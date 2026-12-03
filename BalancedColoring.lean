import Mathlib

/-!
# The balanced coloring theorem (Golubitsky–Stewart)
Disclaimer: I used Claude in this repository. My main goal was to learn Lean while
formalizing this theorem. I began by writing the Lean code myself and used Claude to
check best practices in Mathlib.

Let `N` be a network with set of nodes `C`, and let `⋈` be a coloring (equivalence relation)
on `C`. Then the polydiagonal `Δ_⋈` is flow-invariant under every admissible vector field
on `N` if and only if `⋈` is balanced.

Here "S corresponds to a balanced polydiagonal" is made precise by quantifying over
colorings: the subspaces in question are exactly the polydiagonals
`Δ_⋈ = {x : ∀ c d, c ⋈ d → x c = x d}`, and the condition on `S = Δ_⋈` is that `⋈` is
balanced. A stronger version says *every* subspace `S` that is invariant under all
admissible vector fields is of the form `Δ_⋈` for a balanced `⋈`, but we will not prove
that here.

Dependent definitions:
1. Network.
   Not in Mathlib (there is nothing on coupled cell networks).
   Closest structure: `Quiver` (`Mathlib/Combinatorics/Quiver/Basic.lean`), which allows
   multiple arrows between two cells (`a ⟶ b` is a `Type`). Multiplicity matters here,
   because balance counts input arrows. `Digraph` (`Mathlib/Combinatorics/Digraph/Basic.lean`)
   is only a relation, so it cannot express multiple arrows. Cell types and arrow types
   (labels, or equivalence relations on cells and arrows) still need to be added on top.
2. Admissible vector field.
   Not in Mathlib. For a map `f : (C → E) → (C → E)` (cell phase space `E`),
   `f` is admissible if each component `f c` depends only on `x c` and on `x (source a)`
   for the input arrows `a` of `c`, and `f c` and `f d` are given by the same function
   (up to an arrow-type-preserving bijection of inputs) whenever `c` and `d` are
   input-equivalent.
   - Input set
   - Input isomorphism
   - Pullback map
3. Flow-invariant.
   Mathlib has `IsInvariant ϕ s` (`Mathlib/Dynamics/Flow.lean`): `∀ t, MapsTo (ϕ t) s s`.
   But it needs a global flow `ϕ : τ → α → α`, and an admissible vector field generally
   only has a local flow. Integral curves are available: `IsIntegralCurveOn γ v s`
   (`Mathlib/Analysis/ODE/Basic.lean`), with uniqueness in `Mathlib/Analysis/ODE/ExistUnique.lean`.
   Suggested definition (the one used by Stewart–Golubitsky–Pivato): a subspace `S` is
   flow-invariant for `f` if `f(S) ⊆ S`, i.e. `Set.MapsTo f S S`. For a linear subspace and
   a locally Lipschitz `f`, this is equivalent to "solutions starting in `S` stay in `S`".
   That equivalence can be a separate lemma, which keeps the main theorem free of ODEs.
4. Balanced coloring.
   Not in Mathlib. (`SimpleGraph.Coloring` requires adjacent vertices to get different
   colors, so it is the wrong notion. `Mathlib/Data/Set/Equitable.lean` is about functions
   whose values differ by at most 1, which is unrelated.)
   Represent a coloring as `⋈ : Setoid C`, or as `κ : C → K` together with
   `Setoid.ker κ` (`Mathlib/Order/Setoid/Basic.lean`). `⋈` is balanced if whenever
   `c ⋈ d`, there is an arrow-type-preserving bijection `I(c) ≃ I(d)` between input
   arrows such that corresponding arrows have `⋈`-related sources.
5. Balanced polydiagonal.
   Not in Mathlib. `Δ_⋈ := {x : C → E | ∀ c d, c ⋈ d → x c = x d}`; as a
   `Submodule ℝ (C → E)` this is easy to define directly.
-/

/-- Here, I treat a Network as a structure N = (V,A,s,t) where
1. V is the set of vertices,
2. A is the set of arrows
3. s : A → V is the source map
4. t : A → V is the target map
There are also different types of nodes and arrows, which
we define as the functions nodeType and arrowType. Note that
two arrows of the same type must have sources of the same
type and targets of the same type

Note: this theorem could also be proven with the quiver formalism
`Mathlib/Combinatorics/Quiver/Basic.lean`
-/
@[ext]
structure Network (V A Vtypes Atypes : Type*) where
-- Note V A Vtyp Atyp are arbitrary types.
-- To instantiate, use (Fin n) as in the example below
   s : A → V
   t : A → V
   nodeType : V → Vtypes
   arrowType : A → Atypes
   -- Arrows can only have the same type if their source and target nodes are the same
   compatible : ∀ a b, arrowType a = arrowType b →
   nodeType (s a) = nodeType (s b) ∧ nodeType (t a) = nodeType (t b)

/-- 3 cells and 2 arrows, `0 → 1` and `0 → 2`. Cell 0 has type 0, cells 1 and 2
have type 1, and both arrows have type 0. -/
example : Network (Fin 3) (Fin 2) (Fin 2) (Fin 1) where
  s := ![0, 0]
  t := ![1, 2]
  nodeType := ![0, 1, 1]
  arrowType := ![0, 0]
  compatible := by decide -- Lean can check finitely many cases for a and b

section
variable {V A Vtypes Atypes : Type*} [Finite A] (N : Network V A Vtypes Atypes)

/-- InputSet:
Given a network `N` and a node `v`, this returns the set of
arrows with t a = v
-/
def InputSet (v : V) : (Set A) := {a | N.t a = v}

/-- IsInputIso
If we declare that for a Network, two vertices u and v are
input isomorphic, there exists a arrow type preserving bijection
between the input sets to u and v

/ -- InputIso
An arrow type preserving bijection between input sets
-/
structure InputIso (u v : V) where
   toEquiv : InputSet N u ≃ InputSet N v -- bijection between sets
   type_eq : ∀ a, N.arrowType (toEquiv a) = N.arrowType a --arrow types preserved
/-- InputEquivalent
Nodes are input equivalent if they have the same node type and
the set of input isomorphisms is nonempty.
-/
def InputEquivalent (u v : V) : Prop :=
   N.nodeType u = N.nodeType v ∧ Nonempty (InputIso N u v)


-- Node compatibility follows since it's a function on nodeType
section
variable {NodeSpace : Vtypes → Type*}

variable (NodeSpace) in
abbrev InputState (v : V) := (a : InputSet N v) → NodeSpace (N.nodeType (N.s a))

omit [Finite A] in
theorem InputIso.source_type_eq (u v : V) (β : InputIso N u v) (a : InputSet N u) :
   N.nodeType (N.s (β.toEquiv a)) = N.nodeType (N.s a) := by
   have ateq : N.arrowType (β.toEquiv a) = N.arrowType a := β.type_eq a
   have seq {a b : A} : N.arrowType a = N.arrowType b
      → N.nodeType (N.s a) = N.nodeType (N.s b) := by
      intro h
      exact (N.compatible a b h).1
   exact seq ateq


def InputIso.pullback (u v : V) (β : InputIso N u v) :
   InputState N NodeSpace v → InputState N NodeSpace u :=
   fun z a ↦ InputIso.source_type_eq N u v β a ▸ z (β.toEquiv a)

/-- Admissible
A vector field f is admissible if there exists
-/
structure Admissible where
   VecField : ((u : V) → NodeSpace (N.nodeType u)) → ((v : V) → NodeSpace (N.nodeType v))
   -- For each vertex, there should be a function that takes two arguments:
   -- (1) the state of the cell and (2) the state of the input vectors
   comp_map : (v : V) → NodeSpace (N.nodeType v)
   → InputState N NodeSpace v → NodeSpace (N.nodeType v)
    -- domain condition: f_v only sees x v and the inputs of v
   domain : ∀ x : ((u : V) → NodeSpace (N.nodeType u)), ∀  (v : V),
   VecField x v = comp_map v (x v) (fun a : InputSet N v ↦ x (N.s a))
    -- pullback condition: input-equivalent cells use the same function, up to β
   pullback : ∀ u v, (type_eq : N.nodeType u = N.nodeType v) → ∀ β : InputIso N u v,
      ∀ (y : NodeSpace (N.nodeType u)),
      ∀ (z : InputState N NodeSpace v),
      comp_map v (type_eq ▸ y) z = type_eq ▸ comp_map u y ((InputIso.pullback N u v β) z)


end -- End section with {NodeSpace}

end -- End  section with {V A Vtypes Atypes : Type*} (N : Network V A Vtypes Atypes)


/-- A subspace `S` of `ℝⁿ` is *flow invariant* under `f` if `f` maps `S` into itself,
i.e. ` ∀x ∈ S → f x ∈ S`.
-/
def flow_invariant {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
   (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
   Set.MapsTo f S S
