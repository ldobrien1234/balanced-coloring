import Mathlib

/-!
# The balanced coloring theorem (Golubitsky–Stewart)
Disclaimer: I used Claude in this repository. My main goal was to learn Lean while
formalizing this theorem. I began by writing the Lean code myself and used Claude to
check best practices in Mathlib.

**Theorem.** Let `N` be a network with nodes `C` and let `⋈` be a coloring (an equivalence
relation on `C`). The polydiagonal `Δ_⋈ = {x | ∀ c d, c ⋈ d → x c = x d}` is flow-invariant
under every admissible vector field on `N` if and only if `⋈` is balanced.

(The stronger statement, that every subspace invariant under all admissible vector fields
is a balanced polydiagonal, is not proved here.)

## Main definitions
- `Network`: nodes, arrows, source/target maps, and node/arrow types.
- `InputSet`, `InputIso`, `InputEquivalent`: input arrows of a node and arrow-type-preserving
  bijections between them.
- `Admissible`: a vector field whose component at each node depends only on that node and
  its inputs, with input-equivalent nodes using the same function.
- `FlowInvariant`: `f` maps `S` into itself. For a linear subspace and locally Lipschitz `f`,
  this is equivalent to solutions starting in `S` staying in `S`.
-/


/-- A network `N = (V, A, s, t)` with nodes of type `V`, arrows of type `A`, a source map
`s : A → V` and a target map `t : A → V`. Each node and each arrow also carries a type,
given by `nodeType : V → Vtypes` and `arrowType : A → Atypes`. Two arrows of the same type
must have sources of the same type and targets of the same type.

All of `V`, `A`, `Vtypes` and `Atypes` are arbitrary types; for a finite network, use `Fin n`
as in the example below.

This could also be set up using Mathlib's `Quiver` (`Mathlib/Combinatorics/Quiver/Basic.lean`).
-/
structure Network (V A Vtypes Atypes : Type*) where
  /-- The source map, sending each arrow to the node it starts at. -/
  s : A → V
  /-- The target map, sending each arrow to the node it ends at. -/
  t : A → V
  /-- The type of each node. -/
  nodeType : V → Vtypes
  /-- The type of each arrow. -/
  arrowType : A → Atypes
  /-- Arrows of the same type have sources of the same type and targets of the same type. -/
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
variable {V A Vtypes Atypes : Type*} (N : Network V A Vtypes Atypes)

/-- The input set of a node `v`: the set of arrows of `N` whose target is `v`. -/
def InputSet (u : V) : (Set A) := {a | N.t a = u}

/-- An input isomorphism from `u` to `v`: an arrow-type-preserving bijection from the input
set of `u` to the input set of `v`. -/
structure InputIso (u v : V) where
  /-- The underlying bijection between the input sets. -/
  toEquiv : InputSet N u ≃ InputSet N v
  /-- The bijection preserves arrow types. -/
  type_eq : ∀ a, N.arrowType (toEquiv a) = N.arrowType a

/-- Two nodes are input equivalent if they have the same node type and there is an input
isomorphism between them. -/
def InputEquivalent (u v : V) : Prop :=
  N.nodeType u = N.nodeType v ∧ Nonempty (InputIso N u v)


section
variable {NodeSpace : Vtypes → Type*} -- Node compatibility follows since it's a function on VTypes

variable (NodeSpace) in
/-- The state of the inputs to `v`: for each arrow `a` in the input set of `v`, maps to a point in
the node space of the source of `a`. -/
abbrev InputState (u : V) := (a : InputSet N u) → NodeSpace (N.nodeType (N.s a))

/-- An input isomorphism `β` from `u` to `v` preserves the node types of sources: the source
of `β a` has the same node type as the source of `a`. -/
theorem InputIso.source_type_eq (u v : V) (β : InputIso N u v) (a : InputSet N u) :
    N.nodeType (N.s (β.toEquiv a)) = N.nodeType (N.s a) := by
  have ateq : N.arrowType (β.toEquiv a) = N.arrowType a := β.type_eq a
  have seq {a b : A} : N.arrowType a = N.arrowType b
      → N.nodeType (N.s a) = N.nodeType (N.s b) := by
    intro h
    exact (N.compatible a b h).1
  exact seq ateq

/-- Pull back an input state of `v` to an input state of `u` along an input isomorphism `β`
from `u` to `v`: the input to `u` from `a` is defined as the input of `v` from `β a`. -/
def InputIso.pullback (u v : V) (β : InputIso N u v) :
    InputState N NodeSpace v → InputState N NodeSpace u :=
  -- z : InputState N NodeSpace v
  -- a : InputSet N u
  -- z (β.toEquiv a) : NodeSpace (N.nodeType (N.s (β.toEquiv a)))
  -- source_type_eq casts the above to NodeSpace (N.nodeType (N.s a))
  -- fun z a ↦ InputIso.source_type_eq N u v β a ▸ z (β.toEquiv a)
  fun z a ↦ cast (congrArg NodeSpace (InputIso.source_type_eq N u v β a)) (z (β.toEquiv a))

/-- Given a state associated with the network `x` and a node `u`,
this function returns the state of the nodes with arrows to `u`. -/
def inputStateInstance (x : (v : V) → NodeSpace (N.nodeType v)) (u : V) :
    InputState N NodeSpace u := fun a : InputSet N u ↦ x (N.s a)

/-- An admissible vector field on `N`: a vector field `map` whose component at each node
`v` is given by a function `compMap v` of the state of `v` and the states of its inputs, such
that nodes of the same type related by an input isomorphism `β` use the same function, up to
reordering the inputs by any such `β`. -/
structure Admissible where
  /-- The vector field on the total state space. -/
  map : ((u : V) → NodeSpace (N.nodeType u)) → ((v : V) → NodeSpace (N.nodeType v))
  /-- For each node `v`, the component function, taking the state of `v` and the state of its
  inputs. -/
  compMap : (u : V) → NodeSpace (N.nodeType u)
      → InputState N NodeSpace u → NodeSpace (N.nodeType u)
  /-- Domain condition: the component of `map` at `v` depends only on the state of `v`
  and the states of its inputs. -/
  domain : ∀ x : ((u : V) → NodeSpace (N.nodeType u)), ∀  (v : V),
      map x v = compMap v (x v) (inputStateInstance N x v)
  /-- Pullback condition: nodes of the same type related by an input isomorphism `β` use the
  same component function, up to pulling back the inputs via any such `β`. -/
  pullback : ∀ u v, (type_eq : N.nodeType u = N.nodeType v) → ∀ β : InputIso N u v,
      ∀ (y : NodeSpace (N.nodeType u)),
      ∀ (z : InputState N NodeSpace v),
      compMap v (cast (congrArg NodeSpace type_eq) y) z -- NodeSpace (N.nodeType v)
      =  cast (congrArg NodeSpace type_eq) (compMap u y ((InputIso.pullback N u v β) z))

section
variable {colors : Type*}
section
variable (κ : V → colors) -- coloring map maps vertices to colors

/-- A coloring is `NodeBalanced` if nodes colored the same have the same node type -/
def NodeBalanced : Prop := ∀ u v : V, κ u = κ v → N.nodeType u = N.nodeType v

/-- A coloring is `InputBalanced` if for any vertices `u`, `v` colored the same,
there exists a color preserving isomorphism between their input sets -/
def InputBalanced : Prop := ∀ u v : V, κ u = κ v → ∃ β : InputIso N u v,
    ∀ a : InputSet N u, κ (N.s a) = κ (N.s (β.toEquiv a))

/-- A coloring is balanced means it is node balanced and input balanced -/
def isBalanced : Prop := (NodeBalanced N κ) ∧ (InputBalanced N κ)

/-- For a given balanced coloring, there is a corresponding subspace
of the state space where nodes of the state space are synchronous/equal -/
def BalancedPolydiagonal (node_balanced : NodeBalanced N κ) :
    (Set ((u : V) → NodeSpace (N.nodeType u))) :=
  {x : (u : V) → NodeSpace (N.nodeType u) | ∀ u v : V, (h : κ u = κ v)
    → cast (congrArg NodeSpace (node_balanced u v h)) (x u) = x v}

/-- A set `S` of `ℝⁿ` is flow invariant under `f` if `f` maps `S` into itself,
i.e. `∀ x ∈ S, f x ∈ S`. -/
def FlowInvariant (S : Set ((u : V) → NodeSpace (N.nodeType u)))
    (map : ((u : V) → NodeSpace (N.nodeType u)) → ((v : V) → NodeSpace (N.nodeType v))) :
    Prop := Set.MapsTo map S S

/-- If there's a color-preserving input-isomorphism `β` between two nodes `u` and `v`,
then for any `x` in a balanced polydiagonal, the input state to `u` is equal to the
pullback of the input state of `v` -/
theorem BalancedColoring.pullback_eq (u v : V)
    (nb : NodeBalanced N κ)
    (x : (w : V) → NodeSpace (N.nodeType w))
    (hx : x ∈ BalancedPolydiagonal N κ nb)
    (β : InputIso N u v)
    (hβ : (a : InputSet N u) → κ (N.s a) = κ (N.s (β.toEquiv a))) :
    (InputIso.pullback N u v β) (inputStateInstance N x v) = inputStateInstance N x u := by
  ext a
  simp only [InputIso.pullback, inputStateInstance]
  have color_eq : κ (N.s (β.toEquiv a)) = κ (N.s a) := (hβ a).symm
  exact hx (N.s (β.toEquiv a)) (N.s a) color_eq

#check congrArg

/-- `BalancedColoringForward` is the forward direction of the balanced
coloring theorem. If a coloring is balanced, then the balanced polydiagonal
is invariant under all admissible maps. We also must assume that every
node space is Nontrivial (i.e. that it contains at least 2 elements).
-/
theorem BalancedColoringForward (bal : isBalanced N κ) :
    -- iff the balanced polydiagonal Δ_κ  is flow invariant under all admissible maps
    ∀ F : Admissible (NodeSpace := NodeSpace) N,
    FlowInvariant N (BalancedPolydiagonal N κ bal.1) F.map := by
  intro F x xΔ u v col_eq
  have ⟨β,col_pres⟩ := bal.2 u v col_eq
  have node_state_eq := xΔ u v col_eq -- x u = x v
  -- Vector field at node w can be written as the component map
  have domain_u (w : V) : F.map x w =
      F.compMap w (x w) (inputStateInstance N x w) := F.domain x w
  have fufv := F.pullback u v (bal.1 u v col_eq) β
  have fufu_p := BalancedColoring.pullback_eq N κ u v bal.1 x xΔ β col_pres
  rw [domain_u u, domain_u v]
  rw[<-node_state_eq]
  rw [fufv (x u) (inputStateInstance N x v)]
  rw [fufu_p]

end -- End section with (κ : V → colors)

/-- If no input isomorphism from `u` to `v` matches up the input states (when
the full state is `x`) then some admissible map applied to `x` has
`u` and `v` components that are not equal. -/
theorem Admissible.exists_separating_components [∀ i, Nontrivial (NodeSpace i)]
    {x : (u : V) → NodeSpace (N.nodeType u)}
    (u v : V)
    (type_eq : N.nodeType u = N.nodeType v) :
    (
    ∀ (β : InputIso N u v), ∃ (a : InputSet N u),
    x (N.s a) ≠ cast (congrArg NodeSpace (InputIso.source_type_eq N u v β a))
    (x (N.s (β.toEquiv a)))
    )
    → (∃ F : Admissible N, cast (congrArg NodeSpace type_eq) (F.map x u) ≠ F.map x v) := by
    intro hyp
    let F := fun
    sorry

#check congrArg

/-- `colorSetoid` is a Setoid (set with equivalence relation) defined from
a set `S`. We say that two nodes `u` and `v` are equivalent if `x u = x v`
for all `x ∈ S`.
-/
def colorSetoid (S : Set ((u : V) → NodeSpace (N.nodeType u))) : Setoid V where
  r u v := ∃ h : N.nodeType u = N.nodeType v,
      ∀ x ∈ S, cast (congrArg NodeSpace h) (x u) = x v
  iseqv := {
    refl := by
      intro v
      exact ⟨rfl, fun x xs ↦ rfl⟩
    symm := by
      rintro u v conc
      rcases conc with ⟨ntype_uv, xu_eq_xv⟩
      refine ⟨Eq.symm ntype_uv, fun x xs ↦ Eq.symm ?_⟩
      rw [<-(xu_eq_xv x xs)]
      have node_space_eq := congrArg NodeSpace ntype_uv
      rw [cast_cast node_space_eq node_space_eq.symm, cast_eq]
    trans := by
      rintro u v w uv vw
      rcases uv with ⟨ntype_uv, xu_xv⟩
      rcases vw with ⟨ntype_vw, xv_xw⟩
      refine ⟨Eq.trans ntype_uv ntype_vw, fun x xs ↦ ?_⟩
      have xu_xv_c := xu_xv x xs
      have xv_xw_c := xv_xw x xs
      rw [<-xu_xv_c] at xv_xw_c
      rw [cast_cast (congrArg NodeSpace ntype_uv) (congrArg NodeSpace ntype_vw)] at xv_xw_c
      exact xv_xw_c }


/-- `BalancedColoringBackwards` is the backwards direction of the balanced
coloring theorem. We prove the following version: if a subspace `Δ`
is invariant under all admissible maps `F`, then `Δ` is a balanced
polydiagonal
-/
theorem BalancedColoringBackward
    -- assume each nodespace is a module over ℝ
    [∀ i, AddCommGroup (NodeSpace i)] [∀ i, Module ℝ (NodeSpace i)] [∀ i, Nontrivial (NodeSpace i)]
    (S : Submodule ℝ ((u : V) → NodeSpace (N.nodeType u))) -- S is a submodule
    (all_inv : ∀ F : Admissible (NodeSpace := NodeSpace) N, FlowInvariant N S F.map) :
    ∃ (κ : V → V) (col_bal : isBalanced N κ),
    -- Assert that S is a set in addition to a submodule
    BalancedPolydiagonal N κ col_bal.1 = (S : Set ((u : V) → NodeSpace (N.nodeType u))) := by
    -- Quotient.mk maps an element to it's equivalence class
    -- Quotient.out maps an equivalence class to a representative element
    -- In total, col maps each node u to its equivalence class (given by S)
    let col : V → V := fun u ↦ Quotient.out
        (Quotient.mk (colorSetoid N (S : Set ((u : V) → NodeSpace (N.nodeType u)))) u)
    have is_bal : isBalanced N col := by
      simp only [isBalanced]
      constructor
      · simp only [NodeBalanced]
        rintro u v col_eq
        have uv : (colorSetoid N (S : Set ((u : V) → NodeSpace (N.nodeType u)))).r u v := by
          unfold col at col_eq
          rw [Quotient.out_inj] at col_eq
          exact Quotient.exact col_eq
        exact uv.1
      · simp only [InputBalanced]
        rintro u v col_eq
        contrapose! all_inv
    sorry

#print Quotient.exact
#print Quotient.out_eq

/-- `BalancedColoringTheorem` states that a coloring is balanced if and only
if its corresponding polydiagonal `Δ_κ` is invariant under all admissible maps.
Since we haven't assumed that each node space is `ℝ^n` for some `N`, we must
assume that each NodeSpace contains at least two elements, otherwise the backwards
direction is false -/

end -- End section with {colors}
end -- End section with {NodeSpace}
end -- End section with {V A Vtypes Atypes : Type*} (N : Network V A Vtypes Atypes)
