import Mathlib

/-!
# The balanced coloring theorem (Golubitsky–Stewart)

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




/-- A subspace `S` of `ℝⁿ` is *flow invariant* under `f` if `f` maps `S` into itself,
i.e. ` ∀x ∈ S → f x ∈ S`.
-/
def flow_invariant {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
   (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
   Set.MapsTo f S S
