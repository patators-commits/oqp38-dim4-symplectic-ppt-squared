module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Dimension-4 Symplectic PPT-Squared Resolution and Balanced CCNR Realignment Bounds (Open Quantum Problem 38)

Standalone statement surface formalizing the unconditional resolution of the PPT-squared conjecture
(Open Quantum Problem 38) across the entire 3-parameter `USp(4)` symplectic / Werner / isotropic /
Breuer-Hall Choi family in open dimension `d = 4` via an explicit 4-phase rank-1 separable product
decomposition, together with general finite-dimensional balanced-PPT CCNR realignment bounds and
polarized symplectic Gram inequalities.
-/

namespace Oqp38SymplecticPptSquared

open scoped BigOperators Matrix ComplexConjugate

abbrev D := Fin 4
abbrev Vec := D → ℂ
abbrev Ch := D → D → D → D → ℂ

noncomputable def δ (i j : D) : ℂ :=
  if i = j then 1 else 0

def mate : D → D := ![1, 0, 3, 2]

noncomputable def signJ : D → ℂ := ![1, -1, 1, -1]

def pt (A : Ch) : Ch :=
  fun i j k l => A i j l k

noncomputable def link (A B : Ch) : Ch :=
  fun i j k l => ∑ r, ∑ s, A i j r s * B r s k l

noncomputable def scale (t : ℝ) (A : Ch) : Ch :=
  fun i j k l => (t : ℂ) * A i j k l

noncomputable def product (x y : Vec) : Ch :=
  fun i j k l =>
    (x i * conj (x j)) * (y k * conj (y l))

inductive Sep : Ch → Prop
  | zero : Sep 0
  | productVec (x y : Vec) : Sep (product x y)
  | plus {A B : Ch} : Sep A → Sep B → Sep (A + B)
  | weight (t : ℝ) {A : Ch} :
      0 ≤ t → Sep A → Sep (scale t A)

def PSD (A : Ch) : Prop :=
  ∀ (n : ℕ) (f g : Fin n → D) (z : Fin n → ℂ),
    0 ≤ (∑ i, ∑ j,
      conj (z i) * A (f i) (f j) (g i) (g j) * z j).re

def PPT (A : Ch) : Prop :=
  PSD A ∧ PSD (pt A)

noncomputable def model (a b c : ℝ) : Ch :=
  fun i j k l =>
    (a : ℂ) * (δ i j * δ k l) +
    (b : ℂ) * (δ i k * δ j l) +
    ((c : ℂ) * (signJ k * signJ l)) *
      (δ i (mate l) * δ j (mate k))

noncomputable def breuer (t : ℝ) : Ch :=
  model 1 t t

def InSymplecticFamily (A : Ch) : Prop :=
  ∃ a b c : ℝ, A = model a b c

abbrev M (ι : Type) := Matrix ι ι ℂ

noncomputable def rt {ι : Type} [Fintype ι] (A : M ι) : ℝ :=
  ∑ i, (A i i).re

noncomputable def gram {ι : Type} [Fintype ι] (A : M ι) : M ι :=
  Aᴴ * A

structure SymplecticFrame (ι : Type) [Fintype ι] [DecidableEq ι] where
  a : M ι
  b : M ι
  x : M ι
  y : M ι
  z : M ι
  t : M ι
  hp : gram b = gram a
  hr : gram y + gram t = gram x + gram z
  ht : bᴴ * t = (aᴴ * x)ᴴ
  hz : bᴴ * z = -((aᴴ * y)ᴴ)
  hzero : xᴴ * y + zᴴ * t = 0

noncomputable def frameP {ι : Type} [Fintype ι] [DecidableEq ι] (H : SymplecticFrame ι) : M ι :=
  gram H.a

noncomputable def frameR {ι : Type} [Fintype ι] [DecidableEq ι] (H : SymplecticFrame ι) : M ι :=
  gram H.x + gram H.z

noncomputable def frameCorr {ι : Type} [Fintype ι] [DecidableEq ι] (H K : SymplecticFrame ι) : ℝ :=
  rt ((H.aᴴ * H.x) * (K.aᴴ * K.x)ᴴ) + rt ((H.aᴴ * H.y) * (K.aᴴ * K.y)ᴴ)

noncomputable def frameCost {ι : Type} [Fintype ι] [DecidableEq ι] (H K : SymplecticFrame ι) : ℝ :=
  rt (frameR H * frameP K)

structure PPTGram (α ι : Type) [Fintype ι] [DecidableEq ι] where
  u : α → M ι
  v : α → M ι
  ppt : ∀ i j, (u i)ᴴ * u j = (v j)ᴴ * v i

noncomputable def blk {α ι : Type} [Fintype ι] [DecidableEq ι] (A : PPTGram α ι) (i j : α) : M ι :=
  (A.u i)ᴴ * A.u j

noncomputable def energy {α ι : Type} [Fintype α] [Fintype ι] (f : α → α → M ι) : ℝ :=
  ∑ i, ∑ j, rt (gram (f i j))

noncomputable def marginal {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι] (A : PPTGram α ι) : M ι :=
  ∑ i, gram (A.u i)

noncomputable def pairing {α ι : Type} [Fintype α] [Fintype ι] (f g : α → α → M ι) : ℝ :=
  ∑ i, ∑ j, rt ((f i j)ᴴ * g i j)

noncomputable def testAction {α β ι : Type} [Fintype β] (U : α → α → β → β → ℂ)
    (f : β → β → M ι) : α → α → M ι :=
  fun i j => ∑ k, ∑ l, U i j k l • f k l

def Contractive {α β : Type} [Fintype α] [Fintype β]
    (U : α → α → β → β → ℂ) (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ f : β → β → M ι, energy (testAction U f) ≤ energy f


/-- **Dimension-4 Symplectic `PPT^2` Separability (`Open Quantum Problem 38` on the `USp(4)` Family)**:
for any two `PPT` maps in the 3-parameter dimension-4 symplectic / Werner / isotropic / Breuer-Hall
Choi family `model a b c`, their composition `link A B` belongs to the explicit finite cone `Sep` of
rank-1 separable / entanglement-breaking product operators. -/
theorem dim4_symplectic_ppt_composition_separable :
    (∀ a b c d e f : ℝ,
      PPT (model a b c) → PPT (model d e f) →
      Sep (link (model a b c) (model d e f))) ∧
    (∀ A B : Ch,
      InSymplecticFamily A → InSymplecticFamily B →
      PPT A → PPT B → Sep (link A B)) := by
  sorry

/-- **Exact Bilinear Composition Law and Breuer-Hall Ray Entanglement-Breaking Closure (`d = 4`)**:
exact algebraic multiplication formula for `link (model a b c) (model d e f)` and unconditional
separability of `link (breuer t) (breuer s)` for all `s, t ∈ [0, 1]` along the Breuer-Hall ray. -/
theorem dim4_symplectic_composition_law_and_breuer_ray :
    (∀ a b c d e f : ℝ,
      link (model a b c) (model d e f) =
        model (4 * a * d + a * (e + f) + d * (b + c))
          (b * e + c * f) (b * f + c * e)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      Sep (link (breuer t) (breuer s))) := by
  sorry

/-- **General Balanced-PPT Dual CCNR / Realignment Impenetrability**:
for any finite-dimensional `PPT` Gram factorizations `A` and `B` with equal marginals
(`marginal A = marginal B`) and any energy-contractive realignment operator `U`,
`pairing (blk A) (testAction U (blk B)) ≤ rt (marginal A * marginal B)`. -/
theorem balanced_ppt_ccnr_realignment_bound {α β ι : Type}
    [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
    (A : PPTGram α ι) (B : PPTGram β ι)
    (U : α → α → β → β → ℂ)
    (hu : Contractive U ι)
    (hm : marginal A = marginal B) :
    pairing (blk A) (testAction U (blk B)) ≤
      rt (marginal A * marginal B) := by
  sorry

/-- **Polarized Symplectic Gram Inequality, Breuer-Hall Gap Nonnegativity, and Frobenius Star Bound**:
every pair of canonical symplectic Gram frames `H, K` satisfies `2 corr(H, K) ≤ cost(H, K) + cost(K, H)`,
`0 ≤ 4 (cost(H, K) + cost(K, H) - 2 corr(H, K))`, and `2 blockPurity(H) ≤ marginalPurity(H)`. -/
theorem symplectic_frame_polarized_star_and_purity_bound {ι : Type}
    [Fintype ι] [DecidableEq ι] (H K : SymplecticFrame ι) :
    2 * frameCorr H K ≤ frameCost H K + frameCost K H ∧
    0 ≤ 4 * (frameCost H K + frameCost K H - 2 * frameCorr H K) ∧
    2 * (2 * (rt (frameP H * frameP H) + rt (frameR H * frameR H)) + 4 * frameCorr H H) ≤
      4 * rt ((frameP H + frameR H) * (frameP H + frameR H)) := by
  sorry

end Oqp38SymplecticPptSquared
