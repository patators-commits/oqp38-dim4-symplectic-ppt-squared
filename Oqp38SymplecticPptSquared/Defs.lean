module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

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

end Oqp38SymplecticPptSquared
