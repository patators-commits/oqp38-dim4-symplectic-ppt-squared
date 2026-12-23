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

end Oqp38SymplecticPptSquared
