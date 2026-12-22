module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Oqp38SymplecticPptSquared.Core
private theorem re_fin_sum {κ : Type} [Fintype κ]
    (f : κ → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  let L : ℂ →+ ℝ :=
    { toFun := Complex.re
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum L f Finset.univ

/-!
  I. Матрицы Грама.
  Все матрицы допускают дополнение нулевыми строками.
-/

namespace Gram

variable {ι : Type} [Fintype ι]

abbrev M (ι : Type) := Matrix ι ι ℂ

def rt (A : M ι) : ℝ :=
  ∑ i, (A i i).re

def gram (A : M ι) : M ι :=
  Aᴴ * A

theorem rt_add (A B : M ι) :
    rt (A + B) = rt A + rt B := by
  simp [rt, Finset.sum_add_distrib]

theorem rt_sub (A B : M ι) :
    rt (A - B) = rt A - rt B := by
  simp [rt, Finset.sum_sub_distrib]

theorem rt_adj (A : M ι) :
    rt (Aᴴ) = rt A := by
  simp [rt, Matrix.conjTranspose_apply, Complex.star_def]

theorem rt_cycle (A B : M ι) :
    rt (A * B) = rt (B * A) := by
  simp only [rt, Matrix.mul_apply, re_fin_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_comm]

theorem gram_nonneg (A : M ι) :
    0 ≤ rt (gram A) := by
  simp only [rt, gram, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, re_fin_sum]
  refine Finset.sum_nonneg ?_
  intro i _
  refine Finset.sum_nonneg ?_
  intro j _
  simp only [Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem gram_neg (A : M ι) :
    gram (-A) = gram A := by
  classical
  simp [gram]

theorem hs_symm (A B : M ι) :
    rt (Aᴴ * B) = rt (Bᴴ * A) := by
  have h := rt_adj (Aᴴ * B)
  simpa only [Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using h.symm

/-- Неравенство из квадрата нормы A - B. -/
theorem hs_two (A B : M ι) :
    2 * rt (Aᴴ * B) ≤ rt (gram A) + rt (gram B) := by
  classical
  have h := gram_nonneg (A - B)
  unfold gram at h ⊢
  simp only [Matrix.conjTranspose_sub,
    sub_mul, mul_sub, rt_sub] at h
  rw [hs_symm B A] at h
  linarith only [h]

theorem gram_rotate (A B : M ι) :
    rt (gram (A * Bᴴ)) = rt (gram A * gram B) := by
  classical
  simp only [gram, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [rt_cycle B]
  simp only [mul_assoc]

/-- Перекрёстная оценка без обращения матриц. -/
theorem crossed (a x b t : M ι) :
    2 * rt ((aᴴ * x) * (bᴴ * t)) ≤
      rt (gram x * gram b) + rt (gram a * gram t) := by
  classical
  have h := hs_two (a * tᴴ) (x * bᴴ)
  have e :
      rt ((a * tᴴ)ᴴ * (x * bᴴ)) =
        rt ((aᴴ * x) * (bᴴ * t)) := by
    simp only [Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
    rw [rt_cycle t]
    simp only [mul_assoc]
  rw [e, gram_rotate, gram_rotate] at h
  exact h.trans_eq (add_comm _ _)

/-!
  II. Симплектический блок.

  Четыре столбца матрицы Грама имеют вид

       a  0  x  y
       0  b  z  t

  Их матрица Грама имеет каноническую форму H
  с диагональными блоками P,P,R,R.
-/

structure Frame (ι : Type) [Fintype ι] [DecidableEq ι] where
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

section FrameResults

variable [DecidableEq ι]

def P (H : Frame ι) : M ι :=
  gram H.a

def R (H : Frame ι) : M ι :=
  gram H.x + gram H.z

def X (H : Frame ι) : M ι :=
  H.aᴴ * H.x

def Y (H : Frame ι) : M ι :=
  H.aᴴ * H.y

def corr (H K : Frame ι) : ℝ :=
  rt (X H * (X K)ᴴ) + rt (Y H * (Y K)ᴴ)

def cost (H K : Frame ι) : ℝ :=
  rt (R H * P K)

theorem corr_symm (H K : Frame ι) :
    corr H K = corr K H := by
  have hx := rt_adj (X H * (X K)ᴴ)
  have hy := rt_adj (Y H * (Y K)ᴴ)
  simp only [Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at hx hy
  unfold corr
  rw [hx, hy]

private theorem half_bound (H K : Frame ι) :
    2 * corr H K ≤
      rt ((gram H.x + gram H.y) * gram K.a) +
      rt ((gram K.t + gram K.z) * gram H.a) := by
  have hx := crossed H.a H.x K.b K.t
  have hy := crossed H.a H.y K.b (-K.z)
  rw [K.ht, K.hp, rt_cycle (gram H.a) (gram K.t)] at hx
  rw [mul_neg, K.hz, neg_neg, K.hp, gram_neg,
    rt_cycle (gram H.a) (gram K.z)] at hy
  simp only [corr, X, Y, add_mul, rt_add]
  linarith only [hx, hy]

private theorem paired_cost (H K : Frame ι) :
    rt ((gram H.x + gram H.y) * gram K.a) +
    rt ((gram H.t + gram H.z) * gram K.a) =
      2 * cost H K := by
  have h := congrArg
    (fun A : M ι => rt (A * gram K.a)) H.hr
  simp only [cost, R, P, add_mul, rt_add] at h ⊢
  linarith only [h]

/-- Поляризованная версия леммы (★). -/
theorem polarized_star (H K : Frame ι) :
    2 * corr H K ≤ cost H K + cost K H := by
  have h := add_le_add (half_bound H K) (half_bound K H)
  rw [corr_symm K H] at h
  have h₁ := paired_cost H K
  have h₂ := paired_cost K H
  linarith only [h, h₁, h₂]

/-- Точное ядро положительности функционала BH. -/
def bhGap (H K : Frame ι) : ℝ :=
  4 * (cost H K + cost K H - 2 * corr H K)

theorem bhGap_nonneg (H K : Frame ι) :
    0 ≤ bhGap H K := by
  unfold bhGap
  exact mul_nonneg (by norm_num)
    (sub_nonneg.mpr (polarized_star H K))

/-- Квадрат нормы Фробениуса канонического блока H. -/
def blockPurity (H : Frame ι) : ℝ :=
  2 * (rt (P H * P H) + rt (R H * R H)) +
  4 * corr H H

/-- Квадрат нормы маргинала 2(P+R). -/
def marginalPurity (H : Frame ι) : ℝ :=
  4 * rt ((P H + R H) * (P H + R H))

theorem star_bound (H : Frame ι) :
    2 * blockPurity H ≤ marginalPurity H := by
  have h := polarized_star H H
  unfold cost at h
  simp only [blockPurity, marginalPurity,
    add_mul, mul_add, rt_add]
  rw [rt_cycle (P H) (R H)]
  linarith only [h]

end FrameResults

/-!
  III. Критерий редукции через две факторизации Грама.

  u задаёт исходный положительный блок,
  v задаёт положительный частично транспонированный блок.
-/

structure PPTGram (α ι : Type) [Fintype ι]
    [DecidableEq ι] where
  u : α → M ι
  v : α → M ι
  ppt : ∀ i j, (u i)ᴴ * u j = (v j)ᴴ * v i

variable {α β : Type}

def blk [DecidableEq ι] (A : PPTGram α ι)
    (i j : α) : M ι :=
  (A.u i)ᴴ * A.u j

theorem ppt_pair [DecidableEq ι]
    (A : PPTGram α ι) (i j : α) :
    rt (gram (blk A i j)) ≤
      rt (gram (A.u i) * gram (A.u j)) := by
  have h := crossed (A.u j) (A.u i) (A.v j) (A.v i)
  have hi : gram (A.v i) = gram (A.u i) :=
    (A.ppt i i).symm
  have hj : gram (A.v j) = gram (A.u j) :=
    (A.ppt j j).symm
  rw [← A.ppt i j, hi, hj,
    rt_cycle (gram (A.u j)) (gram (A.u i))] at h
  change rt (((A.u i)ᴴ * A.u j)ᴴ *
    ((A.u i)ᴴ * A.u j)) ≤ _
  rw [Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  linarith only [h]

variable [Fintype α] [Fintype β]

def energy (f : α → α → M ι) : ℝ :=
  ∑ i, ∑ j, rt (gram (f i j))

def marginal [DecidableEq ι]
    (A : PPTGram α ι) : M ι :=
  ∑ i, gram (A.u i)

theorem rt_sum (f : α → M ι) :
    rt (∑ i, f i) = ∑ i, rt (f i) := by
  let L : M ι →+ ℝ :=
    { toFun := rt
      map_zero' := by simp [rt]
      map_add' := fun A B => rt_add A B }
  exact map_sum L f Finset.univ

theorem ppt_reduction [DecidableEq ι]
    (A : PPTGram α ι) :
    energy (blk A) ≤ rt (marginal A * marginal A) := by
  unfold energy marginal
  rw [Finset.sum_mul, rt_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [Finset.mul_sum, rt_sum]
  refine Finset.sum_le_sum ?_
  intro j _
  exact ppt_pair A i j

def pairing (f g : α → α → M ι) : ℝ :=
  ∑ i, ∑ j, rt ((f i j)ᴴ * g i j)

theorem pairing_bound (f g : α → α → M ι) :
    2 * pairing f g ≤ energy f + energy g := by
  unfold pairing energy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro j _
  exact hs_two (f i j) (g i j)

/-- Действие коэффициентов двойственного теста realignment. -/
def testAction (U : α → α → β → β → ℂ)
    (f : β → β → M ι) : α → α → M ι :=
  fun i j => ∑ k, ∑ l, U i j k l • f k l

def Contractive (U : α → α → β → β → ℂ)
    (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ f : β → β → M ι, energy (testAction U f) ≤ energy f

/-- Двойственная оценка CCNR после балансировки. -/
theorem ccnr_balanced [DecidableEq ι]
    (A : PPTGram α ι) (B : PPTGram β ι)
    (U : α → α → β → β → ℂ)
    (hu : Contractive U ι)
    (hm : marginal A = marginal B) :
    pairing (blk A) (testAction U (blk B)) ≤
      rt (marginal A * marginal B) := by
  have h₁ := pairing_bound (blk A) (testAction U (blk B))
  have h₂ := (hu (blk B)).trans (ppt_reduction B)
  have h₃ := ppt_reduction A
  have h := h₁.trans (add_le_add h₃ h₂)
  rw [hm] at h ⊢
  linarith only [h]

end Gram

/-!
  IV. Координатная матрица Чоя в размерности 4.

  Порядок аргументов A i j k l соответствует
  матричному элементу A_(i,k),(j,l).
-/

namespace Choi4

abbrev D := Fin 4
abbrev Vec := D → ℂ
abbrev Ch := D → D → D → D → ℂ

def δ (i j : D) : ℂ :=
  if i = j then 1 else 0

def mate : D → D := ![1, 0, 3, 2]

def signJ : D → ℂ := ![1, -1, 1, -1]

def pt (A : Ch) : Ch :=
  fun i j k l => A i j l k

def link (A B : Ch) : Ch :=
  fun i j k l => ∑ r, ∑ s, A i j r s * B r s k l

def scale (t : ℝ) (A : Ch) : Ch :=
  fun i j k l => (t : ℂ) * A i j k l

def product (x y : Vec) : Ch :=
  fun i j k l =>
    (x i * conj (x j)) * (y k * conj (y l))

/-- Конечный конус положительных произведений. -/
inductive Sep : Ch → Prop
  | zero : Sep 0
  | productVec (x y : Vec) : Sep (product x y)
  | plus {A B : Ch} : Sep A → Sep B → Sep (A + B)
  | weight (t : ℝ) {A : Ch} :
      0 ≤ t → Sep A → Sep (scale t A)

/-- Квадратичная форма с произвольным конечным списком координат. -/
def PSD (A : Ch) : Prop :=
  ∀ (n : ℕ) (f g : Fin n → D) (z : Fin n → ℂ),
    0 ≤ (∑ i, ∑ j,
      conj (z i) * A (f i) (f j) (g i) (g j) * z j).re

def PPT (A : Ch) : Prop :=
  PSD A ∧ PSD (pt A)

def PPTComposition4 : Prop :=
  ∀ A B : Ch, PPT A → PPT B → Sep (link A B)

def twist (A : Ch) : Ch :=
  fun i j k l =>
    signJ k * signJ l * A i j (mate l) (mate k)

private theorem cardD :
    Fintype.card D = 4 :=
  Fintype.card_fin 4

private theorem delta_self (i : D) :
    δ i i = 1 := by
  simp [δ]

private theorem delta_sq (i j : D) :
    δ i j * δ i j = δ i j := by
  by_cases h : i = j <;> simp [δ, h]

private theorem delta_sum (i : D) :
    (∑ j, δ i j) = 1 := by
  simp [δ]

private theorem delta_row (i j : D) :
    (∑ r, δ i r * δ j r) = δ i j := by
  simp [δ, mul_ite]

private theorem mate_mate (i : D) :
    mate (mate i) = i := by
  fin_cases i <;> rfl

private theorem sign_cases (i : D) :
    (signJ i = 1 ∧ signJ (mate i) = -1) ∨
    (signJ i = -1 ∧ signJ (mate i) = 1) := by
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem sign_mate (i : D) :
    signJ (mate i) = -signJ i := by
  rcases sign_cases i with ⟨h, e⟩ | ⟨h, e⟩
  · rw [h, e]
  · rw [h, e, neg_neg]

private theorem sign_sq (i : D) :
    signJ i * signJ i = 1 := by
  rcases sign_cases i with ⟨h, _⟩ | ⟨h, _⟩ <;>
    simp [h]

private theorem delta_mate (i j : D) :
    δ i (mate j) = δ (mate i) j := by
  have he : i = mate j ↔ mate i = j := by
    constructor
    · intro h
      rw [h, mate_mate]
    · intro h
      rw [← h, mate_mate]
  simp only [δ, he]

private theorem delta_mate_mate (i j : D) :
    δ (mate i) (mate j) = δ i j := by
  rw [delta_mate, mate_mate]

private theorem sign_delta (k l : D) :
    signJ k * signJ l * δ (mate l) (mate k) = δ k l := by
  rw [delta_mate_mate]
  by_cases h : k = l
  · subst l
    rw [sign_sq, one_mul]
  · simp [δ, h, Ne.symm h]

theorem conj_delta (i j : D) :
    conj (δ i j) = δ i j := by
  by_cases h : i = j <;> simp [δ, h]

theorem conj_sign (i : D) :
    conj (signJ i) = signJ i := by
  rcases sign_cases i with ⟨h, _⟩ | ⟨h, _⟩ <;>
    simp [h]

theorem double_conj (z : ℂ) :
    conj (conj z) = z := by
  simp

theorem twist_zero : twist 0 = 0 := by
  funext i j k l
  simp [twist]

theorem twist_add (A B : Ch) :
    twist (A + B) = twist A + twist B := by
  funext i j k l
  simp [twist, mul_add]

theorem twist_scale (t : ℝ) (A : Ch) :
    twist (scale t A) = scale t (twist A) := by
  funext i j k l
  simp only [twist, scale]
  ring

theorem twist_product (x y : Vec) :
    twist (product x y) =
      product x (fun k => signJ k * conj (y (mate k))) := by
  funext i j k l
  simp only [twist, product, map_mul, conj_sign, double_conj]
  ring

theorem sep_twist {A : Ch} (h : Sep A) :
    Sep (twist A) := by
  induction h with
  | zero =>
      rw [twist_zero]
      exact Sep.zero
  | productVec x y =>
      rw [twist_product]
      exact Sep.productVec _ _
  | plus _ _ ih₁ ih₂ =>
      rw [twist_add]
      exact Sep.plus ih₁ ih₂
  | weight t ht _ ih =>
      rw [twist_scale]
      exact Sep.weight t ht ih

theorem sep_sum (f : D → Ch) (hf : ∀ i, Sep (f i)) :
    Sep (∑ i, f i) := by
  have aux (s : Finset D) : Sep (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        exact Sep.zero
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact Sep.plus (hf i) ih
  exact aux Finset.univ

/-- Перенос положительности через симплектическое сопряжение. -/
private theorem psd_twist {A : Ch} (h : PSD (pt A)) :
    PSD (twist A) := by
  intro n f g z
  have hp := h n f (fun i => mate (g i))
    (fun i => signJ (g i) * z i)
  refine le_of_le_of_eq hp ?_
  apply congrArg Complex.re
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [pt, twist, map_mul, conj_sign]
  ring

/-!
  V. Симплектически ковариантные отображения.

  model a b c = J(a Δ + b id + c θ).
-/

def model (a b c : ℝ) : Ch :=
  fun i j k l =>
    (a : ℂ) * (δ i j * δ k l) +
    (b : ℂ) * (δ i k * δ j l) +
    ((c : ℂ) * (signJ k * signJ l)) *
      (δ i (mate l) * δ j (mate k))

/-- Симплектическое сопряжение переставляет коэффициенты b и c. -/
private theorem twist_model_all (a b c : ℝ) :
    twist (model a b c) = model a c b := by
  funext i j k l
  simp only [twist, model, mate_mate, sign_mate]
  calc
    _ = (a : ℂ) *
          (δ i j * (signJ k * signJ l * δ (mate l) (mate k))) +
        ((c : ℂ) *
          ((signJ k * signJ k) * (signJ l * signJ l))) *
          (δ i k * δ j l) +
        ((b : ℂ) * (signJ k * signJ l)) *
          (δ i (mate l) * δ j (mate k)) := by
            ring
    _ = _ := by
      simp only [sign_delta, sign_sq, one_mul, mul_one]

theorem twist_model (a b : ℝ) :
    twist (model a b 0) = model a 0 b :=
  twist_model_all a b 0

private theorem signed_mate_entry (i j : D) :
    (signJ i * signJ j) *
      (δ i (mate j) * δ j (mate i)) =
        -δ (mate i) j := by
  rw [delta_mate i j]
  by_cases h : j = mate i
  · subst j
    rw [sign_mate, mul_neg, sign_sq]
    simp only [delta_self, mul_one]
  · simp [δ, h, Ne.symm h]

private theorem model_diag_entry (a b c : ℝ) (i j : D) :
    model a b c i j i j =
      (a : ℂ) * δ i j + (b : ℂ) -
        (c : ℂ) * δ (mate i) j := by
  simp only [model, delta_sq, delta_self, mul_one]
  rw [mul_assoc (c : ℂ), signed_mate_entry,
    mul_neg, sub_eq_add_neg]

private theorem model_diag_row (a b c : ℝ) (i : D) :
    (∑ j, model a b c i j i j) =
      ((a + 4*b - c : ℝ) : ℂ) := by
  simp only [model_diag_entry, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [← Finset.mul_sum, delta_sum,
    Finset.sum_const, Finset.card_univ, cardD, nsmul_eq_mul,
    ← Finset.mul_sum, delta_sum]
  push_cast
  ring

/-- Значение первой двухкоординатной квадратичной формы. -/
private theorem model_pair_value (a b c : ℝ) :
    (model a b c 0 0 2 2 + model a b c 0 3 2 1 +
      (model a b c 3 0 1 2 + model a b c 3 3 1 1)).re =
      2 * (a - c) := by
  have h₀ : model a b c 0 0 2 2 = (a : ℂ) := by
    change (a : ℂ) * (1 * 1) +
      (b : ℂ) * (0 * 0) +
      ((c : ℂ) * (1 * 1)) * (0 * 0) = _
    simp
  have h₁ : model a b c 0 3 2 1 = -(c : ℂ) := by
    change (a : ℂ) * (0 * 0) +
      (b : ℂ) * (0 * 0) +
      ((c : ℂ) * (1 * (-1))) * (1 * 1) = _
    simp
  have h₂ : model a b c 3 0 1 2 = -(c : ℂ) := by
    change (a : ℂ) * (0 * 0) +
      (b : ℂ) * (0 * 0) +
      ((c : ℂ) * ((-1) * 1)) * (1 * 1) = _
    simp
  have h₃ : model a b c 3 3 1 1 = (a : ℂ) := by
    change (a : ℂ) * (1 * 1) +
      (b : ℂ) * (0 * 0) +
      ((c : ℂ) * ((-1) * (-1))) * (0 * 0) = _
    simp
  rw [h₀, h₁, h₂, h₃]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  ring

/-- Значение формы на максимально запутанном векторе. -/
private theorem model_diag_value (a b c : ℝ) :
    (∑ i : D, ∑ j : D, model a b c i j i j).re =
      4 * (a + 4*b - c) := by
  simp only [model_diag_row]
  rw [re_fin_sum]
  simp only [Complex.ofReal_re, Finset.sum_const,
    Finset.card_univ, cardD, nsmul_eq_mul]
  norm_num

/-- Два тестовых вектора для положительности исходной матрицы. -/
private theorem psd_model_constraints (a b c : ℝ)
    (h : PSD (model a b c)) :
    0 ≤ a - c ∧ 0 ≤ a + 4*b - c := by
  constructor
  · have ht := h 2 ![0, 3] ![2, 1] (fun _ => 1)
    simp only [Fin.sum_univ_two, map_one, one_mul, mul_one] at ht
    change 0 ≤
      (model a b c 0 0 2 2 + model a b c 0 3 2 1 +
        (model a b c 3 0 1 2 + model a b c 3 3 1 1)).re at ht
    rw [model_pair_value] at ht
    linarith only [ht]
  · have ht := h 4 (fun i => i) (fun i => i) (fun _ => 1)
    simp only [map_one, one_mul, mul_one] at ht
    change 0 ≤
      (∑ i : D, ∑ j : D, model a b c i j i j).re at ht
    rw [model_diag_value] at ht
    linarith only [ht]

/-- Четыре необходимых PPT-неравенства. -/
theorem ppt_constraints (a b c : ℝ)
    (h : PPT (model a b c)) :
    0 ≤ a - b ∧ 0 ≤ a - c ∧
    0 ≤ a + 4*b - c ∧ 0 ≤ a + 4*c - b := by
  have hp := psd_twist h.2
  rw [twist_model_all] at hp
  have h₁ := psd_model_constraints a b c h.1
  have h₂ := psd_model_constraints a c b hp
  exact ⟨h₂.1, h₁.1, h₁.2, h₂.2⟩

theorem point_sum (f : D → D → ℂ) (u v : D) (z : ℂ) :
    (∑ r, ∑ s, f r s * (z * (δ r u * δ s v))) =
      f u v * z := by
  calc
    _ = ∑ r, f r v * (z * δ r u) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases h : r = u
      · simp [δ, h, mul_ite]
      · simp [δ, h]
    _ = _ := by
      simp [δ, mul_ite]

theorem diagonal_sum (f : D → D → ℂ) (z w : ℂ) :
    (∑ r, ∑ s, f r s * (z * (δ r s * w))) =
      (∑ r, f r r) * (z * w) := by
  simp [δ, ite_mul, mul_ite, Finset.sum_mul]

theorem model_action (f : D → D → ℂ)
    (a b c : ℝ) (k l : D) :
    (∑ r, ∑ s, f r s * model a b c r s k l) =
      (∑ r, f r r) * ((a : ℂ) * δ k l) +
      f k l * (b : ℂ) +
      f (mate l) (mate k) *
        ((c : ℂ) * (signJ k * signJ l)) := by
  simp only [model, mul_add, Finset.sum_add_distrib]
  rw [diagonal_sum, point_sum, point_sum]

theorem model_trace (a b c : ℝ) (i j : D) :
    (∑ r, model a b c i j r r) =
      (4 * (a : ℂ) + b + c) * δ i j := by
  simp only [model, delta_self, sign_sq, mul_one,
    delta_mate, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, cardD,
    nsmul_eq_mul, ← Finset.mul_sum, delta_row,
    ← Finset.mul_sum, delta_row, delta_mate_mate]
  norm_num <;> ring

/-- Скалярное тождество коэффициентов композиции. -/
private theorem model_link_scalar
    (a b c d e f p q r s : ℂ) :
    ((4*a+b+c)*p)*(d*q) +
      (a*(p*q)+b*r+c*s)*e +
      f*(a*(p*q)+c*r+b*s) =
    (4*a*d+a*(e+f)+d*(b+c))*(p*q) +
      (b*e+c*f)*r + (b*f+c*e)*s := by
  ring

theorem model_link (a b c d e f : ℝ) :
    link (model a b c) (model d e f) =
      model (4*a*d + a*(e+f) + d*(b+c))
        (b*e+c*f) (b*f+c*e) := by
  funext i j k l
  unfold link
  rw [model_action (model a b c i j) d e f k l,
    model_trace a b c i j]
  have hz :
      model a b c i j (mate l) (mate k) *
        ((f : ℂ) * (signJ k * signJ l)) =
      (f : ℂ) * model a c b i j k l := by
    rw [← twist_model_all a b c]
    unfold twist
    ring
  rw [hz]
  simp only [model]
  push_cast
  simp only [mul_assoc]
  simpa only [mul_assoc] using
    (model_link_scalar
      (a : ℂ) (b : ℂ) (c : ℂ)
      (d : ℂ) (e : ℂ) (f : ℂ)
      (δ i j) (δ k l)
      (δ i k * δ j l)
      ((signJ k * signJ l) *
        (δ i (mate l) * δ j (mate k))))

/-!
  VI. Явное сепарабельное разложение четырьмя фазами.
-/

def pr (r s : D) : Ch :=
  fun i j k l =>
    (δ r i * δ r j) * (δ s k * δ s l)

theorem sep_pr (r s : D) : Sep (pr r s) := by
  have e : pr r s = product (δ r) (δ s) := by
    funext i j k l
    simp only [pr, product, conj_delta]
  rw [e]
  exact Sep.productVec _ _

def ket (r s : D) (z : ℂ) : Vec :=
  fun i => δ r i + z * δ s i

def slot (r s : D) (q z : ℂ) : Ch :=
  product (ket r s z) (ket r s (q * conj z))

def packet (r s : D) (q : ℂ) : Ch :=
  scale (1/4)
    (slot r s q 1 + slot r s q (-1) +
      slot r s q Complex.I + slot r s q (-Complex.I))

theorem sep_packet (r s : D) (q : ℂ) :
    Sep (packet r s q) := by
  unfold packet slot
  apply Sep.weight
  · norm_num
  · exact Sep.plus
      (Sep.plus
        (Sep.plus (Sep.productVec _ _) (Sep.productVec _ _))
        (Sep.productVec _ _))
      (Sep.productVec _ _)

private def atom (a b c d u v w x q z t : ℂ) : ℂ :=
  ((a + z*b) * (c + t*d)) *
    ((u + (q*t)*v) * (w + (q*z)*x))

private def wave (p r s u v w z t : ℂ) : ℂ :=
  (p + r*z + s*t) * (u + v*z + w*t)

/-- Усреднение четырёх фаз после сведения к линейным множителям. -/
private theorem wave_sum (p r s u v w : ℂ) :
    wave p r s u v w 1 1 +
    wave p r s u v w (-1) (-1) +
    wave p r s u v w Complex.I (-Complex.I) +
    wave p r s u v w (-Complex.I) Complex.I =
      4 * (p*u + r*w + s*v) := by
  unfold wave
  calc
    _ = 4 * (p*u + r*w + s*v) +
        2 * (Complex.I^2 + 1) * (r-s) * (v-w) := by
          ring
    _ = _ := by
      simp [Complex.I_sq]

private theorem atom_wave
    (a b c d u v w x q z t : ℂ)
    (hq : q^2 = 1) (hz : z*t = 1) :
    atom a b c d u v w x q z t =
      wave (a*c+b*d) (b*c) (a*d)
        (u*w+v*x) (q*(u*x)) (q*(v*w)) z t := by
  unfold atom wave
  have h₁ :
      (a + z*b) * (c + t*d) =
        a*c + b*d + (b*c)*z + (a*d)*t := by
    calc
      _ = (a*c + (z*t)*(b*d)) +
          (b*c)*z + (a*d)*t := by ring
      _ = _ := by rw [hz, one_mul]
  have h₂ :
      (u + (q*t)*v) * (w + (q*z)*x) =
        u*w + v*x + (q*(u*x))*z + (q*(v*w))*t := by
    calc
      _ = (u*w + (q^2)*(z*t)*(v*x)) +
          (q*(u*x))*z + (q*(v*w))*t := by ring
      _ = _ := by rw [hq, hz, one_mul, one_mul]
  rw [h₁, h₂]

private theorem phase_identity
    (a b c d u v w x q : ℂ) (hq : q^2 = 1) :
    atom a b c d u v w x q 1 1 +
    atom a b c d u v w x q (-1) (-1) +
    atom a b c d u v w x q Complex.I (-Complex.I) +
    atom a b c d u v w x q (-Complex.I) Complex.I =
      4 * ((a*c+b*d)*(u*w+v*x) +
        q*(a*d*(u*x)+b*c*(v*w))) := by
  have hi : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, ← pow_two, Complex.I_sq, neg_neg]
  have hi' : (-Complex.I) * Complex.I = 1 := by
    rw [mul_comm]
    exact hi
  rw [atom_wave a b c d u v w x q 1 1 hq (by simp),
      atom_wave a b c d u v w x q (-1) (-1) hq (by simp),
      atom_wave a b c d u v w x q Complex.I (-Complex.I) hq hi,
      atom_wave a b c d u v w x q (-Complex.I) Complex.I hq hi',
      wave_sum]
  ring

/-- Координатное представление одного фазового произведения. -/
private theorem slot_atom
    (r s i j k l : D) (q z : ℂ)
    (hc : conj q = q) :
    slot r s q z i j k l =
      atom (δ r i) (δ s i) (δ r j) (δ s j)
        (δ r k) (δ s k) (δ r l) (δ s l)
        q z (conj z) := by
  simp only [slot, product, ket, atom, map_add, map_mul,
    conj_delta, hc, double_conj]

/-- Скалярное раскрытие усреднённого фазового произведения. -/
private theorem packet_scalar
    (a b c d u v w x q : ℂ) :
    (1 / 4 : ℂ) *
      (4 * ((a*c+b*d)*(u*w+v*x) +
        q*(a*d*(u*x)+b*c*(v*w)))) =
      (a*c)*(u*w) + (b*d)*(v*x) +
      (a*c)*(v*x) + (b*d)*(u*w) +
      q*((a*u)*(d*x)+(b*v)*(c*w)) := by
  ring

theorem packet_formula (r s i j k l : D) (q : ℂ)
    (hq : q^2 = 1) (hc : conj q = q) :
    packet r s q i j k l =
      pr r r i j k l + pr s s i j k l +
      pr r s i j k l + pr s r i j k l +
      q * (pr r s i k j l + pr s r i k j l) := by
  simp only [packet, scale, Pi.add_apply]
  rw [slot_atom r s i j k l q 1 hc,
      slot_atom r s i j k l q (-1) hc,
      slot_atom r s i j k l q Complex.I hc,
      slot_atom r s i j k l q (-Complex.I) hc]
  simp only [map_one, map_neg, Complex.conj_I, neg_neg]
  rw [phase_identity
    (δ r i) (δ s i) (δ r j) (δ s j)
    (δ r k) (δ s k) (δ r l) (δ s l) q hq]
  simp only [pr]
  push_cast
  exact packet_scalar
    (δ r i) (δ s i) (δ r j) (δ s j)
    (δ r k) (δ s k) (δ r l) (δ s l) q

def cell (q : ℂ) (r s : D) : Ch :=
  fun i j k l =>
    (pr r r i j k l + pr s s i j k l -
      (if r = s then 8 * pr r s i j k l else 0)) +
    ((3-q) * pr r s i j k l + (3-q) * pr s r i j k l) +
    (q * pr r s i k j l + q * pr s r i k j l)

theorem sep_cell (q : ℝ) (hq : q^2 = 1)
    (hp : 0 ≤ 2-q) (r s : D) :
    Sep (cell (q : ℂ) r s) := by
  have he : (q : ℂ)^2 = 1 := by
    simpa using congrArg Complex.ofReal hq
  by_cases hrs : r = s
  · subst s
    have hzero : cell (q : ℂ) r r = 0 := by
      funext i j k l
      simp [cell, pr]
      ring
    rw [hzero]
    exact Sep.zero
  · have e :
        cell (q : ℂ) r s =
          packet r s (q : ℂ) +
          scale (2-q) (pr r s + pr s r) := by
      funext i j k l
      simp only [cell, if_neg hrs, Pi.add_apply, scale]
      rw [packet_formula r s i j k l (q : ℂ) he
        (Complex.conj_ofReal q)]
      push_cast
      ring
    rw [e]
    exact Sep.plus (sep_packet _ _ _)
      (Sep.weight (2-q) hp
        (Sep.plus (sep_pr _ _) (sep_pr _ _)))

theorem delta_orthogonal (i j : D) :
    (∑ r, δ r i * δ r j) = δ i j := by
  simp [δ]
  by_cases h : i = j
  · simp [h]
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

theorem sum_pr (i j k l : D) :
    (∑ r, ∑ s, pr r s i j k l) = δ i j * δ k l := by
  simp only [pr, ← Finset.mul_sum, ← Finset.sum_mul,
    delta_orthogonal]

theorem sum_pr_rev (i j k l : D) :
    (∑ r, ∑ s, pr s r i j k l) = δ i j * δ k l := by
  rw [Finset.sum_comm]
  exact sum_pr i j k l

/-- Сокращение диагональных поправок при суммировании ячеек. -/
private theorem sum_diag_cancel (p : D → D → ℂ) :
    (∑ r, ∑ s,
      (p r r + p s s - (if r = s then 8 * p r s else 0))) =
        0 := by
  have row (r : D) :
      (∑ s, (p r r + p s s -
        (if r = s then 8 * p r s else 0))) =
        (∑ s, p s s) - 4 * p r r := by
    have hit :
        (∑ s, if r = s then 8 * p r s else 0) =
          8 * p r r := by
      simp
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hit, Finset.sum_const, Finset.card_univ, cardD,
      nsmul_eq_mul]
    norm_num <;> ring
  simp only [row]
  rw [Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, cardD, nsmul_eq_mul, ← Finset.mul_sum]
  norm_num <;> ring

private theorem double_sum_add (f g : D → D → ℂ) :
    (∑ r, ∑ s, (f r s + g r s)) =
      (∑ r, ∑ s, f r s) + (∑ r, ∑ s, g r s) := by
  simp only [Finset.sum_add_distrib]

private theorem sum_pr_pair (q : ℂ) (i j k l : D) :
    (∑ r, ∑ s,
      (q * pr r s i j k l + q * pr s r i j k l)) =
      2 * q * (δ i j * δ k l) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pr, sum_pr_rev]
  ring

private theorem sum_cell_entry (q : ℂ) (i j k l : D) :
    (∑ r, ∑ s, cell q r s i j k l) =
      2 * (3-q) * (δ i j * δ k l) +
      2 * q * (δ i k * δ j l) := by
  have hd :
      (∑ r, ∑ s,
        (pr r r i j k l + pr s s i j k l -
          (if r = s then 8 * pr r s i j k l else 0))) = 0 :=
    sum_diag_cancel (fun r s => pr r s i j k l)
  simp only [cell]
  rw [double_sum_add, double_sum_add, hd,
    zero_add, sum_pr_pair, sum_pr_pair]

theorem sum_cells (q : ℝ) :
    scale (1/2) (∑ r, ∑ s, cell (q : ℂ) r s) =
      model (3-q) q 0 := by
  funext i j k l
  simp only [scale, Finset.sum_apply]
  rw [sum_cell_entry]
  simp only [model]
  push_cast
  ring

theorem sep_line (q : ℝ) (hq : q^2 = 1)
    (hp : 0 ≤ 2-q) :
    Sep (model (3-q) q 0) := by
  rw [← sum_cells]
  apply Sep.weight
  · norm_num
  · apply sep_sum
    intro r
    apply sep_sum
    intro s
    exact sep_cell q hq hp r s

/-- Конус, порождённый 2I+Ω и 4I-Ω. -/
theorem iso_sep (a b : ℝ)
    (h₁ : 2*b ≤ a) (h₂ : -4*b ≤ a) :
    Sep (model a b 0) := by
  have hp := sep_line 1 (by norm_num) (by norm_num)
  have hn := sep_line (-1) (by norm_num) (by norm_num)
  have e :
      scale ((a+4*b)/6) (model (3-1) 1 0) +
      scale ((a-2*b)/6) (model (3-(-1)) (-1) 0) =
        model a b 0 := by
    funext i j k l
    simp only [Pi.add_apply, scale, model]
    push_cast
    ring
  rw [← e]
  exact Sep.plus
    (Sep.weight ((a+4*b)/6) (by linarith only [h₂]) hp)
    (Sep.weight ((a-2*b)/6) (by linarith only [h₁]) hn)

theorem model_sep (a b c : ℝ)
    (h₁ : 2*b + 2*c ≤ a)
    (h₂ : 2*b - 4*c ≤ a)
    (h₃ : -4*b + 2*c ≤ a)
    (h₄ : -4*b - 4*c ≤ a) :
    Sep (model a b c) := by
  let w := max (2*b) (-4*b)
  have hw₁ : 2*b ≤ w := le_max_left _ _
  have hw₂ : -4*b ≤ w := le_max_right _ _
  have hw₃ : w ≤ a-2*c := by
    exact max_le (by linarith only [h₁]) (by linarith only [h₃])
  have hw₄ : w ≤ a+4*c := by
    exact max_le (by linarith only [h₂]) (by linarith only [h₄])
  have hb := iso_sep w b hw₁ hw₂
  have hc := sep_twist
    (iso_sep (a-w) c
      (by linarith only [hw₃]) (by linarith only [hw₄]))
  rw [twist_model] at hc
  have e : model w b 0 + model (a-w) 0 c = model a b c := by
    funext i j k l
    simp only [model, Pi.add_apply]
    push_cast
    ring
  rw [← e]
  exact Sep.plus hb hc

/-!
  VII. Билинейное замыкание симплектического класса.

  T = 4a+b+c, U = b+c, V = b-c.
-/

def Box (T U V : ℝ) : Prop :=
  0 ≤ T-3*U ∧
  0 ≤ T+5*U ∧
  0 ≤ T-5*V ∧
  0 ≤ T+5*V

theorem ppt_box (a b c : ℝ) (h : PPT (model a b c)) :
    Box (4*a+b+c) (b+c) (b-c) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ppt_constraints a b c h
  unfold Box
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h₁, h₂]
  · linarith only [h₃, h₄]
  · linarith only [h₁, h₄]
  · linarith only [h₂, h₃]

/-- Усреднение двух неотрицательных произведений. -/
private theorem product_average {x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a + b = 2 * (y - x)) :
    x ≤ y := by
  have h := add_nonneg ha hb
  rw [he] at h
  linarith only [h]

/-- Взвешенное усреднение с коэффициентами 5 и 3. -/
private theorem product_weighted {x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 5*a + 3*b = 8 * (y - x)) :
    x ≤ y := by
  have h : 0 ≤ 5*a + 3*b :=
    add_nonneg
      (mul_nonneg (by norm_num) ha)
      (mul_nonneg (by norm_num) hb)
  rw [he] at h
  linarith only [h]

theorem box_product {T U V S W Z : ℝ}
    (h : Box T U V) (k : Box S W Z) :
    9*U*W ≤ T*S ∧
    -15*U*W ≤ T*S ∧
    25*V*Z ≤ T*S ∧
    -25*V*Z ≤ T*S := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨k₁, k₂, k₃, k₄⟩ := k
  have h₅ : 0 ≤ T+3*U := by linarith only [h₁, h₂]
  have k₅ : 0 ≤ S+3*W := by linarith only [k₁, k₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact product_average
      (mul_nonneg h₁ k₅) (mul_nonneg h₅ k₁) (by ring)
  · exact product_weighted
      (mul_nonneg h₁ k₁) (mul_nonneg h₂ k₂) (by ring)
  · exact product_average
      (mul_nonneg h₃ k₄) (mul_nonneg h₄ k₃) (by ring)
  · exact product_average
      (mul_nonneg h₃ k₃) (mul_nonneg h₄ k₄) (by ring)

/-- Линейный переход от произведения координат к EB-конусу. -/
private theorem product_cone (A B C : ℝ)
    (h₁ : 9*(B+C) ≤ 4*A+(B+C))
    (h₂ : -15*(B+C) ≤ 4*A+(B+C))
    (h₃ : 25*(B-C) ≤ 4*A+(B+C))
    (h₄ : -25*(B-C) ≤ 4*A+(B+C)) :
    Sep (model A B C) := by
  apply model_sep
  · linarith only [h₁]
  · linarith only [h₁, h₂, h₃, h₄]
  · linarith only [h₁, h₂, h₃, h₄]
  · linarith only [h₂]

/-- Центральная теорема сценария Б в координатах Чоя. -/
theorem usp4_composition_sep (a b c d e f : ℝ)
    (h : PPT (model a b c))
    (k : PPT (model d e f)) :
    Sep (link (model a b c) (model d e f)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    box_product (ppt_box a b c h) (ppt_box d e f k)
  have hu :
      (b*e+c*f) + (b*f+c*e) = (b+c)*(e+f) := by
    ring
  have hv :
      (b*e+c*f) - (b*f+c*e) = (b-c)*(e-f) := by
    ring
  have ht :
      4*(4*a*d + a*(e+f) + d*(b+c)) + (b+c)*(e+f) =
        (4*a+b+c)*(4*d+e+f) := by
    ring
  rw [model_link]
  apply product_cone
  · rw [hu, ht]
    simpa only [mul_assoc] using h₁
  · rw [hu, ht]
    simpa only [mul_assoc] using h₂
  · rw [hu, hv, ht]
    simpa only [mul_assoc] using h₃
  · rw [hu, hv, ht]
    simpa only [mul_assoc] using h₄

/-- Контрольное семейство Бройера. -/
def breuer (t : ℝ) : Ch :=
  model 1 t t

theorem breuer_link (s t : ℝ) :
    link (breuer t) (breuer s) =
      model (4+2*s+2*t) (2*s*t) (2*s*t) := by
  unfold breuer
  rw [model_link]
  congr 1 <;> ring

/-- Усиление результата о луче Бройера через явный EB-конус. -/
theorem breuer_link_sep (s t : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Sep (link (breuer t) (breuer s)) := by
  rw [breuer_link]
  have h₀ := mul_nonneg hs ht
  have h₁ := mul_nonneg hs (sub_nonneg.mpr ht')
  have h₂ := mul_nonneg ht (sub_nonneg.mpr hs')
  have h₃ : 0 ≤ 4 + 2*s + 2*t := by
    linarith only [hs, ht]
  apply model_sep
  · linear_combination 2 * hs' + 2 * ht' + 4 * h₁ + 4 * h₂
  · linear_combination h₃ + 4 * h₀
  · linear_combination h₃ + 4 * h₀
  · linear_combination h₃ + 16 * h₀

/-!
  VIII. Открытый рубеж.

  Оставшиеся пары матриц Чоя вынесены отдельно.
-/

def InSymplecticFamily (A : Ch) : Prop :=
  ∃ a b c : ℝ, A = model a b c

theorem symplectic_family_closed (A B : Ch)
    (ha : InSymplecticFamily A)
    (hb : InSymplecticFamily B)
    (pa : PPT A) (pb : PPT B) :
    Sep (link A B) := by
  obtain ⟨a, b, c, rfl⟩ := ha
  obtain ⟨d, e, f, rfl⟩ := hb
  exact usp4_composition_sep a b c d e f pa pb

structure Remaining4 : Prop where
  outside :
    ∀ A B : Ch, PPT A → PPT B →
      ¬ (InSymplecticFamily A ∧ InSymplecticFamily B) →
      Sep (link A B)

/-- Точная редукция общей задачи к оставшемуся классу. -/
theorem full_iff_remaining :
    PPTComposition4 ↔ Remaining4 := by
  constructor
  · intro h
    exact ⟨fun A B pa pb _ => h A B pa pb⟩
  · intro h A B pa pb
    by_cases hs : InSymplecticFamily A ∧ InSymplecticFamily B
    · exact symplectic_family_closed A B hs.1 hs.2 pa pb
    · exact h.outside A B pa pb hs

end Choi4

/-!
  IX. Паули. Комбинаторная лемма выбора плоскостей.

  Три ненулевых вектора F₂² нумеруются 0,1,2.
  Смешанный блок полярной формы задают четыре бита.
-/

namespace Pauli

abbrev I3 := Fin 3

def bx (x y : Bool) : Bool :=
  if x then !y else y

def mixed (a b c d : Bool) : I3 → I3 → Bool :=
  ![![a, b, bx a b],
    ![c, d, bx c d],
    ![bx a c, bx b d, bx (bx a b) (bx c d)]]

abbrev Distinct3 (i j k : I3) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k

/--
  Выбираются две совместимые произведённые плоскости.
  Третьей служит оставшаяся произведённая плоскость
  либо один из двух совместимых графиков.
-/
private theorem mixed_orders (a b c d : Bool) :
    ∃ i j k r s t : I3,
      Distinct3 i j k ∧ Distinct3 r s t ∧
      mixed a b c d i s = false ∧
      mixed a b c d j r = false ∧
      (mixed a b c d k t = false ∨
        mixed a b c d j t = true) := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact ⟨0, 1, 2, 0, 1, 2, by decide⟩
  · exact ⟨0, 1, 2, 0, 1, 2, by decide⟩
  · exact ⟨0, 1, 2, 1, 0, 2, by decide⟩
  · exact ⟨0, 1, 2, 2, 0, 1, by decide⟩
  · exact ⟨1, 0, 2, 0, 1, 2, by decide⟩
  · exact ⟨2, 0, 1, 0, 1, 2, by decide⟩
  · exact ⟨0, 1, 2, 1, 0, 2, by decide⟩
  · exact ⟨0, 1, 2, 2, 0, 1, by decide⟩
  · exact ⟨1, 0, 2, 1, 0, 2, by decide⟩
  · exact ⟨0, 1, 2, 0, 1, 2, by decide⟩
  · exact ⟨2, 0, 1, 1, 0, 2, by decide⟩
  · exact ⟨0, 1, 2, 2, 1, 0, by decide⟩
  · exact ⟨1, 0, 2, 2, 0, 1, by decide⟩
  · exact ⟨0, 1, 2, 0, 2, 1, by decide⟩
  · exact ⟨0, 1, 2, 1, 2, 0, by decide⟩
  · exact ⟨2, 0, 1, 2, 0, 1, by decide⟩

/--
  e — сумма двух внутренних коэффициентов
  чередующейся формы на F₂² ⊕ F₂².
-/
theorem compatible_three (a b c d e : Bool) :
    ∃ i j k r s t : I3,
      Distinct3 i j k ∧ Distinct3 r s t ∧
      mixed a b c d i s = false ∧
      mixed a b c d j r = false ∧
      (mixed a b c d k t = false ∨
        e = bx (mixed a b c d i s) (mixed a b c d j r) ∨
        e = bx (mixed a b c d i s) (mixed a b c d j t)) := by
  obtain ⟨i, j, k, r, s, t, h₁, h₂, h₃, h₄, h₅⟩ :=
    mixed_orders a b c d
  refine ⟨i, j, k, r, s, t, h₁, h₂, h₃, h₄, ?_⟩
  rcases h₅ with h | h
  · exact Or.inl h
  · right
    rw [h₃, h₄, h]
    cases e <;> decide

/-- Ненулевая частота произведения двух шестёрок. -/
theorem six_frequency (x y : ℝ)
    (hx : x^2 = 1/9) (hy : y^2 = 1/9) :
    (x*y)^2 = 1/81 := by
  rw [mul_pow, hx, hy]
  norm_num

/-- Нормировка девяти равновесных слагаемых EB. -/
theorem nine_weights :
    (9 : ℝ) * (1/9) = 1 := by
  norm_num

/-- Три плоскости и шесть одиночных частот. -/
theorem frequency_count :
    3 * (4 - 1) + 6 = (16 - 1 : ℕ) := by
  decide

end Pauli

/-!
  X. Спиновый шар и контрольная арифметика стенда.
-/

namespace Checks

private theorem two_sq_bound {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2 + b^2 ≤ (a+b)^2 := by
  have h := mul_nonneg ha hb
  linear_combination 2 * h

private theorem four_sq_bound {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a^2+b^2+c^2+d^2 ≤ (a+b+c+d)^2 := by
  have h₁ := two_sq_bound ha hb
  have h₂ := two_sq_bound (add_nonneg ha hb) hc
  have h₃ := two_sq_bound (add_nonneg (add_nonneg ha hb) hc) hd
  linarith only [h₁, h₂, h₃]

private theorem unit_sq_bound {x : ℝ}
    (hx : 0 ≤ x) (h : x ≤ 1) :
    x^2 ≤ 1 := by
  have hh := mul_self_le_mul_self hx h
  simpa only [pow_two, one_mul] using hh

theorem spin_positive
    (u₁ u₂ u₃ u₄ t : ℝ)
    (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂)
    (h₃ : 0 ≤ u₃) (h₄ : 0 ≤ u₄)
    (ht : 0 ≤ t)
    (h : u₁+u₂+u₃+u₄+3*t ≤ 1) :
    (u₁+t)^2 + (u₂+t)^2 + (u₃+t)^2 +
    (u₄+t)^2 + t^2 ≤ 1 := by
  have hu : 0 ≤ u₁+u₂+u₃+u₄ :=
    add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄
  have hz : 0 ≤ u₁+u₂+u₃+u₄+3*t :=
    add_nonneg hu (mul_nonneg (by norm_num) ht)
  have hs := unit_sq_bound hz h
  have hsum := four_sq_bound h₁ h₂ h₃ h₄
  have hp := mul_nonneg hu ht
  have hq := sq_nonneg t
  linear_combination hsum + hs + 4 * hp + 4 * hq

theorem spin_negative
    (a b c d t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : t ≤ 0)
    (h : a+b+c+d-t ≤ 1) :
    a^2+b^2+c^2+d^2+t^2 ≤ 1 := by
  have h₀ : 0 ≤ -t := neg_nonneg.mpr ht
  have hu : 0 ≤ a+b+c+d :=
    add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd
  have h₁ : 0 ≤ a+b+c+d-t := sub_nonneg.mpr (ht.trans hu)
  have h₂ := unit_sq_bound h₁ h
  have h₃ := four_sq_bound ha hb hc hd
  have h₄ := two_sq_bound hu h₀
  rw [neg_sq, ← sub_eq_add_neg] at h₄
  linarith only [h₂, h₃, h₄]

/-- Поляризация спинового шара. -/
theorem spin_pair {n : Type} [Fintype n]
    (x y : n → ℝ)
    (hx : ∑ i, (x i)^2 ≤ 1)
    (hy : ∑ i, (y i)^2 ≤ 1) :
    0 ≤ 1 - ∑ i, x i * y i := by
  have h : ∑ i, 2 * (x i * y i) ≤
      ∑ i, ((x i)^2 + (y i)^2) := by
    apply Finset.sum_le_sum
    intro i _
    have hs := sq_nonneg (x i - y i)
    linear_combination hs
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith only [h, hx, hy]

theorem bh_decomposition
    (m h k inner : ℝ)
    (hmh : 2*h ≤ m)
    (hmk : 2*k ≤ m)
    (hd : 0 ≤ h+k-2*inner) :
    0 ≤ m-2*inner := by
  linarith only [hmh, hmk, hd]

theorem bh_exact_check :
    (33542204 : ℤ) = 7252844 + 16186056 + 10103304 := by
  norm_num

theorem breuer_single_ccnr :
    (16 : ℚ)/24 = 2/3 := by
  norm_num

theorem breuer_square_ccnr :
    (56 : ℚ)/144 = 7/18 := by
  norm_num

theorem double_eigenvalue_correction :
    2 * ((-2 : ℚ)/6) = -2/3 ∧
    (-2 : ℚ)/3 ≠ -1/6 := by
  norm_num

theorem tiles_ccnr_certificate :
    (1 : ℚ) < 4893358/4500009 := by
  norm_num

theorem ball_counterexample_arithmetic :
    (19 : ℚ)/256 > 1/15 ∧
    (19 : ℚ)/256 - 1/15 = 29/3840 := by
  norm_num

theorem dps_schur_margin :
    (1 : ℚ)/2 - 250^2/1000000 = 7/16 ∧
    (0 : ℚ) < 7/16 := by
  norm_num

theorem dps_tiles_separation :
    (500 : ℚ) * (4893358/4500009) - 6 > 537 ∧
    (537 : ℚ) > 518 := by
  norm_num

/-- Координатный минимум билинейной задачи. -/
def alternatingCost (x y : ℝ) : ℝ :=
  x*(1-y) + (1-x)*y - (1-x)*(1-y)

theorem alternating_counterexample :
    alternatingCost 1 1 = 0 ∧
    (∀ x : ℝ, 0 ≤ x → x < 1 →
      alternatingCost 1 1 < alternatingCost x 1) ∧
    (∀ y : ℝ, 0 ≤ y → y < 1 →
      alternatingCost 1 1 < alternatingCost 1 y) ∧
    alternatingCost 0 0 < alternatingCost 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [alternatingCost]
  · intro x _ hx
    simpa [alternatingCost] using (sub_pos.mpr hx)
  · intro y _ hy
    simpa [alternatingCost] using (sub_pos.mpr hy)
  · norm_num [alternatingCost]

end Checks

end Oqp38SymplecticPptSquared.Core
end
