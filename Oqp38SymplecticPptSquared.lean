module

public import Oqp38SymplecticPptSquared.Defs
public import Oqp38SymplecticPptSquared.Core

@[expose] public section

namespace Oqp38SymplecticPptSquared

private lemma sep_of_core {A : Ch} (h : Core.Choi4.Sep A) : Sep A := by
  induction h with
  | zero => exact Sep.zero
  | productVec x y => exact Sep.productVec x y
  | plus _ _ ih₁ ih₂ => exact Sep.plus ih₁ ih₂
  | weight t ht _ ih => exact Sep.weight t ht ih

private def toCoreFrame {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SymplecticFrame ι) : Core.Gram.Frame ι :=
  { a := H.a
    b := H.b
    x := H.x
    y := H.y
    z := H.z
    t := H.t
    hp := H.hp
    hr := H.hr
    ht := H.ht
    hz := H.hz
    hzero := H.hzero }

private def toCorePPTGram {α ι : Type} [Fintype ι] [DecidableEq ι]
    (A : PPTGram α ι) : Core.Gram.PPTGram α ι :=
  { u := A.u
    v := A.v
    ppt := A.ppt }

theorem dim4_symplectic_ppt_composition_separable :
    (∀ a b c d e f : ℝ,
      PPT (model a b c) → PPT (model d e f) →
      Sep (link (model a b c) (model d e f))) ∧
    (∀ A B : Ch,
      InSymplecticFamily A → InSymplecticFamily B →
      PPT A → PPT B → Sep (link A B)) := by
  refine ⟨?_, ?_⟩
  · intro a b c d e f ha hb
    exact sep_of_core (Core.Choi4.usp4_composition_sep a b c d e f ha hb)
  · intro A B ha hb pa pb
    exact sep_of_core (Core.Choi4.symplectic_family_closed A B ha hb pa pb)

theorem dim4_symplectic_composition_law_and_breuer_ray :
    (∀ a b c d e f : ℝ,
      link (model a b c) (model d e f) =
        model (4 * a * d + a * (e + f) + d * (b + c))
          (b * e + c * f) (b * f + c * e)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      Sep (link (breuer t) (breuer s))) := by
  refine ⟨?_, ?_⟩
  · intro a b c d e f
    exact Core.Choi4.model_link a b c d e f
  · intro s t hs hs' ht ht'
    exact sep_of_core (Core.Choi4.breuer_link_sep s t hs hs' ht ht')

theorem balanced_ppt_ccnr_realignment_bound {α β ι : Type}
    [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
    (A : PPTGram α ι) (B : PPTGram β ι)
    (U : α → α → β → β → ℂ)
    (hu : Contractive U ι)
    (hm : marginal A = marginal B) :
    pairing (blk A) (testAction U (blk B)) ≤
      rt (marginal A * marginal B) :=
  Core.Gram.ccnr_balanced (toCorePPTGram A) (toCorePPTGram B) U hu hm

theorem symplectic_frame_polarized_star_and_purity_bound {ι : Type}
    [Fintype ι] [DecidableEq ι] (H K : SymplecticFrame ι) :
    2 * frameCorr H K ≤ frameCost H K + frameCost K H ∧
    0 ≤ 4 * (frameCost H K + frameCost K H - 2 * frameCorr H K) ∧
    2 * (2 * (rt (frameP H * frameP H) + rt (frameR H * frameR H)) + 4 * frameCorr H H) ≤
      4 * rt ((frameP H + frameR H) * (frameP H + frameR H)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Core.Gram.polarized_star (toCoreFrame H) (toCoreFrame K)
  · exact Core.Gram.bhGap_nonneg (toCoreFrame H) (toCoreFrame K)
  · exact Core.Gram.star_bound (toCoreFrame H)

end Oqp38SymplecticPptSquared
