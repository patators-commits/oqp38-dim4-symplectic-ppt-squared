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

end Oqp38SymplecticPptSquared
