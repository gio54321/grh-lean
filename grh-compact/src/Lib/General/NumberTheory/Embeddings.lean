import Lib.Adelic.Adeles.CoprimeValuation

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Complex embeddings of a totally complex field come in conjugate pairs. -/

open NumberField Polynomial ComplexEmbedding InfinitePlace Finset IsTotallyComplex


variable {E} [Field E] [IsTotallyComplex E]

@[simp, grind] lemma conjugate_ne_self σ : @conjugate E _ σ ≠ σ := complexEmbedding_not_isReal _

@[to_additive] lemma prod_embeddings_eq_prod_pairs [NumberField E]
  [PlaceEmbedding E] {M} [CommMonoid M] (F : (E →+* ℂ) → M) : ∏ σ, F σ = ∏ v, F (Φ v) * F (conjugate
  (Φ v)) := prod_fiberwise _ mk F ▸ by congr!; apply prod_eq_mul <;> grind [mk_Φ, mk_eq_iff]

omit [IsTotallyComplex E] in
lemma roots_map_conjugate (P : E[X]) σ : (P.map (conjugate σ)).roots = (P.map σ).roots.map star :=
  by
    have hc : (starRingEnd ℂ).comp σ = conjugate σ := by
      ext x; simp only [RingHom.coe_comp, Function.comp_apply, conjugate, RingHom.star_apply, starRingEnd_apply]
    simpa only [Polynomial.map_map, hc, starRingEnd_apply] using
      (IsAlgClosed.splits (P.map σ)).roots_map (starRingEnd ℂ)
