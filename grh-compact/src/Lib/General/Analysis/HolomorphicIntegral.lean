import Lib.General.Analysis.OstrowskiTaussky

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Holomorphic implies analytic in several variables; analyticity of parameter integrals.
Cauchy estimate, holomorphy of parametric integrals, Mellin integrals on a strip. -/

open MeasureTheory Metric ContinuousMap Module Real Finset AbstractMeasure Complex Set
universe u
variable {E : Type u} {F K} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {p : E}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K] {f : E → K → ℂ}
  {_ : MeasurableSpace K} [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

lemma strongIntegral_eval (f : C(K, ℂ)) : strongIntegral μ (evalCLM ℂ) f = ∫ k, f k ∂μ :=
  strongIntegral_apply _ _ (·.memLp μ ℂ |>.integrable le_rfl) f

/-- f : E → K → ℂ agrees near a with a map from E to the Banach space C(K, ℂ) that is analytic
at a. -/
def IsAnalyticFamily (f : E → K → ℂ) a := ∃ g : _ → C(K, ℂ), AnalyticAt ℂ g a ∧ ∀ᶠ x in nhds a,
  g x = f x

omit [FiniteDimensional ℂ E] in
lemma IsAnalyticFamily.analyticAt_integral : IsAnalyticFamily f p → AnalyticAt ℂ (∫ k,
  f · k ∂μ) p := fun ⟨_, a, b⟩ ↦ (((strongIntegral μ (evalCLM ℂ)).analyticAt _).comp a).congr
  (b.mono (by grind [strongIntegral_eval]))

variable [R1Space K]

set_option synthInstance.maxHeartbeats 200000 in
/-- Let K be compact and R1, E finite-dimensional. If, for all x near p and all k, f is jointly
continuous at (x, k) and f(·, k) is complex differentiable at x, then f is analytic at p as a map to
C(K, ℂ). -/
lemma isAnalyticFamily_of_differentiable (hf : ∀ᶠ x in nhds p, ∀ k, ContinuousAt f.uncurry (x, k) ∧
    DifferentiableAt ℂ (f · k) x) : IsAnalyticFamily f p := by
  induction' _ : finrank ℂ E with n i generalizing E K
  use .const _ ⟨f p, .of_at ?_⟩ <;> simp_all [finrank_zero_iff_forall_zero] <;> fun_prop
  have e : E ≃L[ℂ] ℂ × ULift.{u} (Fin n → ℂ) := .ofFinrankEq (by simpa [add_comm])
  choose r o s using (nhds_basis_closedBall.1 _).1 (e.symm_map_nhds_eq _ ▸ hf)
  let u (w : ℂ) : C(K × sphere (e p).1 r, ℂ) := .mk (·.2) - w • 1
  have U {w} (_ : dist w (e p).1 < r) := (u w).isUnit_iff_forall_isUnit.2 (by
    simp [u]; grind [dist_eq_norm])
  let φ (x : ULift.{u} (Fin n → ℂ)) (q : K × sphere (e p).1 r) : ℂ :=
    u (e p).1 q * Complex.I * f (e.symm (q.2, x)) q.1 / (2 * π * Complex.I)
  have hder : ∀ᶠ x in nhds (e p).2, ∀ q, ContinuousAt φ.uncurry (x, q) ∧
      DifferentiableAt ℂ (φ · q) x := by
    filter_upwards [ball_mem_nhds (e p).2 o] with x hx
    intro q
    have hball : (q.2.1, x) ∈ closedBall (e p) r := by
      exact max_le q.2.2.le hx.le
    have hq : ContinuousAt f.uncurry (e.symm (q.2.1, x), q.1) ∧
        DifferentiableAt ℂ (f · q.1) (e.symm (q.2.1, x)) := s hball q.1
    constructor
    · have hc : ContinuousAt (fun z : ULift.{u} (Fin n → ℂ) × (K × sphere (e p).1 r) ↦
          u (e p).1 z.2) (x, q) := (u (e p).1).continuous.continuousAt.comp continuousAt_snd
      have hfq : ContinuousAt (fun z : ULift.{u} (Fin n → ℂ) × (K × sphere (e p).1 r) ↦
          f (e.symm (z.2.2.1, z.1)) z.2.1) (x, q) := by
        change ContinuousAt (f.uncurry ∘ fun z : ULift.{u} (Fin n → ℂ) ×
          (K × sphere (e p).1 r) ↦ (e.symm (z.2.2.1, z.1), z.2.1)) (x, q)
        exact ContinuousAt.comp (x := (x, q)) hq.1 (by fun_prop)
      exact ((hc.mul_const _).mul hfq).div_const _
    · have he : DifferentiableAt ℂ (fun y : ULift.{u} (Fin n → ℂ) ↦ e.symm (q.2.1, y)) x := by fun_prop
      have hd := hq.2.comp x he
      convert (hd.const_mul (u (e p).1 q * Complex.I)).mul_const (2 * π * Complex.I)⁻¹ using 1 <;>
        simp [φ, div_eq_mul_inv]
  have hdim : finrank ℂ (ULift.{u} (Fin n → ℂ)) = n := by simp
  obtain ⟨H, a, g⟩ := i (f := φ) hder hdim
  let J : C(K × sphere (e p).1 r, ℂ) →L[ℂ] C(K, ℂ) :=
    contractSndCLM (X := K) (Y := sphere (e p).1 r) (R := ℂ) (strongIntegral
      (Y := sphere (e p).1 r) (X := C(sphere (e p).1 r, ℂ)) (Z := ℂ)
      ((volume.restrict (.Icc 0 (2 * π))).map (⟨_, circleMap_mem_sphere _ o.le ·⟩)) (evalCLM ℂ))
  refine ⟨fun y ↦ J (Ring.inverse (u (e y).1) * H (e y).2), ?_, ?_⟩
  · exact (J.analyticAt _).comp (((((analyticOnNhd_inverse (𝕜 := ℂ)
      (A := C(K × sphere (e p).1 r, ℂ)) _ (U (by simpa))).comp (by fun_prop)).comp
      analyticAt_fst).mul (a.comp analyticAt_snd)).comp (e.analyticAt _))
  · refine .mono (e.continuousAt (prod_mem_nhds (ball_mem_nhds _
    o) (g.and (ball_mem_nhds _ o)))) fun y ⟨w, g, x⟩ ↦ ?_
    ext; dsimp [J]; erw [strongIntegral_eval, integral_map] <;> try fun_prop
    simpa [circleIntegral_def_Icc, g, φ, u, integral_div, mul_left_comm, field, mul_div,
      eq_inv_of_mul_eq_one_left congr($(Ring.inverse_mul_cancel _ (U w)) _)] using
      DifferentiableOn.circleIntegral_sub_inv_smul (fun z h ↦ (@s (z, _) (max_le h x.le)
      _).2.comp_differentiableWithinAt z (by fun_prop)) w

/-- If ι: K → F is continuous, K compact and R1, and Θ is analytic at (p, ι k) for every k,
then x ↦ Θ(x, ι ·) is analytic at p as a map to C(K, ℂ). -/
lemma IsAnalyticFamily.of_analyticAt {ι : K → F} (c : Continuous ι) Θ (h : ∀ k,
  AnalyticAt ℂ Θ (p, ι k)) : IsAnalyticFamily (Θ ⟨·, ι ·⟩) p :=
  isAnalyticFamily_of_differentiable ((isCompact_univ.eventually_forall_mem (·, ι ·) _
  fun k _ ↦ (h k).eventually_analyticAt).mono (by simp; refine fun _ _ _ ↦ ⟨?_, ?_⟩ <;> fun_prop))

/-- A map between finite-dimensional complex normed spaces that is complex differentiable at
every point near p is analytic at p. -/
lemma analyticAt_of_eventually_differentiable [FiniteDimensional ℂ F] {f : E → F} (h : ∀ᶠ z in nhds
  p, DifferentiableAt ℂ f z) : AnalyticAt ℂ f p := let e := (finBasis ℂ F).equivFunL; by simpa using
    ((e.symm.analyticAt _).fun_comp (.pi fun i ↦
    (isAnalyticFamily_of_differentiable (f := fun y _ ↦ e (f y) i) (h.mono fun _ h _ ↦
    fun _ ↦ by use ?_ <;> fun_prop h.continuousAt)).analyticAt_integral (.dirac ())))

/-- A complex polynomial P in finitely many variables is differentiable at every x, with
derivative v ↦ ∑ᵢ (∂P/∂Xᵢ)(x)·vᵢ, given by the formal partial derivatives. -/
@[fun_prop] lemma hasFDerivAt_mvPolynomial_eval {ι} [Fintype ι] (P : MvPolynomial ι ℂ) x :
  HasFDerivAt (𝕜 := ℂ) (P.eval ·) (∑ i, (P.pderiv i).eval x • .proj i) x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    convert hasFDerivAt_const (𝕜 := ℂ) c x using 1
    · funext y; simp
    · ext v : 1
      simp
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext y; simp
    · ext v : 1
      simp only [map_add, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    convert hp.mul (show HasFDerivAt (fun x : ι → ℂ ↦ x i) (.proj i) x by fun_prop) using 1
    · funext y; simp
    · ext v : 1
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        MvPolynomial.eval_X, apply_ite, Pi.single_apply, map_one, map_zero, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      calc
        _ = (∑ j, if i = j then p.eval x * v j else 0) +
            ∑ j, x i * (p.pderiv j).eval x * v j := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
        _ = _ := by simp [mul_assoc]

variable {E F : _} {X} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace
  ℂ F] [MeasurableSpace X] {μ : Measure X}

/-- A map P between complex normed spaces that is complex differentiable at 0 and satisfies
P(2w) = 2P(w) for all w equals its derivative at 0, so is ℂ-linear. -/
lemma eq_fderiv_of_double (P : E → F) (hP : DifferentiableAt ℂ P 0) (h : ∀ w, P (w + w) = P w +
    P w) w : P w = fderiv ℂ P 0 w := tendsto_const_nhds_iff.1 ((hP.hasFDerivAt.lim w (c := (2 ^ ·))
    (l := .atTop) (by simp [tendsto_pow_atTop_atTop_of_one_lt])).congr (Nat.rec
    (by simpa using h 0) (by norm_num [← h, pow_add, mul_smul, smul_sub, two_smul, ← add_smul])))

/-- Schwarz lemma in Lipschitz form: if f is complex differentiable and of norm at most B on the
open ball of radius r about c, then ‖f(z) − f(c)‖ ≤ (2B/r)·‖z − c‖ for z in that ball. -/
lemma norm_sub_le_of_holomorphic_bdd {f : E → F} {c r B} (h : ∀ w ∈ ball c r, DifferentiableAt ℂ f
  w ∧ ‖f w‖ ≤ B) z (hz : z ∈ ball c r) : ‖f z - f c‖ ≤ (B + B) / r * ‖z - c‖ := by
  simpa [dist_eq_norm] using dist_le_div_mul_dist_of_mapsTo_ball (h · · |>.1.differentiableWithinAt)
    (by simp_all [MapsTo, dist_eq_norm, norm_sub_le_of_le, pos_of_mem_ball hz]) hz

/-- Complex differentiation under the integral sign: if each f(w, ·) is a.e. strongly measurable
and, for w near z and all x, f(·, x) is differentiable at w with ‖f(w, x)‖ ≤ g(x), g
integrable, then ∫ f(w, x) dμ is differentiable at z. -/
lemma eventually_differentiableAt_integral {f : E → X → F} {z g} [FiniteDimensional ℂ E] (i :
  Integrable g μ) (m : ∀ w, AEStronglyMeasurable (f w) μ) (h : ∀ᶠ w in nhds z, ∀ x,
  DifferentiableAt ℂ (f · x) w ∧ ‖f w x‖ ≤ g x) : ∀ᶠ w in nhds z, DifferentiableAt ℂ (∫ x,
  f · x ∂μ) w := h.eventually_nhds.mono fun z k ↦ have ⟨_, o, h⟩ := eventually_nhds_iff_ball.1 k
  have d := .of_forall (k.self_of_nhds · |>.1.hasFDerivAt)
  ⟨_, (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds z o) (by tauto) (by simp_all
    [i.mono']) ((((finBasis ℂ E).equivFunL.arrowCongr 1).trans (.piRing _)).isHomeomorph.isEmbedding
  |>.aestronglyMeasurable_comp_iff.1 (.of_eval fun _ ↦ memLp_zero_iff_aestronglyMeasurable.2
  (aestronglyMeasurable_of_tendsto_ae _ (by
  fun_prop) (d.mono fun _ d ↦ (d.hasLineDerivAt _).tendsto_slope_zero)) : MemLp _ 0
    _).aestronglyMeasurable
  )
  (.of_forall fun x ↦ norm_sub_le_of_holomorphic_bdd (h · · x)) (by fun_prop) d).2⟩

/-- Let N > 0 be measurable, T·N^t integrable and the integral of |T|·N^s finite. Then ∫ T·N^z dμ
converges absolutely and is continuous for real z in [s, t], and is real-analytic on (s, t). -/
lemma mellin_analytic_on_strip {T : X → ℂ} {N} {s t : ℝ} (p : ∀ a, 0 < N a) (n : Measurable N) :
    let F z a := T a * (N a ^ z : ℝ); HasFiniteIntegral (F s) μ → Integrable (F t) μ →
    (∀ z ∈ Set.Icc s t, Integrable (F z) μ) ∧ ContinuousOn (∫ a, F · a ∂μ) (Set.Icc s t) ∧
    AnalyticOnNhd ℝ (∫ a, F · a ∂μ) (Set.Ioo s t) := by
  push_cast [Real.rpow_def_of_pos, p]; intro h k
  have m := by simpa [← Complex.exp_add, mul_assoc, mul_sub] using fun z ↦
    k.1.fun_mul (n.log.complex_ofReal.mul_const (z - t)).cexp.aestronglyMeasurable
  have I := (k.prodMk ⟨m s, h⟩).norm
  have b (z : ℂ) (hz : z.re ∈ Set.Icc s t) (a : X) :
      DifferentiableAt ℂ (fun z ↦ T a * Complex.exp (↑(Real.log (N a)) * z)) z ∧
      ‖T a * Complex.exp (↑(Real.log (N a)) * z)‖ ≤
        ‖(T a * Complex.exp (↑(Real.log (N a)) * ↑t),
          T a * Complex.exp (↑(Real.log (N a)) * ↑s))‖ := by
    constructor
    · fun_prop
    · rcases hz with ⟨hzs, hzt⟩
      simp only [Prod.norm_def, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← Real.rpow_def_of_pos (p a)]
      rcases le_total 1 (N a) with hlarge | hsmall
      · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlarge hzt)
          (norm_nonneg _)).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (p a) hsmall hzs)
          (norm_nonneg _)).trans (le_max_right _ _)
  have J (z : ℂ) (hz : z.re ∈ Set.Icc s t) : ∀ᵐ a ∂μ,
      ‖T a * Complex.exp (↑(Real.log (N a)) * z)‖ ≤
        ‖(T a * Complex.exp (↑(Real.log (N a)) * ↑t),
          T a * Complex.exp (↑(Real.log (N a)) * ↑s))‖ := .of_forall fun a ↦ (b z hz a).2
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact I.mono' (m z) (J z hz)
  · exact continuousOn_of_dominated (fun z _ ↦ m z) (fun z hz ↦ J z hz) I
      (.of_forall (by fun_prop))
  · intro z hz
    exact (analyticAt_of_eventually_differentiable (eventually_differentiableAt_integral I m
      (.mono (continuous_re.tendsto _ (by simpa)) b))).restrictScalars.comp (ofRealCLM.analyticAt z)
