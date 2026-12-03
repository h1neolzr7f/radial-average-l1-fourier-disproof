import OMAStatements.S_mo_92533

-- Problem: Do the translates of an integrable function approximate its radial
-- part only when its Fourier transform is nowhere vanishing? (MathOverflow 92533)
-- Disproof: Take n = 1, mu = dirac 1 on SO(1) = {1}, and f(x) = 1_{[0, 1]}(x 0).
-- Then f is nonzero and integrable on R^1, radial mu f = f (so one translate
-- with c = 1, v = 0 gives exact approximation with error 0 < eps), yet
-- fourier f (fun _ => 1) = integral_0^1 exp(-2 pi i t) dt = 0.
-- Credit: @h1neolzr7f

namespace OMA.Mo92533Disproof

open MeasureTheory Set OMA.S_mo_92533

private lemma rot1_eq_one (R : Rot 1) : R = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i
  fin_cases j
  have hdet : (R : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := R.2.2
  rw [Matrix.det_fin_one] at hdet
  exact hdet

private noncomputable def μ1 : Measure (Rot 1) := Measure.dirac 1

private lemma isProb_μ1 : IsProbabilityMeasure μ1 :=
  Measure.dirac.isProbabilityMeasure

private lemma isMulLeftInv_μ1 : μ1.IsMulLeftInvariant := by
  constructor
  intro g
  have hg : g = 1 := rot1_eq_one g
  subst hg
  have hid : (fun x : Rot 1 => (1 : Rot 1) * x) = id := by
    funext x
    exact one_mul x
  rw [hid, Measure.map_id]

private noncomputable def f1 : V 1 → ℂ :=
  fun x => (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) (x 0)

private lemma integrable_f1 : Integrable f1 := by
  have hg : Integrable ((Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ))) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  exact (hmp.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr hg

private lemma radial_f1 (x : V 1) : radial μ1 f1 x = f1 x := by
  have : MeasurableSingletonClass (Rot 1) := by
    refine ⟨fun a => ?_⟩
    convert MeasurableSet.univ
    ext b
    simp [rot1_eq_one a, rot1_eq_one b]
  unfold radial μ1
  rw [integral_dirac]
  simp

private lemma fourier_f1_one : OMA.S_mo_92533.fourier f1 (fun _ => 1) = 0 := by
  unfold OMA.S_mo_92533.fourier f1
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have h1 : (∫ x : V 1,
      Complex.exp (-2 * Real.pi * Complex.I * (∑ i : Fin 1, (x i : ℂ) * (1 : ℝ))) *
        (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) (x 0)) =
      ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) *
        (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t := by
    have hcomp := hmp.integral_comp'
      (g := fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) *
        (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t)
    simpa [MeasurableEquiv.funUnique] using hcomp
  rw [h1]
  have hind : (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) *
      (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t) =
      (Set.Icc (0 : ℝ) 1).indicator (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))) := by
    funext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]
  rw [hind, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let c : ℂ := -2 * Real.pi * Complex.I
  have hc : c ≠ 0 := by
    simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
  let F : ℝ → ℂ := fun t => Complex.exp (c * (t : ℂ)) / c
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa using this
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
        (Complex.exp (c * (t : ℂ)) * c) t := hlin.cexp
    have hdiv := hexp.div_const c
    simpa [F, mul_div_cancel_right₀ _ hc] using hdiv
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hrew : (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))) = F 1 - F 0 :=
    hftc
  rw [hrew]
  have hexp1 : Complex.exp c = 1 := by
    have hneg : c = -(2 * Real.pi * Complex.I) := by
      dsimp only [c]
      ring
    rw [hneg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  simp [F, hexp1, one_div]

theorem disproof_proof : ¬ (∀ (n : ℕ) (_ : 0 < n) (μ : Measure (Rot n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (f : V n → ℂ),
    Integrable f →
    (∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (v : Fin m → V n),
      (∫ x, ‖radial μ f x - ∑ j, c j * f (x + v j)‖) < ε) →
    ∀ ξ : V n, OMA.S_mo_92533.fourier f ξ ≠ 0) := by
  intro hmain
  have : IsProbabilityMeasure μ1 := isProb_μ1
  have : μ1.IsMulLeftInvariant := isMulLeftInv_μ1
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (v : Fin m → V 1),
      (∫ x, ‖radial μ1 f1 x - ∑ j, c j * f1 (x + v j)‖) < ε := by
    intro ε hε
    refine ⟨1, fun _ => 1, fun _ => 0, ?_⟩
    simp [radial_f1, hε]
  exact hmain 1 (by norm_num) μ1 f1 integrable_f1 happrox (fun _ => 1) fourier_f1_one

end OMA.Mo92533Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92533.main) :=
  OMA.Mo92533Disproof.disproof_proof
