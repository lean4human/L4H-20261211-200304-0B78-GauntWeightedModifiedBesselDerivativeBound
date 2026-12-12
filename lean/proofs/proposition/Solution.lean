-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Analytic.GauntBesselTail.Result

open Real Set MeasureTheory Filter
open scoped Topology Asymptotics

open D5.S3.Analytic.GammaGammaNBU.Result (besselK)
open D5.S3.Analytic.GauntBesselTail.Result (sinh_gap_pos)

-- The private lemmas below are extracted from the pinned proof of Gaunt's tail bound.
-- The last two private lemmas expose its local derivative calculation and positivity argument.

private lemma gauntDerivative_cosh_sqrt_deriv (u s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => cosh (u * sqrt s))
      (u / (2 * sqrt s) * sinh (u * sqrt s)) s := by
  convert (hasDerivAt_cosh (u * sqrt s)).comp s
    ((hasDerivAt_sqrt hs.ne').const_mul u) using 1
  · rfl
  · ring

private lemma gauntDerivative_cosh_sqrt_deriv2 (u s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => u / (2 * sqrt s) * sinh (u * sqrt s))
      (u / (4 * (sqrt s) ^ 3) * (u * sqrt s * cosh (u * sqrt s) - sinh (u * sqrt s))) s := by
  have hn := (sqrt_pos_of_pos hs).ne'
  convert ((hasDerivAt_const s u).div ((hasDerivAt_sqrt hs.ne').const_mul 2)
    (mul_ne_zero (by norm_num) hn)).mul
    ((hasDerivAt_sinh (u * sqrt s)).comp s ((hasDerivAt_sqrt hs.ne').const_mul u)) using 1
  · rfl
  · dsimp
    field_simp
    ring

private lemma gauntDerivative_squared_order_strictConvex {u : ℝ} (hu : 0 < u) :
    StrictConvexOn ℝ (Ici 0) (fun s : ℝ => cosh (u * sqrt s)) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici 0) (by fun_prop)
  intro s hs
  rw [interior_Ici] at hs
  have he : deriv (fun s : ℝ => cosh (u * sqrt s)) =ᶠ[𝓝 s]
      (fun s => u / (2 * sqrt s) * sinh (u * sqrt s)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (gauntDerivative_cosh_sqrt_deriv u t ht).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, he.deriv_eq]
  rw [(gauntDerivative_cosh_sqrt_deriv2 u s hs).deriv]
  have hsqrt := sqrt_pos_of_pos hs
  exact mul_pos (div_pos hu (by positivity))
    (sinh_gap_pos (mul_pos hu (sqrt_pos_of_pos hs)))

private lemma gauntDerivative_cosh_sqrt_sq (u a : ℝ) (hu : 0 ≤ u) :
    cosh (u * sqrt (a ^ 2)) = cosh (a * u) := by
  calc
    _ = cosh |u * a| := by rw [sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hu]
    _ = _ := by rw [cosh_abs, mul_comm]

private lemma gauntDerivative_positive_order_kernel {u p q ν : ℝ} (hu : 0 < u)
    (hq : 0 < q) (hν : q < ν) (he : p ^ 2 = q ^ 2 + 2 * ν + 1) :
    cosh (q * u) * cosh u + ν / q * sinh (q * u) * sinh u < cosh (p * u) := by
  have hab : (q - 1) ^ 2 < (q + 1) ^ 2 := by nlinarith
  have hbc : (q + 1) ^ 2 < p ^ 2 := by nlinarith
  have hc := (gauntDerivative_squared_order_strictConvex hu).slope_strict_mono_adjacent
    (sq_nonneg (q - 1)) (sq_nonneg p) hab hbc
  rw [gauntDerivative_cosh_sqrt_sq u (q + 1) hu.le, gauntDerivative_cosh_sqrt_sq u (q - 1) hu.le,
    gauntDerivative_cosh_sqrt_sq u p hu.le] at hc
  rw [add_mul, sub_mul, one_mul, cosh_add, cosh_sub] at hc
  have hc' := (div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)).mp hc
  rw [he] at hc'
  ring_nf at hc'
  apply (mul_lt_mul_iff_right₀ hq).mp
  field_simp
  nlinarith [hc']

private lemma gauntDerivative_zero_order_kernel {u p ν : ℝ} (hu : 0 < u) (hν : 0 < ν)
    (he : p ^ 2 = 2 * ν + 1) :
    cosh u + ν * u * sinh u < cosh (p * u) := by
  have hc := (gauntDerivative_squared_order_strictConvex hu).lt_slope_of_hasDerivAt
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (sq_nonneg p)
    (show 1 < p ^ 2 by linarith) (gauntDerivative_cosh_sqrt_deriv u 1 (by norm_num))
  simp only [sqrt_one, mul_one, slope_def_field] at hc
  rw [gauntDerivative_cosh_sqrt_sq u p hu.le] at hc
  have hc' := (lt_div_iff₀ (show 0 < p ^ 2 - 1 by linarith)).mp hc
  rw [he] at hc'
  ring_nf at hc' ⊢
  linarith

private lemma gauntDerivative_parameters {ν n : ℝ} (hn : n < 1)
    (hν : 1 - n + sqrt (2 * (1 - n)) ≤ ν) :
    0 ≤ (ν + n) ^ 2 - 2 * ν - 1 ∧
    sqrt ((ν + n) ^ 2 - 2 * ν - 1) < ν ∧
    sqrt ((ν + n) ^ 2 - 2 * ν - 1) + 1 < ν + n := by
  have hd : 0 < 2 * (1 - n) := by linarith
  have hs := sqrt_pos_of_pos hd
  have hss := sq_sqrt hd.le
  have hv : sqrt (2 * (1 - n)) ≤ ν + n - 1 := by linarith
  have hv0 : 0 < ν + n - 1 := lt_of_lt_of_le hs hv
  have hdisc : 0 ≤ (ν + n) ^ 2 - 2 * ν - 1 := by nlinarith
  have hq := sqrt_nonneg ((ν + n) ^ 2 - 2 * ν - 1)
  have hq2 := sq_sqrt hdisc
  have hb : sqrt ((ν + n) ^ 2 - 2 * ν - 1) < ν + n - 1 := by nlinarith
  exact ⟨hdisc, by linarith, by linarith⟩

private lemma gauntDerivative_exponential_kernel_integrable (z A : ℝ) (hz : 0 < z) :
    Integrable (fun u : ℝ => exp (-z * cosh u + A * u)) := by
  have hi := (integrable_cexp_quadratic (b := ((z / 2 : ℝ) : ℂ))
    (by simpa using half_pos hz) (A : ℂ) 0).norm
  have hg : Integrable (fun u : ℝ => exp (-(z / 2) * u ^ 2 + A * u)) := by
    convert hi using 1
    ext u
    simp [Complex.norm_exp, Complex.mul_re, pow_two]
  apply hg.mono' (by fun_prop)
  filter_upwards with u
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left
    (D5.S3.TotalVariation.Asymptotics.GaussianCoshKernel.cosh_quadratic_lower u) hz.le
  nlinarith

private lemma gauntDerivative_bessel_kernel_integrable (r z : ℝ) (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => exp (-z * cosh u) * cosh (r * u)) (Ioi 0) := by
  have hi := ((gauntDerivative_exponential_kernel_integrable z r hz).add
    (gauntDerivative_exponential_kernel_integrable z (-r) hz)).div_const 2
  apply hi.integrableOn.congr
  filter_upwards with u
  dsimp
  simp only [cosh_eq, exp_add, neg_mul]
  ring

private lemma gauntDerivative_bessel_cosh_integrable (r z : ℝ) (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => exp (-z * cosh u) * cosh u * cosh (r * u)) (Ioi 0) := by
  have hi := ((gauntDerivative_bessel_kernel_integrable (r + 1) z hz).add
    (gauntDerivative_bessel_kernel_integrable (r - 1) z hz)).div_const 2
  apply hi.congr
  filter_upwards with u
  dsimp
  rw [add_mul, sub_mul, one_mul, cosh_add, cosh_sub]
  ring

private lemma gauntDerivative_bessel_hasDerivAt (r : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselK r)
      (-(∫ u in Ioi 0, exp (-z * cosh u) * cosh u * cosh (r * u))) z := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z u : ℝ => exp (-z * cosh u) * cosh (r * u))
    (F' := fun z u : ℝ => -(exp (-z * cosh u) * cosh u * cosh (r * u)))
    (s := Ioi (z / 2)) (bound := fun u => exp (-(z / 2) * cosh u) * cosh u * cosh (r * u))
    (Ioi_mem_nhds (by linarith : z / 2 < z))
    (Eventually.of_forall (fun _ => by fun_prop)) (gauntDerivative_bessel_kernel_integrable r z hz)
    (by fun_prop) ?_ (gauntDerivative_bessel_cosh_integrable r (z / 2) (half_pos hz)) ?_
  · unfold besselK
    simpa only [integral_neg] using hd.2
  · filter_upwards with u
    intro t ht
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact ht.le
  · filter_upwards with u
    intro t _
    convert (((hasDerivAt_id t).neg.mul_const (cosh u)).exp).mul_const (cosh (r * u)) using 1
    · rfl
    · dsimp
      ring

private lemma gauntDerivative_abs_sinh_le_cosh (u : ℝ) : |sinh u| ≤ cosh u := by
  apply abs_le.mpr
  constructor
  · have h := (sinh_lt_cosh (x := -u)).le
    simp only [sinh_neg, cosh_neg] at h
    linarith
  · exact (sinh_lt_cosh (x := u)).le

private lemma gauntDerivative_bessel_sinh_integrable (r z : ℝ) (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => exp (-z * cosh u) * sinh (r * u) * sinh u) (Ioi 0) := by
  apply (gauntDerivative_bessel_cosh_integrable r z hz).mono' (by fun_prop)
  filter_upwards with u
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  calc
    _ ≤ exp (-z * cosh u) * cosh (r * u) * cosh u := by
      gcongr <;> apply gauntDerivative_abs_sinh_le_cosh
    _ = _ := mul_right_comm _ _ _

private lemma gauntDerivative_exponential_kernel_tendsto (z A : ℝ) (hz : 0 < z) :
    Tendsto (fun u : ℝ => exp (-z * cosh u + A * u)) atTop (𝓝 0) := by
  have hp : Tendsto (fun u : ℝ => (z / 2 * u - A) * u) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-A) (tendsto_id.const_mul_atTop (half_pos hz))).atTop_mul_atTop₀ tendsto_id
  have ht : Tendsto (fun u : ℝ => exp (-(z / 2) * u ^ 2 + A * u)) atTop (𝓝 0) := by
    convert tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp) using 1
    ext u
    congr 1
    dsimp
    ring
  apply squeeze_zero_norm (fun u => ?_) ht
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left
    (D5.S3.TotalVariation.Asymptotics.GaussianCoshKernel.cosh_quadratic_lower u) hz.le]

private lemma gauntDerivative_u_exponential_integrable (z A : ℝ) (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => u * exp (-z * cosh u + A * u)) (Ioi 0) := by
  apply (gauntDerivative_exponential_kernel_integrable z (A + 1) hz).integrableOn.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (exp_nonneg _)]
  calc
    _ ≤ exp u * exp (-z * cosh u + A * u) := by
      gcongr
      linarith [add_one_le_exp u]
    _ = _ := by rw [← exp_add]; congr 1; ring

private lemma gauntDerivative_u_exponential_tendsto (z : ℝ) (hz : 0 < z) :
    Tendsto (fun u : ℝ => u * exp (-z * cosh u)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (eventually_ge_atTop (0 : ℝ) |>.mono fun u hu => ?_)
    (gauntDerivative_exponential_kernel_tendsto z 1 hz)
  rw [norm_mul, Real.norm_of_nonneg hu, Real.norm_of_nonneg (exp_nonneg _)]
  calc
    _ ≤ exp u * exp (-z * cosh u) := by
      gcongr
      linarith [add_one_le_exp u]
    _ = _ := by rw [← exp_add]; congr 1; ring

private noncomputable def gauntDerivative_S (r u : ℝ) : ℝ := if r = 0 then u else sinh (r * u) / r

private lemma gauntDerivative_S_deriv (r u : ℝ) : HasDerivAt (gauntDerivative_S r) (cosh (r * u)) u := by
  by_cases hr : r = 0
  · subst r
    simp only [zero_mul, cosh_zero]
    convert hasDerivAt_id u using 1
    ext v
    simp [gauntDerivative_S]
  · unfold gauntDerivative_S
    simp only [ite_eq_right hr]
    convert (((hasDerivAt_id u).const_mul r).sinh).div_const r using 1
    · rfl
    · dsimp
      field_simp

private lemma gauntDerivative_S_sinh_integrable (r z : ℝ) (hz : 0 < z) :
    IntegrableOn (fun u => exp (-z * cosh u) * gauntDerivative_S r u * sinh u) (Ioi 0) := by
  by_cases hr : r = 0
  · subst r
    have hi := ((gauntDerivative_u_exponential_integrable z 1 hz).sub
      (gauntDerivative_u_exponential_integrable z (-1) hz)).div_const 2
    apply hi.congr
    filter_upwards with u
    simp only [Pi.sub_apply, gauntDerivative_S, ite_true, sinh_eq, exp_add, neg_mul]
    ring
  · apply ((gauntDerivative_bessel_sinh_integrable r z hz).div_const r).congr
    filter_upwards with u
    simp only [gauntDerivative_S, ite_eq_right hr]
    ring

private lemma gauntDerivative_S_kernel_tendsto (r z : ℝ) (hz : 0 < z) :
    Tendsto (fun u => exp (-z * cosh u) * gauntDerivative_S r u) atTop (𝓝 0) := by
  by_cases hr : r = 0
  · subst r
    simpa [gauntDerivative_S, mul_comm] using gauntDerivative_u_exponential_tendsto z hz
  · have h := (((gauntDerivative_exponential_kernel_tendsto z r hz).sub
      (gauntDerivative_exponential_kernel_tendsto z (-r) hz)).div_const 2).div_const r
    convert h using 1
    · ext u
      simp only [Pi.sub_apply, gauntDerivative_S, ite_eq_right hr, sinh_eq, exp_add, neg_mul]
      ring
    · simp

private lemma gauntDerivative_bessel_ibp (r : ℝ) {z : ℝ} (hz : 0 < z) :
    besselK r z = z * (∫ u in Ioi 0, exp (-z * cosh u) * gauntDerivative_S r u * sinh u) := by
  have hd (u : ℝ) : HasDerivAt (fun u => exp (-z * cosh u) * gauntDerivative_S r u)
      (exp (-z * cosh u) * cosh (r * u) - z * (exp (-z * cosh u) * gauntDerivative_S r u * sinh u)) u := by
    convert (((hasDerivAt_cosh u).const_mul (-z)).exp).mul (gauntDerivative_S_deriv r u) using 1
    <;> first | rfl | ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0:ℝ)) (fun u _ => hd u)
    ((gauntDerivative_bessel_kernel_integrable r z hz).sub ((gauntDerivative_S_sinh_integrable r z hz).const_mul z))
    (gauntDerivative_S_kernel_tendsto r z hz)
  rw [integral_sub (gauntDerivative_bessel_kernel_integrable r z hz)
    ((gauntDerivative_S_sinh_integrable r z hz).const_mul z), integral_const_mul] at h
  simpa [besselK, gauntDerivative_S] using (sub_eq_zero.mp (by simpa [gauntDerivative_S] using h))

private noncomputable def gauntDerivative_H (ν p r u : ℝ) : ℝ :=
  cosh (p * u) - cosh (r * u) * cosh u - ν * gauntDerivative_S r u * sinh u

private noncomputable def gauntDerivative_J (ν p r t : ℝ) : ℝ := ∫ u in Ioi 0, exp (-t * cosh u) * gauntDerivative_H ν p r u

private lemma gauntDerivative_H_integrable (ν p r : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => exp (-t * cosh u) * gauntDerivative_H ν p r u) (Ioi 0) := by
  apply ((gauntDerivative_bessel_kernel_integrable p t ht).sub
    ((gauntDerivative_bessel_cosh_integrable r t ht).add ((gauntDerivative_S_sinh_integrable r t ht).const_mul ν))).congr
  filter_upwards with u
  dsimp [gauntDerivative_H]
  ring

private lemma gauntDerivative_J_eq (ν p r : ℝ) {t : ℝ} (ht : 0 < t) :
    gauntDerivative_J ν p r t = besselK p t - (besselK (r + 1) t + besselK (r - 1) t) / 2 - ν / t * besselK r t := by
  have hc : (∫ u in Ioi 0, exp (-t * cosh u) * cosh u * cosh (r * u)) =
      (besselK (r + 1) t + besselK (r - 1) t) / 2 := by
    unfold besselK
    rw [← integral_add (gauntDerivative_bessel_kernel_integrable (r + 1) t ht)
      (gauntDerivative_bessel_kernel_integrable (r - 1) t ht), ← integral_div]
    apply integral_congr_ae
    filter_upwards with u
    rw [add_mul, sub_mul, one_mul, cosh_add, cosh_sub]
    ring
  have he : (fun u => exp (-t * cosh u) * gauntDerivative_H ν p r u) =
      (fun u => exp (-t * cosh u) * cosh (p * u)) - (fun u => exp (-t * cosh u) * cosh u * cosh (r * u)) - (fun u => ν * (exp (-t * cosh u) * gauntDerivative_S r u * sinh u)) := by ext u; dsimp [gauntDerivative_H]; ring
  rw [gauntDerivative_J, he]
  change (∫ u in Ioi 0, (exp (-t * cosh u) * cosh (p * u) - exp (-t * cosh u) * cosh u * cosh (r * u)) - ν * (exp (-t * cosh u) * gauntDerivative_S r u * sinh u)) = _
  have h1 := integral_sub ((gauntDerivative_bessel_kernel_integrable p t ht).sub
    (gauntDerivative_bessel_cosh_integrable r t ht)) ((gauntDerivative_S_sinh_integrable r t ht).const_mul ν)
  simp only [Pi.sub_apply] at h1
  rw [h1, integral_sub (gauntDerivative_bessel_kernel_integrable p t ht) (gauntDerivative_bessel_cosh_integrable r t ht),
    integral_const_mul, hc]
  rw [gauntDerivative_bessel_ibp r ht]
  dsimp [besselK]
  field_simp

private lemma gauntDerivative_integral_Ioi_pos {f : ℝ → ℝ} {a : ℝ}
    (hi : IntegrableOn f (Ioi a)) (hp : ∀ u ∈ Ioi a, 0 < f u) :
    0 < ∫ u in Ioi a, f u := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).mpr
  · have hs : Function.support f ∩ Ioi a = Ioi a := by
      ext u
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
      exact ⟨And.right, fun hu => ⟨(hp u hu).ne', hu⟩⟩
    rw [hs]
    simp only [Real.volume_Ioi, ENNReal.zero_lt_top]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hp u hu).le

private lemma gauntDerivative_weighted_bessel_hasDerivAt (ν p r t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t ^ (-ν) * besselK r t)
      (t ^ (-ν) * gauntDerivative_J ν p r t - t ^ (-ν) * besselK p t) t := by
  have hc : (∫ u in Ioi 0, exp (-t * cosh u) * cosh u * cosh (r * u)) =
      (besselK (r + 1) t + besselK (r - 1) t) / 2 := by
    unfold besselK
    rw [← integral_add (gauntDerivative_bessel_kernel_integrable (r + 1) t ht)
      (gauntDerivative_bessel_kernel_integrable (r - 1) t ht), ← integral_div]
    apply integral_congr_ae
    filter_upwards with u
    rw [add_mul, sub_mul, one_mul, cosh_add, cosh_sub]
    ring
  convert (hasDerivAt_rpow_const (p := -ν) (Or.inl ht.ne')).mul
    (gauntDerivative_bessel_hasDerivAt r ht) using 1
  rw [gauntDerivative_J_eq ν p r ht, hc, rpow_sub ht, rpow_one]
  ring

private lemma gauntDerivative_kernel_integral_pos {ν p q : ℝ} (hq : 0 ≤ q) (hν : q < ν)
    (he : p ^ 2 = q ^ 2 + 2 * ν + 1) (x : ℝ) (hx : 0 < x) : 0 < gauntDerivative_J ν p q x := by
  have hh (u : ℝ) (hu : 0 < u) : 0 < gauntDerivative_H ν p q u := by
    rcases eq_or_lt_of_le hq with hq0 | hq0
    · subst q
      have h := gauntDerivative_zero_order_kernel hu hν (by simpa using he)
      simp only [gauntDerivative_H, gauntDerivative_S, zero_mul, cosh_zero, one_mul, ite_true]
      linarith
    · have h := gauntDerivative_positive_order_kernel hu hq0 hν he
      dsimp [gauntDerivative_H, gauntDerivative_S]
      rw [ite_eq_right hq0.ne']
      have heq : ν * (sinh (q * u) / q) * sinh u = ν / q * sinh (q * u) * sinh u := by ring
      rw [heq]
      linarith
  have hj (t : ℝ) (ht : 0 < t) : 0 < gauntDerivative_J ν p q t :=
    gauntDerivative_integral_Ioi_pos (gauntDerivative_H_integrable ν p q ht) (fun u hu => mul_pos (exp_pos _) (hh u hu))
  exact hj x hx

private theorem gauntDerivative_derivative_bound (n ν : ℝ) (hn : n < 1)
    (hν : 1 - n + sqrt (2 * (1 - n)) ≤ ν) (x : ℝ) (hx : 0 < x) :
    -(x ^ (-ν) * besselK (ν + n) x) <
      deriv (fun t : ℝ => t ^ (-ν) * besselK (ν + n - D5.S3.Analytic.GauntBesselTail.Result.alpha ν n) t) x := by
  let p := ν + n
  let q := sqrt (p ^ 2 - 2 * ν - 1)
  have hp := gauntDerivative_parameters hn hν
  have hq : 0 ≤ q := sqrt_nonneg _
  have hqν : q < ν := hp.2.1
  have he : p ^ 2 = q ^ 2 + 2 * ν + 1 := by
    dsimp [q, p]
    nlinarith [sq_sqrt hp.1]
  have hderiv := gauntDerivative_weighted_bessel_hasDerivAt ν p q x hx
  have hpositive : 0 < x ^ (-ν) * gauntDerivative_J ν p q x :=
    mul_pos (rpow_pos_of_pos hx _) (gauntDerivative_kernel_integral_pos hq hqν he x hx)
  have hbound : -(x ^ (-ν) * besselK p x) <
      deriv (fun t : ℝ => t ^ (-ν) * besselK q t) x := by
    rw [hderiv.deriv]
    linarith
  simpa only [p, q, D5.S3.Analytic.GauntBesselTail.Result.alpha, sub_sub_cancel] using hbound

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, D5.S3.Analytic.GauntBesselTail.Result.alpha,
    D5.S3.Analytic.GammaGammaNBU.Result.besselK] using
    gauntDerivative_derivative_bound
