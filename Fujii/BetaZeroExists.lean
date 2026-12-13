import Fujii.ZeroResidues
import Fujii.ExplicitFormulaBridge
import Fujii.VerticalDecay
import Vendor.GoldbachLean.LeanLab.PNTPort.DirichletZF.Growth
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! Existence of a zero of the Dirichlet beta function in the open critical strip.
A zero-free completion would have an entire logarithm. The functional equation and
log-convexity of the real Gamma function bound its real part on disks. Cauchy's
estimate then forces the logarithm to be affine, contradicting vertical decay. -/

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace Fujii

private abbrev completedBeta := DirichletCharacter.completedLFunction chi4

private lemma betaOdd : chi4.Odd := by
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]
  norm_num

private lemma beta_reflection (z : ℂ) : completedBeta (1 - z) =
    (4 : ℂ) ^ (z - 1 / 2) * chi4.rootNumber * completedBeta z := by
  have hinv : chi4⁻¹ = chi4 := (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv
  simpa only [hinv, Nat.cast_ofNat] using ExplicitFormulaBridge.chi4_isPrimitive.completedLFunction_one_sub z

private lemma beta_completed_right {z : ℂ} (hz : 0 < z.re) :
    completedBeta z = chi4.LFunction z * Gammaℝ (z + 1) := by
  have h := chi4.LFunction_eq_completed_div_gammaFactor z (Or.inr (by decide))
  rw [betaOdd.gammaFactor_def] at h
  exact ((eq_div_iff (Gammaℝ_ne_zero_of_re_pos (by simpa using (by linarith : 0 < z.re + 1)))).mp h).symm

private lemma beta_no_strip_right (h : ¬Nonempty StripZero) {z : ℂ} (hz : 0 < z.re) :
    completedBeta z ≠ 0 := by
  rw [beta_completed_right hz]
  refine mul_ne_zero ?_ (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  by_cases h₁ : 1 ≤ z.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (Or.inl chi4_ne_one) h₁
  · exact fun hβ => h ⟨⟨z, hz, lt_of_not_ge h₁, hβ⟩⟩

private lemma beta_root_of_no_strip (h : ¬Nonempty StripZero) : chi4.rootNumber = 1 := by
  have hmid := beta_reflection (1 / 2)
  rw [sub_self, cpow_zero, one_mul, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at hmid
  apply mul_right_cancel₀ (beta_no_strip_right h (z := 1 / 2) (by norm_num))
  simpa using hmid.symm

private lemma beta_no_strip_completed (h : ¬Nonempty StripZero) (z : ℂ) : completedBeta z ≠ 0 := by
  by_cases hz : 0 < z.re
  · exact beta_no_strip_right h hz
  · have hr : 0 < (1 - z).re := by simp; linarith
    have he := beta_reflection (1 - z)
    rw [sub_sub_cancel, beta_root_of_no_strip h, mul_one] at he
    rw [he]
    exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by norm_num))) (beta_no_strip_right h hr)

/-- Integrate the logarithmic derivative on the plane, fixing its additive constant at zero. -/
private lemma entire_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, exp (g z) = f z := by
  obtain ⟨p, hp⟩ := (hf.deriv.div hf hn).isExactOn_univ.with_val_at 0 0
  obtain ⟨hp0, hp⟩ := hp
  have hd (z : ℂ) : HasDerivAt p (deriv f z / f z) z := hp z (mem_univ z)
  let k (z : ℂ) := exp (-p z) * f z
  have hk (z : ℂ) : HasDerivAt k 0 z := by
    convert ((hd z).neg.cexp.mul (hf z).hasDerivAt) using 1
    field_simp [hn z]
    ring
  have he (z : ℂ) : k z = f 0 := by
    simpa [k, hp0] using is_const_of_deriv_eq_zero (fun w => (hk w).differentiableAt)
      (fun w => (hk w).deriv) z 0
  refine ⟨fun z => p z + log (f 0), fun z => (hd z).differentiableAt.add_const _, fun z => ?_⟩
  rw [exp_add, exp_log (hn 0), ← he z]
  simp [k, exp_neg]

private abbrev gammaOffset : ℝ := |Real.log (Real.Gamma (1 / 2))| + 1

/-- On `[1/2,n+1]` log-convexity bounds Gamma by its two endpoint values. -/
private lemma gamma_log_bound {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (n + 1)) :
    Real.log (Real.Gamma x) ≤ gammaOffset + n * Real.log n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.convexOn_log_Gamma.le_max_of_mem_Icc (x := 1 / 2) (y := (n : ℝ) + 1)
    (by norm_num) (show 0 < (n : ℝ) + 1 by positivity) hx
  change Real.log (Real.Gamma x) ≤ max (Real.log (Real.Gamma (1 / 2))) (Real.log (Real.Gamma (n + 1))) at h
  apply h.trans (max_le _ _)
  · have hlog := Real.log_nonneg hn'
    have habs := le_abs_self (Real.log (Real.Gamma (1 / 2)))
    dsimp [gammaOffset]
    linarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ)) hlog]
  · rw [Real.Gamma_nat_eq_factorial]
    have hf : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have hlog := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) hf
    rw [Real.log_pow] at hlog
    exact hlog.trans (le_add_of_nonneg_left (by dsimp [gammaOffset]; positivity))

private lemma beta_pi_factor_le {z : ℂ} (hz : 0 < z.re) :
    ‖(Real.pi : ℂ) ^ (-(z + 1) / 2)‖ ≤ 1 := by
  rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
  simp
  linarith

/-- Bound the completion on the right half of a disk using the positive-half-plane beta bound. -/
private lemma beta_right_bound {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : (1 / 2 : ℝ) ≤ z.re)
    (hzn : ‖z‖ ≤ 2 * n) :
    ‖completedBeta z‖ ≤ Real.exp (gammaOffset + n * Real.log n + 16 * n) := by
  have hr : 0 < z.re := by linarith
  have hx : ((z + 1) / 2).re = (z.re + 1) / 2 := by simp
  have hxpos : 0 < ((z + 1) / 2).re := by rw [hx]; linarith
  have hxI : ((z + 1) / 2).re ∈ Icc (1 / 2 : ℝ) (n + 1) := by
    rw [hx]; constructor <;> linarith [Complex.re_le_norm z]
  have hG := (norm_Gamma_le_real hxpos).trans ((Real.log_le_iff_le_exp
    (Real.Gamma_pos_of_pos hxpos)).mp (gamma_log_bound hn hxI))
  have hL := LeanLab.PNTPort.DirichletZF.norm_LFunction_le chi4_ne_one hr
  have hL' : ‖chi4.LFunction z‖ ≤ Real.exp (16 * n) := by
    apply hL.trans (le_trans ?_ (show 16 * (n : ℝ) ≤ Real.exp (16 * n) by linarith [Real.add_one_le_exp (16 * n)]))
    apply (div_le_iff₀ hr).mpr
    calc (4 : ℝ) * ‖z‖ ≤ 4 * (2 * n) := by gcongr
         _ ≤ (16 * n) * z.re := by nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hz)]
  rw [beta_completed_right hr, Gammaℝ_def, norm_mul, norm_mul, Real.exp_add]
  calc _ ≤ Real.exp (16 * n) * (1 * Real.exp (gammaOffset + n * Real.log n)) := by
         gcongr
         exact beta_pi_factor_le hr
       _ = _ := by ring

/-- Reflect the left half of each disk. The conductor factor contributes at most `exp (8n)`. -/
private lemma beta_disk_bound (h : ¬Nonempty StripZero) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ n) : ‖completedBeta z‖ ≤ Real.exp (gammaOffset + n * (Real.log n + 24)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hr : (1 / 2 : ℝ) ≤ z.re
  · exact (beta_right_bound hn hr (by linarith)).trans (Real.exp_le_exp.mpr (by nlinarith))
  · let w : ℂ := 1 - z
    have hwr : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hwn : ‖w‖ ≤ 2 * n := (norm_sub_le (1 : ℂ) z).trans (by rw [norm_one]; linarith)
    have he := beta_reflection w
    rw [show 1 - w = z by dsimp [w]; ring, beta_root_of_no_strip h, mul_one] at he
    have hc : ‖(4 : ℂ) ^ (w - 1 / 2)‖ ≤ Real.exp (8 * n) := by
      change ‖((4 : ℝ) : ℂ) ^ (w - 1 / 2)‖ ≤ _
      rw [norm_cpow_eq_rpow_re_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hsub : (w - 1 / 2).re = w.re - 1 / 2 := by norm_num
      rw [hsub]
      calc Real.log 4 * (w.re - 1 / 2) ≤ 4 * (w.re - 1 / 2) := mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr hwr)
           _ ≤ _ := by linarith [Complex.re_le_norm w]
    rw [he, norm_mul]
    calc _ ≤ Real.exp (8 * n) * Real.exp (gammaOffset + n * Real.log n + 16 * n) := by
             exact mul_le_mul hc (beta_right_bound hn hwr hwn) (norm_nonneg _) (Real.exp_pos _).le
         _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Borel–Carathéodory on the disk of radius `2n` about `c`, then Cauchy on its inner circle. -/
private lemma beta_log_cauchy {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ¬Nonempty StripZero) (he : ∀ z, exp (g z) = completedBeta z)
    {c : ℂ} {n : ℕ} (hn : 1 ≤ n) (hc : ‖c‖ ≤ n) :
    ‖iteratedDeriv 2 g c‖ ≤ 2 * (2 * (gammaOffset + (4 * n) * (Real.log (4 * n) + 24))
      + 3 * ‖g c‖) / (n : ℝ)^2 := by
  let R : ℝ := n
  let M : ℝ := gammaOffset + (4 * R) * (Real.log (4 * R) + 24)
  have hR : 1 ≤ R := by change (1 : ℝ) ≤ n; exact_mod_cast hn
  have hRpos : 0 < R := by linarith
  have hM : 0 < M := by
    have hlog := Real.log_nonneg (show 1 ≤ 4 * R by linarith)
    dsimp [M, gammaOffset]
    positivity
  let p : ℂ → ℂ := fun z => g (c + z)
  have hp : Differentiable ℂ p := hg.comp ((differentiable_const c).add differentiable_id)
  have hbound : MapsTo p (ball 0 (2 * R)) {w | w.re ≤ M} := by
    intro z hz
    have hzn := mem_ball_zero_iff.mp hz
    have hcz : ‖c + z‖ ≤ ((4 * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; change ‖c + z‖ ≤ 4 * R
      exact (norm_add_le c z).trans (by change ‖c‖ ≤ R at hc; linarith)
    have hb := beta_disk_bound h (by omega : 1 ≤ 4 * n) hcz
    rw [← he, Complex.norm_exp, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat] at hb
    exact hb
  have hcircle (z : ℂ) (hz : z ∈ sphere c R) : ‖g z‖ ≤ 2 * M + 3 * ‖g c‖ := by
    have hd : ‖z - c‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hin : z - c ∈ ball 0 (2 * R) := mem_ball_zero_iff.mpr (by rw [hd]; linarith)
    have hb := Complex.borelCaratheodory hM hp.differentiableOn hbound (by positivity) hin
    simp only [p, add_sub_cancel, add_zero, hd] at hb
    convert hb using 1
    field_simp
    ring
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hRpos hg.diffContOnCl hcircle
  simpa [M, R, Nat.factorial] using h2

private lemma beta_log_second_deriv {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ¬Nonempty StripZero) (he : ∀ z, exp (g z) = completedBeta z) (c : ℂ) :
    deriv (deriv g) c = 0 := by
  let bound (n : ℕ) : ℝ := 2 * (2 * (gammaOffset + (4 * n) * (Real.log (4 * n) + 24))
    + 3 * ‖g c‖) / (n : ℝ)^2
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcast
  have hl : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hcast
  have hlim : Tendsto bound atTop (𝓝 0) := by
    have ht := (((h1.pow 2).const_mul (4 * gammaOffset + 6 * ‖g c‖)).add
      (hl.const_mul 16)).add (h1.const_mul (16 * (Real.log 4 + 24)))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp [bound]
    rw [Real.log_mul (by norm_num) hn']
    field_simp
    ring
  have hle : ∀ᶠ n : ℕ in atTop, ‖iteratedDeriv 2 g c‖ ≤ bound n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_atTop.1 hcast ‖c‖)] with n hn hcn
    exact beta_log_cauchy hg h he hn hcn
  have hz := norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle)
  simpa only [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero] using hz

private lemma beta_log_affine {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ¬Nonempty StripZero) (he : ∀ z, exp (g z) = completedBeta z) :
    ∃ a b : ℂ, ∀ z, g z = a * z + b := by
  let a := deriv g 0
  have ha (z : ℂ) : deriv g z = a :=
    is_const_of_deriv_eq_zero hg.deriv (beta_log_second_deriv hg h he) z 0
  let q (z : ℂ) := g z - a * z
  have hd (z : ℂ) : HasDerivAt q 0 z := by
    change HasDerivAt (g - fun t => a * t) 0 z
    simpa [ha z] using ((hg z).hasDerivAt.sub ((hasDerivAt_id z).const_mul a))
  refine ⟨a, g 0, fun z => ?_⟩
  have hq := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) z 0
  simp only [q, mul_zero, sub_zero] at hq
  linear_combination hq

/-- On `Re s = 1`, the second-order Gamma recurrence more than absorbs the growth of beta. -/
private lemma beta_vertical_bound (t : ℝ) : (1 + |t|) * ‖completedBeta (vertical 1 t)‖ ≤ 72 := by
  let s := vertical 1 t
  let G := ‖Complex.Gamma ((s + 1) / 2)‖
  let x := 1 + |t|
  have hr : s.re = 1 := vertical_re _ _
  have hrp : 0 < s.re := by rw [hr]; norm_num
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs : ‖s‖ ≤ x := by simpa [s, x, vertical, norm_mul] using norm_add_le ((1 : ℝ) : ℂ) ((t : ℂ) * I)
  have hL : ‖chi4.LFunction s‖ ≤ 4 * x := by
    have hh := LeanLab.PNTPort.DirichletZF.norm_LFunction_le chi4_ne_one hrp
    rw [hr, div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have harg : vertical 2 t = s + 1 := by dsimp [s, vertical]; ring
  have hGamma : Real.Gamma (2 / 2 + (2 : ℕ)) = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num [Nat.factorial]
  have hG : x^2 * G ≤ 18 := by
    have hh := gamma_vertical_decay (a := 2) (σ := 2) (by norm_num) (by norm_num) 2 t
    rw [harg, hGamma] at hh
    norm_num at hh
    exact hh
  change x * ‖completedBeta s‖ ≤ 72
  rw [beta_completed_right hrp, Gammaℝ_def, norm_mul, norm_mul]
  calc _ ≤ x * ((4 * x) * (1 * G)) := by
           exact mul_le_mul_of_nonneg_left (mul_le_mul hL
             (mul_le_mul_of_nonneg_right (beta_pi_factor_le hrp) (norm_nonneg _))
             (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)) hx
       _ = 4 * (x^2 * G) := by ring
       _ ≤ 72 := by linarith

/-- The Dirichlet beta function has a genuine zero with `0 < Re s < 1`. -/
theorem stripZero_nonempty : Nonempty StripZero := by
  by_contra h
  obtain ⟨g, hg, he⟩ := entire_log (DirichletCharacter.differentiable_completedLFunction chi4_ne_one)
    (beta_no_strip_completed h)
  obtain ⟨a, b, hab⟩ := beta_log_affine hg h he
  let E := Real.exp (a.re + b.re)
  have hE : 0 < E := Real.exp_pos _
  let T : ℝ := 73 / E
  have hT : 0 < T := div_pos (by norm_num) hE
  have hline (t : ℝ) (ht : a.im * t ≤ 0) : (1 + |t|) * E ≤ 72 := by
    have hnorm : E ≤ ‖completedBeta (vertical 1 t)‖ := by
      change E ≤ ‖DirichletCharacter.completedLFunction chi4 (vertical 1 t)‖
      rw [← he (vertical 1 t), hab, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [add_re, mul_re, vertical_re, vertical_im, mul_one]
      linarith
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans (beta_vertical_bound t)
  have hu : (1 + T) * E ≤ 72 := by
    by_cases ha : a.im ≤ 0
    · simpa [abs_of_pos hT] using hline T (mul_nonpos_of_nonpos_of_nonneg ha hT.le)
    · simpa [abs_of_pos hT] using hline (-T) (mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge ha) (by linarith))
  have hTE : T * E = 73 := div_mul_cancel₀ _ hE.ne'
  linarith only [show (1 + T) * E = E + T * E by ring, hTE, hu, hE]

end Fujii
