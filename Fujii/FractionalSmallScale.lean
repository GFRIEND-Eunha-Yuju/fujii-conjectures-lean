import Fujii.FractionalSmallScaleContour
import Fujii.FractionalPrimePowers

/-! Small scales in the proof of Theorem 3.3. For parameters in a compact subset of the positive
quadrant, the whole absolute prime tail from 5 is uniformly little-o of the kernel
at 3. The definitions of the Mellin kernel, character and race are those of the project. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Fujii

private def tailWeight (k : ℕ) : ℝ := (3 / ((k + 5 : ℕ) : ℝ)) ^ 2

private lemma tailWeight_summable : Summable tailWeight := by
  have h := (summable_nat_add_iff 5).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  exact (h.mul_left 9).congr fun k => by dsimp [tailWeight]; rw [div_pow]; ring

/-- On a positive order interval there is one prefactor for every requested power
of `3/n`. Increasing the power only requires decreasing the cutoff in `X`. -/
private theorem comparison_box {a₀ m R : ℝ} (ha₀ : 0 < a₀) (hm : 0 < m) (hR : 0 < R) :
    ∃ B > 0, ∀ j : ℕ, ∃ δ > 0, ∀ a ≥ a₀, ∀ r ∈ Icc m R, ∀ X > 0, X < δ →
      0 < (inverseKernel a r (3/X)).re ∧ ∀ k : ℕ,
      ‖inverseKernel a r (((k + 5 : ℕ) : ℝ)/X)‖ ≤
        B * (3/5:ℝ)^j * tailWeight k * (inverseKernel a r (3/X)).re := by
  obtain ⟨L,hL,U,hU,S,hS,hmass⟩ := SmallScaleSaddle.wave_mass_bounds (R := R) hm
  refine ⟨U/L, div_pos hU hL, ?_⟩
  intro j
  let C := max (S^2) (((j : ℝ) + 2)/a₀)
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hSC : S^2 ≤ C := le_max_left ..
  have hC := (sq_pos_of_pos hSpos).trans_le hSC
  obtain ⟨δ,hδ,hline⟩ := SmallScaleSaddle.exists_saddle_uniform ha₀ hR hC
  refine ⟨δ,hδ,?_⟩
  intro a ha r hr X hX hsmall
  have hrpos := hm.trans_le hr.1
  obtain ⟨c,hc,he⟩ := hline a ha r hrpos hr.2 X hX hsmall
  let s := Real.sqrt c
  have hcpos := hC.trans_le hc
  have hs : S ≤ s := Real.le_sqrt_of_sq_le (hSC.trans hc)
  have hspos := hSpos.trans_le hs
  have hsq : s^2 = c := Real.sq_sqrt hcpos.le
  have hdegree : (j : ℝ)+2 ≤ a*s^2 := by
    rw [hsq]
    calc (j : ℝ)+2 ≤ c*a₀ := (div_le_iff₀ ha₀).mp ((le_max_right ..).trans hc)
         _ ≤ a*c := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right ha hcpos.le
  have hx : 0 < 3/X := by positivity
  obtain ⟨hl,hu⟩ := hmass r hr s hs
  obtain ⟨hlead,hcomp⟩ := SmallScaleSaddle.kernel_comparison (ha₀.trans_le ha) hrpos hspos hx
    (hsq ▸ he) hL hU hl hu
  refine ⟨hlead, ?_⟩
  intro k
  let n : ℝ := ((k+5 : ℕ) : ℝ)
  have hn : 5 ≤ n := by dsimp [n]; exact_mod_cast Nat.le_add_left 5 k
  have hnpos : 0 < n := by linarith
  have hbase : 0 < 3/n := div_pos (by norm_num) hnpos
  have hbase1 : 3/n ≤ 1 := (div_le_iff₀ hnpos).mpr (by linarith)
  have hbase5 : 3/n ≤ (3/5 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
  have hpow : (3/n)^(a*s^2) ≤ (3/5:ℝ)^j * tailWeight k := by
    calc _ ≤ (3/n)^((j : ℝ)+2) := Real.rpow_le_rpow_of_exponent_ge hbase hbase1 hdegree
         _ = (3/n)^j * tailWeight k := by rw [Real.rpow_add hbase, Real.rpow_natCast, Real.rpow_two]; rfl
         _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase.le hbase5 j) (sq_nonneg _)
  have hratio : (3/X)/(n/X) = 3/n := by field_simp
  have hb := hcomp (n/X) (div_pos hnpos hX)
  rw [hratio] at hb
  calc _ ≤ U/L * (3/n)^(a*s^2) * (inverseKernel a r (3/X)).re := hb
       _ ≤ (U/L * ((3/5:ℝ)^j * tailWeight k)) * (inverseKernel a r (3/X)).re :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (div_pos hU hL).le) hlead.le
       _ = _ := by ring

/-- Uniform absolute dominance of the first odd prime. The cutoff is chosen before
both the parameter pair and the scale. Absolute convergence is part of the conclusion. -/
theorem fractionalRace_primeThree_dominates_uniform_compact {P : Set (ℝ × ℝ)} (hP : IsCompact P)
    (hpos : P ⊆ Ioi 0 ×ˢ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ P, ∀ X > 0, X < δ →
      0 < (inverseKernel p.1 p.2 (3/X)).re ∧
      Summable (fun k : ℕ => |primeCoeff (k+5) * (inverseKernel p.1 p.2 (((k+5 : ℕ) : ℝ)/X)).re|) ∧
      (∑' k : ℕ, |primeCoeff (k+5) * (inverseKernel p.1 p.2 (((k+5 : ℕ) : ℝ)/X)).re|) <
        ε * (inverseKernel p.1 p.2 (3/X)).re := by
  rcases P.eq_empty_or_nonempty with he | hne
  · subst P; exact ⟨1, one_pos, by simp⟩
  obtain ⟨p₀,hp₀,hminA⟩ := hP.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨p₁,hp₁,hminR⟩ := hP.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨p₂,hp₂,hmaxR⟩ := hP.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨B,hB,hbox⟩ := comparison_box (hpos hp₀).1 (hpos hp₁).2 (hpos hp₂).2
  let H := ∑' k, tailWeight k
  have hlim : Tendsto (fun j : ℕ => (B*H) * (3/5:ℝ)^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num : (3/5:ℝ) < 1)).const_mul (B*H)
  obtain ⟨j,hj⟩ := (hlim.eventually_lt_const hε).exists
  obtain ⟨δ,hδ,hk⟩ := hbox j
  refine ⟨δ,hδ,?_⟩
  intro p hp X hX hsmall
  obtain ⟨hlead,htail⟩ := hk p.1 (hminA hp) p.2 ⟨hminR hp,hmaxR hp⟩ X hX hsmall
  let W := (inverseKernel p.1 p.2 (3/X)).re
  let term (k : ℕ) := primeCoeff (k+5) * (inverseKernel p.1 p.2 (((k+5 : ℕ) : ℝ)/X)).re
  let D := B * (3/5:ℝ)^j * W
  have hb (k : ℕ) : |term k| ≤ D * tailWeight k := by
    dsimp only [term]; rw [abs_mul]
    calc _ ≤ |(inverseKernel p.1 p.2 (((k+5 : ℕ) : ℝ)/X)).re| :=
           mul_le_of_le_one_left (abs_nonneg _) (abs_primeCoeff_le _)
         _ ≤ _ := (Complex.abs_re_le_norm _).trans ((htail k).trans_eq (by dsimp [D,W]; ring))
  have hmajor := tailWeight_summable.mul_left D
  have hsum : Summable (fun k => |term k|) := hmajor.of_norm_bounded fun k => by
    simpa only [Real.norm_eq_abs, abs_abs] using hb k
  refine ⟨hlead, hsum, ?_⟩
  change (∑' k, |term k|) < ε * W
  calc _ ≤ ∑' k, D * tailWeight k := hsum.tsum_le_tsum hb hmajor
       _ = ((B*H) * (3/5:ℝ)^j) * W := by rw [tsum_mul_left]; dsimp only [D,H]; ring
       _ < _ := mul_lt_mul_of_pos_right hj hlead

/-- Small-scale sign in the proof of Theorem 3.3 on any compact
positive parameter set. One scale works simultaneously for all pairs. -/
theorem fractionalRace_neg_small_uniform_compact {P : Set (ℝ × ℝ)} (hP : IsCompact P)
    (hpos : P ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ δ > 0, ∀ p ∈ P, ∀ X > 0, X < δ → fractionalRace p.1 p.2 X < 0 := by
  obtain ⟨δ,hδ,hdom⟩ := fractionalRace_primeThree_dominates_uniform_compact hP hpos one_pos
  refine ⟨δ,hδ,?_⟩
  intro p hp X hX hsmall
  obtain ⟨_,habs,hsmallTail⟩ := hdom p hp X hX hsmall
  let f (n : ℕ) := primeCoeff n * (inverseKernel p.1 p.2 ((n : ℝ)/X)).re
  have htail : Summable (fun k : ℕ => f (k+5)) := habs.of_norm_bounded fun _ => le_rfl
  have hf : Summable f := (summable_nat_add_iff 5).mp htail
  have hhead : ∑ n ∈ Finset.range 5, f n = -(inverseKernel p.1 p.2 (3/X)).re := by
    norm_num [f, Finset.sum_range_succ, primeCoeff, ZMod.χ₄_nat_eq_if_mod_four, Nat.reduceMod]
  have hle := htail.tsum_le_tsum (fun k => le_abs_self (f (k+5))) habs
  change (∑' n, f n) < 0
  rw [← hf.sum_add_tsum_nat_add 5, hhead]
  have hlt : (∑' k, f (k+5)) < (inverseKernel p.1 p.2 (3/X)).re :=
    hle.trans_lt (by simpa only [one_mul] using hsmallTail)
  linarith only [hlt]

end Fujii
