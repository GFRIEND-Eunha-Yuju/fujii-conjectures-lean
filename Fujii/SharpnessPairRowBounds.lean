import Fujii.SharpnessPairAngles

/-! Turn the checked integer square and dot products into bounds for the original
Gamma pair at every point of a catalog bracket. -/
noncomputable section
open Complex
namespace Fujii.SharpnessFine.PairBounds
set_option maxRecDepth 8192

private theorem normCap_sound {q w d cap : ℤ} (hd : 0 < (d:ℝ))
    (hc : normCapCheck q w d cap = true) : ‖pairCenter q w d‖ ≤ atUnit cap := by
  simp only [normCapCheck, decide_eq_true_eq] at hc
  have hcap : 0 ≤ (cap:ℝ) := by exact_mod_cast hc.1
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hcap unit_pos.le)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  let R := gammaRe realNum q w
  let J := gammaIm realNum q w
  have hv : (16:ℝ)*((R:ℝ)^2+(J:ℝ)^2)*(unit:ℝ)^2 ≤ ((cap:ℝ)*d)^2 := by exact_mod_cast hc.2
  change ((↑(4*R:ℤ):ℝ)/d)*((↑(4*R:ℤ):ℝ)/d) + ((↑(4*J:ℤ):ℝ)/d)*((↑(4*J:ℤ):ℝ)/d) ≤ ((cap:ℝ)/unit)^2
  push_cast
  rw [show (4*(R:ℝ)/d)*(4*(R:ℝ)/d) + (4*(J:ℝ)/d)*(4*(J:ℝ)/d) = 16*((R:ℝ)^2+(J:ℝ)^2)/(d:ℝ)^2 by ring, div_pow]
  exact (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos unit_pos)).mpr (by linarith only [hv])

private theorem dot_lower (k R J c s d : ℤ) (hd : 0 < (d:ℝ))
    (h : k*d*fp ≤ -4*(R*c-J*s)*unit) :
    atUnit k ≤ -(rect (4*R) (4*J) d * rect c s fp).re := by
  have hv : (k:ℝ)*d*fp ≤ -4*((R:ℝ)*c-(J:ℝ)*s)*unit := by exact_mod_cast h
  rw [Complex.mul_re]
  change (k:ℝ)/unit ≤ -(((↑(4*R:ℤ):ℝ)/d)*((c:ℝ)/fp)-((↑(4*J:ℤ):ℝ)/d)*((s:ℝ)/fp))
  push_cast
  rw [show -((4*(R:ℝ)/d)*((c:ℝ)/fp)-(4*(J:ℝ)/d)*((s:ℝ)/fp)) = -4*((R:ℝ)*c-(J:ℝ)*s)/((d:ℝ)*fp) by ring]
  exact (div_le_div_iff₀ unit_pos (mul_pos hd fp_pos)).mpr (by linarith only [hv])

private theorem dot_sound {r : PairRow} (hc : dotCheck r = true) :
    atUnit r.highTerm ≤ -(pairCenter r.q wHigh denHigh * rect (trigRe r.angle) (trigIm r.angle) fp).re :=
  dot_lower _ _ _ _ _ _ (by norm_num [denHigh]) (of_decide_eq_true hc)

private theorem norm_at_bracket {r : PairRow} {b : Bool} {t : ℝ} (ht : t ∈ rowInterval b r)
    (hg : geometryCheck b r = true) {w den cap : ℤ}
    (ha : 20 ≤ atUnit w) (hb : atUnit w ≤ 21) (hw : realNum ≤ w) (hd : fp ≤ den)
    (hden : gammaRe realNum 0 w = den ∧ gammaIm realNum 0 w = 0)
    (hn : normCapCheck r.q w den cap = true) : ‖pairGamma (atUnit w) t‖ ≤ atUnit (cap+200) := by
  have h := geometry_bounds hg ht
  have hv := pairGamma_sub_le ha hb h.1 h.2.2.1
  have ev := hv.trans (mul_le_mul_of_nonneg_left h.2.2.2.1 (by norm_num))
  have ed := scaledPair_disk (q:=r.q) hw hd hden
  have hc := normCap_sound (fp_pos.trans_le (by exact_mod_cast hd)) hn
  have h₁ := norm_le_insert' (pairGamma (atUnit w) t) (pairGamma (atUnit w) (atUnit r.q))
  have h₂ := norm_le_insert' (scaledPair (atUnit w) (atUnit r.q)) (pairCenter r.q w den)
  rw [norm_scaledPair] at h₂
  have hbound := h₁.trans (add_le_add (h₂.trans (add_le_add hc ed)) ev)
  apply hbound.trans
  dsimp only [atUnit]; push_cast; rw [add_div]; norm_num [unit]; linarith

private theorem signed_at_bracket {r : PairRow} {t : ℝ} (ht : t ∈ rowInterval true r)
    (hg : geometryCheck true r = true) (hr : angleCheck r = true) (hc : dotCheck r = true) :
    atUnit (r.highTerm-200) ≤ signedGammaPair (atUnit wHigh) (witness:ℝ) t := by
  let a := atUnit wHigh
  let v := atUnit r.q
  let x := t*(witness:ℝ) + (r.q:ℝ)/wHigh*Real.log 64
  let C := scaledPair a v
  let B := pairCenter r.q wHigh denHigh
  let T := rect (trigRe r.angle) (trigIm r.angle) fp
  have ha : 20 ≤ a := by norm_num [a,atUnit,wHigh,unit]
  have hb : a ≤ 21 := by norm_num [a,atUnit,wHigh,unit]
  have h := geometry_bounds hg ht
  have ed : ‖C-B‖ ≤ 16/10^21 := scaledPair_disk (by decide) (by decide) denHigh_checked
  have he : ‖phase x - T‖ ≤ 2/(unit:ℝ) + 1/10^21 := reduced_phase_disk ht hg hr
  have hB : ‖B‖ ≤ 5 := by
    have hC : ‖C‖ ≤ 4 := (norm_scaledPair ..).le.trans (norm_pairGamma_le_four (by linarith only [ha]) _)
    have hB := norm_le_insert C B
    linarith only [hB,ed,hC]
  have e : ‖C*phase x-B*T‖ ≤ 16/10^21 + 5*(2/(unit:ℝ) + 1/10^21) := calc
    _ = ‖(C-B)*phase x+B*(phase x-T)‖ := by congr 1; ring
    _ ≤ ‖C-B‖ + ‖B‖*‖phase x-T‖ := by simpa only [norm_mul, norm_phase, mul_one] using norm_add_le ((C-B)*phase x) (B*(phase x-T))
    _ ≤ _ := add_le_add ed (mul_le_mul hB he (norm_nonneg _) (by norm_num))
  have eRe : |(C*phase x).re-(B*T).re| ≤ _ := (Complex.abs_re_le_norm (C*phase x-B*T)).trans e
  have ev := signed_sub_le (θ:=t*(witness:ℝ)) (y:=(witness:ℝ)) ha hb h.1 h.2.2.1
  rw [sub_self,abs_zero,mul_zero,add_zero,product_scaledPair, sample_ratio] at ev
  change |signedGammaPair a (witness:ℝ) t - (-(C*phase x).re)| ≤ _ at ev
  have eOrd := ev.trans (mul_le_mul_of_nonneg_left h.2.2.2.1 (by norm_num))
  have hFloor : atUnit r.highTerm ≤ -(B*T).re := dot_sound hc
  rw [abs_le] at eRe eOrd
  have hscale : atUnit (r.highTerm-200) = atUnit r.highTerm - 200/(unit:ℝ) := by simp [atUnit,sub_div]
  have budget : 16/(10:ℝ)^21 + 5*(2/(unit:ℝ) + 1/10^21) + 14*(10/(unit:ℝ)) ≤ 200/(unit:ℝ) := by norm_num [unit]
  change atUnit (r.highTerm-200) ≤ signedGammaPair a (witness:ℝ) t
  rw [hscale]; linarith only [eRe.2,eOrd.1,hFloor,budget]

/-- Upper norm on all 1000 selected intervals and signed lower bound at the upper
sharpness there. Outside the first 162 intervals the second quantity is the negative norm. -/
theorem row_bounds {b : Bool} {r : PairRow} (hc : rowCheck b r = true)
    {t : ℝ} (ht : t ∈ rowInterval b r) :
    ‖pairGamma 20.404423534 t‖ ≤ atUnit (r.lowCap+200) ∧
    atUnit (r.highTerm-200) ≤ (if b then signedGammaPair 20.404424091 (witness:ℝ) t else -‖pairGamma 20.404424091 t‖) := by
  simp only [rowCheck,Bool.and_eq_true] at hc
  have l : atUnit wLow = 20.404423534 := by norm_num [atUnit,wLow,unit]
  have u : atUnit wHigh = 20.404424091 := by norm_num [atUnit,wHigh,unit]
  refine ⟨l ▸ norm_at_bracket ht hc.1.1 (by rw [l]; norm_num) (by rw [l]; norm_num) (by decide) (by decide) denLow_checked hc.1.2, ?_⟩
  cases b with
  | true =>
    have hh : angleCheck r = true ∧ dotCheck r = true := by simpa using hc.2
    exact u ▸ signed_at_bracket ht hc.1.1 hh.1 hh.2
  | false =>
    have hh : normCapCheck r.q wHigh denHigh (-r.highTerm) = true := hc.2
    have h := norm_at_bracket ht hc.1.1 (by rw [u]; norm_num) (by rw [u]; norm_num) (by decide) (by decide) denHigh_checked hh
    have eh : atUnit (r.highTerm-200) = -atUnit (-r.highTerm+200) := by dsimp [atUnit]; push_cast; ring
    rw [eh]; exact u ▸ neg_le_neg h

end Fujii.SharpnessFine.PairBounds
