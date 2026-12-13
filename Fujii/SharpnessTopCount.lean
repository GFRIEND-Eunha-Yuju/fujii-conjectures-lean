import Fujii.SharpnessTopPrefixData00
import Fujii.SharpnessTopPrefixData01
import Fujii.SharpnessTopPrefixData02
import Fujii.SharpnessTopPrefixData03
import Fujii.SharpnessTopPrefixData04
import Fujii.SharpnessTopPrefixData05
import Fujii.SharpnessTopPrefixData06
import Fujii.SharpnessTopPrefixData07
import Fujii.SharpnessTopPrefixData08
import Fujii.SharpnessTopPrefixData09
import Fujii.SharpnessTopPrefixData10
import Fujii.SharpnessTopPrefixData11
import Fujii.SharpnessTopPrefixData12
import Fujii.SharpnessTopPrefixData13
import Fujii.SharpnessTopPrefixData14
import Fujii.SharpnessTopPrefixData15
import Fujii.SharpnessTopPrefixData16
import Fujii.SharpnessTopPrefixData17
import Fujii.SharpnessTopPrefixData18
import Fujii.SharpnessTopPrefixData19
import Fujii.SharpnessTopPrefixData20
import Fujii.SharpnessTopPrefixData21
import Fujii.SharpnessTopPrefixData22
import Fujii.SharpnessTopPrefixData23
import Fujii.SharpnessTopPrefixData24
import Fujii.SharpnessTopPrefixData25
import Fujii.SharpnessTopPrefixData26
import Fujii.SharpnessTopPrefixData27
import Fujii.SharpnessTopPrefixData28
import Fujii.SharpnessTopPrefixData29
import Fujii.SharpnessCountThetaWindow

/-! The Dirichlet beta function has exactly 1000 zeros with imaginary part in `(0,1127]`,
counted with their analytic multiplicities. -/

namespace Fujii.SharpnessTopAbel

theorem criticalPrefixBounds : PrefixBounds 1418 (3695658) := by
  have h00 := prefixStep00 prefixBounds_zero
  have h01 := prefixStep01 h00
  have h02 := prefixStep02 h01
  have h03 := prefixStep03 h02
  have h04 := prefixStep04 h03
  have h05 := prefixStep05 h04
  have h06 := prefixStep06 h05
  have h07 := prefixStep07 h06
  have h08 := prefixStep08 h07
  have h09 := prefixStep09 h08
  have h10 := prefixStep10 h09
  have h11 := prefixStep11 h10
  have h12 := prefixStep12 h11
  have h13 := prefixStep13 h12
  have h14 := prefixStep14 h13
  have h15 := prefixStep15 h14
  have h16 := prefixStep16 h15
  have h17 := prefixStep17 h16
  have h18 := prefixStep18 h17
  have h19 := prefixStep19 h18
  have h20 := prefixStep20 h19
  have h21 := prefixStep21 h20
  have h22 := prefixStep22 h21
  have h23 := prefixStep23 h22
  have h24 := prefixStep24 h23
  have h25 := prefixStep25 h24
  have h26 := prefixStep26 h25
  have h27 := prefixStep27 h26
  have h28 := prefixStep28 h27
  have h29 := prefixStep29 h28
  exact h29

theorem betaTop_re_pos : ∀ x ∈ Set.Icc (1/2:ℝ) 2, 0 < (SharpnessZeroCount.betaTop x).re :=
  positive_edge_of_prefixes criticalPrefixBounds.floorBound criticalPrefixBounds.lateBound

end Fujii.SharpnessTopAbel

namespace Fujii.SharpnessZeroCount

/-- Height 1127 includes exactly 1000 positive ordinates, with multiplicities. -/
theorem betaZeroCount_1127 : betaZeroCount 0 1127 = 1000 := by
  have hp := SharpnessTopAbel.betaTop_re_pos
  have h0 := hp (1/2) ⟨le_rfl, by norm_num⟩
  have ha := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl h0)
  have hb := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h0)
  have hc := count_mul_pi_of_positive_edge hp
  obtain ⟨hlo,hhi⟩ := betaTheta_rounding_band
  have hl : 999 < betaZeroCount 0 1127 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by linarith only [hc,hlo,ha] :
      (999:ℝ)*Real.pi < (betaZeroCount 0 1127:ℝ)*Real.pi) Real.pi_pos.le)
  have hu : betaZeroCount 0 1127 < 1001 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by linarith only [hc,hhi,hb] :
      (betaZeroCount 0 1127:ℝ)*Real.pi < (1001:ℝ)*Real.pi) Real.pi_pos.le)
  omega

end Fujii.SharpnessZeroCount
