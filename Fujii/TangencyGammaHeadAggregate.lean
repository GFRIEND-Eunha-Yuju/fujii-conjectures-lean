import Fujii.TangencyBlockGammaLiteral.Certify
import Fujii.TangencyGammaHead.Part000
import Fujii.TangencyGammaHead.Part001
import Fujii.TangencyGammaHead.Part002
import Fujii.TangencyGammaHead.Part003
import Fujii.TangencyGammaHead.Part004
import Fujii.TangencyGammaHead.Part005
import Fujii.TangencyGammaHead.Part006
import Fujii.TangencyGammaHead.Part007
import Fujii.TangencyGammaHead.Part008
import Fujii.TangencyGammaHead.Part009
import Fujii.TangencyGammaHead.Part010
import Fujii.TangencyGammaHead.Part011
import Fujii.TangencyGammaHead.Part012
import Fujii.TangencyGammaHead.Part013
import Fujii.TangencyGammaHead.Part014
import Fujii.TangencyGammaHead.Part015
import Fujii.TangencyGammaHead.Part016
import Fujii.TangencyGammaHead.Part017
import Fujii.TangencyGammaHead.Part018
import Fujii.TangencyGammaHead.Part019
import Fujii.TangencyGammaHead.Part020
import Fujii.TangencyGammaHead.Part021
import Fujii.TangencyGammaHead.Part022
import Fujii.TangencyGammaHead.Part023
import Fujii.TangencyGammaHead.Part024
import Fujii.TangencyGammaHead.Part025
import Fujii.TangencyGammaHead.Part026
import Fujii.TangencyGammaHead.Part027
import Fujii.TangencyGammaHead.Part028
import Fujii.TangencyGammaHead.Part029
import Fujii.TangencyGammaHead.Part030
import Fujii.TangencyGammaHead.Part031
import Fujii.TangencyGammaHead.Part032
import Fujii.TangencyGammaHead.Part033
import Fujii.TangencyGammaHead.Part034
import Fujii.TangencyGammaHead.Part035
import Fujii.TangencyGammaHead.Part036
import Fujii.TangencyGammaHead.Part037
import Fujii.TangencyGammaHead.Part038
import Fujii.TangencyGammaHead.Part039
import Fujii.TangencyGammaHead.Part040
import Fujii.TangencyGammaHead.Part041
import Fujii.TangencyGammaHead.Part042
import Fujii.TangencyGammaHead.Part043
import Fujii.TangencyGammaHead.Part044
import Fujii.TangencyGammaHead.Part045
import Fujii.TangencyGammaHead.Part046
import Fujii.TangencyGammaHead.Part047
import Fujii.TangencyGammaHead.Part048
import Fujii.TangencyGammaHead.Part049
import Fujii.TangencyGammaHead.Part050
import Fujii.TangencyGammaHead.Part051
import Fujii.TangencyGammaHead.Part052
import Fujii.TangencyGammaHead.Part053
import Fujii.TangencyGammaHead.Part054
import Fujii.TangencyGammaHead.Part055
import Fujii.TangencyGammaHead.Part056
import Fujii.TangencyGammaHead.Part057
import Fujii.TangencyGammaHead.Part058
import Fujii.TangencyGammaHead.Part059
import Fujii.TangencyGammaHead.Part060
import Fujii.TangencyGammaHead.Part061
import Fujii.TangencyGammaHead.Part062
import Fujii.TangencyGammaHead.Part063
import Fujii.TangencyGammaHead.Part064
import Fujii.TangencyGammaHead.Part065
import Fujii.TangencyGammaHead.Part066
import Fujii.TangencyGammaHead.Part067
import Fujii.TangencyGammaHead.Part068
import Fujii.TangencyGammaHead.Part069
import Fujii.TangencyGammaHead.Part070
import Fujii.TangencyGammaHead.Part071
import Fujii.TangencyGammaHead.Part072
import Fujii.TangencyGammaHead.Part073
import Fujii.TangencyGammaHead.Part074
import Fujii.TangencyGammaHead.Part075
import Fujii.TangencyGammaHead.Part076
import Fujii.TangencyGammaHead.Part077
import Fujii.TangencyGammaHead.Part078
import Fujii.TangencyGammaHead.Part079
import Fujii.TangencyGammaHead.Part080
import Fujii.TangencyGammaHead.Part081
import Fujii.TangencyGammaHead.Part082
import Fujii.TangencyGammaHead.Part083
import Fujii.TangencyGammaHead.Part084
import Fujii.TangencyGammaHead.Part085
import Fujii.TangencyGammaHead.Part086
import Fujii.TangencyGammaHead.Part087
import Fujii.TangencyGammaHead.Part088
import Fujii.TangencyGammaHead.Part089
import Fujii.TangencyGammaHead.Part090
import Fujii.TangencyGammaHead.Part091
import Fujii.TangencyGammaHead.Part092
import Fujii.TangencyGammaHead.Part093
import Fujii.TangencyGammaHead.Part094
import Fujii.TangencyGammaHead.Part095

/-! Fixed-point centers of the analytic log Gamma on the nonnegative head mesh. -/

namespace Fujii.Tangency.BlockGamma.Literal

private structure CheckedHead (b : ℕ) where
  rows : Fin 16 → Row
  valid : ∀ i, rowTest (1+16*b+i.val) (rows i)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private def headPart : (b : Fin 96) → CheckedHead b.val
  | ⟨0, _⟩ => ⟨Part000.rows, Part000.valid⟩
  | ⟨1, _⟩ => ⟨Part001.rows, Part001.valid⟩
  | ⟨2, _⟩ => ⟨Part002.rows, Part002.valid⟩
  | ⟨3, _⟩ => ⟨Part003.rows, Part003.valid⟩
  | ⟨4, _⟩ => ⟨Part004.rows, Part004.valid⟩
  | ⟨5, _⟩ => ⟨Part005.rows, Part005.valid⟩
  | ⟨6, _⟩ => ⟨Part006.rows, Part006.valid⟩
  | ⟨7, _⟩ => ⟨Part007.rows, Part007.valid⟩
  | ⟨8, _⟩ => ⟨Part008.rows, Part008.valid⟩
  | ⟨9, _⟩ => ⟨Part009.rows, Part009.valid⟩
  | ⟨10, _⟩ => ⟨Part010.rows, Part010.valid⟩
  | ⟨11, _⟩ => ⟨Part011.rows, Part011.valid⟩
  | ⟨12, _⟩ => ⟨Part012.rows, Part012.valid⟩
  | ⟨13, _⟩ => ⟨Part013.rows, Part013.valid⟩
  | ⟨14, _⟩ => ⟨Part014.rows, Part014.valid⟩
  | ⟨15, _⟩ => ⟨Part015.rows, Part015.valid⟩
  | ⟨16, _⟩ => ⟨Part016.rows, Part016.valid⟩
  | ⟨17, _⟩ => ⟨Part017.rows, Part017.valid⟩
  | ⟨18, _⟩ => ⟨Part018.rows, Part018.valid⟩
  | ⟨19, _⟩ => ⟨Part019.rows, Part019.valid⟩
  | ⟨20, _⟩ => ⟨Part020.rows, Part020.valid⟩
  | ⟨21, _⟩ => ⟨Part021.rows, Part021.valid⟩
  | ⟨22, _⟩ => ⟨Part022.rows, Part022.valid⟩
  | ⟨23, _⟩ => ⟨Part023.rows, Part023.valid⟩
  | ⟨24, _⟩ => ⟨Part024.rows, Part024.valid⟩
  | ⟨25, _⟩ => ⟨Part025.rows, Part025.valid⟩
  | ⟨26, _⟩ => ⟨Part026.rows, Part026.valid⟩
  | ⟨27, _⟩ => ⟨Part027.rows, Part027.valid⟩
  | ⟨28, _⟩ => ⟨Part028.rows, Part028.valid⟩
  | ⟨29, _⟩ => ⟨Part029.rows, Part029.valid⟩
  | ⟨30, _⟩ => ⟨Part030.rows, Part030.valid⟩
  | ⟨31, _⟩ => ⟨Part031.rows, Part031.valid⟩
  | ⟨32, _⟩ => ⟨Part032.rows, Part032.valid⟩
  | ⟨33, _⟩ => ⟨Part033.rows, Part033.valid⟩
  | ⟨34, _⟩ => ⟨Part034.rows, Part034.valid⟩
  | ⟨35, _⟩ => ⟨Part035.rows, Part035.valid⟩
  | ⟨36, _⟩ => ⟨Part036.rows, Part036.valid⟩
  | ⟨37, _⟩ => ⟨Part037.rows, Part037.valid⟩
  | ⟨38, _⟩ => ⟨Part038.rows, Part038.valid⟩
  | ⟨39, _⟩ => ⟨Part039.rows, Part039.valid⟩
  | ⟨40, _⟩ => ⟨Part040.rows, Part040.valid⟩
  | ⟨41, _⟩ => ⟨Part041.rows, Part041.valid⟩
  | ⟨42, _⟩ => ⟨Part042.rows, Part042.valid⟩
  | ⟨43, _⟩ => ⟨Part043.rows, Part043.valid⟩
  | ⟨44, _⟩ => ⟨Part044.rows, Part044.valid⟩
  | ⟨45, _⟩ => ⟨Part045.rows, Part045.valid⟩
  | ⟨46, _⟩ => ⟨Part046.rows, Part046.valid⟩
  | ⟨47, _⟩ => ⟨Part047.rows, Part047.valid⟩
  | ⟨48, _⟩ => ⟨Part048.rows, Part048.valid⟩
  | ⟨49, _⟩ => ⟨Part049.rows, Part049.valid⟩
  | ⟨50, _⟩ => ⟨Part050.rows, Part050.valid⟩
  | ⟨51, _⟩ => ⟨Part051.rows, Part051.valid⟩
  | ⟨52, _⟩ => ⟨Part052.rows, Part052.valid⟩
  | ⟨53, _⟩ => ⟨Part053.rows, Part053.valid⟩
  | ⟨54, _⟩ => ⟨Part054.rows, Part054.valid⟩
  | ⟨55, _⟩ => ⟨Part055.rows, Part055.valid⟩
  | ⟨56, _⟩ => ⟨Part056.rows, Part056.valid⟩
  | ⟨57, _⟩ => ⟨Part057.rows, Part057.valid⟩
  | ⟨58, _⟩ => ⟨Part058.rows, Part058.valid⟩
  | ⟨59, _⟩ => ⟨Part059.rows, Part059.valid⟩
  | ⟨60, _⟩ => ⟨Part060.rows, Part060.valid⟩
  | ⟨61, _⟩ => ⟨Part061.rows, Part061.valid⟩
  | ⟨62, _⟩ => ⟨Part062.rows, Part062.valid⟩
  | ⟨63, _⟩ => ⟨Part063.rows, Part063.valid⟩
  | ⟨64, _⟩ => ⟨Part064.rows, Part064.valid⟩
  | ⟨65, _⟩ => ⟨Part065.rows, Part065.valid⟩
  | ⟨66, _⟩ => ⟨Part066.rows, Part066.valid⟩
  | ⟨67, _⟩ => ⟨Part067.rows, Part067.valid⟩
  | ⟨68, _⟩ => ⟨Part068.rows, Part068.valid⟩
  | ⟨69, _⟩ => ⟨Part069.rows, Part069.valid⟩
  | ⟨70, _⟩ => ⟨Part070.rows, Part070.valid⟩
  | ⟨71, _⟩ => ⟨Part071.rows, Part071.valid⟩
  | ⟨72, _⟩ => ⟨Part072.rows, Part072.valid⟩
  | ⟨73, _⟩ => ⟨Part073.rows, Part073.valid⟩
  | ⟨74, _⟩ => ⟨Part074.rows, Part074.valid⟩
  | ⟨75, _⟩ => ⟨Part075.rows, Part075.valid⟩
  | ⟨76, _⟩ => ⟨Part076.rows, Part076.valid⟩
  | ⟨77, _⟩ => ⟨Part077.rows, Part077.valid⟩
  | ⟨78, _⟩ => ⟨Part078.rows, Part078.valid⟩
  | ⟨79, _⟩ => ⟨Part079.rows, Part079.valid⟩
  | ⟨80, _⟩ => ⟨Part080.rows, Part080.valid⟩
  | ⟨81, _⟩ => ⟨Part081.rows, Part081.valid⟩
  | ⟨82, _⟩ => ⟨Part082.rows, Part082.valid⟩
  | ⟨83, _⟩ => ⟨Part083.rows, Part083.valid⟩
  | ⟨84, _⟩ => ⟨Part084.rows, Part084.valid⟩
  | ⟨85, _⟩ => ⟨Part085.rows, Part085.valid⟩
  | ⟨86, _⟩ => ⟨Part086.rows, Part086.valid⟩
  | ⟨87, _⟩ => ⟨Part087.rows, Part087.valid⟩
  | ⟨88, _⟩ => ⟨Part088.rows, Part088.valid⟩
  | ⟨89, _⟩ => ⟨Part089.rows, Part089.valid⟩
  | ⟨90, _⟩ => ⟨Part090.rows, Part090.valid⟩
  | ⟨91, _⟩ => ⟨Part091.rows, Part091.valid⟩
  | ⟨92, _⟩ => ⟨Part092.rows, Part092.valid⟩
  | ⟨93, _⟩ => ⟨Part093.rows, Part093.valid⟩
  | ⟨94, _⟩ => ⟨Part094.rows, Part094.valid⟩
  | ⟨95, _⟩ => ⟨Part095.rows, Part095.valid⟩
  | ⟨n+96, h⟩ => False.elim (by omega)

/-- Fixed-point center with denominator `2^272`; mesh point `j` has height `j/16`. -/
def headCenter : Fin 1536 → ZC
  | ⟨0, _⟩ => (5259982286749126417595361146064736782515612392593158740778868244835202300390401976, 0)
  | ⟨n+1, h⟩ => ((headPart ⟨n/16, by omega⟩).rows ⟨n%16, by omega⟩).center

theorem dyadicNode_eq_headCenter (j : Fin 1536) : dyadicNode j.val = headCenter j := by
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero => exact dyadicNode_zero
  | succ n =>
    let b : Fin 96 := ⟨n/16, by omega⟩
    let i : Fin 16 := ⟨n%16, by omega⟩
    have hv := (headPart b).valid i
    change rowTest (1+16*(n/16)+n%16) ((headPart b).rows i) = true at hv
    rw [show 1+16*(n/16)+n%16 = n+1 by omega] at hv
    exact rowTest_sound (n+1) (by omega) (by omega) ((headPart b).rows i) hv

theorem logGamma_headCenter_error (j : Fin 1536) :
    |(Fujii.logGamma (vertical 3 ((j.val:ℝ)/16))).re - ((headCenter j).1:ℝ)/(2:ℝ)^272| ≤ 1/(2:ℝ)^272 ∧
    |(Fujii.logGamma (vertical 3 ((j.val:ℝ)/16))).im - ((headCenter j).2:ℝ)/(2:ℝ)^272| ≤ 1/(2:ℝ)^272 := by
  simpa only [← dyadicNode_eq_headCenter j] using dyadicNode_error j.val (by omega)

#print axioms logGamma_headCenter_error
end Fujii.Tangency.BlockGamma.Literal
