import Fujii.HardyHigh.Row0086Part00
import Fujii.HardyHigh.Row0086Part01
import Fujii.HardyHigh.Row0086Part02
import Fujii.HardyHigh.Row0086Part03
import Fujii.HardyHigh.Row0086Part04
import Fujii.HardyHigh.Row0086Part05
import Fujii.HardyHigh.Row0086Part06
import Fujii.HardyHigh.Row0086Part07
import Fujii.HardyHigh.Row0086Part08
import Fujii.HardyHigh.Row0086Part09
import Fujii.HardyHigh.Row0086Part10
import Fujii.HardyHigh.Row0086Part11
import Fujii.HardyHigh.Row0086Part12
import Fujii.HardyHigh.Row0086Part13
import Fujii.HardyHigh.Row0086Part14
import Fujii.HardyHigh.Row0086Part15
import Fujii.HardyHigh.Row0086Part16
import Fujii.HardyHigh.Row0086Part17
import Fujii.HardyHigh.Row0086Part18
import Fujii.HardyHigh.Row0086Part19
import Fujii.HardyHigh.Row0086Part20
import Fujii.HardyHigh.Row0086Part21
import Fujii.SharpnessHardySignsNodesHigh
import Fujii.SharpnessHardySignsEndpoint
import Fujii.SharpnessHardySignsReplay

/-! The exact sign change at both original dyadic endpoints of one catalog row. -/
open Fujii.SharpnessHardySigns Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessZeroCatalog (betaHardy)
open Fujii.HardyHigh

namespace Fujii.HardyHigh
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def loBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0086Part00.lo⟩,
  ⟨highNodesPart01, Row0086Part01.lo⟩,
  ⟨highNodesPart02, Row0086Part02.lo⟩,
  ⟨highNodesPart03, Row0086Part03.lo⟩,
  ⟨highNodesPart04, Row0086Part04.lo⟩,
  ⟨highNodesPart05, Row0086Part05.lo⟩,
  ⟨highNodesPart06, Row0086Part06.lo⟩,
  ⟨highNodesPart07, Row0086Part07.lo⟩,
  ⟨highNodesPart08, Row0086Part08.lo⟩,
  ⟨highNodesPart09, Row0086Part09.lo⟩,
  ⟨highNodesPart10, Row0086Part10.lo⟩,
  ⟨highNodesPart11, Row0086Part11.lo⟩,
  ⟨highNodesPart12, Row0086Part12.lo⟩,
  ⟨highNodesPart13, Row0086Part13.lo⟩,
  ⟨highNodesPart14, Row0086Part14.lo⟩,
  ⟨highNodesPart15, Row0086Part15.lo⟩,
  ⟨highNodesPart16, Row0086Part16.lo⟩,
  ⟨highNodesPart17, Row0086Part17.lo⟩,
  ⟨highNodesPart18, Row0086Part18.lo⟩,
  ⟨highNodesPart19, Row0086Part19.lo⟩,
  ⟨highNodesPart20, Row0086Part20.lo⟩,
  ⟨highNodesPart21, Row0086Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x964bde2efb80bf60c20b5c4ced504aa449847e5cfd468186ede35dd0fcc2f61890df232c75b2a53e4b9777d13ca42f5290de81b99fe2c468a90a1af447aff96ea419235ca399e5a0e255fe63d7d9c56f675725f29a135b083f9fea9b4d4ade652df024019123a7879b47b337c3fb4329e5dda3619cd1e01d7d2c582fe7e7198f6f513858223dd1842854ba284013425dfa3699c6e3f1116d5194705fae6a66ccf2573cdc0efec8dfc8939083727e549b07b17a1c348f147856906902efbd6869351d7e4dd5e39b1bc80a0898850375777308af56f905e4e87516b6af942301ac0bed7321e4eea9e0403a3f9c17fefb2f11fbdbd3bd72c537adc9f89a8113767cd5a7abda9a329cde3027452586dc30306c8f6684a89791be1c2230d6b66f0a22f5fa50caaf3600343231394175f465d409b0130ad02083a34ed2054faffed728bbc80ca795c6b57879e387a731536dd69bf73364356c2fa4691b1e4631d72e22fb089f879e9ca6a14a306c17e672822c8a8523942c7c36aa1795a768e8a7452720443ec2f34da0bb7d423c8ec9e42bfd5709c6b2b097a92fe49daca7117d2e63e6e8388cada469d09eabefef1dbe0e7201 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0086Part00.lo_sum,
    Row0086Part01.lo_sum,
    Row0086Part02.lo_sum,
    Row0086Part03.lo_sum,
    Row0086Part04.lo_sum,
    Row0086Part05.lo_sum,
    Row0086Part06.lo_sum,
    Row0086Part07.lo_sum,
    Row0086Part08.lo_sum,
    Row0086Part09.lo_sum,
    Row0086Part10.lo_sum,
    Row0086Part11.lo_sum,
    Row0086Part12.lo_sum,
    Row0086Part13.lo_sum,
    Row0086Part14.lo_sum,
    Row0086Part15.lo_sum,
    Row0086Part16.lo_sum,
    Row0086Part17.lo_sum,
    Row0086Part18.lo_sum,
    Row0086Part19.lo_sum,
    Row0086Part20.lo_sum,
    Row0086Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0086Part00.hi⟩,
  ⟨highNodesPart01, Row0086Part01.hi⟩,
  ⟨highNodesPart02, Row0086Part02.hi⟩,
  ⟨highNodesPart03, Row0086Part03.hi⟩,
  ⟨highNodesPart04, Row0086Part04.hi⟩,
  ⟨highNodesPart05, Row0086Part05.hi⟩,
  ⟨highNodesPart06, Row0086Part06.hi⟩,
  ⟨highNodesPart07, Row0086Part07.hi⟩,
  ⟨highNodesPart08, Row0086Part08.hi⟩,
  ⟨highNodesPart09, Row0086Part09.hi⟩,
  ⟨highNodesPart10, Row0086Part10.hi⟩,
  ⟨highNodesPart11, Row0086Part11.hi⟩,
  ⟨highNodesPart12, Row0086Part12.hi⟩,
  ⟨highNodesPart13, Row0086Part13.hi⟩,
  ⟨highNodesPart14, Row0086Part14.hi⟩,
  ⟨highNodesPart15, Row0086Part15.hi⟩,
  ⟨highNodesPart16, Row0086Part16.hi⟩,
  ⟨highNodesPart17, Row0086Part17.hi⟩,
  ⟨highNodesPart18, Row0086Part18.hi⟩,
  ⟨highNodesPart19, Row0086Part19.hi⟩,
  ⟨highNodesPart20, Row0086Part20.hi⟩,
  ⟨highNodesPart21, Row0086Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x964bde2efb80bf60c20b5c4ced504aa449847e5cfd468186ede35dd0fcc2f61890df232c75b2a53e4b9777d13ca42f5290de81b99fe2c468a90a1af447aff96ea419235ca399e5a0e255fe63d7d9c56f675725f29a135b083f9fea9b4d4ade652df024019123a7879b47b337c3fb4329e5dda3619cd1e01d7d2c582fe7e7198f6f513858223dd1842854ba284013425dfa3699c6e3f1116d5194705fae6a66ccf2573cdc0efec8dfc8939083727e549b07b17a1c348f147856906902efbd6869351d7e4dd5e39b1bc80a0898850375777308af56f905e4e87516b6af942301ac0bed7321e4eea9e0403a3f9c17fefb2f11fbdbd3bd72c537adc9f89a8113767cd5a7abda9a329cde3027452586dc30306c8f6684a89791be1c2230d6b66f0a22f5fa50caaf3600343231394175f465d409b0130ad02083a34ed2054faffed728bbc80ca795c6b57879e387a731536dd69bf73364356c2fa4691b1e4631d72e22fb089f879e9ca6a14a306c17e672822c8a8523942c7c36aa1795a768e8a7452720443ec2f34da0bb7d423c8ec9e42bfd5709c6b2b097a92fe49daca7117d2e63e6e8388cada469d09eabefef1dbe0e7206 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0086Part00.hi_sum,
    Row0086Part01.hi_sum,
    Row0086Part02.hi_sum,
    Row0086Part03.hi_sum,
    Row0086Part04.hi_sum,
    Row0086Part05.hi_sum,
    Row0086Part06.hi_sum,
    Row0086Part07.hi_sum,
    Row0086Part08.hi_sum,
    Row0086Part09.hi_sum,
    Row0086Part10.hi_sum,
    Row0086Part11.hi_sum,
    Row0086Part12.hi_sum,
    Row0086Part13.hi_sum,
    Row0086Part14.hi_sum,
    Row0086Part15.hi_sum,
    Row0086Part16.hi_sum,
    Row0086Part17.hi_sum,
    Row0086Part18.hi_sum,
    Row0086Part19.hi_sum,
    Row0086Part20.hi_sum,
    Row0086Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (85 : Fin 1000) = true := by
  have hlo : (rowAt (85 : Fin 1000).val).lo = 0x964bde2efb80bf60c20b5c4ced504aa449847e5cfd468186ede35dd0fcc2f61890df232c75b2a53e4b9777d13ca42f5290de81b99fe2c468a90a1af447aff96ea419235ca399e5a0e255fe63d7d9c56f675725f29a135b083f9fea9b4d4ade652df024019123a7879b47b337c3fb4329e5dda3619cd1e01d7d2c582fe7e7198f6f513858223dd1842854ba284013425dfa3699c6e3f1116d5194705fae6a66ccf2573cdc0efec8dfc8939083727e549b07b17a1c348f147856906902efbd6869351d7e4dd5e39b1bc80a0898850375777308af56f905e4e87516b6af942301ac0bed7321e4eea9e0403a3f9c17fefb2f11fbdbd3bd72c537adc9f89a8113767cd5a7abda9a329cde3027452586dc30306c8f6684a89791be1c2230d6b66f0a22f5fa50caaf3600343231394175f465d409b0130ad02083a34ed2054faffed728bbc80ca795c6b57879e387a731536dd69bf73364356c2fa4691b1e4631d72e22fb089f879e9ca6a14a306c17e672822c8a8523942c7c36aa1795a768e8a7452720443ec2f34da0bb7d423c8ec9e42bfd5709c6b2b097a92fe49daca7117d2e63e6e8388cada469d09eabefef1dbe0e7201 := by decide +kernel
  have hden : bracketDen (focusAt (85 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x964bde2efb80bf60c20b5c4ced504aa449847e5cfd468186ede35dd0fcc2f61890df232c75b2a53e4b9777d13ca42f5290de81b99fe2c468a90a1af447aff96ea419235ca399e5a0e255fe63d7d9c56f675725f29a135b083f9fea9b4d4ade652df024019123a7879b47b337c3fb4329e5dda3619cd1e01d7d2c582fe7e7198f6f513858223dd1842854ba284013425dfa3699c6e3f1116d5194705fae6a66ccf2573cdc0efec8dfc8939083727e549b07b17a1c348f147856906902efbd6869351d7e4dd5e39b1bc80a0898850375777308af56f905e4e87516b6af942301ac0bed7321e4eea9e0403a3f9c17fefb2f11fbdbd3bd72c537adc9f89a8113767cd5a7abda9a329cde3027452586dc30306c8f6684a89791be1c2230d6b66f0a22f5fa50caaf3600343231394175f465d409b0130ad02083a34ed2054faffed728bbc80ca795c6b57879e387a731536dd69bf73364356c2fa4691b1e4631d72e22fb089f879e9ca6a14a306c17e672822c8a8523942c7c36aa1795a768e8a7452720443ec2f34da0bb7d423c8ec9e42bfd5709c6b2b097a92fe49daca7117d2e63e6e8388cada469d09eabefef1dbe0e7201 : ℤ) + 5 = 0x964bde2efb80bf60c20b5c4ced504aa449847e5cfd468186ede35dd0fcc2f61890df232c75b2a53e4b9777d13ca42f5290de81b99fe2c468a90a1af447aff96ea419235ca399e5a0e255fe63d7d9c56f675725f29a135b083f9fea9b4d4ade652df024019123a7879b47b337c3fb4329e5dda3619cd1e01d7d2c582fe7e7198f6f513858223dd1842854ba284013425dfa3699c6e3f1116d5194705fae6a66ccf2573cdc0efec8dfc8939083727e549b07b17a1c348f147856906902efbd6869351d7e4dd5e39b1bc80a0898850375777308af56f905e4e87516b6af942301ac0bed7321e4eea9e0403a3f9c17fefb2f11fbdbd3bd72c537adc9f89a8113767cd5a7abda9a329cde3027452586dc30306c8f6684a89791be1c2230d6b66f0a22f5fa50caaf3600343231394175f465d409b0130ad02083a34ed2054faffed728bbc80ca795c6b57879e387a731536dd69bf73364356c2fa4691b1e4631d72e22fb089f879e9ca6a14a306c17e672822c8a8523942c7c36aa1795a768e8a7452720443ec2f34da0bb7d423c8ec9e42bfd5709c6b2b097a92fe49daca7117d2e63e6e8388cada469d09eabefef1dbe0e7206 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0086 :
    betaHardy (catalogLo (85 : Fin 1000)) * betaHardy (catalogHi (85 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
