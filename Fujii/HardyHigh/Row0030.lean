import Fujii.HardyHigh.Row0030Part00
import Fujii.HardyHigh.Row0030Part01
import Fujii.HardyHigh.Row0030Part02
import Fujii.HardyHigh.Row0030Part03
import Fujii.HardyHigh.Row0030Part04
import Fujii.HardyHigh.Row0030Part05
import Fujii.HardyHigh.Row0030Part06
import Fujii.HardyHigh.Row0030Part07
import Fujii.HardyHigh.Row0030Part08
import Fujii.HardyHigh.Row0030Part09
import Fujii.HardyHigh.Row0030Part10
import Fujii.HardyHigh.Row0030Part11
import Fujii.HardyHigh.Row0030Part12
import Fujii.HardyHigh.Row0030Part13
import Fujii.HardyHigh.Row0030Part14
import Fujii.HardyHigh.Row0030Part15
import Fujii.HardyHigh.Row0030Part16
import Fujii.HardyHigh.Row0030Part17
import Fujii.HardyHigh.Row0030Part18
import Fujii.HardyHigh.Row0030Part19
import Fujii.HardyHigh.Row0030Part20
import Fujii.HardyHigh.Row0030Part21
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
  ⟨highNodesPart00, Row0030Part00.lo⟩,
  ⟨highNodesPart01, Row0030Part01.lo⟩,
  ⟨highNodesPart02, Row0030Part02.lo⟩,
  ⟨highNodesPart03, Row0030Part03.lo⟩,
  ⟨highNodesPart04, Row0030Part04.lo⟩,
  ⟨highNodesPart05, Row0030Part05.lo⟩,
  ⟨highNodesPart06, Row0030Part06.lo⟩,
  ⟨highNodesPart07, Row0030Part07.lo⟩,
  ⟨highNodesPart08, Row0030Part08.lo⟩,
  ⟨highNodesPart09, Row0030Part09.lo⟩,
  ⟨highNodesPart10, Row0030Part10.lo⟩,
  ⟨highNodesPart11, Row0030Part11.lo⟩,
  ⟨highNodesPart12, Row0030Part12.lo⟩,
  ⟨highNodesPart13, Row0030Part13.lo⟩,
  ⟨highNodesPart14, Row0030Part14.lo⟩,
  ⟨highNodesPart15, Row0030Part15.lo⟩,
  ⟨highNodesPart16, Row0030Part16.lo⟩,
  ⟨highNodesPart17, Row0030Part17.lo⟩,
  ⟨highNodesPart18, Row0030Part18.lo⟩,
  ⟨highNodesPart19, Row0030Part19.lo⟩,
  ⟨highNodesPart20, Row0030Part20.lo⟩,
  ⟨highNodesPart21, Row0030Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x43a30d3ee7120882ac44492454b56a41663a128806c4d21956a5ce79fda2682f452452cb8e372d13c11fb184dcbd46213b03e9173146e8f67a219d4069bc5cd2c8c960686df68c02a2414e5b1d4e0a69515304678ea72aca1cbb7c8ee6776311bb7350b8f27c5aa6467b8b63aaf667233143749ad5a2b04d76998250d84fe3aa4d5fbf8356252d2571d2ea24c78af1fa835b18b7a3279f4bce19e116f2a88e231dac5429e7db08568e1ae84e1cc2d143e8edae3c361dbe8f21eef4bffadb43872c63d482bb6e1670044117d8ecb50e2a7e6700175a9f041c6d969dfa2c4bba19d4935758eeea8442812344e9845896d8421083f6f6c357ca91a2a1fb83d8c7718901f3100b8faf63e4128bc2e3cf58ad612fed5a9d5ae1c0a1df22d48096e8a6b7137d3044a2894632f5e0f7b670b30ace436ec7d1fd446162e09573081f44a6930fa1071828f845c47db5b9b38d32e4cec7123329684b30245608c73c062c31b76fb3de966841109997b4a20480d1d0eeef1d01ec2a6f96c35045c9eafb922236e9745fc9e17c180f993e8d60134194a03f052755a76a6993fddfa23876a5b48762e50f7a9a0d9587aa7d1962919f06d6 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0030Part00.lo_sum,
    Row0030Part01.lo_sum,
    Row0030Part02.lo_sum,
    Row0030Part03.lo_sum,
    Row0030Part04.lo_sum,
    Row0030Part05.lo_sum,
    Row0030Part06.lo_sum,
    Row0030Part07.lo_sum,
    Row0030Part08.lo_sum,
    Row0030Part09.lo_sum,
    Row0030Part10.lo_sum,
    Row0030Part11.lo_sum,
    Row0030Part12.lo_sum,
    Row0030Part13.lo_sum,
    Row0030Part14.lo_sum,
    Row0030Part15.lo_sum,
    Row0030Part16.lo_sum,
    Row0030Part17.lo_sum,
    Row0030Part18.lo_sum,
    Row0030Part19.lo_sum,
    Row0030Part20.lo_sum,
    Row0030Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0030Part00.hi⟩,
  ⟨highNodesPart01, Row0030Part01.hi⟩,
  ⟨highNodesPart02, Row0030Part02.hi⟩,
  ⟨highNodesPart03, Row0030Part03.hi⟩,
  ⟨highNodesPart04, Row0030Part04.hi⟩,
  ⟨highNodesPart05, Row0030Part05.hi⟩,
  ⟨highNodesPart06, Row0030Part06.hi⟩,
  ⟨highNodesPart07, Row0030Part07.hi⟩,
  ⟨highNodesPart08, Row0030Part08.hi⟩,
  ⟨highNodesPart09, Row0030Part09.hi⟩,
  ⟨highNodesPart10, Row0030Part10.hi⟩,
  ⟨highNodesPart11, Row0030Part11.hi⟩,
  ⟨highNodesPart12, Row0030Part12.hi⟩,
  ⟨highNodesPart13, Row0030Part13.hi⟩,
  ⟨highNodesPart14, Row0030Part14.hi⟩,
  ⟨highNodesPart15, Row0030Part15.hi⟩,
  ⟨highNodesPart16, Row0030Part16.hi⟩,
  ⟨highNodesPart17, Row0030Part17.hi⟩,
  ⟨highNodesPart18, Row0030Part18.hi⟩,
  ⟨highNodesPart19, Row0030Part19.hi⟩,
  ⟨highNodesPart20, Row0030Part20.hi⟩,
  ⟨highNodesPart21, Row0030Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x43a30d3ee7120882ac44492454b56a41663a128806c4d21956a5ce79fda2682f452452cb8e372d13c11fb184dcbd46213b03e9173146e8f67a219d4069bc5cd2c8c960686df68c02a2414e5b1d4e0a69515304678ea72aca1cbb7c8ee6776311bb7350b8f27c5aa6467b8b63aaf667233143749ad5a2b04d76998250d84fe3aa4d5fbf8356252d2571d2ea24c78af1fa835b18b7a3279f4bce19e116f2a88e231dac5429e7db08568e1ae84e1cc2d143e8edae3c361dbe8f21eef4bffadb43872c63d482bb6e1670044117d8ecb50e2a7e6700175a9f041c6d969dfa2c4bba19d4935758eeea8442812344e9845896d8421083f6f6c357ca91a2a1fb83d8c7718901f3100b8faf63e4128bc2e3cf58ad612fed5a9d5ae1c0a1df22d48096e8a6b7137d3044a2894632f5e0f7b670b30ace436ec7d1fd446162e09573081f44a6930fa1071828f845c47db5b9b38d32e4cec7123329684b30245608c73c062c31b76fb3de966841109997b4a20480d1d0eeef1d01ec2a6f96c35045c9eafb922236e9745fc9e17c180f993e8d60134194a03f052755a76a6993fddfa23876a5b48762e50f7a9a0d9587aa7d1962919f06db (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0030Part00.hi_sum,
    Row0030Part01.hi_sum,
    Row0030Part02.hi_sum,
    Row0030Part03.hi_sum,
    Row0030Part04.hi_sum,
    Row0030Part05.hi_sum,
    Row0030Part06.hi_sum,
    Row0030Part07.hi_sum,
    Row0030Part08.hi_sum,
    Row0030Part09.hi_sum,
    Row0030Part10.hi_sum,
    Row0030Part11.hi_sum,
    Row0030Part12.hi_sum,
    Row0030Part13.hi_sum,
    Row0030Part14.hi_sum,
    Row0030Part15.hi_sum,
    Row0030Part16.hi_sum,
    Row0030Part17.hi_sum,
    Row0030Part18.hi_sum,
    Row0030Part19.hi_sum,
    Row0030Part20.hi_sum,
    Row0030Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (29 : Fin 1000) = true := by
  have hlo : (rowAt (29 : Fin 1000).val).lo = 0x43a30d3ee7120882ac44492454b56a41663a128806c4d21956a5ce79fda2682f452452cb8e372d13c11fb184dcbd46213b03e9173146e8f67a219d4069bc5cd2c8c960686df68c02a2414e5b1d4e0a69515304678ea72aca1cbb7c8ee6776311bb7350b8f27c5aa6467b8b63aaf667233143749ad5a2b04d76998250d84fe3aa4d5fbf8356252d2571d2ea24c78af1fa835b18b7a3279f4bce19e116f2a88e231dac5429e7db08568e1ae84e1cc2d143e8edae3c361dbe8f21eef4bffadb43872c63d482bb6e1670044117d8ecb50e2a7e6700175a9f041c6d969dfa2c4bba19d4935758eeea8442812344e9845896d8421083f6f6c357ca91a2a1fb83d8c7718901f3100b8faf63e4128bc2e3cf58ad612fed5a9d5ae1c0a1df22d48096e8a6b7137d3044a2894632f5e0f7b670b30ace436ec7d1fd446162e09573081f44a6930fa1071828f845c47db5b9b38d32e4cec7123329684b30245608c73c062c31b76fb3de966841109997b4a20480d1d0eeef1d01ec2a6f96c35045c9eafb922236e9745fc9e17c180f993e8d60134194a03f052755a76a6993fddfa23876a5b48762e50f7a9a0d9587aa7d1962919f06d6 := by decide +kernel
  have hden : bracketDen (focusAt (29 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x43a30d3ee7120882ac44492454b56a41663a128806c4d21956a5ce79fda2682f452452cb8e372d13c11fb184dcbd46213b03e9173146e8f67a219d4069bc5cd2c8c960686df68c02a2414e5b1d4e0a69515304678ea72aca1cbb7c8ee6776311bb7350b8f27c5aa6467b8b63aaf667233143749ad5a2b04d76998250d84fe3aa4d5fbf8356252d2571d2ea24c78af1fa835b18b7a3279f4bce19e116f2a88e231dac5429e7db08568e1ae84e1cc2d143e8edae3c361dbe8f21eef4bffadb43872c63d482bb6e1670044117d8ecb50e2a7e6700175a9f041c6d969dfa2c4bba19d4935758eeea8442812344e9845896d8421083f6f6c357ca91a2a1fb83d8c7718901f3100b8faf63e4128bc2e3cf58ad612fed5a9d5ae1c0a1df22d48096e8a6b7137d3044a2894632f5e0f7b670b30ace436ec7d1fd446162e09573081f44a6930fa1071828f845c47db5b9b38d32e4cec7123329684b30245608c73c062c31b76fb3de966841109997b4a20480d1d0eeef1d01ec2a6f96c35045c9eafb922236e9745fc9e17c180f993e8d60134194a03f052755a76a6993fddfa23876a5b48762e50f7a9a0d9587aa7d1962919f06d6 : ℤ) + 5 = 0x43a30d3ee7120882ac44492454b56a41663a128806c4d21956a5ce79fda2682f452452cb8e372d13c11fb184dcbd46213b03e9173146e8f67a219d4069bc5cd2c8c960686df68c02a2414e5b1d4e0a69515304678ea72aca1cbb7c8ee6776311bb7350b8f27c5aa6467b8b63aaf667233143749ad5a2b04d76998250d84fe3aa4d5fbf8356252d2571d2ea24c78af1fa835b18b7a3279f4bce19e116f2a88e231dac5429e7db08568e1ae84e1cc2d143e8edae3c361dbe8f21eef4bffadb43872c63d482bb6e1670044117d8ecb50e2a7e6700175a9f041c6d969dfa2c4bba19d4935758eeea8442812344e9845896d8421083f6f6c357ca91a2a1fb83d8c7718901f3100b8faf63e4128bc2e3cf58ad612fed5a9d5ae1c0a1df22d48096e8a6b7137d3044a2894632f5e0f7b670b30ace436ec7d1fd446162e09573081f44a6930fa1071828f845c47db5b9b38d32e4cec7123329684b30245608c73c062c31b76fb3de966841109997b4a20480d1d0eeef1d01ec2a6f96c35045c9eafb922236e9745fc9e17c180f993e8d60134194a03f052755a76a6993fddfa23876a5b48762e50f7a9a0d9587aa7d1962919f06db by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0030 :
    betaHardy (catalogLo (29 : Fin 1000)) * betaHardy (catalogHi (29 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
