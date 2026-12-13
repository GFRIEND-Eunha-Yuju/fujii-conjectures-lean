import Fujii.TangencyBlockIntervalTail

/-! Integer witnesses for the Gamma product and the mixed nine-block budgets. -/
namespace Fujii.Tangency.BlockInterval
open Certificate (Channel)
open private shiftProduct from Fujii.TangencyBlockIntervalTail


/-- Certified bits of decay of Gamma on each unit height interval from 32 to 143. -/
def gammaBits (T : ℕ) : ℕ := (#[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      58, 60, 62, 64, 66, 69, 71, 73, 75, 77, 79, 81, 84, 86, 88, 90,
      92, 94, 96, 99, 101, 103, 105, 107, 109, 112, 114, 116, 118, 120, 122, 125,
      127, 129, 131, 133, 135, 138, 140, 142, 144, 146, 148, 151, 153, 155, 157, 159,
      161, 164, 166, 168, 170, 172, 174, 177, 179, 181, 183, 185, 187, 190, 192, 194,
      196, 198, 200, 203, 205, 207, 209, 211, 213, 215, 218, 220, 222, 224, 226, 228,
      231, 233, 235, 237, 239, 241, 243, 246, 248, 250, 252, 254, 256, 259, 261, 263,
      265, 267, 269, 271, 274, 276, 278, 280, 282, 284, 286, 289, 291, 293, 295, 297 ] : Array ℕ)[T]?.getD 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem bits_check : ∀ T : Fin 144, 32 ≤ T.val →
    2^(2*gammaBits T.val) * (Nat.factorial 2050)^2 ≤ shiftProduct T.val 2048 := by
  decide +kernel

/-- The squared, exact Gamma recurrence certificate for the specified unit cell. -/
theorem gamma_product_check (T : ℕ) (lo : 32 ≤ T) (hi : T < 144) :
    2^(2*gammaBits T) * (Nat.factorial 2050)^2 ≤ shiftProduct T 2048 := bits_check ⟨T,hi⟩ lo

/-- First block of each channel whose signed value can be replaced by its absolute bound. -/
def magnitudeStart : Channel → ℕ
  | .order => 3
  | .curvature => 2
  | .slope => 5
  | .negSlope => 5
  | .negLeft => 6
  | .right => 6

/-- Upper ceilings in units of `10⁻²⁴`, with magnitude estimates at the higher frequencies. -/
def mixedCeiling : Channel → Vector ℤ 9
  | .order => ⟨#[
      -5777328327607223645705807, 582581808805213453990406, -2568965244118300064227,
      16742448012034098307292, 153688015416264533997, 1188891777322472384,
      9684174055261489, 67344047005591, 506882368833 ], rfl⟩
  | .curvature => ⟨#[
      -26432878038532140151116215, 5424106388435010002279728, 1589597066243489583333334,
      16742448012034098307292, 153688015416264533997, 1188891777322472384,
      9684174055261489, 67344047005591, 506882368833 ], rfl⟩
  | .slope => ⟨#[
      -59801841394639638747638, 58907441933616316265046, 883357339909827757190,
      10889234564342963858, 89156373266329280, 13577846402768046,
      93694533613113, 563558459159, 3745195705 ], rfl⟩
  | .negSlope => ⟨#[
      59801847953651448535543, -58907440619655794897493, -883357315026933187717,
      -10889234302156557713, -89156370777804223, 13577846402768046,
      93694533613113, 563558459159, 3745195705 ], rfl⟩
  | .negLeft => ⟨#[
      -18885817013826091399989, 18985948423358892741226, -100118661283148548963,
      -11577395413544033, -1192819685213267, -9217066660525,
      907126225988, 4718447855, 27683296 ], rfl⟩
  | .right => ⟨#[
      18885816897627899349100, -18985948411837820773430, 100118661229296781648,
      11577396040031397, 1192819688504351, 9217066676826,
      907126225988, 4718447855, 27683296 ], rfl⟩

end Fujii.Tangency.BlockInterval
