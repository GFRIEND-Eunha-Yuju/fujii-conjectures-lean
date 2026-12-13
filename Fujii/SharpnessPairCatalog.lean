import Fujii.SharpnessPairDataHead00
import Fujii.SharpnessPairDataHead01
import Fujii.SharpnessPairDataTail00
import Fujii.SharpnessPairDataTail01
import Fujii.SharpnessPairDataTail02
import Fujii.SharpnessPairDataTail03
import Fujii.SharpnessPairDataTail04
import Fujii.SharpnessPairDataTail05
import Fujii.SharpnessPairDataTail06
import Fujii.SharpnessPairDataTail07
import Fujii.SharpnessPairDataTail08

/-! Generated from the pinned sharpness brackets by `scripts/catalog.py`. -/
namespace Fujii.SharpnessFine.PairBounds
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def headRows : List PairRow := head000 ++ head001 ++ head002 ++ head003 ++ head004 ++ head005 ++ head006 ++ head007 ++ head008 ++ head009 ++ head010 ++ head011 ++ head012 ++ head013 ++ head014 ++ head015 ++ head016 ++ head017 ++ head018 ++ head019 ++ head020
theorem head_checked : headRows.all (rowCheck true) = true := by
  simp only [headRows, List.all_append, head000_checked, head001_checked, head002_checked, head003_checked, head004_checked, head005_checked, head006_checked, head007_checked, head008_checked, head009_checked, head010_checked, head011_checked, head012_checked, head013_checked, head014_checked, head015_checked, head016_checked, head017_checked, head018_checked, head019_checked, head020_checked, Bool.and_self]
theorem head_length : headRows.length = 162 := by decide +kernel

def tailRows : List PairRow := tail000 ++ tail001 ++ tail002 ++ tail003 ++ tail004 ++ tail005 ++ tail006 ++ tail007 ++ tail008 ++ tail009 ++ tail010 ++ tail011 ++ tail012 ++ tail013 ++ tail014 ++ tail015 ++ tail016 ++ tail017 ++ tail018 ++ tail019 ++ tail020 ++ tail021 ++ tail022 ++ tail023 ++ tail024 ++ tail025 ++ tail026 ++ tail027 ++ tail028 ++ tail029 ++ tail030 ++ tail031 ++ tail032 ++ tail033 ++ tail034 ++ tail035 ++ tail036 ++ tail037 ++ tail038 ++ tail039 ++ tail040 ++ tail041 ++ tail042 ++ tail043 ++ tail044 ++ tail045 ++ tail046 ++ tail047 ++ tail048 ++ tail049 ++ tail050 ++ tail051 ++ tail052 ++ tail053 ++ tail054 ++ tail055 ++ tail056 ++ tail057 ++ tail058 ++ tail059 ++ tail060 ++ tail061 ++ tail062 ++ tail063 ++ tail064 ++ tail065 ++ tail066 ++ tail067 ++ tail068 ++ tail069 ++ tail070 ++ tail071 ++ tail072 ++ tail073 ++ tail074 ++ tail075 ++ tail076 ++ tail077 ++ tail078 ++ tail079 ++ tail080 ++ tail081 ++ tail082 ++ tail083 ++ tail084 ++ tail085 ++ tail086 ++ tail087 ++ tail088 ++ tail089 ++ tail090 ++ tail091 ++ tail092 ++ tail093 ++ tail094 ++ tail095 ++ tail096 ++ tail097 ++ tail098 ++ tail099 ++ tail100 ++ tail101 ++ tail102 ++ tail103 ++ tail104
theorem tail_checked : tailRows.all (rowCheck false) = true := by
  simp only [tailRows, List.all_append, tail000_checked, tail001_checked, tail002_checked, tail003_checked, tail004_checked, tail005_checked, tail006_checked, tail007_checked, tail008_checked, tail009_checked, tail010_checked, tail011_checked, tail012_checked, tail013_checked, tail014_checked, tail015_checked, tail016_checked, tail017_checked, tail018_checked, tail019_checked, tail020_checked, tail021_checked, tail022_checked, tail023_checked, tail024_checked, tail025_checked, tail026_checked, tail027_checked, tail028_checked, tail029_checked, tail030_checked, tail031_checked, tail032_checked, tail033_checked, tail034_checked, tail035_checked, tail036_checked, tail037_checked, tail038_checked, tail039_checked, tail040_checked, tail041_checked, tail042_checked, tail043_checked, tail044_checked, tail045_checked, tail046_checked, tail047_checked, tail048_checked, tail049_checked, tail050_checked, tail051_checked, tail052_checked, tail053_checked, tail054_checked, tail055_checked, tail056_checked, tail057_checked, tail058_checked, tail059_checked, tail060_checked, tail061_checked, tail062_checked, tail063_checked, tail064_checked, tail065_checked, tail066_checked, tail067_checked, tail068_checked, tail069_checked, tail070_checked, tail071_checked, tail072_checked, tail073_checked, tail074_checked, tail075_checked, tail076_checked, tail077_checked, tail078_checked, tail079_checked, tail080_checked, tail081_checked, tail082_checked, tail083_checked, tail084_checked, tail085_checked, tail086_checked, tail087_checked, tail088_checked, tail089_checked, tail090_checked, tail091_checked, tail092_checked, tail093_checked, tail094_checked, tail095_checked, tail096_checked, tail097_checked, tail098_checked, tail099_checked, tail100_checked, tail101_checked, tail102_checked, tail103_checked, tail104_checked, Bool.and_self]
theorem tail_length : tailRows.length = 838 := by decide +kernel

def catalogRows : List PairRow := headRows ++ tailRows
def rowAt (i : ℕ) : PairRow := catalogRows.getD i default

theorem low_sum_checked : isum (fun k ↦ (rowAt k).lowCap + 200) 1000 = 999999999956549741 := by decide +kernel
theorem high_sum_checked : isum (fun k ↦ (rowAt k).highTerm - 200) 1000 = 1000000014745471938 := by decide +kernel

end Fujii.SharpnessFine.PairBounds
