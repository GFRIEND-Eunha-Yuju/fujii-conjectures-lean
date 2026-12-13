import Fujii.TangencyMeshPrimeCenters00
import Fujii.TangencyMeshPrimeCenters01
import Fujii.TangencyMeshPrimeCenters02
import Fujii.TangencyMeshPrimeCenters03
import Fujii.TangencyMeshPrimeCenters04
import Fujii.TangencyMeshPrimeCenters05
import Fujii.TangencyMeshPrimeCenters06
import Fujii.TangencyMeshPrimeCenters07

namespace Fujii.Tangency.MeshPrimes
def table : Array (Array (ℤ × ℤ)) := #[table00, table01, table02, table03, table04, table05, table06, table07, table08, table09, table10, table11, table12, table13, table14, table15, table16, table17, table18, table19, table20, table21, table22, table23, table24, table25, table26, table27, table28, table29, table30, table31, table32, table33, table34, table35, table36, table37, table38, table39, table40, table41, table42, table43, table44, table45, table46, table47]

def headCenter (j : ℕ) : ℤ × ℤ := (table[j/32]!)[j%32]!

end Fujii.Tangency.MeshPrimes
