import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0870
import HardyBatch.Row0871
import HardyBatch.Row0872
import HardyBatch.Row0873
import HardyBatch.Row0874
import HardyBatch.Row0875
import HardyBatch.Row0876
import HardyBatch.Row0877
import HardyBatch.Row0878
import HardyBatch.Row0879
import HardyBatch.Row0880
import HardyBatch.Row0881
import HardyBatch.Row0882
import HardyBatch.Row0883
import HardyBatch.Row0884
import HardyBatch.Row0885
import HardyBatch.Row0886
import HardyBatch.Row0887
import HardyBatch.Row0888
import HardyBatch.Row0889
import HardyBatch.Row0890
import HardyBatch.Row0891
import HardyBatch.Row0892
import HardyBatch.Row0893
import HardyBatch.Row0894
import HardyBatch.Row0895
import HardyBatch.Row0896
import HardyBatch.Row0897
import HardyBatch.Row0898
import HardyBatch.Row0899
import HardyBatch.Row0900
import HardyBatch.Row0901

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0870_0901 : SignSpan 869 901 :=
  (@SignSpan.join 869 885 901
    (@SignSpan.join 869 877 885
    (@SignSpan.join 869 873 877
    (@SignSpan.join 869 871 873
    (@SignSpan.join 869 870 871
    (SignSpan.single ⟨869, by decide⟩ hardy_sign_0870)
    (SignSpan.single ⟨870, by decide⟩ hardy_sign_0871))
    (@SignSpan.join 871 872 873
    (SignSpan.single ⟨871, by decide⟩ hardy_sign_0872)
    (SignSpan.single ⟨872, by decide⟩ hardy_sign_0873)))
    (@SignSpan.join 873 875 877
    (@SignSpan.join 873 874 875
    (SignSpan.single ⟨873, by decide⟩ hardy_sign_0874)
    (SignSpan.single ⟨874, by decide⟩ hardy_sign_0875))
    (@SignSpan.join 875 876 877
    (SignSpan.single ⟨875, by decide⟩ hardy_sign_0876)
    (SignSpan.single ⟨876, by decide⟩ hardy_sign_0877))))
    (@SignSpan.join 877 881 885
    (@SignSpan.join 877 879 881
    (@SignSpan.join 877 878 879
    (SignSpan.single ⟨877, by decide⟩ hardy_sign_0878)
    (SignSpan.single ⟨878, by decide⟩ hardy_sign_0879))
    (@SignSpan.join 879 880 881
    (SignSpan.single ⟨879, by decide⟩ hardy_sign_0880)
    (SignSpan.single ⟨880, by decide⟩ hardy_sign_0881)))
    (@SignSpan.join 881 883 885
    (@SignSpan.join 881 882 883
    (SignSpan.single ⟨881, by decide⟩ hardy_sign_0882)
    (SignSpan.single ⟨882, by decide⟩ hardy_sign_0883))
    (@SignSpan.join 883 884 885
    (SignSpan.single ⟨883, by decide⟩ hardy_sign_0884)
    (SignSpan.single ⟨884, by decide⟩ hardy_sign_0885)))))
    (@SignSpan.join 885 893 901
    (@SignSpan.join 885 889 893
    (@SignSpan.join 885 887 889
    (@SignSpan.join 885 886 887
    (SignSpan.single ⟨885, by decide⟩ hardy_sign_0886)
    (SignSpan.single ⟨886, by decide⟩ hardy_sign_0887))
    (@SignSpan.join 887 888 889
    (SignSpan.single ⟨887, by decide⟩ hardy_sign_0888)
    (SignSpan.single ⟨888, by decide⟩ hardy_sign_0889)))
    (@SignSpan.join 889 891 893
    (@SignSpan.join 889 890 891
    (SignSpan.single ⟨889, by decide⟩ hardy_sign_0890)
    (SignSpan.single ⟨890, by decide⟩ hardy_sign_0891))
    (@SignSpan.join 891 892 893
    (SignSpan.single ⟨891, by decide⟩ hardy_sign_0892)
    (SignSpan.single ⟨892, by decide⟩ hardy_sign_0893))))
    (@SignSpan.join 893 897 901
    (@SignSpan.join 893 895 897
    (@SignSpan.join 893 894 895
    (SignSpan.single ⟨893, by decide⟩ hardy_sign_0894)
    (SignSpan.single ⟨894, by decide⟩ hardy_sign_0895))
    (@SignSpan.join 895 896 897
    (SignSpan.single ⟨895, by decide⟩ hardy_sign_0896)
    (SignSpan.single ⟨896, by decide⟩ hardy_sign_0897)))
    (@SignSpan.join 897 899 901
    (@SignSpan.join 897 898 899
    (SignSpan.single ⟨897, by decide⟩ hardy_sign_0898)
    (SignSpan.single ⟨898, by decide⟩ hardy_sign_0899))
    (@SignSpan.join 899 900 901
    (SignSpan.single ⟨899, by decide⟩ hardy_sign_0900)
    (SignSpan.single ⟨900, by decide⟩ hardy_sign_0901))))))

end Fujii.SharpnessFine.PairBounds
