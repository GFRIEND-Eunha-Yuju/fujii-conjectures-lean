import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0934
import HardyBatch.Row0935
import HardyBatch.Row0936
import HardyBatch.Row0937
import HardyBatch.Row0938
import HardyBatch.Row0939
import HardyBatch.Row0940
import HardyBatch.Row0941
import HardyBatch.Row0942
import HardyBatch.Row0943
import HardyBatch.Row0944
import HardyBatch.Row0945
import HardyBatch.Row0946
import HardyBatch.Row0947
import HardyBatch.Row0948
import HardyBatch.Row0949
import HardyBatch.Row0950
import HardyBatch.Row0951
import HardyBatch.Row0952
import HardyBatch.Row0953
import HardyBatch.Row0954
import HardyBatch.Row0955
import HardyBatch.Row0956
import HardyBatch.Row0957
import HardyBatch.Row0958
import HardyBatch.Row0959
import HardyBatch.Row0960
import HardyBatch.Row0961
import HardyBatch.Row0962
import HardyBatch.Row0963
import HardyBatch.Row0964
import HardyBatch.Row0965

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0934_0965 : SignSpan 933 965 :=
  (@SignSpan.join 933 949 965
    (@SignSpan.join 933 941 949
    (@SignSpan.join 933 937 941
    (@SignSpan.join 933 935 937
    (@SignSpan.join 933 934 935
    (SignSpan.single ⟨933, by decide⟩ hardy_sign_0934)
    (SignSpan.single ⟨934, by decide⟩ hardy_sign_0935))
    (@SignSpan.join 935 936 937
    (SignSpan.single ⟨935, by decide⟩ hardy_sign_0936)
    (SignSpan.single ⟨936, by decide⟩ hardy_sign_0937)))
    (@SignSpan.join 937 939 941
    (@SignSpan.join 937 938 939
    (SignSpan.single ⟨937, by decide⟩ hardy_sign_0938)
    (SignSpan.single ⟨938, by decide⟩ hardy_sign_0939))
    (@SignSpan.join 939 940 941
    (SignSpan.single ⟨939, by decide⟩ hardy_sign_0940)
    (SignSpan.single ⟨940, by decide⟩ hardy_sign_0941))))
    (@SignSpan.join 941 945 949
    (@SignSpan.join 941 943 945
    (@SignSpan.join 941 942 943
    (SignSpan.single ⟨941, by decide⟩ hardy_sign_0942)
    (SignSpan.single ⟨942, by decide⟩ hardy_sign_0943))
    (@SignSpan.join 943 944 945
    (SignSpan.single ⟨943, by decide⟩ hardy_sign_0944)
    (SignSpan.single ⟨944, by decide⟩ hardy_sign_0945)))
    (@SignSpan.join 945 947 949
    (@SignSpan.join 945 946 947
    (SignSpan.single ⟨945, by decide⟩ hardy_sign_0946)
    (SignSpan.single ⟨946, by decide⟩ hardy_sign_0947))
    (@SignSpan.join 947 948 949
    (SignSpan.single ⟨947, by decide⟩ hardy_sign_0948)
    (SignSpan.single ⟨948, by decide⟩ hardy_sign_0949)))))
    (@SignSpan.join 949 957 965
    (@SignSpan.join 949 953 957
    (@SignSpan.join 949 951 953
    (@SignSpan.join 949 950 951
    (SignSpan.single ⟨949, by decide⟩ hardy_sign_0950)
    (SignSpan.single ⟨950, by decide⟩ hardy_sign_0951))
    (@SignSpan.join 951 952 953
    (SignSpan.single ⟨951, by decide⟩ hardy_sign_0952)
    (SignSpan.single ⟨952, by decide⟩ hardy_sign_0953)))
    (@SignSpan.join 953 955 957
    (@SignSpan.join 953 954 955
    (SignSpan.single ⟨953, by decide⟩ hardy_sign_0954)
    (SignSpan.single ⟨954, by decide⟩ hardy_sign_0955))
    (@SignSpan.join 955 956 957
    (SignSpan.single ⟨955, by decide⟩ hardy_sign_0956)
    (SignSpan.single ⟨956, by decide⟩ hardy_sign_0957))))
    (@SignSpan.join 957 961 965
    (@SignSpan.join 957 959 961
    (@SignSpan.join 957 958 959
    (SignSpan.single ⟨957, by decide⟩ hardy_sign_0958)
    (SignSpan.single ⟨958, by decide⟩ hardy_sign_0959))
    (@SignSpan.join 959 960 961
    (SignSpan.single ⟨959, by decide⟩ hardy_sign_0960)
    (SignSpan.single ⟨960, by decide⟩ hardy_sign_0961)))
    (@SignSpan.join 961 963 965
    (@SignSpan.join 961 962 963
    (SignSpan.single ⟨961, by decide⟩ hardy_sign_0962)
    (SignSpan.single ⟨962, by decide⟩ hardy_sign_0963))
    (@SignSpan.join 963 964 965
    (SignSpan.single ⟨963, by decide⟩ hardy_sign_0964)
    (SignSpan.single ⟨964, by decide⟩ hardy_sign_0965))))))

end Fujii.SharpnessFine.PairBounds
