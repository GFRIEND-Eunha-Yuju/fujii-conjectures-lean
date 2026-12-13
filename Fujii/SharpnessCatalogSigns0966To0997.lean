import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0966
import HardyBatch.Row0967
import HardyBatch.Row0968
import HardyBatch.Row0969
import HardyBatch.Row0970
import HardyBatch.Row0971
import HardyBatch.Row0972
import HardyBatch.Row0973
import HardyBatch.Row0974
import HardyBatch.Row0975
import HardyBatch.Row0976
import HardyBatch.Row0977
import HardyBatch.Row0978
import HardyBatch.Row0979
import HardyBatch.Row0980
import HardyBatch.Row0981
import HardyBatch.Row0982
import HardyBatch.Row0983
import HardyBatch.Row0984
import HardyBatch.Row0985
import HardyBatch.Row0986
import HardyBatch.Row0987
import HardyBatch.Row0988
import HardyBatch.Row0989
import HardyBatch.Row0990
import HardyBatch.Row0991
import HardyBatch.Row0992
import HardyBatch.Row0993
import HardyBatch.Row0994
import HardyBatch.Row0995
import HardyBatch.Row0996
import HardyBatch.Row0997

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0966_0997 : SignSpan 965 997 :=
  (@SignSpan.join 965 981 997
    (@SignSpan.join 965 973 981
    (@SignSpan.join 965 969 973
    (@SignSpan.join 965 967 969
    (@SignSpan.join 965 966 967
    (SignSpan.single ⟨965, by decide⟩ hardy_sign_0966)
    (SignSpan.single ⟨966, by decide⟩ hardy_sign_0967))
    (@SignSpan.join 967 968 969
    (SignSpan.single ⟨967, by decide⟩ hardy_sign_0968)
    (SignSpan.single ⟨968, by decide⟩ hardy_sign_0969)))
    (@SignSpan.join 969 971 973
    (@SignSpan.join 969 970 971
    (SignSpan.single ⟨969, by decide⟩ hardy_sign_0970)
    (SignSpan.single ⟨970, by decide⟩ hardy_sign_0971))
    (@SignSpan.join 971 972 973
    (SignSpan.single ⟨971, by decide⟩ hardy_sign_0972)
    (SignSpan.single ⟨972, by decide⟩ hardy_sign_0973))))
    (@SignSpan.join 973 977 981
    (@SignSpan.join 973 975 977
    (@SignSpan.join 973 974 975
    (SignSpan.single ⟨973, by decide⟩ hardy_sign_0974)
    (SignSpan.single ⟨974, by decide⟩ hardy_sign_0975))
    (@SignSpan.join 975 976 977
    (SignSpan.single ⟨975, by decide⟩ hardy_sign_0976)
    (SignSpan.single ⟨976, by decide⟩ hardy_sign_0977)))
    (@SignSpan.join 977 979 981
    (@SignSpan.join 977 978 979
    (SignSpan.single ⟨977, by decide⟩ hardy_sign_0978)
    (SignSpan.single ⟨978, by decide⟩ hardy_sign_0979))
    (@SignSpan.join 979 980 981
    (SignSpan.single ⟨979, by decide⟩ hardy_sign_0980)
    (SignSpan.single ⟨980, by decide⟩ hardy_sign_0981)))))
    (@SignSpan.join 981 989 997
    (@SignSpan.join 981 985 989
    (@SignSpan.join 981 983 985
    (@SignSpan.join 981 982 983
    (SignSpan.single ⟨981, by decide⟩ hardy_sign_0982)
    (SignSpan.single ⟨982, by decide⟩ hardy_sign_0983))
    (@SignSpan.join 983 984 985
    (SignSpan.single ⟨983, by decide⟩ hardy_sign_0984)
    (SignSpan.single ⟨984, by decide⟩ hardy_sign_0985)))
    (@SignSpan.join 985 987 989
    (@SignSpan.join 985 986 987
    (SignSpan.single ⟨985, by decide⟩ hardy_sign_0986)
    (SignSpan.single ⟨986, by decide⟩ hardy_sign_0987))
    (@SignSpan.join 987 988 989
    (SignSpan.single ⟨987, by decide⟩ hardy_sign_0988)
    (SignSpan.single ⟨988, by decide⟩ hardy_sign_0989))))
    (@SignSpan.join 989 993 997
    (@SignSpan.join 989 991 993
    (@SignSpan.join 989 990 991
    (SignSpan.single ⟨989, by decide⟩ hardy_sign_0990)
    (SignSpan.single ⟨990, by decide⟩ hardy_sign_0991))
    (@SignSpan.join 991 992 993
    (SignSpan.single ⟨991, by decide⟩ hardy_sign_0992)
    (SignSpan.single ⟨992, by decide⟩ hardy_sign_0993)))
    (@SignSpan.join 993 995 997
    (@SignSpan.join 993 994 995
    (SignSpan.single ⟨993, by decide⟩ hardy_sign_0994)
    (SignSpan.single ⟨994, by decide⟩ hardy_sign_0995))
    (@SignSpan.join 995 996 997
    (SignSpan.single ⟨995, by decide⟩ hardy_sign_0996)
    (SignSpan.single ⟨996, by decide⟩ hardy_sign_0997))))))

end Fujii.SharpnessFine.PairBounds
