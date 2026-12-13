import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0902
import HardyBatch.Row0903
import HardyBatch.Row0904
import HardyBatch.Row0905
import HardyBatch.Row0906
import HardyBatch.Row0907
import HardyBatch.Row0908
import HardyBatch.Row0909
import HardyBatch.Row0910
import HardyBatch.Row0911
import HardyBatch.Row0912
import HardyBatch.Row0913
import HardyBatch.Row0914
import HardyBatch.Row0915
import HardyBatch.Row0916
import HardyBatch.Row0917
import HardyBatch.Row0918
import HardyBatch.Row0919
import HardyBatch.Row0920
import HardyBatch.Row0921
import HardyBatch.Row0922
import HardyBatch.Row0923
import HardyBatch.Row0924
import HardyBatch.Row0925
import HardyBatch.Row0926
import HardyBatch.Row0927
import HardyBatch.Row0928
import HardyBatch.Row0929
import HardyBatch.Row0930
import HardyBatch.Row0931
import HardyBatch.Row0932
import HardyBatch.Row0933

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0902_0933 : SignSpan 901 933 :=
  (@SignSpan.join 901 917 933
    (@SignSpan.join 901 909 917
    (@SignSpan.join 901 905 909
    (@SignSpan.join 901 903 905
    (@SignSpan.join 901 902 903
    (SignSpan.single ⟨901, by decide⟩ hardy_sign_0902)
    (SignSpan.single ⟨902, by decide⟩ hardy_sign_0903))
    (@SignSpan.join 903 904 905
    (SignSpan.single ⟨903, by decide⟩ hardy_sign_0904)
    (SignSpan.single ⟨904, by decide⟩ hardy_sign_0905)))
    (@SignSpan.join 905 907 909
    (@SignSpan.join 905 906 907
    (SignSpan.single ⟨905, by decide⟩ hardy_sign_0906)
    (SignSpan.single ⟨906, by decide⟩ hardy_sign_0907))
    (@SignSpan.join 907 908 909
    (SignSpan.single ⟨907, by decide⟩ hardy_sign_0908)
    (SignSpan.single ⟨908, by decide⟩ hardy_sign_0909))))
    (@SignSpan.join 909 913 917
    (@SignSpan.join 909 911 913
    (@SignSpan.join 909 910 911
    (SignSpan.single ⟨909, by decide⟩ hardy_sign_0910)
    (SignSpan.single ⟨910, by decide⟩ hardy_sign_0911))
    (@SignSpan.join 911 912 913
    (SignSpan.single ⟨911, by decide⟩ hardy_sign_0912)
    (SignSpan.single ⟨912, by decide⟩ hardy_sign_0913)))
    (@SignSpan.join 913 915 917
    (@SignSpan.join 913 914 915
    (SignSpan.single ⟨913, by decide⟩ hardy_sign_0914)
    (SignSpan.single ⟨914, by decide⟩ hardy_sign_0915))
    (@SignSpan.join 915 916 917
    (SignSpan.single ⟨915, by decide⟩ hardy_sign_0916)
    (SignSpan.single ⟨916, by decide⟩ hardy_sign_0917)))))
    (@SignSpan.join 917 925 933
    (@SignSpan.join 917 921 925
    (@SignSpan.join 917 919 921
    (@SignSpan.join 917 918 919
    (SignSpan.single ⟨917, by decide⟩ hardy_sign_0918)
    (SignSpan.single ⟨918, by decide⟩ hardy_sign_0919))
    (@SignSpan.join 919 920 921
    (SignSpan.single ⟨919, by decide⟩ hardy_sign_0920)
    (SignSpan.single ⟨920, by decide⟩ hardy_sign_0921)))
    (@SignSpan.join 921 923 925
    (@SignSpan.join 921 922 923
    (SignSpan.single ⟨921, by decide⟩ hardy_sign_0922)
    (SignSpan.single ⟨922, by decide⟩ hardy_sign_0923))
    (@SignSpan.join 923 924 925
    (SignSpan.single ⟨923, by decide⟩ hardy_sign_0924)
    (SignSpan.single ⟨924, by decide⟩ hardy_sign_0925))))
    (@SignSpan.join 925 929 933
    (@SignSpan.join 925 927 929
    (@SignSpan.join 925 926 927
    (SignSpan.single ⟨925, by decide⟩ hardy_sign_0926)
    (SignSpan.single ⟨926, by decide⟩ hardy_sign_0927))
    (@SignSpan.join 927 928 929
    (SignSpan.single ⟨927, by decide⟩ hardy_sign_0928)
    (SignSpan.single ⟨928, by decide⟩ hardy_sign_0929)))
    (@SignSpan.join 929 931 933
    (@SignSpan.join 929 930 931
    (SignSpan.single ⟨929, by decide⟩ hardy_sign_0930)
    (SignSpan.single ⟨930, by decide⟩ hardy_sign_0931))
    (@SignSpan.join 931 932 933
    (SignSpan.single ⟨931, by decide⟩ hardy_sign_0932)
    (SignSpan.single ⟨932, by decide⟩ hardy_sign_0933))))))

end Fujii.SharpnessFine.PairBounds
