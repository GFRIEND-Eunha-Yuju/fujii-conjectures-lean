import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0838
import HardyBatch.Row0839
import HardyBatch.Row0840
import HardyBatch.Row0841
import HardyBatch.Row0842
import HardyBatch.Row0843
import HardyBatch.Row0844
import HardyBatch.Row0845
import HardyBatch.Row0846
import HardyBatch.Row0847
import HardyBatch.Row0848
import HardyBatch.Row0849
import HardyBatch.Row0850
import HardyBatch.Row0851
import HardyBatch.Row0852
import HardyBatch.Row0853
import HardyBatch.Row0854
import HardyBatch.Row0855
import HardyBatch.Row0856
import HardyBatch.Row0857
import HardyBatch.Row0858
import HardyBatch.Row0859
import HardyBatch.Row0860
import HardyBatch.Row0861
import HardyBatch.Row0862
import HardyBatch.Row0863
import HardyBatch.Row0864
import HardyBatch.Row0865
import HardyBatch.Row0866
import HardyBatch.Row0867
import HardyBatch.Row0868
import HardyBatch.Row0869

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0838_0869 : SignSpan 837 869 :=
  (@SignSpan.join 837 853 869
    (@SignSpan.join 837 845 853
    (@SignSpan.join 837 841 845
    (@SignSpan.join 837 839 841
    (@SignSpan.join 837 838 839
    (SignSpan.single ⟨837, by decide⟩ hardy_sign_0838)
    (SignSpan.single ⟨838, by decide⟩ hardy_sign_0839))
    (@SignSpan.join 839 840 841
    (SignSpan.single ⟨839, by decide⟩ hardy_sign_0840)
    (SignSpan.single ⟨840, by decide⟩ hardy_sign_0841)))
    (@SignSpan.join 841 843 845
    (@SignSpan.join 841 842 843
    (SignSpan.single ⟨841, by decide⟩ hardy_sign_0842)
    (SignSpan.single ⟨842, by decide⟩ hardy_sign_0843))
    (@SignSpan.join 843 844 845
    (SignSpan.single ⟨843, by decide⟩ hardy_sign_0844)
    (SignSpan.single ⟨844, by decide⟩ hardy_sign_0845))))
    (@SignSpan.join 845 849 853
    (@SignSpan.join 845 847 849
    (@SignSpan.join 845 846 847
    (SignSpan.single ⟨845, by decide⟩ hardy_sign_0846)
    (SignSpan.single ⟨846, by decide⟩ hardy_sign_0847))
    (@SignSpan.join 847 848 849
    (SignSpan.single ⟨847, by decide⟩ hardy_sign_0848)
    (SignSpan.single ⟨848, by decide⟩ hardy_sign_0849)))
    (@SignSpan.join 849 851 853
    (@SignSpan.join 849 850 851
    (SignSpan.single ⟨849, by decide⟩ hardy_sign_0850)
    (SignSpan.single ⟨850, by decide⟩ hardy_sign_0851))
    (@SignSpan.join 851 852 853
    (SignSpan.single ⟨851, by decide⟩ hardy_sign_0852)
    (SignSpan.single ⟨852, by decide⟩ hardy_sign_0853)))))
    (@SignSpan.join 853 861 869
    (@SignSpan.join 853 857 861
    (@SignSpan.join 853 855 857
    (@SignSpan.join 853 854 855
    (SignSpan.single ⟨853, by decide⟩ hardy_sign_0854)
    (SignSpan.single ⟨854, by decide⟩ hardy_sign_0855))
    (@SignSpan.join 855 856 857
    (SignSpan.single ⟨855, by decide⟩ hardy_sign_0856)
    (SignSpan.single ⟨856, by decide⟩ hardy_sign_0857)))
    (@SignSpan.join 857 859 861
    (@SignSpan.join 857 858 859
    (SignSpan.single ⟨857, by decide⟩ hardy_sign_0858)
    (SignSpan.single ⟨858, by decide⟩ hardy_sign_0859))
    (@SignSpan.join 859 860 861
    (SignSpan.single ⟨859, by decide⟩ hardy_sign_0860)
    (SignSpan.single ⟨860, by decide⟩ hardy_sign_0861))))
    (@SignSpan.join 861 865 869
    (@SignSpan.join 861 863 865
    (@SignSpan.join 861 862 863
    (SignSpan.single ⟨861, by decide⟩ hardy_sign_0862)
    (SignSpan.single ⟨862, by decide⟩ hardy_sign_0863))
    (@SignSpan.join 863 864 865
    (SignSpan.single ⟨863, by decide⟩ hardy_sign_0864)
    (SignSpan.single ⟨864, by decide⟩ hardy_sign_0865)))
    (@SignSpan.join 865 867 869
    (@SignSpan.join 865 866 867
    (SignSpan.single ⟨865, by decide⟩ hardy_sign_0866)
    (SignSpan.single ⟨866, by decide⟩ hardy_sign_0867))
    (@SignSpan.join 867 868 869
    (SignSpan.single ⟨867, by decide⟩ hardy_sign_0868)
    (SignSpan.single ⟨868, by decide⟩ hardy_sign_0869))))))

end Fujii.SharpnessFine.PairBounds
