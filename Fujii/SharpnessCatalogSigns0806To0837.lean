import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0806
import HardyBatch.Row0807
import HardyBatch.Row0808
import HardyBatch.Row0809
import HardyBatch.Row0810
import HardyBatch.Row0811
import HardyBatch.Row0812
import HardyBatch.Row0813
import HardyBatch.Row0814
import HardyBatch.Row0815
import HardyBatch.Row0816
import HardyBatch.Row0817
import HardyBatch.Row0818
import HardyBatch.Row0819
import HardyBatch.Row0820
import HardyBatch.Row0821
import HardyBatch.Row0822
import HardyBatch.Row0823
import HardyBatch.Row0824
import HardyBatch.Row0825
import HardyBatch.Row0826
import HardyBatch.Row0827
import HardyBatch.Row0828
import HardyBatch.Row0829
import HardyBatch.Row0830
import HardyBatch.Row0831
import HardyBatch.Row0832
import HardyBatch.Row0833
import HardyBatch.Row0834
import HardyBatch.Row0835
import HardyBatch.Row0836
import HardyBatch.Row0837

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0806_0837 : SignSpan 805 837 :=
  (@SignSpan.join 805 821 837
    (@SignSpan.join 805 813 821
    (@SignSpan.join 805 809 813
    (@SignSpan.join 805 807 809
    (@SignSpan.join 805 806 807
    (SignSpan.single ⟨805, by decide⟩ hardy_sign_0806)
    (SignSpan.single ⟨806, by decide⟩ hardy_sign_0807))
    (@SignSpan.join 807 808 809
    (SignSpan.single ⟨807, by decide⟩ hardy_sign_0808)
    (SignSpan.single ⟨808, by decide⟩ hardy_sign_0809)))
    (@SignSpan.join 809 811 813
    (@SignSpan.join 809 810 811
    (SignSpan.single ⟨809, by decide⟩ hardy_sign_0810)
    (SignSpan.single ⟨810, by decide⟩ hardy_sign_0811))
    (@SignSpan.join 811 812 813
    (SignSpan.single ⟨811, by decide⟩ hardy_sign_0812)
    (SignSpan.single ⟨812, by decide⟩ hardy_sign_0813))))
    (@SignSpan.join 813 817 821
    (@SignSpan.join 813 815 817
    (@SignSpan.join 813 814 815
    (SignSpan.single ⟨813, by decide⟩ hardy_sign_0814)
    (SignSpan.single ⟨814, by decide⟩ hardy_sign_0815))
    (@SignSpan.join 815 816 817
    (SignSpan.single ⟨815, by decide⟩ hardy_sign_0816)
    (SignSpan.single ⟨816, by decide⟩ hardy_sign_0817)))
    (@SignSpan.join 817 819 821
    (@SignSpan.join 817 818 819
    (SignSpan.single ⟨817, by decide⟩ hardy_sign_0818)
    (SignSpan.single ⟨818, by decide⟩ hardy_sign_0819))
    (@SignSpan.join 819 820 821
    (SignSpan.single ⟨819, by decide⟩ hardy_sign_0820)
    (SignSpan.single ⟨820, by decide⟩ hardy_sign_0821)))))
    (@SignSpan.join 821 829 837
    (@SignSpan.join 821 825 829
    (@SignSpan.join 821 823 825
    (@SignSpan.join 821 822 823
    (SignSpan.single ⟨821, by decide⟩ hardy_sign_0822)
    (SignSpan.single ⟨822, by decide⟩ hardy_sign_0823))
    (@SignSpan.join 823 824 825
    (SignSpan.single ⟨823, by decide⟩ hardy_sign_0824)
    (SignSpan.single ⟨824, by decide⟩ hardy_sign_0825)))
    (@SignSpan.join 825 827 829
    (@SignSpan.join 825 826 827
    (SignSpan.single ⟨825, by decide⟩ hardy_sign_0826)
    (SignSpan.single ⟨826, by decide⟩ hardy_sign_0827))
    (@SignSpan.join 827 828 829
    (SignSpan.single ⟨827, by decide⟩ hardy_sign_0828)
    (SignSpan.single ⟨828, by decide⟩ hardy_sign_0829))))
    (@SignSpan.join 829 833 837
    (@SignSpan.join 829 831 833
    (@SignSpan.join 829 830 831
    (SignSpan.single ⟨829, by decide⟩ hardy_sign_0830)
    (SignSpan.single ⟨830, by decide⟩ hardy_sign_0831))
    (@SignSpan.join 831 832 833
    (SignSpan.single ⟨831, by decide⟩ hardy_sign_0832)
    (SignSpan.single ⟨832, by decide⟩ hardy_sign_0833)))
    (@SignSpan.join 833 835 837
    (@SignSpan.join 833 834 835
    (SignSpan.single ⟨833, by decide⟩ hardy_sign_0834)
    (SignSpan.single ⟨834, by decide⟩ hardy_sign_0835))
    (@SignSpan.join 835 836 837
    (SignSpan.single ⟨835, by decide⟩ hardy_sign_0836)
    (SignSpan.single ⟨836, by decide⟩ hardy_sign_0837))))))

end Fujii.SharpnessFine.PairBounds
