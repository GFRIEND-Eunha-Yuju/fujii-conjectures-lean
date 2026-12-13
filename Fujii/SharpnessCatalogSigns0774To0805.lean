import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0774
import HardyBatch.Row0775
import HardyBatch.Row0776
import HardyBatch.Row0777
import HardyBatch.Row0778
import HardyBatch.Row0779
import HardyBatch.Row0780
import HardyBatch.Row0781
import HardyBatch.Row0782
import HardyBatch.Row0783
import HardyBatch.Row0784
import HardyBatch.Row0785
import HardyBatch.Row0786
import HardyBatch.Row0787
import HardyBatch.Row0788
import HardyBatch.Row0789
import HardyBatch.Row0790
import HardyBatch.Row0791
import HardyBatch.Row0792
import HardyBatch.Row0793
import HardyBatch.Row0794
import HardyBatch.Row0795
import HardyBatch.Row0796
import HardyBatch.Row0797
import HardyBatch.Row0798
import HardyBatch.Row0799
import HardyBatch.Row0800
import HardyBatch.Row0801
import HardyBatch.Row0802
import HardyBatch.Row0803
import HardyBatch.Row0804
import HardyBatch.Row0805

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0774_0805 : SignSpan 773 805 :=
  (@SignSpan.join 773 789 805
    (@SignSpan.join 773 781 789
    (@SignSpan.join 773 777 781
    (@SignSpan.join 773 775 777
    (@SignSpan.join 773 774 775
    (SignSpan.single ⟨773, by decide⟩ hardy_sign_0774)
    (SignSpan.single ⟨774, by decide⟩ hardy_sign_0775))
    (@SignSpan.join 775 776 777
    (SignSpan.single ⟨775, by decide⟩ hardy_sign_0776)
    (SignSpan.single ⟨776, by decide⟩ hardy_sign_0777)))
    (@SignSpan.join 777 779 781
    (@SignSpan.join 777 778 779
    (SignSpan.single ⟨777, by decide⟩ hardy_sign_0778)
    (SignSpan.single ⟨778, by decide⟩ hardy_sign_0779))
    (@SignSpan.join 779 780 781
    (SignSpan.single ⟨779, by decide⟩ hardy_sign_0780)
    (SignSpan.single ⟨780, by decide⟩ hardy_sign_0781))))
    (@SignSpan.join 781 785 789
    (@SignSpan.join 781 783 785
    (@SignSpan.join 781 782 783
    (SignSpan.single ⟨781, by decide⟩ hardy_sign_0782)
    (SignSpan.single ⟨782, by decide⟩ hardy_sign_0783))
    (@SignSpan.join 783 784 785
    (SignSpan.single ⟨783, by decide⟩ hardy_sign_0784)
    (SignSpan.single ⟨784, by decide⟩ hardy_sign_0785)))
    (@SignSpan.join 785 787 789
    (@SignSpan.join 785 786 787
    (SignSpan.single ⟨785, by decide⟩ hardy_sign_0786)
    (SignSpan.single ⟨786, by decide⟩ hardy_sign_0787))
    (@SignSpan.join 787 788 789
    (SignSpan.single ⟨787, by decide⟩ hardy_sign_0788)
    (SignSpan.single ⟨788, by decide⟩ hardy_sign_0789)))))
    (@SignSpan.join 789 797 805
    (@SignSpan.join 789 793 797
    (@SignSpan.join 789 791 793
    (@SignSpan.join 789 790 791
    (SignSpan.single ⟨789, by decide⟩ hardy_sign_0790)
    (SignSpan.single ⟨790, by decide⟩ hardy_sign_0791))
    (@SignSpan.join 791 792 793
    (SignSpan.single ⟨791, by decide⟩ hardy_sign_0792)
    (SignSpan.single ⟨792, by decide⟩ hardy_sign_0793)))
    (@SignSpan.join 793 795 797
    (@SignSpan.join 793 794 795
    (SignSpan.single ⟨793, by decide⟩ hardy_sign_0794)
    (SignSpan.single ⟨794, by decide⟩ hardy_sign_0795))
    (@SignSpan.join 795 796 797
    (SignSpan.single ⟨795, by decide⟩ hardy_sign_0796)
    (SignSpan.single ⟨796, by decide⟩ hardy_sign_0797))))
    (@SignSpan.join 797 801 805
    (@SignSpan.join 797 799 801
    (@SignSpan.join 797 798 799
    (SignSpan.single ⟨797, by decide⟩ hardy_sign_0798)
    (SignSpan.single ⟨798, by decide⟩ hardy_sign_0799))
    (@SignSpan.join 799 800 801
    (SignSpan.single ⟨799, by decide⟩ hardy_sign_0800)
    (SignSpan.single ⟨800, by decide⟩ hardy_sign_0801)))
    (@SignSpan.join 801 803 805
    (@SignSpan.join 801 802 803
    (SignSpan.single ⟨801, by decide⟩ hardy_sign_0802)
    (SignSpan.single ⟨802, by decide⟩ hardy_sign_0803))
    (@SignSpan.join 803 804 805
    (SignSpan.single ⟨803, by decide⟩ hardy_sign_0804)
    (SignSpan.single ⟨804, by decide⟩ hardy_sign_0805))))))

end Fujii.SharpnessFine.PairBounds
