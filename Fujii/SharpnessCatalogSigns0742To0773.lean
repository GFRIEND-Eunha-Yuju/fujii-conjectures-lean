import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0742
import HardyBatch.Row0743
import HardyBatch.Row0744
import HardyBatch.Row0745
import HardyBatch.Row0746
import HardyBatch.Row0747
import HardyBatch.Row0748
import HardyBatch.Row0749
import HardyBatch.Row0750
import HardyBatch.Row0751
import HardyBatch.Row0752
import HardyBatch.Row0753
import HardyBatch.Row0754
import HardyBatch.Row0755
import HardyBatch.Row0756
import HardyBatch.Row0757
import HardyBatch.Row0758
import HardyBatch.Row0759
import HardyBatch.Row0760
import HardyBatch.Row0761
import HardyBatch.Row0762
import HardyBatch.Row0763
import HardyBatch.Row0764
import HardyBatch.Row0765
import HardyBatch.Row0766
import HardyBatch.Row0767
import HardyBatch.Row0768
import HardyBatch.Row0769
import HardyBatch.Row0770
import HardyBatch.Row0771
import HardyBatch.Row0772
import HardyBatch.Row0773

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0742_0773 : SignSpan 741 773 :=
  (@SignSpan.join 741 757 773
    (@SignSpan.join 741 749 757
    (@SignSpan.join 741 745 749
    (@SignSpan.join 741 743 745
    (@SignSpan.join 741 742 743
    (SignSpan.single ⟨741, by decide⟩ hardy_sign_0742)
    (SignSpan.single ⟨742, by decide⟩ hardy_sign_0743))
    (@SignSpan.join 743 744 745
    (SignSpan.single ⟨743, by decide⟩ hardy_sign_0744)
    (SignSpan.single ⟨744, by decide⟩ hardy_sign_0745)))
    (@SignSpan.join 745 747 749
    (@SignSpan.join 745 746 747
    (SignSpan.single ⟨745, by decide⟩ hardy_sign_0746)
    (SignSpan.single ⟨746, by decide⟩ hardy_sign_0747))
    (@SignSpan.join 747 748 749
    (SignSpan.single ⟨747, by decide⟩ hardy_sign_0748)
    (SignSpan.single ⟨748, by decide⟩ hardy_sign_0749))))
    (@SignSpan.join 749 753 757
    (@SignSpan.join 749 751 753
    (@SignSpan.join 749 750 751
    (SignSpan.single ⟨749, by decide⟩ hardy_sign_0750)
    (SignSpan.single ⟨750, by decide⟩ hardy_sign_0751))
    (@SignSpan.join 751 752 753
    (SignSpan.single ⟨751, by decide⟩ hardy_sign_0752)
    (SignSpan.single ⟨752, by decide⟩ hardy_sign_0753)))
    (@SignSpan.join 753 755 757
    (@SignSpan.join 753 754 755
    (SignSpan.single ⟨753, by decide⟩ hardy_sign_0754)
    (SignSpan.single ⟨754, by decide⟩ hardy_sign_0755))
    (@SignSpan.join 755 756 757
    (SignSpan.single ⟨755, by decide⟩ hardy_sign_0756)
    (SignSpan.single ⟨756, by decide⟩ hardy_sign_0757)))))
    (@SignSpan.join 757 765 773
    (@SignSpan.join 757 761 765
    (@SignSpan.join 757 759 761
    (@SignSpan.join 757 758 759
    (SignSpan.single ⟨757, by decide⟩ hardy_sign_0758)
    (SignSpan.single ⟨758, by decide⟩ hardy_sign_0759))
    (@SignSpan.join 759 760 761
    (SignSpan.single ⟨759, by decide⟩ hardy_sign_0760)
    (SignSpan.single ⟨760, by decide⟩ hardy_sign_0761)))
    (@SignSpan.join 761 763 765
    (@SignSpan.join 761 762 763
    (SignSpan.single ⟨761, by decide⟩ hardy_sign_0762)
    (SignSpan.single ⟨762, by decide⟩ hardy_sign_0763))
    (@SignSpan.join 763 764 765
    (SignSpan.single ⟨763, by decide⟩ hardy_sign_0764)
    (SignSpan.single ⟨764, by decide⟩ hardy_sign_0765))))
    (@SignSpan.join 765 769 773
    (@SignSpan.join 765 767 769
    (@SignSpan.join 765 766 767
    (SignSpan.single ⟨765, by decide⟩ hardy_sign_0766)
    (SignSpan.single ⟨766, by decide⟩ hardy_sign_0767))
    (@SignSpan.join 767 768 769
    (SignSpan.single ⟨767, by decide⟩ hardy_sign_0768)
    (SignSpan.single ⟨768, by decide⟩ hardy_sign_0769)))
    (@SignSpan.join 769 771 773
    (@SignSpan.join 769 770 771
    (SignSpan.single ⟨769, by decide⟩ hardy_sign_0770)
    (SignSpan.single ⟨770, by decide⟩ hardy_sign_0771))
    (@SignSpan.join 771 772 773
    (SignSpan.single ⟨771, by decide⟩ hardy_sign_0772)
    (SignSpan.single ⟨772, by decide⟩ hardy_sign_0773))))))

end Fujii.SharpnessFine.PairBounds
