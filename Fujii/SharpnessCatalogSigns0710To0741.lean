import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0710
import HardyBatch.Row0711
import HardyBatch.Row0712
import HardyBatch.Row0713
import HardyBatch.Row0714
import HardyBatch.Row0715
import HardyBatch.Row0716
import HardyBatch.Row0717
import HardyBatch.Row0718
import HardyBatch.Row0719
import HardyBatch.Row0720
import HardyBatch.Row0721
import HardyBatch.Row0722
import HardyBatch.Row0723
import HardyBatch.Row0724
import HardyBatch.Row0725
import HardyBatch.Row0726
import HardyBatch.Row0727
import HardyBatch.Row0728
import HardyBatch.Row0729
import HardyBatch.Row0730
import HardyBatch.Row0731
import HardyBatch.Row0732
import HardyBatch.Row0733
import HardyBatch.Row0734
import HardyBatch.Row0735
import HardyBatch.Row0736
import HardyBatch.Row0737
import HardyBatch.Row0738
import HardyBatch.Row0739
import HardyBatch.Row0740
import HardyBatch.Row0741

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0710_0741 : SignSpan 709 741 :=
  (@SignSpan.join 709 725 741
    (@SignSpan.join 709 717 725
    (@SignSpan.join 709 713 717
    (@SignSpan.join 709 711 713
    (@SignSpan.join 709 710 711
    (SignSpan.single ⟨709, by decide⟩ hardy_sign_0710)
    (SignSpan.single ⟨710, by decide⟩ hardy_sign_0711))
    (@SignSpan.join 711 712 713
    (SignSpan.single ⟨711, by decide⟩ hardy_sign_0712)
    (SignSpan.single ⟨712, by decide⟩ hardy_sign_0713)))
    (@SignSpan.join 713 715 717
    (@SignSpan.join 713 714 715
    (SignSpan.single ⟨713, by decide⟩ hardy_sign_0714)
    (SignSpan.single ⟨714, by decide⟩ hardy_sign_0715))
    (@SignSpan.join 715 716 717
    (SignSpan.single ⟨715, by decide⟩ hardy_sign_0716)
    (SignSpan.single ⟨716, by decide⟩ hardy_sign_0717))))
    (@SignSpan.join 717 721 725
    (@SignSpan.join 717 719 721
    (@SignSpan.join 717 718 719
    (SignSpan.single ⟨717, by decide⟩ hardy_sign_0718)
    (SignSpan.single ⟨718, by decide⟩ hardy_sign_0719))
    (@SignSpan.join 719 720 721
    (SignSpan.single ⟨719, by decide⟩ hardy_sign_0720)
    (SignSpan.single ⟨720, by decide⟩ hardy_sign_0721)))
    (@SignSpan.join 721 723 725
    (@SignSpan.join 721 722 723
    (SignSpan.single ⟨721, by decide⟩ hardy_sign_0722)
    (SignSpan.single ⟨722, by decide⟩ hardy_sign_0723))
    (@SignSpan.join 723 724 725
    (SignSpan.single ⟨723, by decide⟩ hardy_sign_0724)
    (SignSpan.single ⟨724, by decide⟩ hardy_sign_0725)))))
    (@SignSpan.join 725 733 741
    (@SignSpan.join 725 729 733
    (@SignSpan.join 725 727 729
    (@SignSpan.join 725 726 727
    (SignSpan.single ⟨725, by decide⟩ hardy_sign_0726)
    (SignSpan.single ⟨726, by decide⟩ hardy_sign_0727))
    (@SignSpan.join 727 728 729
    (SignSpan.single ⟨727, by decide⟩ hardy_sign_0728)
    (SignSpan.single ⟨728, by decide⟩ hardy_sign_0729)))
    (@SignSpan.join 729 731 733
    (@SignSpan.join 729 730 731
    (SignSpan.single ⟨729, by decide⟩ hardy_sign_0730)
    (SignSpan.single ⟨730, by decide⟩ hardy_sign_0731))
    (@SignSpan.join 731 732 733
    (SignSpan.single ⟨731, by decide⟩ hardy_sign_0732)
    (SignSpan.single ⟨732, by decide⟩ hardy_sign_0733))))
    (@SignSpan.join 733 737 741
    (@SignSpan.join 733 735 737
    (@SignSpan.join 733 734 735
    (SignSpan.single ⟨733, by decide⟩ hardy_sign_0734)
    (SignSpan.single ⟨734, by decide⟩ hardy_sign_0735))
    (@SignSpan.join 735 736 737
    (SignSpan.single ⟨735, by decide⟩ hardy_sign_0736)
    (SignSpan.single ⟨736, by decide⟩ hardy_sign_0737)))
    (@SignSpan.join 737 739 741
    (@SignSpan.join 737 738 739
    (SignSpan.single ⟨737, by decide⟩ hardy_sign_0738)
    (SignSpan.single ⟨738, by decide⟩ hardy_sign_0739))
    (@SignSpan.join 739 740 741
    (SignSpan.single ⟨739, by decide⟩ hardy_sign_0740)
    (SignSpan.single ⟨740, by decide⟩ hardy_sign_0741))))))

end Fujii.SharpnessFine.PairBounds
