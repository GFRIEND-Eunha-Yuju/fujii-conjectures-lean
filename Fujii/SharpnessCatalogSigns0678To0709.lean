import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0678
import HardyBatch.Row0679
import HardyBatch.Row0680
import HardyBatch.Row0681
import HardyBatch.Row0682
import HardyBatch.Row0683
import HardyBatch.Row0684
import HardyBatch.Row0685
import HardyBatch.Row0686
import HardyBatch.Row0687
import HardyBatch.Row0688
import HardyBatch.Row0689
import HardyBatch.Row0690
import HardyBatch.Row0691
import HardyBatch.Row0692
import HardyBatch.Row0693
import HardyBatch.Row0694
import HardyBatch.Row0695
import HardyBatch.Row0696
import HardyBatch.Row0697
import HardyBatch.Row0698
import HardyBatch.Row0699
import HardyBatch.Row0700
import HardyBatch.Row0701
import HardyBatch.Row0702
import HardyBatch.Row0703
import HardyBatch.Row0704
import HardyBatch.Row0705
import HardyBatch.Row0706
import HardyBatch.Row0707
import HardyBatch.Row0708
import HardyBatch.Row0709

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0678_0709 : SignSpan 677 709 :=
  (@SignSpan.join 677 693 709
    (@SignSpan.join 677 685 693
    (@SignSpan.join 677 681 685
    (@SignSpan.join 677 679 681
    (@SignSpan.join 677 678 679
    (SignSpan.single ⟨677, by decide⟩ hardy_sign_0678)
    (SignSpan.single ⟨678, by decide⟩ hardy_sign_0679))
    (@SignSpan.join 679 680 681
    (SignSpan.single ⟨679, by decide⟩ hardy_sign_0680)
    (SignSpan.single ⟨680, by decide⟩ hardy_sign_0681)))
    (@SignSpan.join 681 683 685
    (@SignSpan.join 681 682 683
    (SignSpan.single ⟨681, by decide⟩ hardy_sign_0682)
    (SignSpan.single ⟨682, by decide⟩ hardy_sign_0683))
    (@SignSpan.join 683 684 685
    (SignSpan.single ⟨683, by decide⟩ hardy_sign_0684)
    (SignSpan.single ⟨684, by decide⟩ hardy_sign_0685))))
    (@SignSpan.join 685 689 693
    (@SignSpan.join 685 687 689
    (@SignSpan.join 685 686 687
    (SignSpan.single ⟨685, by decide⟩ hardy_sign_0686)
    (SignSpan.single ⟨686, by decide⟩ hardy_sign_0687))
    (@SignSpan.join 687 688 689
    (SignSpan.single ⟨687, by decide⟩ hardy_sign_0688)
    (SignSpan.single ⟨688, by decide⟩ hardy_sign_0689)))
    (@SignSpan.join 689 691 693
    (@SignSpan.join 689 690 691
    (SignSpan.single ⟨689, by decide⟩ hardy_sign_0690)
    (SignSpan.single ⟨690, by decide⟩ hardy_sign_0691))
    (@SignSpan.join 691 692 693
    (SignSpan.single ⟨691, by decide⟩ hardy_sign_0692)
    (SignSpan.single ⟨692, by decide⟩ hardy_sign_0693)))))
    (@SignSpan.join 693 701 709
    (@SignSpan.join 693 697 701
    (@SignSpan.join 693 695 697
    (@SignSpan.join 693 694 695
    (SignSpan.single ⟨693, by decide⟩ hardy_sign_0694)
    (SignSpan.single ⟨694, by decide⟩ hardy_sign_0695))
    (@SignSpan.join 695 696 697
    (SignSpan.single ⟨695, by decide⟩ hardy_sign_0696)
    (SignSpan.single ⟨696, by decide⟩ hardy_sign_0697)))
    (@SignSpan.join 697 699 701
    (@SignSpan.join 697 698 699
    (SignSpan.single ⟨697, by decide⟩ hardy_sign_0698)
    (SignSpan.single ⟨698, by decide⟩ hardy_sign_0699))
    (@SignSpan.join 699 700 701
    (SignSpan.single ⟨699, by decide⟩ hardy_sign_0700)
    (SignSpan.single ⟨700, by decide⟩ hardy_sign_0701))))
    (@SignSpan.join 701 705 709
    (@SignSpan.join 701 703 705
    (@SignSpan.join 701 702 703
    (SignSpan.single ⟨701, by decide⟩ hardy_sign_0702)
    (SignSpan.single ⟨702, by decide⟩ hardy_sign_0703))
    (@SignSpan.join 703 704 705
    (SignSpan.single ⟨703, by decide⟩ hardy_sign_0704)
    (SignSpan.single ⟨704, by decide⟩ hardy_sign_0705)))
    (@SignSpan.join 705 707 709
    (@SignSpan.join 705 706 707
    (SignSpan.single ⟨705, by decide⟩ hardy_sign_0706)
    (SignSpan.single ⟨706, by decide⟩ hardy_sign_0707))
    (@SignSpan.join 707 708 709
    (SignSpan.single ⟨707, by decide⟩ hardy_sign_0708)
    (SignSpan.single ⟨708, by decide⟩ hardy_sign_0709))))))

end Fujii.SharpnessFine.PairBounds
