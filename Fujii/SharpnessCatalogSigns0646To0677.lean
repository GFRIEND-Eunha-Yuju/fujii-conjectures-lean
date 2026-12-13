import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0646
import HardyBatch.Row0647
import HardyBatch.Row0648
import HardyBatch.Row0649
import HardyBatch.Row0650
import HardyBatch.Row0651
import HardyBatch.Row0652
import HardyBatch.Row0653
import HardyBatch.Row0654
import HardyBatch.Row0655
import HardyBatch.Row0656
import HardyBatch.Row0657
import HardyBatch.Row0658
import HardyBatch.Row0659
import HardyBatch.Row0660
import HardyBatch.Row0661
import HardyBatch.Row0662
import HardyBatch.Row0663
import HardyBatch.Row0664
import HardyBatch.Row0665
import HardyBatch.Row0666
import HardyBatch.Row0667
import HardyBatch.Row0668
import HardyBatch.Row0669
import HardyBatch.Row0670
import HardyBatch.Row0671
import HardyBatch.Row0672
import HardyBatch.Row0673
import HardyBatch.Row0674
import HardyBatch.Row0675
import HardyBatch.Row0676
import HardyBatch.Row0677

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0646_0677 : SignSpan 645 677 :=
  (@SignSpan.join 645 661 677
    (@SignSpan.join 645 653 661
    (@SignSpan.join 645 649 653
    (@SignSpan.join 645 647 649
    (@SignSpan.join 645 646 647
    (SignSpan.single ⟨645, by decide⟩ hardy_sign_0646)
    (SignSpan.single ⟨646, by decide⟩ hardy_sign_0647))
    (@SignSpan.join 647 648 649
    (SignSpan.single ⟨647, by decide⟩ hardy_sign_0648)
    (SignSpan.single ⟨648, by decide⟩ hardy_sign_0649)))
    (@SignSpan.join 649 651 653
    (@SignSpan.join 649 650 651
    (SignSpan.single ⟨649, by decide⟩ hardy_sign_0650)
    (SignSpan.single ⟨650, by decide⟩ hardy_sign_0651))
    (@SignSpan.join 651 652 653
    (SignSpan.single ⟨651, by decide⟩ hardy_sign_0652)
    (SignSpan.single ⟨652, by decide⟩ hardy_sign_0653))))
    (@SignSpan.join 653 657 661
    (@SignSpan.join 653 655 657
    (@SignSpan.join 653 654 655
    (SignSpan.single ⟨653, by decide⟩ hardy_sign_0654)
    (SignSpan.single ⟨654, by decide⟩ hardy_sign_0655))
    (@SignSpan.join 655 656 657
    (SignSpan.single ⟨655, by decide⟩ hardy_sign_0656)
    (SignSpan.single ⟨656, by decide⟩ hardy_sign_0657)))
    (@SignSpan.join 657 659 661
    (@SignSpan.join 657 658 659
    (SignSpan.single ⟨657, by decide⟩ hardy_sign_0658)
    (SignSpan.single ⟨658, by decide⟩ hardy_sign_0659))
    (@SignSpan.join 659 660 661
    (SignSpan.single ⟨659, by decide⟩ hardy_sign_0660)
    (SignSpan.single ⟨660, by decide⟩ hardy_sign_0661)))))
    (@SignSpan.join 661 669 677
    (@SignSpan.join 661 665 669
    (@SignSpan.join 661 663 665
    (@SignSpan.join 661 662 663
    (SignSpan.single ⟨661, by decide⟩ hardy_sign_0662)
    (SignSpan.single ⟨662, by decide⟩ hardy_sign_0663))
    (@SignSpan.join 663 664 665
    (SignSpan.single ⟨663, by decide⟩ hardy_sign_0664)
    (SignSpan.single ⟨664, by decide⟩ hardy_sign_0665)))
    (@SignSpan.join 665 667 669
    (@SignSpan.join 665 666 667
    (SignSpan.single ⟨665, by decide⟩ hardy_sign_0666)
    (SignSpan.single ⟨666, by decide⟩ hardy_sign_0667))
    (@SignSpan.join 667 668 669
    (SignSpan.single ⟨667, by decide⟩ hardy_sign_0668)
    (SignSpan.single ⟨668, by decide⟩ hardy_sign_0669))))
    (@SignSpan.join 669 673 677
    (@SignSpan.join 669 671 673
    (@SignSpan.join 669 670 671
    (SignSpan.single ⟨669, by decide⟩ hardy_sign_0670)
    (SignSpan.single ⟨670, by decide⟩ hardy_sign_0671))
    (@SignSpan.join 671 672 673
    (SignSpan.single ⟨671, by decide⟩ hardy_sign_0672)
    (SignSpan.single ⟨672, by decide⟩ hardy_sign_0673)))
    (@SignSpan.join 673 675 677
    (@SignSpan.join 673 674 675
    (SignSpan.single ⟨673, by decide⟩ hardy_sign_0674)
    (SignSpan.single ⟨674, by decide⟩ hardy_sign_0675))
    (@SignSpan.join 675 676 677
    (SignSpan.single ⟨675, by decide⟩ hardy_sign_0676)
    (SignSpan.single ⟨676, by decide⟩ hardy_sign_0677))))))

end Fujii.SharpnessFine.PairBounds
