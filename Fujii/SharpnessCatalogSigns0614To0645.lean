import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0614
import HardyBatch.Row0615
import HardyBatch.Row0616
import HardyBatch.Row0617
import HardyBatch.Row0618
import HardyBatch.Row0619
import HardyBatch.Row0620
import HardyBatch.Row0621
import HardyBatch.Row0622
import HardyBatch.Row0623
import HardyBatch.Row0624
import HardyBatch.Row0625
import HardyBatch.Row0626
import HardyBatch.Row0627
import HardyBatch.Row0628
import HardyBatch.Row0629
import HardyBatch.Row0630
import HardyBatch.Row0631
import HardyBatch.Row0632
import HardyBatch.Row0633
import HardyBatch.Row0634
import HardyBatch.Row0635
import HardyBatch.Row0636
import HardyBatch.Row0637
import HardyBatch.Row0638
import HardyBatch.Row0639
import HardyBatch.Row0640
import HardyBatch.Row0641
import HardyBatch.Row0642
import HardyBatch.Row0643
import HardyBatch.Row0644
import HardyBatch.Row0645

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0614_0645 : SignSpan 613 645 :=
  (@SignSpan.join 613 629 645
    (@SignSpan.join 613 621 629
    (@SignSpan.join 613 617 621
    (@SignSpan.join 613 615 617
    (@SignSpan.join 613 614 615
    (SignSpan.single ⟨613, by decide⟩ hardy_sign_0614)
    (SignSpan.single ⟨614, by decide⟩ hardy_sign_0615))
    (@SignSpan.join 615 616 617
    (SignSpan.single ⟨615, by decide⟩ hardy_sign_0616)
    (SignSpan.single ⟨616, by decide⟩ hardy_sign_0617)))
    (@SignSpan.join 617 619 621
    (@SignSpan.join 617 618 619
    (SignSpan.single ⟨617, by decide⟩ hardy_sign_0618)
    (SignSpan.single ⟨618, by decide⟩ hardy_sign_0619))
    (@SignSpan.join 619 620 621
    (SignSpan.single ⟨619, by decide⟩ hardy_sign_0620)
    (SignSpan.single ⟨620, by decide⟩ hardy_sign_0621))))
    (@SignSpan.join 621 625 629
    (@SignSpan.join 621 623 625
    (@SignSpan.join 621 622 623
    (SignSpan.single ⟨621, by decide⟩ hardy_sign_0622)
    (SignSpan.single ⟨622, by decide⟩ hardy_sign_0623))
    (@SignSpan.join 623 624 625
    (SignSpan.single ⟨623, by decide⟩ hardy_sign_0624)
    (SignSpan.single ⟨624, by decide⟩ hardy_sign_0625)))
    (@SignSpan.join 625 627 629
    (@SignSpan.join 625 626 627
    (SignSpan.single ⟨625, by decide⟩ hardy_sign_0626)
    (SignSpan.single ⟨626, by decide⟩ hardy_sign_0627))
    (@SignSpan.join 627 628 629
    (SignSpan.single ⟨627, by decide⟩ hardy_sign_0628)
    (SignSpan.single ⟨628, by decide⟩ hardy_sign_0629)))))
    (@SignSpan.join 629 637 645
    (@SignSpan.join 629 633 637
    (@SignSpan.join 629 631 633
    (@SignSpan.join 629 630 631
    (SignSpan.single ⟨629, by decide⟩ hardy_sign_0630)
    (SignSpan.single ⟨630, by decide⟩ hardy_sign_0631))
    (@SignSpan.join 631 632 633
    (SignSpan.single ⟨631, by decide⟩ hardy_sign_0632)
    (SignSpan.single ⟨632, by decide⟩ hardy_sign_0633)))
    (@SignSpan.join 633 635 637
    (@SignSpan.join 633 634 635
    (SignSpan.single ⟨633, by decide⟩ hardy_sign_0634)
    (SignSpan.single ⟨634, by decide⟩ hardy_sign_0635))
    (@SignSpan.join 635 636 637
    (SignSpan.single ⟨635, by decide⟩ hardy_sign_0636)
    (SignSpan.single ⟨636, by decide⟩ hardy_sign_0637))))
    (@SignSpan.join 637 641 645
    (@SignSpan.join 637 639 641
    (@SignSpan.join 637 638 639
    (SignSpan.single ⟨637, by decide⟩ hardy_sign_0638)
    (SignSpan.single ⟨638, by decide⟩ hardy_sign_0639))
    (@SignSpan.join 639 640 641
    (SignSpan.single ⟨639, by decide⟩ hardy_sign_0640)
    (SignSpan.single ⟨640, by decide⟩ hardy_sign_0641)))
    (@SignSpan.join 641 643 645
    (@SignSpan.join 641 642 643
    (SignSpan.single ⟨641, by decide⟩ hardy_sign_0642)
    (SignSpan.single ⟨642, by decide⟩ hardy_sign_0643))
    (@SignSpan.join 643 644 645
    (SignSpan.single ⟨643, by decide⟩ hardy_sign_0644)
    (SignSpan.single ⟨644, by decide⟩ hardy_sign_0645))))))

end Fujii.SharpnessFine.PairBounds
