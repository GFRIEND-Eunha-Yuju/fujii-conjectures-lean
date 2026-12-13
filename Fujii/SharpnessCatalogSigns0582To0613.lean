import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0582
import HardyBatch.Row0583
import HardyBatch.Row0584
import HardyBatch.Row0585
import HardyBatch.Row0586
import HardyBatch.Row0587
import HardyBatch.Row0588
import HardyBatch.Row0589
import HardyBatch.Row0590
import HardyBatch.Row0591
import HardyBatch.Row0592
import HardyBatch.Row0593
import HardyBatch.Row0594
import HardyBatch.Row0595
import HardyBatch.Row0596
import HardyBatch.Row0597
import HardyBatch.Row0598
import HardyBatch.Row0599
import HardyBatch.Row0600
import HardyBatch.Row0601
import HardyBatch.Row0602
import HardyBatch.Row0603
import HardyBatch.Row0604
import HardyBatch.Row0605
import HardyBatch.Row0606
import HardyBatch.Row0607
import HardyBatch.Row0608
import HardyBatch.Row0609
import HardyBatch.Row0610
import HardyBatch.Row0611
import HardyBatch.Row0612
import HardyBatch.Row0613

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0582_0613 : SignSpan 581 613 :=
  (@SignSpan.join 581 597 613
    (@SignSpan.join 581 589 597
    (@SignSpan.join 581 585 589
    (@SignSpan.join 581 583 585
    (@SignSpan.join 581 582 583
    (SignSpan.single ⟨581, by decide⟩ hardy_sign_0582)
    (SignSpan.single ⟨582, by decide⟩ hardy_sign_0583))
    (@SignSpan.join 583 584 585
    (SignSpan.single ⟨583, by decide⟩ hardy_sign_0584)
    (SignSpan.single ⟨584, by decide⟩ hardy_sign_0585)))
    (@SignSpan.join 585 587 589
    (@SignSpan.join 585 586 587
    (SignSpan.single ⟨585, by decide⟩ hardy_sign_0586)
    (SignSpan.single ⟨586, by decide⟩ hardy_sign_0587))
    (@SignSpan.join 587 588 589
    (SignSpan.single ⟨587, by decide⟩ hardy_sign_0588)
    (SignSpan.single ⟨588, by decide⟩ hardy_sign_0589))))
    (@SignSpan.join 589 593 597
    (@SignSpan.join 589 591 593
    (@SignSpan.join 589 590 591
    (SignSpan.single ⟨589, by decide⟩ hardy_sign_0590)
    (SignSpan.single ⟨590, by decide⟩ hardy_sign_0591))
    (@SignSpan.join 591 592 593
    (SignSpan.single ⟨591, by decide⟩ hardy_sign_0592)
    (SignSpan.single ⟨592, by decide⟩ hardy_sign_0593)))
    (@SignSpan.join 593 595 597
    (@SignSpan.join 593 594 595
    (SignSpan.single ⟨593, by decide⟩ hardy_sign_0594)
    (SignSpan.single ⟨594, by decide⟩ hardy_sign_0595))
    (@SignSpan.join 595 596 597
    (SignSpan.single ⟨595, by decide⟩ hardy_sign_0596)
    (SignSpan.single ⟨596, by decide⟩ hardy_sign_0597)))))
    (@SignSpan.join 597 605 613
    (@SignSpan.join 597 601 605
    (@SignSpan.join 597 599 601
    (@SignSpan.join 597 598 599
    (SignSpan.single ⟨597, by decide⟩ hardy_sign_0598)
    (SignSpan.single ⟨598, by decide⟩ hardy_sign_0599))
    (@SignSpan.join 599 600 601
    (SignSpan.single ⟨599, by decide⟩ hardy_sign_0600)
    (SignSpan.single ⟨600, by decide⟩ hardy_sign_0601)))
    (@SignSpan.join 601 603 605
    (@SignSpan.join 601 602 603
    (SignSpan.single ⟨601, by decide⟩ hardy_sign_0602)
    (SignSpan.single ⟨602, by decide⟩ hardy_sign_0603))
    (@SignSpan.join 603 604 605
    (SignSpan.single ⟨603, by decide⟩ hardy_sign_0604)
    (SignSpan.single ⟨604, by decide⟩ hardy_sign_0605))))
    (@SignSpan.join 605 609 613
    (@SignSpan.join 605 607 609
    (@SignSpan.join 605 606 607
    (SignSpan.single ⟨605, by decide⟩ hardy_sign_0606)
    (SignSpan.single ⟨606, by decide⟩ hardy_sign_0607))
    (@SignSpan.join 607 608 609
    (SignSpan.single ⟨607, by decide⟩ hardy_sign_0608)
    (SignSpan.single ⟨608, by decide⟩ hardy_sign_0609)))
    (@SignSpan.join 609 611 613
    (@SignSpan.join 609 610 611
    (SignSpan.single ⟨609, by decide⟩ hardy_sign_0610)
    (SignSpan.single ⟨610, by decide⟩ hardy_sign_0611))
    (@SignSpan.join 611 612 613
    (SignSpan.single ⟨611, by decide⟩ hardy_sign_0612)
    (SignSpan.single ⟨612, by decide⟩ hardy_sign_0613))))))

end Fujii.SharpnessFine.PairBounds
