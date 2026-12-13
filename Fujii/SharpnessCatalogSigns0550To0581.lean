import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0550
import HardyBatch.Row0551
import HardyBatch.Row0552
import HardyBatch.Row0553
import HardyBatch.Row0554
import HardyBatch.Row0555
import HardyBatch.Row0556
import HardyBatch.Row0557
import HardyBatch.Row0558
import HardyBatch.Row0559
import HardyBatch.Row0560
import HardyBatch.Row0561
import HardyBatch.Row0562
import HardyBatch.Row0563
import HardyBatch.Row0564
import HardyBatch.Row0565
import HardyBatch.Row0566
import HardyBatch.Row0567
import HardyBatch.Row0568
import HardyBatch.Row0569
import HardyBatch.Row0570
import HardyBatch.Row0571
import HardyBatch.Row0572
import HardyBatch.Row0573
import HardyBatch.Row0574
import HardyBatch.Row0575
import HardyBatch.Row0576
import HardyBatch.Row0577
import HardyBatch.Row0578
import HardyBatch.Row0579
import HardyBatch.Row0580
import HardyBatch.Row0581

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0550_0581 : SignSpan 549 581 :=
  (@SignSpan.join 549 565 581
    (@SignSpan.join 549 557 565
    (@SignSpan.join 549 553 557
    (@SignSpan.join 549 551 553
    (@SignSpan.join 549 550 551
    (SignSpan.single ⟨549, by decide⟩ hardy_sign_0550)
    (SignSpan.single ⟨550, by decide⟩ hardy_sign_0551))
    (@SignSpan.join 551 552 553
    (SignSpan.single ⟨551, by decide⟩ hardy_sign_0552)
    (SignSpan.single ⟨552, by decide⟩ hardy_sign_0553)))
    (@SignSpan.join 553 555 557
    (@SignSpan.join 553 554 555
    (SignSpan.single ⟨553, by decide⟩ hardy_sign_0554)
    (SignSpan.single ⟨554, by decide⟩ hardy_sign_0555))
    (@SignSpan.join 555 556 557
    (SignSpan.single ⟨555, by decide⟩ hardy_sign_0556)
    (SignSpan.single ⟨556, by decide⟩ hardy_sign_0557))))
    (@SignSpan.join 557 561 565
    (@SignSpan.join 557 559 561
    (@SignSpan.join 557 558 559
    (SignSpan.single ⟨557, by decide⟩ hardy_sign_0558)
    (SignSpan.single ⟨558, by decide⟩ hardy_sign_0559))
    (@SignSpan.join 559 560 561
    (SignSpan.single ⟨559, by decide⟩ hardy_sign_0560)
    (SignSpan.single ⟨560, by decide⟩ hardy_sign_0561)))
    (@SignSpan.join 561 563 565
    (@SignSpan.join 561 562 563
    (SignSpan.single ⟨561, by decide⟩ hardy_sign_0562)
    (SignSpan.single ⟨562, by decide⟩ hardy_sign_0563))
    (@SignSpan.join 563 564 565
    (SignSpan.single ⟨563, by decide⟩ hardy_sign_0564)
    (SignSpan.single ⟨564, by decide⟩ hardy_sign_0565)))))
    (@SignSpan.join 565 573 581
    (@SignSpan.join 565 569 573
    (@SignSpan.join 565 567 569
    (@SignSpan.join 565 566 567
    (SignSpan.single ⟨565, by decide⟩ hardy_sign_0566)
    (SignSpan.single ⟨566, by decide⟩ hardy_sign_0567))
    (@SignSpan.join 567 568 569
    (SignSpan.single ⟨567, by decide⟩ hardy_sign_0568)
    (SignSpan.single ⟨568, by decide⟩ hardy_sign_0569)))
    (@SignSpan.join 569 571 573
    (@SignSpan.join 569 570 571
    (SignSpan.single ⟨569, by decide⟩ hardy_sign_0570)
    (SignSpan.single ⟨570, by decide⟩ hardy_sign_0571))
    (@SignSpan.join 571 572 573
    (SignSpan.single ⟨571, by decide⟩ hardy_sign_0572)
    (SignSpan.single ⟨572, by decide⟩ hardy_sign_0573))))
    (@SignSpan.join 573 577 581
    (@SignSpan.join 573 575 577
    (@SignSpan.join 573 574 575
    (SignSpan.single ⟨573, by decide⟩ hardy_sign_0574)
    (SignSpan.single ⟨574, by decide⟩ hardy_sign_0575))
    (@SignSpan.join 575 576 577
    (SignSpan.single ⟨575, by decide⟩ hardy_sign_0576)
    (SignSpan.single ⟨576, by decide⟩ hardy_sign_0577)))
    (@SignSpan.join 577 579 581
    (@SignSpan.join 577 578 579
    (SignSpan.single ⟨577, by decide⟩ hardy_sign_0578)
    (SignSpan.single ⟨578, by decide⟩ hardy_sign_0579))
    (@SignSpan.join 579 580 581
    (SignSpan.single ⟨579, by decide⟩ hardy_sign_0580)
    (SignSpan.single ⟨580, by decide⟩ hardy_sign_0581))))))

end Fujii.SharpnessFine.PairBounds
