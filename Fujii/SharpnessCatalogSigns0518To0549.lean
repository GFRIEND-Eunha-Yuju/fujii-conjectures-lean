import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0518
import HardyBatch.Row0519
import HardyBatch.Row0520
import HardyBatch.Row0521
import HardyBatch.Row0522
import HardyBatch.Row0523
import HardyBatch.Row0524
import HardyBatch.Row0525
import HardyBatch.Row0526
import HardyBatch.Row0527
import HardyBatch.Row0528
import HardyBatch.Row0529
import HardyBatch.Row0530
import HardyBatch.Row0531
import HardyBatch.Row0532
import HardyBatch.Row0533
import HardyBatch.Row0534
import HardyBatch.Row0535
import HardyBatch.Row0536
import HardyBatch.Row0537
import HardyBatch.Row0538
import HardyBatch.Row0539
import HardyBatch.Row0540
import HardyBatch.Row0541
import HardyBatch.Row0542
import HardyBatch.Row0543
import HardyBatch.Row0544
import HardyBatch.Row0545
import HardyBatch.Row0546
import HardyBatch.Row0547
import HardyBatch.Row0548
import HardyBatch.Row0549

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0518_0549 : SignSpan 517 549 :=
  (@SignSpan.join 517 533 549
    (@SignSpan.join 517 525 533
    (@SignSpan.join 517 521 525
    (@SignSpan.join 517 519 521
    (@SignSpan.join 517 518 519
    (SignSpan.single ⟨517, by decide⟩ hardy_sign_0518)
    (SignSpan.single ⟨518, by decide⟩ hardy_sign_0519))
    (@SignSpan.join 519 520 521
    (SignSpan.single ⟨519, by decide⟩ hardy_sign_0520)
    (SignSpan.single ⟨520, by decide⟩ hardy_sign_0521)))
    (@SignSpan.join 521 523 525
    (@SignSpan.join 521 522 523
    (SignSpan.single ⟨521, by decide⟩ hardy_sign_0522)
    (SignSpan.single ⟨522, by decide⟩ hardy_sign_0523))
    (@SignSpan.join 523 524 525
    (SignSpan.single ⟨523, by decide⟩ hardy_sign_0524)
    (SignSpan.single ⟨524, by decide⟩ hardy_sign_0525))))
    (@SignSpan.join 525 529 533
    (@SignSpan.join 525 527 529
    (@SignSpan.join 525 526 527
    (SignSpan.single ⟨525, by decide⟩ hardy_sign_0526)
    (SignSpan.single ⟨526, by decide⟩ hardy_sign_0527))
    (@SignSpan.join 527 528 529
    (SignSpan.single ⟨527, by decide⟩ hardy_sign_0528)
    (SignSpan.single ⟨528, by decide⟩ hardy_sign_0529)))
    (@SignSpan.join 529 531 533
    (@SignSpan.join 529 530 531
    (SignSpan.single ⟨529, by decide⟩ hardy_sign_0530)
    (SignSpan.single ⟨530, by decide⟩ hardy_sign_0531))
    (@SignSpan.join 531 532 533
    (SignSpan.single ⟨531, by decide⟩ hardy_sign_0532)
    (SignSpan.single ⟨532, by decide⟩ hardy_sign_0533)))))
    (@SignSpan.join 533 541 549
    (@SignSpan.join 533 537 541
    (@SignSpan.join 533 535 537
    (@SignSpan.join 533 534 535
    (SignSpan.single ⟨533, by decide⟩ hardy_sign_0534)
    (SignSpan.single ⟨534, by decide⟩ hardy_sign_0535))
    (@SignSpan.join 535 536 537
    (SignSpan.single ⟨535, by decide⟩ hardy_sign_0536)
    (SignSpan.single ⟨536, by decide⟩ hardy_sign_0537)))
    (@SignSpan.join 537 539 541
    (@SignSpan.join 537 538 539
    (SignSpan.single ⟨537, by decide⟩ hardy_sign_0538)
    (SignSpan.single ⟨538, by decide⟩ hardy_sign_0539))
    (@SignSpan.join 539 540 541
    (SignSpan.single ⟨539, by decide⟩ hardy_sign_0540)
    (SignSpan.single ⟨540, by decide⟩ hardy_sign_0541))))
    (@SignSpan.join 541 545 549
    (@SignSpan.join 541 543 545
    (@SignSpan.join 541 542 543
    (SignSpan.single ⟨541, by decide⟩ hardy_sign_0542)
    (SignSpan.single ⟨542, by decide⟩ hardy_sign_0543))
    (@SignSpan.join 543 544 545
    (SignSpan.single ⟨543, by decide⟩ hardy_sign_0544)
    (SignSpan.single ⟨544, by decide⟩ hardy_sign_0545)))
    (@SignSpan.join 545 547 549
    (@SignSpan.join 545 546 547
    (SignSpan.single ⟨545, by decide⟩ hardy_sign_0546)
    (SignSpan.single ⟨546, by decide⟩ hardy_sign_0547))
    (@SignSpan.join 547 548 549
    (SignSpan.single ⟨547, by decide⟩ hardy_sign_0548)
    (SignSpan.single ⟨548, by decide⟩ hardy_sign_0549))))))

end Fujii.SharpnessFine.PairBounds
