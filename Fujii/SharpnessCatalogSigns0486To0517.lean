import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0486
import HardyBatch.Row0487
import HardyBatch.Row0488
import HardyBatch.Row0489
import HardyBatch.Row0490
import HardyBatch.Row0491
import HardyBatch.Row0492
import HardyBatch.Row0493
import HardyBatch.Row0494
import HardyBatch.Row0495
import HardyBatch.Row0496
import HardyBatch.Row0497
import HardyBatch.Row0498
import HardyBatch.Row0499
import HardyBatch.Row0500
import HardyBatch.Row0501
import HardyBatch.Row0502
import HardyBatch.Row0503
import HardyBatch.Row0504
import HardyBatch.Row0505
import HardyBatch.Row0506
import HardyBatch.Row0507
import HardyBatch.Row0508
import HardyBatch.Row0509
import HardyBatch.Row0510
import HardyBatch.Row0511
import HardyBatch.Row0512
import HardyBatch.Row0513
import HardyBatch.Row0514
import HardyBatch.Row0515
import HardyBatch.Row0516
import HardyBatch.Row0517

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0486_0517 : SignSpan 485 517 :=
  (@SignSpan.join 485 501 517
    (@SignSpan.join 485 493 501
    (@SignSpan.join 485 489 493
    (@SignSpan.join 485 487 489
    (@SignSpan.join 485 486 487
    (SignSpan.single ⟨485, by decide⟩ hardy_sign_0486)
    (SignSpan.single ⟨486, by decide⟩ hardy_sign_0487))
    (@SignSpan.join 487 488 489
    (SignSpan.single ⟨487, by decide⟩ hardy_sign_0488)
    (SignSpan.single ⟨488, by decide⟩ hardy_sign_0489)))
    (@SignSpan.join 489 491 493
    (@SignSpan.join 489 490 491
    (SignSpan.single ⟨489, by decide⟩ hardy_sign_0490)
    (SignSpan.single ⟨490, by decide⟩ hardy_sign_0491))
    (@SignSpan.join 491 492 493
    (SignSpan.single ⟨491, by decide⟩ hardy_sign_0492)
    (SignSpan.single ⟨492, by decide⟩ hardy_sign_0493))))
    (@SignSpan.join 493 497 501
    (@SignSpan.join 493 495 497
    (@SignSpan.join 493 494 495
    (SignSpan.single ⟨493, by decide⟩ hardy_sign_0494)
    (SignSpan.single ⟨494, by decide⟩ hardy_sign_0495))
    (@SignSpan.join 495 496 497
    (SignSpan.single ⟨495, by decide⟩ hardy_sign_0496)
    (SignSpan.single ⟨496, by decide⟩ hardy_sign_0497)))
    (@SignSpan.join 497 499 501
    (@SignSpan.join 497 498 499
    (SignSpan.single ⟨497, by decide⟩ hardy_sign_0498)
    (SignSpan.single ⟨498, by decide⟩ hardy_sign_0499))
    (@SignSpan.join 499 500 501
    (SignSpan.single ⟨499, by decide⟩ hardy_sign_0500)
    (SignSpan.single ⟨500, by decide⟩ hardy_sign_0501)))))
    (@SignSpan.join 501 509 517
    (@SignSpan.join 501 505 509
    (@SignSpan.join 501 503 505
    (@SignSpan.join 501 502 503
    (SignSpan.single ⟨501, by decide⟩ hardy_sign_0502)
    (SignSpan.single ⟨502, by decide⟩ hardy_sign_0503))
    (@SignSpan.join 503 504 505
    (SignSpan.single ⟨503, by decide⟩ hardy_sign_0504)
    (SignSpan.single ⟨504, by decide⟩ hardy_sign_0505)))
    (@SignSpan.join 505 507 509
    (@SignSpan.join 505 506 507
    (SignSpan.single ⟨505, by decide⟩ hardy_sign_0506)
    (SignSpan.single ⟨506, by decide⟩ hardy_sign_0507))
    (@SignSpan.join 507 508 509
    (SignSpan.single ⟨507, by decide⟩ hardy_sign_0508)
    (SignSpan.single ⟨508, by decide⟩ hardy_sign_0509))))
    (@SignSpan.join 509 513 517
    (@SignSpan.join 509 511 513
    (@SignSpan.join 509 510 511
    (SignSpan.single ⟨509, by decide⟩ hardy_sign_0510)
    (SignSpan.single ⟨510, by decide⟩ hardy_sign_0511))
    (@SignSpan.join 511 512 513
    (SignSpan.single ⟨511, by decide⟩ hardy_sign_0512)
    (SignSpan.single ⟨512, by decide⟩ hardy_sign_0513)))
    (@SignSpan.join 513 515 517
    (@SignSpan.join 513 514 515
    (SignSpan.single ⟨513, by decide⟩ hardy_sign_0514)
    (SignSpan.single ⟨514, by decide⟩ hardy_sign_0515))
    (@SignSpan.join 515 516 517
    (SignSpan.single ⟨515, by decide⟩ hardy_sign_0516)
    (SignSpan.single ⟨516, by decide⟩ hardy_sign_0517))))))

end Fujii.SharpnessFine.PairBounds
