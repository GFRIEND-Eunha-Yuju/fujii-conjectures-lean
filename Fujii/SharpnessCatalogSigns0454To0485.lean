import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0454
import HardyBatch.Row0455
import HardyBatch.Row0456
import HardyBatch.Row0457
import HardyBatch.Row0458
import HardyBatch.Row0459
import HardyBatch.Row0460
import HardyBatch.Row0461
import HardyBatch.Row0462
import HardyBatch.Row0463
import HardyBatch.Row0464
import HardyBatch.Row0465
import HardyBatch.Row0466
import HardyBatch.Row0467
import HardyBatch.Row0468
import HardyBatch.Row0469
import HardyBatch.Row0470
import HardyBatch.Row0471
import HardyBatch.Row0472
import HardyBatch.Row0473
import HardyBatch.Row0474
import HardyBatch.Row0475
import HardyBatch.Row0476
import HardyBatch.Row0477
import HardyBatch.Row0478
import HardyBatch.Row0479
import HardyBatch.Row0480
import HardyBatch.Row0481
import HardyBatch.Row0482
import HardyBatch.Row0483
import HardyBatch.Row0484
import HardyBatch.Row0485

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0454_0485 : SignSpan 453 485 :=
  (@SignSpan.join 453 469 485
    (@SignSpan.join 453 461 469
    (@SignSpan.join 453 457 461
    (@SignSpan.join 453 455 457
    (@SignSpan.join 453 454 455
    (SignSpan.single ⟨453, by decide⟩ hardy_sign_0454)
    (SignSpan.single ⟨454, by decide⟩ hardy_sign_0455))
    (@SignSpan.join 455 456 457
    (SignSpan.single ⟨455, by decide⟩ hardy_sign_0456)
    (SignSpan.single ⟨456, by decide⟩ hardy_sign_0457)))
    (@SignSpan.join 457 459 461
    (@SignSpan.join 457 458 459
    (SignSpan.single ⟨457, by decide⟩ hardy_sign_0458)
    (SignSpan.single ⟨458, by decide⟩ hardy_sign_0459))
    (@SignSpan.join 459 460 461
    (SignSpan.single ⟨459, by decide⟩ hardy_sign_0460)
    (SignSpan.single ⟨460, by decide⟩ hardy_sign_0461))))
    (@SignSpan.join 461 465 469
    (@SignSpan.join 461 463 465
    (@SignSpan.join 461 462 463
    (SignSpan.single ⟨461, by decide⟩ hardy_sign_0462)
    (SignSpan.single ⟨462, by decide⟩ hardy_sign_0463))
    (@SignSpan.join 463 464 465
    (SignSpan.single ⟨463, by decide⟩ hardy_sign_0464)
    (SignSpan.single ⟨464, by decide⟩ hardy_sign_0465)))
    (@SignSpan.join 465 467 469
    (@SignSpan.join 465 466 467
    (SignSpan.single ⟨465, by decide⟩ hardy_sign_0466)
    (SignSpan.single ⟨466, by decide⟩ hardy_sign_0467))
    (@SignSpan.join 467 468 469
    (SignSpan.single ⟨467, by decide⟩ hardy_sign_0468)
    (SignSpan.single ⟨468, by decide⟩ hardy_sign_0469)))))
    (@SignSpan.join 469 477 485
    (@SignSpan.join 469 473 477
    (@SignSpan.join 469 471 473
    (@SignSpan.join 469 470 471
    (SignSpan.single ⟨469, by decide⟩ hardy_sign_0470)
    (SignSpan.single ⟨470, by decide⟩ hardy_sign_0471))
    (@SignSpan.join 471 472 473
    (SignSpan.single ⟨471, by decide⟩ hardy_sign_0472)
    (SignSpan.single ⟨472, by decide⟩ hardy_sign_0473)))
    (@SignSpan.join 473 475 477
    (@SignSpan.join 473 474 475
    (SignSpan.single ⟨473, by decide⟩ hardy_sign_0474)
    (SignSpan.single ⟨474, by decide⟩ hardy_sign_0475))
    (@SignSpan.join 475 476 477
    (SignSpan.single ⟨475, by decide⟩ hardy_sign_0476)
    (SignSpan.single ⟨476, by decide⟩ hardy_sign_0477))))
    (@SignSpan.join 477 481 485
    (@SignSpan.join 477 479 481
    (@SignSpan.join 477 478 479
    (SignSpan.single ⟨477, by decide⟩ hardy_sign_0478)
    (SignSpan.single ⟨478, by decide⟩ hardy_sign_0479))
    (@SignSpan.join 479 480 481
    (SignSpan.single ⟨479, by decide⟩ hardy_sign_0480)
    (SignSpan.single ⟨480, by decide⟩ hardy_sign_0481)))
    (@SignSpan.join 481 483 485
    (@SignSpan.join 481 482 483
    (SignSpan.single ⟨481, by decide⟩ hardy_sign_0482)
    (SignSpan.single ⟨482, by decide⟩ hardy_sign_0483))
    (@SignSpan.join 483 484 485
    (SignSpan.single ⟨483, by decide⟩ hardy_sign_0484)
    (SignSpan.single ⟨484, by decide⟩ hardy_sign_0485))))))

end Fujii.SharpnessFine.PairBounds
