import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0422
import HardyBatch.Row0423
import HardyBatch.Row0424
import HardyBatch.Row0425
import HardyBatch.Row0426
import HardyBatch.Row0427
import HardyBatch.Row0428
import HardyBatch.Row0429
import HardyBatch.Row0430
import HardyBatch.Row0431
import HardyBatch.Row0432
import HardyBatch.Row0433
import HardyBatch.Row0434
import HardyBatch.Row0435
import HardyBatch.Row0436
import HardyBatch.Row0437
import HardyBatch.Row0438
import HardyBatch.Row0439
import HardyBatch.Row0440
import HardyBatch.Row0441
import HardyBatch.Row0442
import HardyBatch.Row0443
import HardyBatch.Row0444
import HardyBatch.Row0445
import HardyBatch.Row0446
import HardyBatch.Row0447
import HardyBatch.Row0448
import HardyBatch.Row0449
import HardyBatch.Row0450
import HardyBatch.Row0451
import HardyBatch.Row0452
import HardyBatch.Row0453

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0422_0453 : SignSpan 421 453 :=
  (@SignSpan.join 421 437 453
    (@SignSpan.join 421 429 437
    (@SignSpan.join 421 425 429
    (@SignSpan.join 421 423 425
    (@SignSpan.join 421 422 423
    (SignSpan.single ⟨421, by decide⟩ hardy_sign_0422)
    (SignSpan.single ⟨422, by decide⟩ hardy_sign_0423))
    (@SignSpan.join 423 424 425
    (SignSpan.single ⟨423, by decide⟩ hardy_sign_0424)
    (SignSpan.single ⟨424, by decide⟩ hardy_sign_0425)))
    (@SignSpan.join 425 427 429
    (@SignSpan.join 425 426 427
    (SignSpan.single ⟨425, by decide⟩ hardy_sign_0426)
    (SignSpan.single ⟨426, by decide⟩ hardy_sign_0427))
    (@SignSpan.join 427 428 429
    (SignSpan.single ⟨427, by decide⟩ hardy_sign_0428)
    (SignSpan.single ⟨428, by decide⟩ hardy_sign_0429))))
    (@SignSpan.join 429 433 437
    (@SignSpan.join 429 431 433
    (@SignSpan.join 429 430 431
    (SignSpan.single ⟨429, by decide⟩ hardy_sign_0430)
    (SignSpan.single ⟨430, by decide⟩ hardy_sign_0431))
    (@SignSpan.join 431 432 433
    (SignSpan.single ⟨431, by decide⟩ hardy_sign_0432)
    (SignSpan.single ⟨432, by decide⟩ hardy_sign_0433)))
    (@SignSpan.join 433 435 437
    (@SignSpan.join 433 434 435
    (SignSpan.single ⟨433, by decide⟩ hardy_sign_0434)
    (SignSpan.single ⟨434, by decide⟩ hardy_sign_0435))
    (@SignSpan.join 435 436 437
    (SignSpan.single ⟨435, by decide⟩ hardy_sign_0436)
    (SignSpan.single ⟨436, by decide⟩ hardy_sign_0437)))))
    (@SignSpan.join 437 445 453
    (@SignSpan.join 437 441 445
    (@SignSpan.join 437 439 441
    (@SignSpan.join 437 438 439
    (SignSpan.single ⟨437, by decide⟩ hardy_sign_0438)
    (SignSpan.single ⟨438, by decide⟩ hardy_sign_0439))
    (@SignSpan.join 439 440 441
    (SignSpan.single ⟨439, by decide⟩ hardy_sign_0440)
    (SignSpan.single ⟨440, by decide⟩ hardy_sign_0441)))
    (@SignSpan.join 441 443 445
    (@SignSpan.join 441 442 443
    (SignSpan.single ⟨441, by decide⟩ hardy_sign_0442)
    (SignSpan.single ⟨442, by decide⟩ hardy_sign_0443))
    (@SignSpan.join 443 444 445
    (SignSpan.single ⟨443, by decide⟩ hardy_sign_0444)
    (SignSpan.single ⟨444, by decide⟩ hardy_sign_0445))))
    (@SignSpan.join 445 449 453
    (@SignSpan.join 445 447 449
    (@SignSpan.join 445 446 447
    (SignSpan.single ⟨445, by decide⟩ hardy_sign_0446)
    (SignSpan.single ⟨446, by decide⟩ hardy_sign_0447))
    (@SignSpan.join 447 448 449
    (SignSpan.single ⟨447, by decide⟩ hardy_sign_0448)
    (SignSpan.single ⟨448, by decide⟩ hardy_sign_0449)))
    (@SignSpan.join 449 451 453
    (@SignSpan.join 449 450 451
    (SignSpan.single ⟨449, by decide⟩ hardy_sign_0450)
    (SignSpan.single ⟨450, by decide⟩ hardy_sign_0451))
    (@SignSpan.join 451 452 453
    (SignSpan.single ⟨451, by decide⟩ hardy_sign_0452)
    (SignSpan.single ⟨452, by decide⟩ hardy_sign_0453))))))

end Fujii.SharpnessFine.PairBounds
