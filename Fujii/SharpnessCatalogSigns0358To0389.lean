import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0358
import HardyBatch.Row0359
import HardyBatch.Row0360
import HardyBatch.Row0361
import HardyBatch.Row0362
import HardyBatch.Row0363
import HardyBatch.Row0364
import HardyBatch.Row0365
import HardyBatch.Row0366
import HardyBatch.Row0367
import HardyBatch.Row0368
import HardyBatch.Row0369
import HardyBatch.Row0370
import HardyBatch.Row0371
import HardyBatch.Row0372
import HardyBatch.Row0373
import HardyBatch.Row0374
import HardyBatch.Row0375
import HardyBatch.Row0376
import HardyBatch.Row0377
import HardyBatch.Row0378
import HardyBatch.Row0379
import HardyBatch.Row0380
import HardyBatch.Row0381
import HardyBatch.Row0382
import HardyBatch.Row0383
import HardyBatch.Row0384
import HardyBatch.Row0385
import HardyBatch.Row0386
import HardyBatch.Row0387
import HardyBatch.Row0388
import HardyBatch.Row0389

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0358_0389 : SignSpan 357 389 :=
  (@SignSpan.join 357 373 389
    (@SignSpan.join 357 365 373
    (@SignSpan.join 357 361 365
    (@SignSpan.join 357 359 361
    (@SignSpan.join 357 358 359
    (SignSpan.single ⟨357, by decide⟩ hardy_sign_0358)
    (SignSpan.single ⟨358, by decide⟩ hardy_sign_0359))
    (@SignSpan.join 359 360 361
    (SignSpan.single ⟨359, by decide⟩ hardy_sign_0360)
    (SignSpan.single ⟨360, by decide⟩ hardy_sign_0361)))
    (@SignSpan.join 361 363 365
    (@SignSpan.join 361 362 363
    (SignSpan.single ⟨361, by decide⟩ hardy_sign_0362)
    (SignSpan.single ⟨362, by decide⟩ hardy_sign_0363))
    (@SignSpan.join 363 364 365
    (SignSpan.single ⟨363, by decide⟩ hardy_sign_0364)
    (SignSpan.single ⟨364, by decide⟩ hardy_sign_0365))))
    (@SignSpan.join 365 369 373
    (@SignSpan.join 365 367 369
    (@SignSpan.join 365 366 367
    (SignSpan.single ⟨365, by decide⟩ hardy_sign_0366)
    (SignSpan.single ⟨366, by decide⟩ hardy_sign_0367))
    (@SignSpan.join 367 368 369
    (SignSpan.single ⟨367, by decide⟩ hardy_sign_0368)
    (SignSpan.single ⟨368, by decide⟩ hardy_sign_0369)))
    (@SignSpan.join 369 371 373
    (@SignSpan.join 369 370 371
    (SignSpan.single ⟨369, by decide⟩ hardy_sign_0370)
    (SignSpan.single ⟨370, by decide⟩ hardy_sign_0371))
    (@SignSpan.join 371 372 373
    (SignSpan.single ⟨371, by decide⟩ hardy_sign_0372)
    (SignSpan.single ⟨372, by decide⟩ hardy_sign_0373)))))
    (@SignSpan.join 373 381 389
    (@SignSpan.join 373 377 381
    (@SignSpan.join 373 375 377
    (@SignSpan.join 373 374 375
    (SignSpan.single ⟨373, by decide⟩ hardy_sign_0374)
    (SignSpan.single ⟨374, by decide⟩ hardy_sign_0375))
    (@SignSpan.join 375 376 377
    (SignSpan.single ⟨375, by decide⟩ hardy_sign_0376)
    (SignSpan.single ⟨376, by decide⟩ hardy_sign_0377)))
    (@SignSpan.join 377 379 381
    (@SignSpan.join 377 378 379
    (SignSpan.single ⟨377, by decide⟩ hardy_sign_0378)
    (SignSpan.single ⟨378, by decide⟩ hardy_sign_0379))
    (@SignSpan.join 379 380 381
    (SignSpan.single ⟨379, by decide⟩ hardy_sign_0380)
    (SignSpan.single ⟨380, by decide⟩ hardy_sign_0381))))
    (@SignSpan.join 381 385 389
    (@SignSpan.join 381 383 385
    (@SignSpan.join 381 382 383
    (SignSpan.single ⟨381, by decide⟩ hardy_sign_0382)
    (SignSpan.single ⟨382, by decide⟩ hardy_sign_0383))
    (@SignSpan.join 383 384 385
    (SignSpan.single ⟨383, by decide⟩ hardy_sign_0384)
    (SignSpan.single ⟨384, by decide⟩ hardy_sign_0385)))
    (@SignSpan.join 385 387 389
    (@SignSpan.join 385 386 387
    (SignSpan.single ⟨385, by decide⟩ hardy_sign_0386)
    (SignSpan.single ⟨386, by decide⟩ hardy_sign_0387))
    (@SignSpan.join 387 388 389
    (SignSpan.single ⟨387, by decide⟩ hardy_sign_0388)
    (SignSpan.single ⟨388, by decide⟩ hardy_sign_0389))))))

end Fujii.SharpnessFine.PairBounds
