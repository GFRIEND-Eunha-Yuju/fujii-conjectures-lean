import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0390
import HardyBatch.Row0391
import HardyBatch.Row0392
import HardyBatch.Row0393
import HardyBatch.Row0394
import HardyBatch.Row0395
import HardyBatch.Row0396
import HardyBatch.Row0397
import HardyBatch.Row0398
import HardyBatch.Row0399
import HardyBatch.Row0400
import HardyBatch.Row0401
import HardyBatch.Row0402
import HardyBatch.Row0403
import HardyBatch.Row0404
import HardyBatch.Row0405
import HardyBatch.Row0406
import HardyBatch.Row0407
import HardyBatch.Row0408
import HardyBatch.Row0409
import HardyBatch.Row0410
import HardyBatch.Row0411
import HardyBatch.Row0412
import HardyBatch.Row0413
import HardyBatch.Row0414
import HardyBatch.Row0415
import HardyBatch.Row0416
import HardyBatch.Row0417
import HardyBatch.Row0418
import HardyBatch.Row0419
import HardyBatch.Row0420
import HardyBatch.Row0421

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0390_0421 : SignSpan 389 421 :=
  (@SignSpan.join 389 405 421
    (@SignSpan.join 389 397 405
    (@SignSpan.join 389 393 397
    (@SignSpan.join 389 391 393
    (@SignSpan.join 389 390 391
    (SignSpan.single ⟨389, by decide⟩ hardy_sign_0390)
    (SignSpan.single ⟨390, by decide⟩ hardy_sign_0391))
    (@SignSpan.join 391 392 393
    (SignSpan.single ⟨391, by decide⟩ hardy_sign_0392)
    (SignSpan.single ⟨392, by decide⟩ hardy_sign_0393)))
    (@SignSpan.join 393 395 397
    (@SignSpan.join 393 394 395
    (SignSpan.single ⟨393, by decide⟩ hardy_sign_0394)
    (SignSpan.single ⟨394, by decide⟩ hardy_sign_0395))
    (@SignSpan.join 395 396 397
    (SignSpan.single ⟨395, by decide⟩ hardy_sign_0396)
    (SignSpan.single ⟨396, by decide⟩ hardy_sign_0397))))
    (@SignSpan.join 397 401 405
    (@SignSpan.join 397 399 401
    (@SignSpan.join 397 398 399
    (SignSpan.single ⟨397, by decide⟩ hardy_sign_0398)
    (SignSpan.single ⟨398, by decide⟩ hardy_sign_0399))
    (@SignSpan.join 399 400 401
    (SignSpan.single ⟨399, by decide⟩ hardy_sign_0400)
    (SignSpan.single ⟨400, by decide⟩ hardy_sign_0401)))
    (@SignSpan.join 401 403 405
    (@SignSpan.join 401 402 403
    (SignSpan.single ⟨401, by decide⟩ hardy_sign_0402)
    (SignSpan.single ⟨402, by decide⟩ hardy_sign_0403))
    (@SignSpan.join 403 404 405
    (SignSpan.single ⟨403, by decide⟩ hardy_sign_0404)
    (SignSpan.single ⟨404, by decide⟩ hardy_sign_0405)))))
    (@SignSpan.join 405 413 421
    (@SignSpan.join 405 409 413
    (@SignSpan.join 405 407 409
    (@SignSpan.join 405 406 407
    (SignSpan.single ⟨405, by decide⟩ hardy_sign_0406)
    (SignSpan.single ⟨406, by decide⟩ hardy_sign_0407))
    (@SignSpan.join 407 408 409
    (SignSpan.single ⟨407, by decide⟩ hardy_sign_0408)
    (SignSpan.single ⟨408, by decide⟩ hardy_sign_0409)))
    (@SignSpan.join 409 411 413
    (@SignSpan.join 409 410 411
    (SignSpan.single ⟨409, by decide⟩ hardy_sign_0410)
    (SignSpan.single ⟨410, by decide⟩ hardy_sign_0411))
    (@SignSpan.join 411 412 413
    (SignSpan.single ⟨411, by decide⟩ hardy_sign_0412)
    (SignSpan.single ⟨412, by decide⟩ hardy_sign_0413))))
    (@SignSpan.join 413 417 421
    (@SignSpan.join 413 415 417
    (@SignSpan.join 413 414 415
    (SignSpan.single ⟨413, by decide⟩ hardy_sign_0414)
    (SignSpan.single ⟨414, by decide⟩ hardy_sign_0415))
    (@SignSpan.join 415 416 417
    (SignSpan.single ⟨415, by decide⟩ hardy_sign_0416)
    (SignSpan.single ⟨416, by decide⟩ hardy_sign_0417)))
    (@SignSpan.join 417 419 421
    (@SignSpan.join 417 418 419
    (SignSpan.single ⟨417, by decide⟩ hardy_sign_0418)
    (SignSpan.single ⟨418, by decide⟩ hardy_sign_0419))
    (@SignSpan.join 419 420 421
    (SignSpan.single ⟨419, by decide⟩ hardy_sign_0420)
    (SignSpan.single ⟨420, by decide⟩ hardy_sign_0421))))))

end Fujii.SharpnessFine.PairBounds
