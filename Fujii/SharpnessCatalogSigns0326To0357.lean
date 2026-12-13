import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0326
import HardyBatch.Row0327
import HardyBatch.Row0328
import HardyBatch.Row0329
import HardyBatch.Row0330
import HardyBatch.Row0331
import HardyBatch.Row0332
import HardyBatch.Row0333
import HardyBatch.Row0334
import HardyBatch.Row0335
import HardyBatch.Row0336
import HardyBatch.Row0337
import HardyBatch.Row0338
import HardyBatch.Row0339
import HardyBatch.Row0340
import HardyBatch.Row0341
import HardyBatch.Row0342
import HardyBatch.Row0343
import HardyBatch.Row0344
import HardyBatch.Row0345
import HardyBatch.Row0346
import HardyBatch.Row0347
import HardyBatch.Row0348
import HardyBatch.Row0349
import HardyBatch.Row0350
import HardyBatch.Row0351
import HardyBatch.Row0352
import HardyBatch.Row0353
import HardyBatch.Row0354
import HardyBatch.Row0355
import HardyBatch.Row0356
import HardyBatch.Row0357

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0326_0357 : SignSpan 325 357 :=
  (@SignSpan.join 325 341 357
    (@SignSpan.join 325 333 341
    (@SignSpan.join 325 329 333
    (@SignSpan.join 325 327 329
    (@SignSpan.join 325 326 327
    (SignSpan.single ⟨325, by decide⟩ hardy_sign_0326)
    (SignSpan.single ⟨326, by decide⟩ hardy_sign_0327))
    (@SignSpan.join 327 328 329
    (SignSpan.single ⟨327, by decide⟩ hardy_sign_0328)
    (SignSpan.single ⟨328, by decide⟩ hardy_sign_0329)))
    (@SignSpan.join 329 331 333
    (@SignSpan.join 329 330 331
    (SignSpan.single ⟨329, by decide⟩ hardy_sign_0330)
    (SignSpan.single ⟨330, by decide⟩ hardy_sign_0331))
    (@SignSpan.join 331 332 333
    (SignSpan.single ⟨331, by decide⟩ hardy_sign_0332)
    (SignSpan.single ⟨332, by decide⟩ hardy_sign_0333))))
    (@SignSpan.join 333 337 341
    (@SignSpan.join 333 335 337
    (@SignSpan.join 333 334 335
    (SignSpan.single ⟨333, by decide⟩ hardy_sign_0334)
    (SignSpan.single ⟨334, by decide⟩ hardy_sign_0335))
    (@SignSpan.join 335 336 337
    (SignSpan.single ⟨335, by decide⟩ hardy_sign_0336)
    (SignSpan.single ⟨336, by decide⟩ hardy_sign_0337)))
    (@SignSpan.join 337 339 341
    (@SignSpan.join 337 338 339
    (SignSpan.single ⟨337, by decide⟩ hardy_sign_0338)
    (SignSpan.single ⟨338, by decide⟩ hardy_sign_0339))
    (@SignSpan.join 339 340 341
    (SignSpan.single ⟨339, by decide⟩ hardy_sign_0340)
    (SignSpan.single ⟨340, by decide⟩ hardy_sign_0341)))))
    (@SignSpan.join 341 349 357
    (@SignSpan.join 341 345 349
    (@SignSpan.join 341 343 345
    (@SignSpan.join 341 342 343
    (SignSpan.single ⟨341, by decide⟩ hardy_sign_0342)
    (SignSpan.single ⟨342, by decide⟩ hardy_sign_0343))
    (@SignSpan.join 343 344 345
    (SignSpan.single ⟨343, by decide⟩ hardy_sign_0344)
    (SignSpan.single ⟨344, by decide⟩ hardy_sign_0345)))
    (@SignSpan.join 345 347 349
    (@SignSpan.join 345 346 347
    (SignSpan.single ⟨345, by decide⟩ hardy_sign_0346)
    (SignSpan.single ⟨346, by decide⟩ hardy_sign_0347))
    (@SignSpan.join 347 348 349
    (SignSpan.single ⟨347, by decide⟩ hardy_sign_0348)
    (SignSpan.single ⟨348, by decide⟩ hardy_sign_0349))))
    (@SignSpan.join 349 353 357
    (@SignSpan.join 349 351 353
    (@SignSpan.join 349 350 351
    (SignSpan.single ⟨349, by decide⟩ hardy_sign_0350)
    (SignSpan.single ⟨350, by decide⟩ hardy_sign_0351))
    (@SignSpan.join 351 352 353
    (SignSpan.single ⟨351, by decide⟩ hardy_sign_0352)
    (SignSpan.single ⟨352, by decide⟩ hardy_sign_0353)))
    (@SignSpan.join 353 355 357
    (@SignSpan.join 353 354 355
    (SignSpan.single ⟨353, by decide⟩ hardy_sign_0354)
    (SignSpan.single ⟨354, by decide⟩ hardy_sign_0355))
    (@SignSpan.join 355 356 357
    (SignSpan.single ⟨355, by decide⟩ hardy_sign_0356)
    (SignSpan.single ⟨356, by decide⟩ hardy_sign_0357))))))

end Fujii.SharpnessFine.PairBounds
