import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0294
import HardyBatch.Row0295
import HardyBatch.Row0296
import HardyBatch.Row0297
import HardyBatch.Row0298
import HardyBatch.Row0299
import HardyBatch.Row0300
import HardyBatch.Row0301
import HardyBatch.Row0302
import HardyBatch.Row0303
import HardyBatch.Row0304
import HardyBatch.Row0305
import HardyBatch.Row0306
import HardyBatch.Row0307
import HardyBatch.Row0308
import HardyBatch.Row0309
import HardyBatch.Row0310
import HardyBatch.Row0311
import HardyBatch.Row0312
import HardyBatch.Row0313
import HardyBatch.Row0314
import HardyBatch.Row0315
import HardyBatch.Row0316
import HardyBatch.Row0317
import HardyBatch.Row0318
import HardyBatch.Row0319
import HardyBatch.Row0320
import HardyBatch.Row0321
import HardyBatch.Row0322
import HardyBatch.Row0323
import HardyBatch.Row0324
import HardyBatch.Row0325

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0294_0325 : SignSpan 293 325 :=
  (@SignSpan.join 293 309 325
    (@SignSpan.join 293 301 309
    (@SignSpan.join 293 297 301
    (@SignSpan.join 293 295 297
    (@SignSpan.join 293 294 295
    (SignSpan.single ⟨293, by decide⟩ hardy_sign_0294)
    (SignSpan.single ⟨294, by decide⟩ hardy_sign_0295))
    (@SignSpan.join 295 296 297
    (SignSpan.single ⟨295, by decide⟩ hardy_sign_0296)
    (SignSpan.single ⟨296, by decide⟩ hardy_sign_0297)))
    (@SignSpan.join 297 299 301
    (@SignSpan.join 297 298 299
    (SignSpan.single ⟨297, by decide⟩ hardy_sign_0298)
    (SignSpan.single ⟨298, by decide⟩ hardy_sign_0299))
    (@SignSpan.join 299 300 301
    (SignSpan.single ⟨299, by decide⟩ hardy_sign_0300)
    (SignSpan.single ⟨300, by decide⟩ hardy_sign_0301))))
    (@SignSpan.join 301 305 309
    (@SignSpan.join 301 303 305
    (@SignSpan.join 301 302 303
    (SignSpan.single ⟨301, by decide⟩ hardy_sign_0302)
    (SignSpan.single ⟨302, by decide⟩ hardy_sign_0303))
    (@SignSpan.join 303 304 305
    (SignSpan.single ⟨303, by decide⟩ hardy_sign_0304)
    (SignSpan.single ⟨304, by decide⟩ hardy_sign_0305)))
    (@SignSpan.join 305 307 309
    (@SignSpan.join 305 306 307
    (SignSpan.single ⟨305, by decide⟩ hardy_sign_0306)
    (SignSpan.single ⟨306, by decide⟩ hardy_sign_0307))
    (@SignSpan.join 307 308 309
    (SignSpan.single ⟨307, by decide⟩ hardy_sign_0308)
    (SignSpan.single ⟨308, by decide⟩ hardy_sign_0309)))))
    (@SignSpan.join 309 317 325
    (@SignSpan.join 309 313 317
    (@SignSpan.join 309 311 313
    (@SignSpan.join 309 310 311
    (SignSpan.single ⟨309, by decide⟩ hardy_sign_0310)
    (SignSpan.single ⟨310, by decide⟩ hardy_sign_0311))
    (@SignSpan.join 311 312 313
    (SignSpan.single ⟨311, by decide⟩ hardy_sign_0312)
    (SignSpan.single ⟨312, by decide⟩ hardy_sign_0313)))
    (@SignSpan.join 313 315 317
    (@SignSpan.join 313 314 315
    (SignSpan.single ⟨313, by decide⟩ hardy_sign_0314)
    (SignSpan.single ⟨314, by decide⟩ hardy_sign_0315))
    (@SignSpan.join 315 316 317
    (SignSpan.single ⟨315, by decide⟩ hardy_sign_0316)
    (SignSpan.single ⟨316, by decide⟩ hardy_sign_0317))))
    (@SignSpan.join 317 321 325
    (@SignSpan.join 317 319 321
    (@SignSpan.join 317 318 319
    (SignSpan.single ⟨317, by decide⟩ hardy_sign_0318)
    (SignSpan.single ⟨318, by decide⟩ hardy_sign_0319))
    (@SignSpan.join 319 320 321
    (SignSpan.single ⟨319, by decide⟩ hardy_sign_0320)
    (SignSpan.single ⟨320, by decide⟩ hardy_sign_0321)))
    (@SignSpan.join 321 323 325
    (@SignSpan.join 321 322 323
    (SignSpan.single ⟨321, by decide⟩ hardy_sign_0322)
    (SignSpan.single ⟨322, by decide⟩ hardy_sign_0323))
    (@SignSpan.join 323 324 325
    (SignSpan.single ⟨323, by decide⟩ hardy_sign_0324)
    (SignSpan.single ⟨324, by decide⟩ hardy_sign_0325))))))

end Fujii.SharpnessFine.PairBounds
