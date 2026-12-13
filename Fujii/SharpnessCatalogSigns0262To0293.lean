import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0262
import HardyBatch.Row0263
import HardyBatch.Row0264
import HardyBatch.Row0265
import HardyBatch.Row0266
import HardyBatch.Row0267
import HardyBatch.Row0268
import HardyBatch.Row0269
import HardyBatch.Row0270
import HardyBatch.Row0271
import HardyBatch.Row0272
import HardyBatch.Row0273
import HardyBatch.Row0274
import HardyBatch.Row0275
import HardyBatch.Row0276
import HardyBatch.Row0277
import HardyBatch.Row0278
import HardyBatch.Row0279
import HardyBatch.Row0280
import HardyBatch.Row0281
import HardyBatch.Row0282
import HardyBatch.Row0283
import HardyBatch.Row0284
import HardyBatch.Row0285
import HardyBatch.Row0286
import HardyBatch.Row0287
import HardyBatch.Row0288
import HardyBatch.Row0289
import HardyBatch.Row0290
import HardyBatch.Row0291
import HardyBatch.Row0292
import HardyBatch.Row0293

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0262_0293 : SignSpan 261 293 :=
  (@SignSpan.join 261 277 293
    (@SignSpan.join 261 269 277
    (@SignSpan.join 261 265 269
    (@SignSpan.join 261 263 265
    (@SignSpan.join 261 262 263
    (SignSpan.single ⟨261, by decide⟩ hardy_sign_0262)
    (SignSpan.single ⟨262, by decide⟩ hardy_sign_0263))
    (@SignSpan.join 263 264 265
    (SignSpan.single ⟨263, by decide⟩ hardy_sign_0264)
    (SignSpan.single ⟨264, by decide⟩ hardy_sign_0265)))
    (@SignSpan.join 265 267 269
    (@SignSpan.join 265 266 267
    (SignSpan.single ⟨265, by decide⟩ hardy_sign_0266)
    (SignSpan.single ⟨266, by decide⟩ hardy_sign_0267))
    (@SignSpan.join 267 268 269
    (SignSpan.single ⟨267, by decide⟩ hardy_sign_0268)
    (SignSpan.single ⟨268, by decide⟩ hardy_sign_0269))))
    (@SignSpan.join 269 273 277
    (@SignSpan.join 269 271 273
    (@SignSpan.join 269 270 271
    (SignSpan.single ⟨269, by decide⟩ hardy_sign_0270)
    (SignSpan.single ⟨270, by decide⟩ hardy_sign_0271))
    (@SignSpan.join 271 272 273
    (SignSpan.single ⟨271, by decide⟩ hardy_sign_0272)
    (SignSpan.single ⟨272, by decide⟩ hardy_sign_0273)))
    (@SignSpan.join 273 275 277
    (@SignSpan.join 273 274 275
    (SignSpan.single ⟨273, by decide⟩ hardy_sign_0274)
    (SignSpan.single ⟨274, by decide⟩ hardy_sign_0275))
    (@SignSpan.join 275 276 277
    (SignSpan.single ⟨275, by decide⟩ hardy_sign_0276)
    (SignSpan.single ⟨276, by decide⟩ hardy_sign_0277)))))
    (@SignSpan.join 277 285 293
    (@SignSpan.join 277 281 285
    (@SignSpan.join 277 279 281
    (@SignSpan.join 277 278 279
    (SignSpan.single ⟨277, by decide⟩ hardy_sign_0278)
    (SignSpan.single ⟨278, by decide⟩ hardy_sign_0279))
    (@SignSpan.join 279 280 281
    (SignSpan.single ⟨279, by decide⟩ hardy_sign_0280)
    (SignSpan.single ⟨280, by decide⟩ hardy_sign_0281)))
    (@SignSpan.join 281 283 285
    (@SignSpan.join 281 282 283
    (SignSpan.single ⟨281, by decide⟩ hardy_sign_0282)
    (SignSpan.single ⟨282, by decide⟩ hardy_sign_0283))
    (@SignSpan.join 283 284 285
    (SignSpan.single ⟨283, by decide⟩ hardy_sign_0284)
    (SignSpan.single ⟨284, by decide⟩ hardy_sign_0285))))
    (@SignSpan.join 285 289 293
    (@SignSpan.join 285 287 289
    (@SignSpan.join 285 286 287
    (SignSpan.single ⟨285, by decide⟩ hardy_sign_0286)
    (SignSpan.single ⟨286, by decide⟩ hardy_sign_0287))
    (@SignSpan.join 287 288 289
    (SignSpan.single ⟨287, by decide⟩ hardy_sign_0288)
    (SignSpan.single ⟨288, by decide⟩ hardy_sign_0289)))
    (@SignSpan.join 289 291 293
    (@SignSpan.join 289 290 291
    (SignSpan.single ⟨289, by decide⟩ hardy_sign_0290)
    (SignSpan.single ⟨290, by decide⟩ hardy_sign_0291))
    (@SignSpan.join 291 292 293
    (SignSpan.single ⟨291, by decide⟩ hardy_sign_0292)
    (SignSpan.single ⟨292, by decide⟩ hardy_sign_0293))))))

end Fujii.SharpnessFine.PairBounds
