import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0230
import HardyBatch.Row0231
import HardyBatch.Row0232
import HardyBatch.Row0233
import HardyBatch.Row0234
import HardyBatch.Row0235
import HardyBatch.Row0236
import HardyBatch.Row0237
import HardyBatch.Row0238
import HardyBatch.Row0239
import HardyBatch.Row0240
import HardyBatch.Row0241
import HardyBatch.Row0242
import HardyBatch.Row0243
import HardyBatch.Row0244
import HardyBatch.Row0245
import HardyBatch.Row0246
import HardyBatch.Row0247
import HardyBatch.Row0248
import HardyBatch.Row0249
import HardyBatch.Row0250
import HardyBatch.Row0251
import HardyBatch.Row0252
import HardyBatch.Row0253
import HardyBatch.Row0254
import HardyBatch.Row0255
import HardyBatch.Row0256
import HardyBatch.Row0257
import HardyBatch.Row0258
import HardyBatch.Row0259
import HardyBatch.Row0260
import HardyBatch.Row0261

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0230_0261 : SignSpan 229 261 :=
  (@SignSpan.join 229 245 261
    (@SignSpan.join 229 237 245
    (@SignSpan.join 229 233 237
    (@SignSpan.join 229 231 233
    (@SignSpan.join 229 230 231
    (SignSpan.single ⟨229, by decide⟩ hardy_sign_0230)
    (SignSpan.single ⟨230, by decide⟩ hardy_sign_0231))
    (@SignSpan.join 231 232 233
    (SignSpan.single ⟨231, by decide⟩ hardy_sign_0232)
    (SignSpan.single ⟨232, by decide⟩ hardy_sign_0233)))
    (@SignSpan.join 233 235 237
    (@SignSpan.join 233 234 235
    (SignSpan.single ⟨233, by decide⟩ hardy_sign_0234)
    (SignSpan.single ⟨234, by decide⟩ hardy_sign_0235))
    (@SignSpan.join 235 236 237
    (SignSpan.single ⟨235, by decide⟩ hardy_sign_0236)
    (SignSpan.single ⟨236, by decide⟩ hardy_sign_0237))))
    (@SignSpan.join 237 241 245
    (@SignSpan.join 237 239 241
    (@SignSpan.join 237 238 239
    (SignSpan.single ⟨237, by decide⟩ hardy_sign_0238)
    (SignSpan.single ⟨238, by decide⟩ hardy_sign_0239))
    (@SignSpan.join 239 240 241
    (SignSpan.single ⟨239, by decide⟩ hardy_sign_0240)
    (SignSpan.single ⟨240, by decide⟩ hardy_sign_0241)))
    (@SignSpan.join 241 243 245
    (@SignSpan.join 241 242 243
    (SignSpan.single ⟨241, by decide⟩ hardy_sign_0242)
    (SignSpan.single ⟨242, by decide⟩ hardy_sign_0243))
    (@SignSpan.join 243 244 245
    (SignSpan.single ⟨243, by decide⟩ hardy_sign_0244)
    (SignSpan.single ⟨244, by decide⟩ hardy_sign_0245)))))
    (@SignSpan.join 245 253 261
    (@SignSpan.join 245 249 253
    (@SignSpan.join 245 247 249
    (@SignSpan.join 245 246 247
    (SignSpan.single ⟨245, by decide⟩ hardy_sign_0246)
    (SignSpan.single ⟨246, by decide⟩ hardy_sign_0247))
    (@SignSpan.join 247 248 249
    (SignSpan.single ⟨247, by decide⟩ hardy_sign_0248)
    (SignSpan.single ⟨248, by decide⟩ hardy_sign_0249)))
    (@SignSpan.join 249 251 253
    (@SignSpan.join 249 250 251
    (SignSpan.single ⟨249, by decide⟩ hardy_sign_0250)
    (SignSpan.single ⟨250, by decide⟩ hardy_sign_0251))
    (@SignSpan.join 251 252 253
    (SignSpan.single ⟨251, by decide⟩ hardy_sign_0252)
    (SignSpan.single ⟨252, by decide⟩ hardy_sign_0253))))
    (@SignSpan.join 253 257 261
    (@SignSpan.join 253 255 257
    (@SignSpan.join 253 254 255
    (SignSpan.single ⟨253, by decide⟩ hardy_sign_0254)
    (SignSpan.single ⟨254, by decide⟩ hardy_sign_0255))
    (@SignSpan.join 255 256 257
    (SignSpan.single ⟨255, by decide⟩ hardy_sign_0256)
    (SignSpan.single ⟨256, by decide⟩ hardy_sign_0257)))
    (@SignSpan.join 257 259 261
    (@SignSpan.join 257 258 259
    (SignSpan.single ⟨257, by decide⟩ hardy_sign_0258)
    (SignSpan.single ⟨258, by decide⟩ hardy_sign_0259))
    (@SignSpan.join 259 260 261
    (SignSpan.single ⟨259, by decide⟩ hardy_sign_0260)
    (SignSpan.single ⟨260, by decide⟩ hardy_sign_0261))))))

end Fujii.SharpnessFine.PairBounds
