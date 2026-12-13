import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0198
import HardyBatch.Row0199
import HardyBatch.Row0200
import HardyBatch.Row0201
import HardyBatch.Row0202
import HardyBatch.Row0203
import HardyBatch.Row0204
import HardyBatch.Row0205
import HardyBatch.Row0206
import HardyBatch.Row0207
import HardyBatch.Row0208
import HardyBatch.Row0209
import HardyBatch.Row0210
import HardyBatch.Row0211
import HardyBatch.Row0212
import HardyBatch.Row0213
import HardyBatch.Row0214
import HardyBatch.Row0215
import HardyBatch.Row0216
import HardyBatch.Row0217
import HardyBatch.Row0218
import HardyBatch.Row0219
import HardyBatch.Row0220
import HardyBatch.Row0221
import HardyBatch.Row0222
import HardyBatch.Row0223
import HardyBatch.Row0224
import HardyBatch.Row0225
import HardyBatch.Row0226
import HardyBatch.Row0227
import HardyBatch.Row0228
import HardyBatch.Row0229

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0198_0229 : SignSpan 197 229 :=
  (@SignSpan.join 197 213 229
    (@SignSpan.join 197 205 213
    (@SignSpan.join 197 201 205
    (@SignSpan.join 197 199 201
    (@SignSpan.join 197 198 199
    (SignSpan.single ⟨197, by decide⟩ hardy_sign_0198)
    (SignSpan.single ⟨198, by decide⟩ hardy_sign_0199))
    (@SignSpan.join 199 200 201
    (SignSpan.single ⟨199, by decide⟩ hardy_sign_0200)
    (SignSpan.single ⟨200, by decide⟩ hardy_sign_0201)))
    (@SignSpan.join 201 203 205
    (@SignSpan.join 201 202 203
    (SignSpan.single ⟨201, by decide⟩ hardy_sign_0202)
    (SignSpan.single ⟨202, by decide⟩ hardy_sign_0203))
    (@SignSpan.join 203 204 205
    (SignSpan.single ⟨203, by decide⟩ hardy_sign_0204)
    (SignSpan.single ⟨204, by decide⟩ hardy_sign_0205))))
    (@SignSpan.join 205 209 213
    (@SignSpan.join 205 207 209
    (@SignSpan.join 205 206 207
    (SignSpan.single ⟨205, by decide⟩ hardy_sign_0206)
    (SignSpan.single ⟨206, by decide⟩ hardy_sign_0207))
    (@SignSpan.join 207 208 209
    (SignSpan.single ⟨207, by decide⟩ hardy_sign_0208)
    (SignSpan.single ⟨208, by decide⟩ hardy_sign_0209)))
    (@SignSpan.join 209 211 213
    (@SignSpan.join 209 210 211
    (SignSpan.single ⟨209, by decide⟩ hardy_sign_0210)
    (SignSpan.single ⟨210, by decide⟩ hardy_sign_0211))
    (@SignSpan.join 211 212 213
    (SignSpan.single ⟨211, by decide⟩ hardy_sign_0212)
    (SignSpan.single ⟨212, by decide⟩ hardy_sign_0213)))))
    (@SignSpan.join 213 221 229
    (@SignSpan.join 213 217 221
    (@SignSpan.join 213 215 217
    (@SignSpan.join 213 214 215
    (SignSpan.single ⟨213, by decide⟩ hardy_sign_0214)
    (SignSpan.single ⟨214, by decide⟩ hardy_sign_0215))
    (@SignSpan.join 215 216 217
    (SignSpan.single ⟨215, by decide⟩ hardy_sign_0216)
    (SignSpan.single ⟨216, by decide⟩ hardy_sign_0217)))
    (@SignSpan.join 217 219 221
    (@SignSpan.join 217 218 219
    (SignSpan.single ⟨217, by decide⟩ hardy_sign_0218)
    (SignSpan.single ⟨218, by decide⟩ hardy_sign_0219))
    (@SignSpan.join 219 220 221
    (SignSpan.single ⟨219, by decide⟩ hardy_sign_0220)
    (SignSpan.single ⟨220, by decide⟩ hardy_sign_0221))))
    (@SignSpan.join 221 225 229
    (@SignSpan.join 221 223 225
    (@SignSpan.join 221 222 223
    (SignSpan.single ⟨221, by decide⟩ hardy_sign_0222)
    (SignSpan.single ⟨222, by decide⟩ hardy_sign_0223))
    (@SignSpan.join 223 224 225
    (SignSpan.single ⟨223, by decide⟩ hardy_sign_0224)
    (SignSpan.single ⟨224, by decide⟩ hardy_sign_0225)))
    (@SignSpan.join 225 227 229
    (@SignSpan.join 225 226 227
    (SignSpan.single ⟨225, by decide⟩ hardy_sign_0226)
    (SignSpan.single ⟨226, by decide⟩ hardy_sign_0227))
    (@SignSpan.join 227 228 229
    (SignSpan.single ⟨227, by decide⟩ hardy_sign_0228)
    (SignSpan.single ⟨228, by decide⟩ hardy_sign_0229))))))

end Fujii.SharpnessFine.PairBounds
