import Fujii.SharpnessCatalogSignSpan
import HardyBatch.Row0166
import HardyBatch.Row0167
import HardyBatch.Row0168
import HardyBatch.Row0169
import HardyBatch.Row0170
import HardyBatch.Row0171
import HardyBatch.Row0172
import HardyBatch.Row0173
import HardyBatch.Row0174
import HardyBatch.Row0175
import HardyBatch.Row0176
import HardyBatch.Row0177
import HardyBatch.Row0178
import HardyBatch.Row0179
import HardyBatch.Row0180
import HardyBatch.Row0181
import HardyBatch.Row0182
import HardyBatch.Row0183
import HardyBatch.Row0184
import HardyBatch.Row0185
import HardyBatch.Row0186
import HardyBatch.Row0187
import HardyBatch.Row0188
import HardyBatch.Row0189
import HardyBatch.Row0190
import HardyBatch.Row0191
import HardyBatch.Row0192
import HardyBatch.Row0193
import HardyBatch.Row0194
import HardyBatch.Row0195
import HardyBatch.Row0196
import HardyBatch.Row0197

namespace Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessHardySigns

attribute [local irreducible] SignSpan SharpnessZeroCatalog.betaHardy catalogLo catalogHi
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem catalogSigns_0166_0197 : SignSpan 165 197 :=
  (@SignSpan.join 165 181 197
    (@SignSpan.join 165 173 181
    (@SignSpan.join 165 169 173
    (@SignSpan.join 165 167 169
    (@SignSpan.join 165 166 167
    (SignSpan.single ⟨165, by decide⟩ hardy_sign_0166)
    (SignSpan.single ⟨166, by decide⟩ hardy_sign_0167))
    (@SignSpan.join 167 168 169
    (SignSpan.single ⟨167, by decide⟩ hardy_sign_0168)
    (SignSpan.single ⟨168, by decide⟩ hardy_sign_0169)))
    (@SignSpan.join 169 171 173
    (@SignSpan.join 169 170 171
    (SignSpan.single ⟨169, by decide⟩ hardy_sign_0170)
    (SignSpan.single ⟨170, by decide⟩ hardy_sign_0171))
    (@SignSpan.join 171 172 173
    (SignSpan.single ⟨171, by decide⟩ hardy_sign_0172)
    (SignSpan.single ⟨172, by decide⟩ hardy_sign_0173))))
    (@SignSpan.join 173 177 181
    (@SignSpan.join 173 175 177
    (@SignSpan.join 173 174 175
    (SignSpan.single ⟨173, by decide⟩ hardy_sign_0174)
    (SignSpan.single ⟨174, by decide⟩ hardy_sign_0175))
    (@SignSpan.join 175 176 177
    (SignSpan.single ⟨175, by decide⟩ hardy_sign_0176)
    (SignSpan.single ⟨176, by decide⟩ hardy_sign_0177)))
    (@SignSpan.join 177 179 181
    (@SignSpan.join 177 178 179
    (SignSpan.single ⟨177, by decide⟩ hardy_sign_0178)
    (SignSpan.single ⟨178, by decide⟩ hardy_sign_0179))
    (@SignSpan.join 179 180 181
    (SignSpan.single ⟨179, by decide⟩ hardy_sign_0180)
    (SignSpan.single ⟨180, by decide⟩ hardy_sign_0181)))))
    (@SignSpan.join 181 189 197
    (@SignSpan.join 181 185 189
    (@SignSpan.join 181 183 185
    (@SignSpan.join 181 182 183
    (SignSpan.single ⟨181, by decide⟩ hardy_sign_0182)
    (SignSpan.single ⟨182, by decide⟩ hardy_sign_0183))
    (@SignSpan.join 183 184 185
    (SignSpan.single ⟨183, by decide⟩ hardy_sign_0184)
    (SignSpan.single ⟨184, by decide⟩ hardy_sign_0185)))
    (@SignSpan.join 185 187 189
    (@SignSpan.join 185 186 187
    (SignSpan.single ⟨185, by decide⟩ hardy_sign_0186)
    (SignSpan.single ⟨186, by decide⟩ hardy_sign_0187))
    (@SignSpan.join 187 188 189
    (SignSpan.single ⟨187, by decide⟩ hardy_sign_0188)
    (SignSpan.single ⟨188, by decide⟩ hardy_sign_0189))))
    (@SignSpan.join 189 193 197
    (@SignSpan.join 189 191 193
    (@SignSpan.join 189 190 191
    (SignSpan.single ⟨189, by decide⟩ hardy_sign_0190)
    (SignSpan.single ⟨190, by decide⟩ hardy_sign_0191))
    (@SignSpan.join 191 192 193
    (SignSpan.single ⟨191, by decide⟩ hardy_sign_0192)
    (SignSpan.single ⟨192, by decide⟩ hardy_sign_0193)))
    (@SignSpan.join 193 195 197
    (@SignSpan.join 193 194 195
    (SignSpan.single ⟨193, by decide⟩ hardy_sign_0194)
    (SignSpan.single ⟨194, by decide⟩ hardy_sign_0195))
    (@SignSpan.join 195 196 197
    (SignSpan.single ⟨195, by decide⟩ hardy_sign_0196)
    (SignSpan.single ⟨196, by decide⟩ hardy_sign_0197))))))

end Fujii.SharpnessFine.PairBounds
