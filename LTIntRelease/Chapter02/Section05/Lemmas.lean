/- Auxiliary lemmas for Section 2.5 of the paper. They are not statements of the paper; the
statements are in `Section05.lean`. -/
import LTIntRelease.Chapter02.Section05.Definitions

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section
universe u v w x s a b c p o e

namespace ExpressionSystem
variable {Q : Type u} {Alph : Type a} {World : Type b} {UseCtx : Type c}
  (E : ExpressionSystem Q Alph World UseCtx)

end ExpressionSystem

namespace AssertionData
variable {Q : Type u} {Alph : Type a} {World : Type b} {UseCtx : Type c}
  {E : ExpressionSystem Q Alph World UseCtx} {Prp : Type p} {Act : Type e}
  (D : AssertionData E Prp Act)

end AssertionData

end

end LTIntRelease.LTInt.Ch2
