import AdS4CFT3.MABJMQuadraticJet
/-! Exact numerator and denominator jets for simultaneous fluctuations
of all six vector multiplet scalars and the radial hyperscalar.
No singlet/traceless or real/imaginary decoupling is assumed:
the actual complex potential gives it in the coefficients. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology
open QJet

local infixl:65 " ⊞ " => QJet.add
local infixl:65 " ⊟ " => QJet.sub
local infixl:70 " ⊠ " => QJet.mul
local notation "J" => QJet.constant

def qNorm (x a:QJet):QJet:=QJet.sq x ⊞ QJet.sq a

def qDen (x y z a b c X:QJet):QJet:=
  QJet.sq (J 1 ⊟ X) ⊠ (J 1 ⊟ qNorm x a) ⊠ (J 1 ⊟ qNorm y b) ⊠ (J 1 ⊟ qNorm z c)

def qNum (x y z a b c X:QJet):QJet:=
  J 2 ⊠ (J 3 ⊠ (J 1 ⊟ qNorm x a) ⊠ (J 1 ⊟ qNorm y b) ⊠ (J 1 ⊟ qNorm z c) ⊟
    J 2 ⊠ ((J 1 ⊟ qNorm y b) ⊠ (J 1 ⊟ qNorm z c) ⊞
    (J 1 ⊟ qNorm z c) ⊠ (J 1 ⊟ qNorm x a) ⊞ (J 1 ⊟ qNorm x a) ⊠ (J 1 ⊟ qNorm y b))) ⊞
  J 2 ⊠ X ⊠ (J 4 ⊞ J 4 ⊠ qNorm x a ⊠ qNorm y b ⊠ qNorm z c ⊟ J 8 ⊠ x ⊠ y ⊠ z ⊞
    J 4 ⊠ ((J 1 ⊞ qNorm x a) ⊠ b ⊠ c ⊞ (J 1 ⊞ qNorm y b) ⊠ c ⊠ a ⊞ (J 1 ⊞ qNorm z c) ⊠ a ⊠ b))

def fullN (A B C a b c d:ℝ):QJet:=
  qNum (affine warner A) (affine warner B) (affine warner C)
    (affine 0 a) (affine 0 b) (affine 0 c) (affine (1/3) d)

def fullD (A B C a b c d:ℝ):QJet:=
  qDen (affine warner A) (affine warner B) (affine warner C)
    (affine 0 a) (affine 0 b) (affine 0 c) (affine (1/3) d)

theorem fullN_eval (A B C a b c d r:ℝ):
    (fullN A B C a b c d).eval r=complexNum (warner+A*r) (warner+B*r) (warner+C*r) (a*r) (b*r) (c*r) (1/3+d*r):=by
  simp [fullN,qNum,qNorm,complexNum,norm2]

theorem fullD_eval (A B C a b c d r:ℝ):
    (fullD A B C a b c d).eval r=complexDen (warner+A*r) (warner+B*r) (warner+C*r) (a*r) (b*r) (c*r) (1/3+d*r):=by
  simp [fullD,qDen,qNorm,complexDen,norm2]

def allQ (A B C a b c:ℝ):ℝ:=chargeNorm A B C+chargeNorm a b c

theorem fullN_zero (A B C a b c d:ℝ):(fullN A B C a b c d).v0=numBase/2:=by
  simp [fullN,qNum,qNorm,QJet.sq,QJet.mul,QJet.add,QJet.sub,QJet.neg,QJet.constant,QJet.affine,numBase]
  linear_combination (-2*(5*warner^4-20*warner^3+66*warner^2-236*warner+869)/3)*warner_poly

theorem fullD_zero (A B C a b c d:ℝ):(fullD A B C a b c d).v0=denBase/2:=by
  simp [fullD,qDen,qNorm,QJet.sq,QJet.mul,QJet.add,QJet.sub,QJet.neg,QJet.constant,QJet.affine,denBase]
  linear_combination (-4*(warner^4-4*warner^3+12*warner^2-44*warner+167)/9)*warner_poly

theorem fullN_first (A B C a b c d:ℝ):(fullN A B C a b c d).v1=
  -48*(26*warner+7)*(A+B+C)-432*(15*warner+4)*d:=by
  simp [fullN,qNum,qNorm,QJet.sq,QJet.mul,QJet.add,QJet.sub,QJet.neg,QJet.constant,QJet.affine]
  -- polynomial reduction below
  linear_combination (4*(-5*A*warner^3 + 20*A*warner^2 - 69*A*warner + 252*A - 5*B*warner^3 + 20*B*warner^2 - 69*B*warner + 252*B - 5*C*warner^3 + 20*C*warner^2 - 69*C*warner + 252*C + 6*d*warner^4 - 24*d*warner^3 + 90*d*warner^2 - 348*d*warner + 1302*d)/3)*warner_poly

theorem fullD_first (A B C a b c d:ℝ):(fullD A B C a b c d).v1=
  -32*(15*warner+4)*(A+B+C)/3-32*(26*warner+7)*d:=by
  simp [fullD,qDen,qNorm,QJet.sq,QJet.mul,QJet.add,QJet.sub,QJet.neg,QJet.constant,QJet.affine]
  linear_combination (4*(-2*A*warner^3 + 8*A*warner^2 - 26*A*warner + 96*A - 2*B*warner^3 + 8*B*warner^2 - 26*B*warner + 96*B - 2*C*warner^3 + 8*C*warner^2 - 26*C*warner + 96*C + 3*d*warner^4 - 12*d*warner^3 + 36*d*warner^2 - 132*d*warner + 501*d)/9)*warner_poly

theorem fullN_second (A B C a b c d:ℝ):(fullN A B C a b c d).v2=
  16*(32*warner+9)*allQ A B C a b c/3+
  16*(133*warner+36)*pairSum A B C/3+
  48*(71*warner+19)*(A+B+C)*d-32*warner*pairSum a b c/3:=by
  simp [fullN,qNum,qNorm,QJet.sq,QJet.mul,QJet.add,QJet.sub,QJet.neg,QJet.constant,QJet.affine,allQ,chargeNorm,pairSum]
  linear_combination (2*(-5*A^2*warner^2 + 20*A^2*warner - 69*A^2 - 20*A*B*warner^2 + 80*A*B*warner - 288*A*B - 20*A*C*warner^2 + 80*A*C*warner - 288*A*C + 24*A*d*warner^3 - 96*A*d*warner^2 + 360*A*d*warner - 1368*A*d - 5*B^2*warner^2 + 20*B^2*warner - 69*B^2 - 20*B*C*warner^2 + 80*B*C*warner - 288*B*C + 24*B*d*warner^3 - 96*B*d*warner^2 + 360*B*d*warner - 1368*B*d - 5*C^2*warner^2 + 20*C^2*warner - 69*C^2 + 24*C*d*warner^3 - 96*C*d*warner^2 + 360*C*d*warner - 1368*C*d - 5*a^2*warner^2 + 20*a^2*warner - 69*a^2 + 4*a*b + 4*a*c - 5*b^2*warner^2 + 20*b^2*warner - 69*b^2 + 4*b*c - 5*c^2*warner^2 + 20*c^2*warner - 69*c^2)/3)*warner_poly

theorem fullD_second (A B C a b c d:ℝ):(fullD A B C a b c d).v2=
  16*(4*warner+1)*allQ A B C a b c/3+
  32*(26*warner+7)*pairSum A B C/9+
  32*(15*warner+4)*(A+B+C)*d+24*(26*warner+7)*d^2:=by
  simp [fullD,qDen,qNorm,QJet.sq,QJet.mul,QJet.add,QJet.sub,QJet.neg,QJet.constant,QJet.affine,allQ,chargeNorm,pairSum]
  linear_combination (-(4*A^2*warner^2 - 16*A^2*warner + 52*A^2 + 16*A*B*warner^2 - 64*A*B*warner + 224*A*B + 16*A*C*warner^2 - 64*A*C*warner + 224*A*C - 24*A*d*warner^3 + 96*A*d*warner^2 - 312*A*d*warner + 1152*A*d + 4*B^2*warner^2 - 16*B^2*warner + 52*B^2 + 16*B*C*warner^2 - 64*B*C*warner + 224*B*C - 24*B*d*warner^3 + 96*B*d*warner^2 - 312*B*d*warner + 1152*B*d + 4*C^2*warner^2 - 16*C^2*warner + 52*C^2 - 24*C*d*warner^3 + 96*C*d*warner^2 - 312*C*d*warner + 1152*C*d + 4*a^2*warner^2 - 16*a^2*warner + 52*a^2 + 4*b^2*warner^2 - 16*b^2*warner + 52*b^2 + 4*c^2*warner^2 - 16*c^2*warner + 52*c^2 + 9*d^2*warner^4 - 36*d^2*warner^3 + 108*d^2*warner^2 - 396*d^2*warner + 1503*d^2)/9)*warner_poly

end AdS4CFT3.MABJM
