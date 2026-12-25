import AdS4CFT3.MellinOddKKFourthTriangle
/-!
# Candidate fifth mixed Einstein radial row and algebraic charge model

The six new spin-ten-diagonal expressions are independently synthesized
from twelve exact integer-charge solutions with a specified pole ansatz.
Their equality with the full Barnes/Mack dynamics at a generic charge
is **not** assumed. The affine-pole representation here provides the
input for subsequent exact residual verification. The lower fourteen
nontrivial cells and the unit scalar are inherited without resampling.
-/
namespace AdS4CFT3.MellinOddKKFifthTriangle
open MellinChargeFactoredPoles (Mono Sheet)
open MellinChargeRayCertificate (const c z twice factor)
open MellinOddKKRayTriangle (X Y P)
open MellinOddKKHigherRowCertificate (evalTable)

def spin10 (p:ℚ):ℚ:=262144*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)/(46189*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19))

def spin8 (p:ℚ):ℚ:=65536*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(19*p+218)/(122265*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(2*p+23))

def spin6 (p:ℚ):ℚ:=2048*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(255*p^3+6358*p^2+47360*p+91488)/(58905*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(2*p+21)*(2*p+23))

def spin4 (p:ℚ):ℚ:=512*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(143*p^4+4914*p^3+60148*p^2+300936*p+478944)/(15015*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(2*p+19)*(2*p+21)*(2*p+23))

def spin2 (p:ℚ):ℚ:=16*(p-1)*(p+2)*(p+4)*(p+8)*(p+10)*(1001*p^6+47762*p^5+921492*p^4+9142328*p^3+48763040*p^2+131019520*p+136522752)/(9009*(p+7)*(p+9)*(p+11)*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23))

def scalar (p:ℚ):ℚ:=4*(p-1)*(p+2)*(p+4)*(p+6)*(3*p+26)*(77*p^6+3542*p^5+65604*p^4+621896*p^3+3152864*p^2+8004352*p+7818240)/(3465*(p+9)*(2*p+15)*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23))

def table (p:ℚ):ℕ→ℕ→ℚ
  | 0,5=>spin10 p
  | 1,4=>spin8 p
  | 2,3=>spin6 p
  | 3,2=>spin4 p
  | 4,1=>spin2 p
  | 5,0=>scalar p
  | q,l=>MellinOddKKFourthTriangle.table p q l

def model:ℕ→ℕ→Sheet
  | 0,5=>MellinChargeFactoredPoles.pure (const (262144/46189)*X 0*X 2*X 4*X 6*X 8*X 10*X 12*X 14*X 16*X 18/(X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*X 19))
  | 1,4=>MellinChargeFactoredPoles.pure (const (65536/122265)*X (-1)*X 4*X 6*X 8*X 10*X 12*X 14*X 16*factor (twice (twice (twice (twice z)))+twice z+z+c 218)*X 2^2/(X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*Y 23))
  | 2,3=>(P [91488,47360,6358,255]).weight (const (2048/58905)*X (-1)*X 2*X 4*X 6*X 8*X 10*X 12*X 14/(X 3*X 5*X 7*X 9*X 11*X 13*X 15*Y 21*Y 23))
  | 3,2=>(P [478944,300936,60148,4914,143]).weight (const (512/15015)*X (-1)*X 2*X 4*X 6*X 8*X 10*X 12/(X 5*X 7*X 9*X 11*X 13*Y 19*Y 21*Y 23))
  | 4,1=>(P [136522752,131019520,48763040,9142328,921492,47762,1001]).weight (const (16/9009)*X (-1)*X 2*X 4*X 8*X 10/(X 7*X 9*X 11*Y 17*Y 19*Y 21*Y 23))
  | 5,0=>(P [7818240,8004352,3152864,621896,65604,3542,77]).weight (const (4/3465)*X (-1)*X 2*X 4*X 6*factor (twice z+z+c 26)/(X 9*Y 15*Y 17*Y 19*Y 21*Y 23))
  | q,l=>MellinOddKKFourthTriangle.model q l

theorem valuation (p:ℚ):evalTable model p=table p := by
  funext q l
  have previous (i j:ℕ):(MellinOddKKFourthTriangle.model i j).value p=MellinOddKKFourthTriangle.table p i j:=
    congrFun (congrFun (MellinOddKKFourthTriangle.valuation p) i) j
  rcases q with _|_|_|_|_|_|q <;> rcases l with _|_|_|_|_|_|l
  all_goals simp only [evalTable,table,model,previous]
  all_goals simp [spin10,spin8,spin6,spin4,spin2,scalar,P,X,Y,MellinChargeFactoredPoles.scalar,
    div_eq_mul_inv,mul_inv_rev] <;> ring

theorem lower (p:ℚ) (q l:ℕ) (h:q+l≤4):table p q l=MellinOddKKFourthTriangle.table p q l := by
  rcases q with _|_|_|_|_|q <;> rcases l with _|_|_|_|_|l <;> first | rfl | omega

end AdS4CFT3.MellinOddKKFifthTriangle
