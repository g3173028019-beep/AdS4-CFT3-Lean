import AdS4CFT3.MellinOddKKHigherRowCertificate
/-!
# Charge-resolved candidate for the next complete, spin-eight diagonal

The five formulas are reconstructed from exact integer-charge solutions
and independent explicit poles. This module encodes the candidates and
their symbolic/polynomial meaning; synthesis by itself is not the proof
of an all-charge solution. The separate pole-degree ledger and exact
root certificates are required before using the row as CFT input.
-/
namespace AdS4CFT3.MellinOddKKFourthTriangle
open MellinChargeFactoredPoles (Mono Sheet)
open MellinChargeRayCertificate (const c z twice factor)
open MellinOddKKRayTriangle (X Y P candidate)
open MellinOddKKTriangularReplay (proposed)
open MellinOddKKHigherRowCertificate (evalTable eqn)

def spin8 (p:ℚ):ℚ:=32768*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)/
  (6435*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15))

def spin6 (p:ℚ):ℚ:=2048*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(15*p+142)/
  (3465*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(2*p+19))

def spin4 (p:ℚ):ℚ:=256*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*
  (143*p^3+2990*p^2+19096*p+34096)/
  (5005*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(2*p+17)*(2*p+19))

def spin2 (p:ℚ):ℚ:=32*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(77*p^4+2178*p^3+22132*p^2+93688*p+132960)/
  (693*(p+5)*(p+7)*(p+9)*(2*p+15)*(2*p+17)*(2*p+19))

def scalar (p:ℚ):ℚ:=2*(p-1)*(p+2)*(p+4)*(3*p+22)*
  (35*p^5+1120*p^4+13804*p^3+81264*p^2+226112*p+234240)/
  (315*(p+7)*(2*p+13)*(2*p+15)*(2*p+17)*(2*p+19))

def table (p:ℚ):ℕ→ℕ→ℚ
  | 0,4=>spin8 p
  | 1,3=>spin6 p
  | 2,2=>spin4 p
  | 3,1=>spin2 p
  | 4,0=>scalar p
  | q,l=>proposed p q l

def model:ℕ→ℕ→Sheet
  | 0,4=>MellinChargeFactoredPoles.pure (const (32768/6435)*X 0*X 2*X 4*X 6*X 8*X 10*X 12*X 14/
      (X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15))
  | 1,3=>(P [142,15]).weight (const (2048/3465)*X (-1)*X 2^2*X 4*X 6*X 8*X 10*X 12/
      (X 1*X 3*X 5*X 7*X 9*X 11*X 13*Y 19))
  | 2,2=>(P [34096,19096,2990,143]).weight (const (256/5005)*X (-1)*X 2*X 4*X 6*X 8*X 10/
      (X 3*X 5*X 7*X 9*X 11*Y 17*Y 19))
  | 3,1=>(P [132960,93688,22132,2178,77]).weight (const (32/693)*X (-1)*X 2*X 4*X 6*X 8/
      (X 5*X 7*X 9*Y 15*Y 17*Y 19))
  | 4,0=>(P [234240,226112,81264,13804,1120,35]).weight
      (const (2/315)*X (-1)*X 2*X 4*factor (twice z+z+c 22)/(X 7*Y 13*Y 15*Y 17*Y 19))
  | q,l=>candidate q l

theorem valuation (p:ℚ):evalTable model p=table p := by
  funext q l
  rcases q with _|_|_|_|_|q <;> rcases l with _|_|_|_|_|l
  all_goals simp only [evalTable,table,model,MellinOddKKRayTriangle.candidate_value]
  all_goals simp [spin8,spin6,spin4,spin2,scalar,P,X,Y,MellinChargeFactoredPoles.scalar,
      div_eq_mul_inv,mul_inv_rev] <;> ring

theorem lower (p:ℚ) (q l:ℕ) (h:q+l≤3):table p q l=proposed p q l := by
  rcases q with _|_|_|_|q <;> rcases l with _|_|_|_|l <;> first | rfl | omega

end AdS4CFT3.MellinOddKKFourthTriangle
