import AdS4CFT3.MellinOddKKFifthTriangle
/-!
# Variable-charge candidates on the complete sixth radial diagonal

Seven separately projected rational functions were reconstructed by
the exact physical ancestor solver at fourteen contiguous integral
charges, the minimum number for the specified degree-thirteen
numerator ansatz. This is an algebraic witness only: until a residual
is proved on the entire ray, the candidate is not a universal CFT
primary. The lower triangle is retained literally, not fitted anew.
-/
namespace AdS4CFT3.MellinOddKKSixthTriangle
open MellinChargeFactoredPoles (Sheet)
open MellinChargeRayCertificate (const c z twice factor)
open MellinOddKKRayTriangle (X Y P)
open MellinOddKKHigherRowCertificate (evalTable)

def spin12 (p:ℚ):ℚ:=4194304*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)*(p+20)*(p+22)/(676039*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)*(p+21)*(p+23))

def spin10 (p:ℚ):ℚ:=524288*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)*(p+20)*(23*p+310)/(1062347*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)*(p+21)*(2*p+27))

def spin8 (p:ℚ):ℚ:=65536*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)*(133*p^3+3850*p^2+32696*p+66896)/(855855*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)*(2*p+25)*(2*p+27))

def spin6 (p:ℚ):ℚ:=4096*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(1615*p^4+65246*p^3+932140*p^2+5350792*p+9243232)/(1119195*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(2*p+23)*(2*p+25)*(2*p+27))

def spin4 (p:ℚ):ℚ:=256*(p-1)*(p+2)*(p+4)*(p+8)*(p+10)*(p+12)*(p+14)*(2431*p^6+135694*p^5+3043068*p^4+34762280*p^3+210525344*p^2+629667456*p+714696192)/(255255*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27))

def spin2 (p:ℚ):ℚ:=32*(p-1)*(p+2)*(p+4)*(p+6)*(p+10)*(p+12)*(1001*p^7+65208*p^6+1773200*p^5+25953200*p^4+219223984*p^3+1058146752*p^2+2666222080*p+2661406720)/(45045*(p+9)*(p+11)*(p+13)*(2*p+19)*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27))

def scalar (p:ℚ):ℚ:=4*(p-1)*(p+2)*(p+4)*(p+6)*(1001*p^9+80080*p^8+2794792*p^7+55728816*p^6+697851440*p^5+5672079296*p^4+29794992768*p^3+96980068864*p^2+176094367744*p+134383714304)/(45045*(p+11)*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27))

def table (p:ℚ):ℕ→ℕ→ℚ
  | 0,6=>spin12 p
  | 1,5=>spin10 p
  | 2,4=>spin8 p
  | 3,3=>spin6 p
  | 4,2=>spin4 p
  | 5,1=>spin2 p
  | 6,0=>scalar p
  | q,l=>MellinOddKKFifthTriangle.table p q l

def model:ℕ→ℕ→Sheet
  | 0,6=>MellinChargeFactoredPoles.pure (const (4194304/676039)*X 0*X 2*X 4*X 6*X 8*X 10*X 12*X 14*X 16*X 18*X 20*X 22/(X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*X 19*X 21*X 23))
  | 1,5=>MellinChargeFactoredPoles.pure (const (524288/1062347)*X (-1)*X 4*X 6*X 8*X 10*X 12*X 14*X 16*X 18*X 20*factor (z+twice (z)+twice (twice (z))+twice (twice (twice (twice (z))))+c 310)*X 2^2/(X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*X 19*X 21*Y 27))
  | 2,4=>(P [66896,32696,3850,133]).weight (const (65536/855855)*X (-1)*X 2*X 4*X 6*X 8*X 10*X 12*X 14*X 16*X 18/(X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*X 19*Y 25*Y 27))
  | 3,3=>(P [9243232,5350792,932140,65246,1615]).weight (const (4096/1119195)*X (-1)*X 2*X 4*X 6*X 8*X 10*X 12*X 14*X 16/(X 5*X 7*X 9*X 11*X 13*X 15*X 17*Y 23*Y 25*Y 27))
  | 4,2=>(P [714696192,629667456,210525344,34762280,3043068,135694,2431]).weight (const (256/255255)*X (-1)*X 2*X 4*X 8*X 10*X 12*X 14/(X 7*X 9*X 11*X 13*X 15*Y 21*Y 23*Y 25*Y 27))
  | 5,1=>(P [2661406720,2666222080,1058146752,219223984,25953200,1773200,65208,1001]).weight (const (32/45045)*X (-1)*X 2*X 4*X 6*X 10*X 12/(X 9*X 11*X 13*Y 19*Y 21*Y 23*Y 25*Y 27))
  | 6,0=>(P [134383714304,176094367744,96980068864,29794992768,5672079296,697851440,55728816,2794792,80080,1001]).weight (const (4/45045)*X (-1)*X 2*X 4*X 6/(X 11*Y 17*Y 19*Y 21*Y 23*Y 25*Y 27))
  | q,l=>MellinOddKKFifthTriangle.model q l

theorem valuation (p:ℚ):evalTable model p=table p :=by
  funext q l
  have old (i j:ℕ):(MellinOddKKFifthTriangle.model i j).value p=MellinOddKKFifthTriangle.table p i j:=
    congrFun (congrFun (MellinOddKKFifthTriangle.valuation p) i) j
  rcases q with _|_|_|_|_|_|_|q <;> rcases l with _|_|_|_|_|_|_|l
  all_goals simp only [evalTable,table,model,old]
  all_goals simp [spin12,spin10,spin8,spin6,spin4,spin2,scalar,P,X,Y,MellinChargeFactoredPoles.scalar,
    div_eq_mul_inv,mul_inv_rev] <;> ring

theorem lower (p:ℚ) (q l:ℕ) (h:q+l≤5):table p q l=MellinOddKKFifthTriangle.table p q l :=by
  rcases q with _|_|_|_|_|_|q <;> rcases l with _|_|_|_|_|_|l <;> first | rfl | omega

end AdS4CFT3.MellinOddKKSixthTriangle
