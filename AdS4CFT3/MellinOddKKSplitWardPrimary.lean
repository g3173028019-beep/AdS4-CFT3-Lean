import AdS4CFT3.MellinOddKKSixthTriangle
/-!
# Reopening the known external-charge factors on the sixth OPE triangle
A charge sheet remembers its poles but discards the location of its
numerator zeros once multiplication is finished. This equivalent
primary representation keeps the explicitly known numerator factors
for combination with the radial propagator. Each of the 28 inputs is
definitionally tied to the original fourth, fifth or sixth primary
charge model; the below table is a representation, not a second fit.
-/
namespace AdS4CFT3.MellinOddKKSplitWardPrimary
open MellinChargeFactoredPoles (Sheet Mono scalar)
open MellinChargeRayCertificate (c const z twice factor)
open MellinOddKKRayTriangle (P X Y)
structure Primary where
  bare:Sheet
  leg:Mono
def Primary.sheet (g:Primary):Sheet:=g.bare.weight g.leg

def split : ℕ→ℕ→Primary
  | 0,0=>⟨scalar 1,const 1⟩
  | 0,1=>⟨scalar 1,(const (8/3)*X 0*X 2/(X 1*X 3))⟩
  | 1,0=>⟨P [10,3],(const (2/3)*X (-1)*X 2/(X 1*Y 7))⟩
  | 0,2=>⟨scalar 1,(const (128/35)*X 0*X 2*X 4*X 6/(X 1*X 3*X 5*X 7))⟩
  | 1,1=>⟨P [38,7],(const (16/21)*X (-1)*X 2^2*X 4/(X 1*X 3*X 5*Y 11))⟩
  | 2,0=>⟨P [72,40,5],(const (2/15)*X (-1)*X 2*factor (twice z+z+c 14)/(X 3*Y 9*Y 11))⟩
  | 0,3=>⟨scalar 1,(const (1024/231)*X 0*X 2*X 4*X 6*X 8*X 10/(X 1*X 3*X 5*X 7*X 9*X 11))⟩
  | 1,2=>⟨P [82,11],(const (256/385)*X (-1)*X 2^2*X 4*X 6*X 8/(X 1*X 3*X 5*X 7*X 9*Y 15))⟩
  | 2,1=>⟨P [992,624,118,7],(const (16/21)*X (-1)*X 2*X 4*X 6/(X 3*X 5*X 7*Y 13*Y 15))⟩
  | 3,0=>⟨P [24352,20680,6132,770,35],(const (4/105)*X (-1)*X 2*X 4/(X 5*Y 11*Y 13*Y 15))⟩
  | 0,4=>⟨scalar 1,(const (32768/6435)*X 0*X 2*X 4*X 6*X 8*X 10*X 12*X 14/ (X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15))⟩
  | 1,3=>⟨P [142,15],(const (2048/3465)*X (-1)*X 2^2*X 4*X 6*X 8*X 10*X 12/ (X 1*X 3*X 5*X 7*X 9*X 11*X 13*Y 19))⟩
  | 2,2=>⟨P [34096,19096,2990,143],(const (256/5005)*X (-1)*X 2*X 4*X 6*X 8*X 10/ (X 3*X 5*X 7*X 9*X 11*Y 17*Y 19))⟩
  | 3,1=>⟨P [132960,93688,22132,2178,77],(const (32/693)*X (-1)*X 2*X 4*X 6*X 8/ (X 5*X 7*X 9*Y 15*Y 17*Y 19))⟩
  | 4,0=>⟨P [234240,226112,81264,13804,1120,35],(const (2/315)*X (-1)*X 2*X 4*factor (twice z+z+c 22)/(X 7*Y 13*Y 15*Y 17*Y 19))⟩
  | 0,5=>⟨scalar 1,(const (262144/46189)*X 0*X 2*X 4*X 6*X 8*X 10*X 12*X 14*X 16*X 18/(X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*X 19))⟩
  | 1,4=>⟨scalar 1,(const (65536/122265)*X (-1)*X 4*X 6*X 8*X 10*X 12*X 14*X 16*factor (twice (twice (twice (twice z)))+twice z+z+c 218)*X 2^2/(X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*Y 23))⟩
  | 2,3=>⟨P [91488,47360,6358,255],(const (2048/58905)*X (-1)*X 2*X 4*X 6*X 8*X 10*X 12*X 14/(X 3*X 5*X 7*X 9*X 11*X 13*X 15*Y 21*Y 23))⟩
  | 3,2=>⟨P [478944,300936,60148,4914,143],(const (512/15015)*X (-1)*X 2*X 4*X 6*X 8*X 10*X 12/(X 5*X 7*X 9*X 11*X 13*Y 19*Y 21*Y 23))⟩
  | 4,1=>⟨P [136522752,131019520,48763040,9142328,921492,47762,1001],(const (16/9009)*X (-1)*X 2*X 4*X 8*X 10/(X 7*X 9*X 11*Y 17*Y 19*Y 21*Y 23))⟩
  | 5,0=>⟨P [7818240,8004352,3152864,621896,65604,3542,77],(const (4/3465)*X (-1)*X 2*X 4*X 6*factor (twice z+z+c 26)/(X 9*Y 15*Y 17*Y 19*Y 21*Y 23))⟩
  | 0,6=>⟨scalar 1,(const (4194304/676039)*X 0*X 2*X 4*X 6*X 8*X 10*X 12*X 14*X 16*X 18*X 20*X 22/(X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*X 19*X 21*X 23))⟩
  | 1,5=>⟨scalar 1,(const (524288/1062347)*X (-1)*X 4*X 6*X 8*X 10*X 12*X 14*X 16*X 18*X 20*factor (z+twice (z)+twice (twice (z))+twice (twice (twice (twice (z))))+c 310)*X 2^2/(X 1*X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*X 19*X 21*Y 27))⟩
  | 2,4=>⟨P [66896,32696,3850,133],(const (65536/855855)*X (-1)*X 2*X 4*X 6*X 8*X 10*X 12*X 14*X 16*X 18/(X 3*X 5*X 7*X 9*X 11*X 13*X 15*X 17*X 19*Y 25*Y 27))⟩
  | 3,3=>⟨P [9243232,5350792,932140,65246,1615],(const (4096/1119195)*X (-1)*X 2*X 4*X 6*X 8*X 10*X 12*X 14*X 16/(X 5*X 7*X 9*X 11*X 13*X 15*X 17*Y 23*Y 25*Y 27))⟩
  | 4,2=>⟨P [714696192,629667456,210525344,34762280,3043068,135694,2431],(const (256/255255)*X (-1)*X 2*X 4*X 8*X 10*X 12*X 14/(X 7*X 9*X 11*X 13*X 15*Y 21*Y 23*Y 25*Y 27))⟩
  | 5,1=>⟨P [2661406720,2666222080,1058146752,219223984,25953200,1773200,65208,1001],(const (32/45045)*X (-1)*X 2*X 4*X 6*X 10*X 12/(X 9*X 11*X 13*Y 19*Y 21*Y 23*Y 25*Y 27))⟩
  | 6,0=>⟨P [134383714304,176094367744,96980068864,29794992768,5672079296,697851440,55728816,2794792,80080,1001],(const (4/45045)*X (-1)*X 2*X 4*X 6/(X 11*Y 17*Y 19*Y 21*Y 23*Y 25*Y 27))⟩
  | _,_=>⟨scalar 0,const 1⟩

theorem model_value (p:ℚ) (i j:ℕ) :
    ((split i j).sheet).value p=(MellinOddKKSixthTriangle.model i j).value p :=by
  rcases i with _|_|_|_|_|_|_|i <;> rcases j with _|_|_|_|_|_|_|j
  all_goals first | rfl | simp [split,Primary.sheet,MellinOddKKSixthTriangle.model,MellinOddKKFifthTriangle.model,
    MellinOddKKFourthTriangle.model,MellinOddKKRayTriangle.candidate,MellinChargeFactoredPoles.scalar]

theorem valued (p:ℚ) (i j:ℕ):((split i j).sheet).value p=MellinOddKKSixthTriangle.table p i j:=
  (model_value p i j).trans (congrFun (congrFun (MellinOddKKSixthTriangle.valuation p) i) j)
#print axioms valued
end AdS4CFT3.MellinOddKKSplitWardPrimary
