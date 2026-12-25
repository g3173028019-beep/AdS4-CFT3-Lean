import AdS4CFT3.MellinOddRRAllOddNonlocalColumns
import AdS4CFT3.MellinOddRROddSevenGammaLadder
/-!
# Actual RR column Gauss sum in absolute Gamma coordinates

The exact rational unweighted Gauss sum is now expressed
using the physical half-parameter Gamma shifts at
arbitrary r,j. The cubic weighted column then becomes
one common Gamma ratio times an explicit degree-three
ascending-factorial polynomial in the Barnes mode.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesColumnGamma
open Real
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddBarnesGauss (S D base S_step S_base)
open MellinOddRRAllOddBarnesMomentFactors (S₁ S₂ S₃)
open MellinOddRRAllOddNonlocalWeight (P₀ P₁ P₂ P₃)
open MellinOddRRAllOddNonlocalColumns (value)
open MellinOddRRAllOddMomentCoefficients (D₀)
noncomputable section

def G (r j:ℕ):ℝ:=Gamma (3/2)*Gamma ((r:ℝ)-1/2)*Gamma ((j:ℝ)+3)/
  (Gamma ((r:ℝ)+5/2+j)*Gamma ((j:ℝ)+9/2))

theorem half_avoid (r:ℕ):((r:ℝ)-1/2)≠0:=MellinOddRROddSevenGammaLadder.denominator r

theorem half_ratio (r:ℕ):
    Gamma ((r:ℝ)+5/2)=((r:ℝ)+3/2)*(r+1/2)*(r-1/2)*Gamma ((r:ℝ)-1/2):=by
  rw [show (r:ℝ)+5/2=(r+3/2)+1 by ring,Gamma_add_one (by positivity),
    show (r:ℝ)+3/2=(r+1/2)+1 by ring,Gamma_add_one (by positivity),
    show (r:ℝ)+1/2=(r-1/2)+1 by ring,Gamma_add_one (half_avoid r)]
  ring

theorem half_constant :Gamma (9/2:ℝ)=(105/8)*Gamma (3/2):=by
  rw [show (9/2:ℝ)=7/2+1 by norm_num,Gamma_add_one (by norm_num),
    show (7/2:ℝ)=5/2+1 by norm_num,Gamma_add_one (by norm_num),
    show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num)]
  ring

theorem G_base (r:ℕ):G r 0=(base r:ℝ):=by
  unfold G base D₀
  push_cast
  norm_num only [Nat.cast_zero,add_zero,zero_add]
  rw [show (3:ℝ)=((2:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial,half_constant,half_ratio]
  norm_num [Nat.factorial]
  have Z:Gamma ((r:ℝ)-1/2)≠0:=by
    intro H
    have Q:=half_ratio r
    rw [H,mul_zero] at Q
    exact (Gamma_pos_of_pos (by positivity:(0:ℝ)<r+5/2)).ne' Q
  have H:2*(r:ℝ)-1≠0:=by intro T;apply half_avoid r;linarith
  have K:Gamma (3/2:ℝ)≠0:=(Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [Z,K,H,half_avoid r,show 2*(r:ℝ)+1≠0 by positivity,show 2*(r:ℝ)+3≠0 by positivity]
  ring_nf
  rw [show (-1/2:ℝ)+(r:ℝ)=r-1/2 by ring, mul_inv_cancel₀ Z,one_mul]

theorem G_step (r j:ℕ):G r (j+1)=((j:ℝ)+3)*G r j/(D r j:ℝ):=by
  unfold G D
  push_cast
  rw [show (j:ℝ)+1+3=(j+3)+1 by ring,Gamma_add_one (by positivity:(j:ℝ)+3≠0),
    show (r:ℝ)+5/2+(j+1)=(r+5/2+j)+1 by ring,
    Gamma_add_one (by positivity:(r:ℝ)+5/2+j≠0),
    show (j:ℝ)+1+9/2=(j+9/2)+1 by ring,Gamma_add_one (by positivity:(j:ℝ)+9/2≠0)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem actual (r j:ℕ):(S r j:ℝ)=G r j:=by
  induction j with
  | zero=>rw [S_base,G_base]
  | succ j ih=>rw [S_step,G_step];push_cast;rw [ih]

/-- True weighted residue polynomial in the additional Barnes
mode, after the three downward Gamma shifts are factored. -/
def poly (r j:ℕ):ℚ:=
  P₀ r*poch ((j:ℚ)+1) 3+
  P₁ r*(3/2)*((r:ℚ)-1/2)*poch ((j:ℚ)+1) 2+
  P₂ r*(3/2)*(5/2)*((r:ℚ)-1/2)*(r+1/2)*poch ((j:ℚ)+1) 1+
  P₃ r*(3/2)*(5/2)*(7/2)*((r:ℚ)-1/2)*(r+1/2)*(r+3/2)

theorem weighted_factor (r j:ℕ):
    value r j=S r (j+1)*poly r j/(((j:ℚ)+1)*(j+2)*(j+3)):=by
  unfold value S₃ S₂ S₁ poly
  norm_num only [poch]
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem gamma_column (r j:ℕ):(value r j:ℝ)=
    Gamma (3/2)*Gamma ((r:ℝ)-1/2)*Gamma ((j:ℝ)+1)*(poly r j:ℝ)/
      (Gamma ((r:ℝ)+7/2+j)*Gamma ((j:ℝ)+11/2)):=by
  rw [weighted_factor]
  push_cast
  rw [actual,G]
  push_cast
  rw [show (r:ℝ)+5/2+(j+1)=r+7/2+j by ring,
    show (j:ℝ)+1+9/2=j+11/2 by ring,
    show (j:ℝ)+1+3=(j+3)+1 by ring,
    Gamma_add_one (by positivity:(j:ℝ)+3≠0),
    show (j:ℝ)+3=(j+2)+1 by ring,Gamma_add_one (by positivity:(j:ℝ)+2≠0),
    show (j:ℝ)+2=(j+1)+1 by ring,Gamma_add_one (by positivity:(j:ℝ)+1≠0)]
  field_simp (disch:=first | positivity | exact (Gamma_pos_of_pos (by positivity)).ne') <;> ring

#print axioms actual
#print axioms gamma_column
end
end AdS4CFT3.MellinOddRRAllOddBarnesColumnGamma
