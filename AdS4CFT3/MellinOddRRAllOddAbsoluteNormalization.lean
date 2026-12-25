import AdS4CFT3.MellinOddRRAllOddResultRational
/-!
# All-odd RR radial contour normalization in exact rational units

At m=s/2=r+7/2 the literal source common radial Gamma
factor, remaining radial Mellin-measure residue, and
t-propagator line conversion have a common pi³ factor.
Combining with the actual integrated angular row (pi)
gives pi⁴ times a rational series. The physical odd DD
convention is separately the displayed 8192/(9 pi^4)
amplitude scale and factor two for the DD; it is not
inserted into the literal RRfinal source.
-/
namespace AdS4CFT3.MellinOddRRAllOddAbsoluteNormalization
open Real
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddRRAllOddBarnesOuterCore (A)
noncomputable section

theorem negative_half (n:ℕ):
    Gamma (1/2-(n:ℝ))*(poch (1/2) n:ℝ)=(-1:ℝ)^n*sqrt π:=by
  induction n with
  | zero=>simp only [Nat.cast_zero,sub_zero,poch,Rat.cast_one,one_mul,mul_one,pow_zero,Gamma_one_half_eq]
  | succ n ih=>
    have H:1/2-((n+1:ℕ):ℝ)≠0:=by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
    have G:=Gamma_add_one H
    rw [show (1/2:ℝ)-((n+1:ℕ):ℝ)+1=1/2-n by push_cast;ring] at G
    rw [poch,pow_succ]
    push_cast at G ⊢
    linear_combination ((poch (1/2) n:ℝ))*G-ih

def P (r:ℕ):ℚ:=poch (1/2) (r+3)

theorem p_pos (r:ℕ):0<P r:=positive (by norm_num) _

theorem gamma_radial (r:ℕ):
    sqrt π*Gamma (A r)/Gamma (A r-1/2)=π*(P r:ℝ)/((r+2).factorial:ℝ):=by
  unfold A P
  rw [show (r:ℝ)+7/2=((r+3:ℕ):ℝ)+1/2 by push_cast;ring,
    MellinOddRROddSevenGammaLadder.half,
    show ((r+3:ℕ):ℝ)+1/2-1/2=((r+2:ℕ):ℝ)+1 by push_cast;ring,
    Gamma_nat_eq_factorial]
  have E:sqrt π*((poch (1/2) (r+3):ℝ)*sqrt π)=(poch (1/2) (r+3):ℝ)*(sqrt π)^2:=by ring
  rw [E,sq_sqrt pi_pos.le]
  ring

theorem gamma_squared (r:ℕ):Gamma (1-A r)^2=π/(P r:ℝ)^2:=by
  have H:=congrArg (fun x:ℝ=>x^2) (negative_half (r+3))
  rw [mul_pow,mul_pow,←pow_mul,show (r+3)*2=2*(r+3) by omega,pow_mul] at H
  norm_num only [neg_sq,one_pow,one_mul,sq_sqrt pi_pos.le] at H
  have Q:0<(P r:ℝ):=by exact_mod_cast p_pos r
  apply (eq_div_iff (by positivity:(P r:ℝ)^2≠0)).2
  unfold P A
  rw [show (1:ℝ)-(r+7/2)=1/2-((r+3:ℕ):ℝ) by push_cast;ring]
  exact H

def radial (r:ℕ):ℝ:=sqrt π*Gamma (A r)/Gamma (A r-1/2)
def contour (r:ℕ):ℝ:=(-1/2)*Gamma (1-A r)^2
def rawPrefactor (r:ℕ):ℝ:=radial r*contour r*(-1/2)*π

theorem raw_exact (r:ℕ):
    rawPrefactor r=π^3/(4*((r+2).factorial:ℝ)*(P r:ℝ)):=by
  unfold rawPrefactor radial contour
  rw [gamma_radial,gamma_squared]
  have Q:0<(P r:ℝ):=by exact_mod_cast p_pos r
  field_simp [Q.ne'] <;> ring

def amplitudeScale :ℝ:=8192/(9*π^4)
def ddFactor (r:ℕ):ℚ:=4096/(9*((r+2).factorial:ℚ)*P r)

theorem dd_exact (r:ℕ) (q:ℚ):
    2*amplitudeScale*rawPrefactor r*(π*(q:ℝ))=(ddFactor r*q:ℚ):=by
  unfold amplitudeScale ddFactor
  rw [raw_exact]
  push_cast
  field_simp [pi_ne_zero]
  ring

#print axioms gamma_squared
#print axioms dd_exact
end
end AdS4CFT3.MellinOddRRAllOddAbsoluteNormalization
