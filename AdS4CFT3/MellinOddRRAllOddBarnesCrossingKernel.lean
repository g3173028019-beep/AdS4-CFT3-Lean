import AdS4CFT3.MellinOddRRAllOddBarnesInput
import AdS4CFT3.MellinOddRROddSevenActualContourPfaff
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
/-!
# True complex Pfaff angular kernel at every odd RR shell

At s=7+2r the Barnes parameter a=A(r)/2 and reflected
contour variable satisfy zbar=A(r)-z. The original
Gamma Taylor insertions obey the finite Pfaff identity
for all r,n,k, before the infinite radial sum.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesCrossingKernel
open Real Finset MeasureTheory
open MellinOddRRAllOddBarnesInput (Input kernel coefficient X z zbar)
open MellinOddRRAllOddBarnesOuterCore (A V)
open MellinOddRROddSevenActualContourPfaff (M finite poch_cast)
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

def aQ (r:ℕ):ℚ:=(r:ℚ)+7/2
def w (r n i:ℕ):ℚ:=(-1:ℚ)^i*poch (aQ r+i) (n-i)/(n-i).factorial
def act (r:ℕ) (v:ℕ→ℚ) (n:ℕ):ℚ:=∑i∈range (n+1),w r n i*v i

def ker (o:Bool) (r n k:ℕ) (y:ℝ):ℂ:=
  if o then Complex.Gamma (z r y)^2*Complex.Gamma (zbar r y+n)*
      Complex.Gamma (zbar r y)/((X r k:ℂ)-z r y)/(n.factorial:ℂ)
  else kernel r n k y/(n.factorial:ℂ)

theorem z_real (r:ℕ) (y:ℝ):(z r y).re=(r:ℝ)/2+7/4:=by
  unfold z
  simp

theorem zbar_real (r:ℕ) (y:ℝ):(zbar r y).re=(r:ℝ)/2+7/4:=by
  unfold zbar
  simp

theorem gamma_jet {z:ℂ} (H:0<z.re) (n:ℕ):
    Complex.Gamma (z+n)/(n.factorial:ℂ)=Complex.Gamma z*M z n:=by
  have A:∀k:ℕ,z≠-k:=by
    intro k K
    have T:=congrArg Complex.re K
    simp at T
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have E:=Complex.Gamma_add_nat_div_Gamma_eq (n:=n) z A
  unfold M
  rw [←E]
  field_simp [Complex.Gamma_ne_zero A] <;> ring

theorem row_false (r n k:ℕ) (y:ℝ):ker false r n k y=ker false r 0 k y*M (z r y) n:=by
  unfold ker kernel
  simp only [Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  have H:=gamma_jet (show 0<(z r y).re by rw [z_real];positivity) n
  simp only [div_eq_mul_inv] at H ⊢
  calc
    _=Complex.Gamma (z r y)*(Complex.Gamma (z r y+n)*(n.factorial:ℂ)⁻¹)*
        Complex.Gamma (zbar r y)^2*((X r k:ℂ)-z r y)⁻¹:=by ring
    _=_:=by rw [H];ring

theorem row_true (r n k:ℕ) (y:ℝ):ker true r n k y=ker false r 0 k y*M (zbar r y) n:=by
  unfold ker kernel
  simp only [ite_true,Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  have H:=gamma_jet (show 0<(zbar r y).re by rw [zbar_real];positivity) n
  simp only [div_eq_mul_inv] at H ⊢
  calc
    _=Complex.Gamma (z r y)^2*(Complex.Gamma (zbar r y+n)*(n.factorial:ℂ)⁻¹)*
        Complex.Gamma (zbar r y)*((X r k:ℂ)-z r y)⁻¹:=by ring
    _=_:=by rw [H];ring

theorem bar (r:ℕ) (y:ℝ):zbar r y=(aQ r:ℂ)-z r y:=by
  unfold zbar aQ z
  push_cast;ring

theorem cast_w (r n i:ℕ):(w r n i:ℂ)=(-1:ℂ)^i*M ((aQ r:ℂ)+i) (n-i):=by
  unfold w M
  push_cast
  rw [poch_cast]
  push_cast;ring

theorem fixed (r n k:ℕ):
    ker true r n k=fun y=>∑i∈range (n+1),(w r n i:ℂ)*ker false r i k y:=by
  funext y
  rw [row_true,bar,finite,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [cast_w,row_false r i k y]
  ring

theorem coefficient_positive (r n k j:ℕ):0<coefficient r n k j:=by
  unfold coefficient V X
  have G:0<Gamma (MellinOddRRAllOddBarnesOuterCore.Y r n+j):=Gamma_pos_of_pos (by unfold MellinOddRRAllOddBarnesOuterCore.Y;positivity)
  have P:0<(poch ((k:ℚ)+r+4) (j+1):ℝ):=by
    exact_mod_cast MellinOddKKPrimaryAngularNormalization.positive (by positivity:0<(k:ℚ)+r+4) (j+1)
  have W:0<Gamma (A r+(j:ℝ)):=Gamma_pos_of_pos (by unfold A;positivity)
  have N:0<Gamma (A r+(n:ℝ)):=Gamma_pos_of_pos (by unfold A;positivity)
  positivity

theorem integrable (B:Input) (r n k:ℕ):Integrable (ker false r n k):=by
  unfold ker
  simp only [Bool.false_eq_true,ite_false]
  apply Integrable.div_const
  by_contra H
  have E:=(B r n k).2
  rw [integral_undef H,mul_zero] at E
  have T:=congrArg Complex.re E
  simp only [Complex.zero_re,Complex.ofReal_re] at T
  have S:=((B r n k).1).sum_le_tsum {0} (fun j _=>(coefficient_positive r n k j).le)
  rw [sum_singleton] at S
  exact ((coefficient_positive r n k 0).trans_le S).ne' T.symm

#print axioms fixed
#print axioms integrable
end
end AdS4CFT3.MellinOddRRAllOddBarnesCrossingKernel
