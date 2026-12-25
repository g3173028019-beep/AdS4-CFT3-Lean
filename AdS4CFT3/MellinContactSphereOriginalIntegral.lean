import AdS4CFT3.MellinContactSphereBetaTriangle
import AdS4CFT3.MellinContactSpherePolynomialProjection
/-!
# Integrate the original pole-canceling sphere contact functions

The two-dimensional contour has Re s=Re t=5/4 and uniform orientation.
The assertion concerns the actual product-measure integral of the
original unprojected R-symmetry-constant Mellin component, not merely
a rule assigning rational numbers to a factorial basis.
-/
namespace AdS4CFT3.MellinContactSphereOriginalIntegral
open Real MeasureTheory FourierTransform
open scoped FourierTransform
open MellinContactSphereBetaTriangle (Profile vertical pair six ft_cont)
open MellinContactSphereHalfMoments (poch basis)
open MellinContactSpherePolynomialProjection (Term Slot original subtracted monomials newton published)
noncomputable section

def mom (u:ℝ):ℂ:=(5/4:ℂ)+2*((-2*π*u:ℝ):ℂ)*Complex.I
def arg (a x:ℝ):ℂ:=(a:ℂ)+((-2*π*x:ℝ):ℂ)*Complex.I

theorem arg_re (a x): (arg a x).re=a:=by simp [arg,Complex.add_re,Complex.mul_re]
theorem mom_re (x): (mom x).re=5/4:=by simp [mom,Complex.add_re,Complex.mul_re]
theorem legs (x y:ℝ):(mom x+1)/2=arg (9/8) x ∧ (mom y-1)/2=arg (1/8) y:=by
  constructor <;> unfold mom arg <;> push_cast <;> ring

/-- Positive real parts keep every integration point strictly away
from every gamma pole, including after each nonnegative shift. -/
theorem gamma_shift {a:ℝ} (ha:0<a) (x:ℝ) (n:ℕ):
    Complex.Gamma (arg (a+n) x)=poch (arg a x) n*Complex.Gamma (arg a x):=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>
    have nz:arg (a+n) x≠0:=by
      intro H;have K:=congrArg Complex.re H
      rw [arg_re,Complex.zero_re] at K;linarith [Nat.cast_nonneg (α:=ℝ) n]
    have e:arg (a+(n+1:ℕ)) x=arg (a+n) x+1:=by unfold arg;push_cast;ring
    have e':arg (a+n) x=arg a x+n:=by unfold arg;push_cast;ring
    rw [e,Complex.Gamma_add_one _ nz,ih,e',poch];ring

theorem shift_pair {a:ℝ} (ha:0<a) (c x:ℝ) (n:ℕ):
    pair (a+n) c x=poch (arg a x) n*pair a c x:=by
  unfold pair vertical
  change Complex.Gamma (arg (a+n) x)*_=poch _ n*(Complex.Gamma (arg a x)*_)
  rw [gamma_shift ha];ring

abbrev area := (volume:Measure ℝ).prod (volume:Measure ℝ)
def density (i j:ℕ) (w:ℝ×ℝ):ℂ:=
  pair (1/8+j) (3/8) w.1*(pair (9/8+i) (3/8) w.2*pair (1/4) (1/4) (w.2+w.1))
def project (f:ℝ×ℝ→ℂ):ℂ:=(2*sqrt π:ℝ)*(∫w,f w ∂area)

theorem pair_data (P:Profile) {a c:ℝ} (ha:0<a) (hc:0<c):
    Integrable (pair a c) ∧ Continuous (pair a c) ∧
      ∀x,‖pair a c x‖≤‖(Gamma (a+c):ℂ)‖*(∫u,‖P.h a c u‖):=by
  have E:pair a c=(fun x=>(Gamma (a+c):ℂ)*𝓕 (P.h a c) x):=funext (P.vertical_pair ha hc)
  rw [E]
  refine ⟨(P.freqInt ha hc).const_mul _,continuous_const.mul (ft_cont _ (P.integ ha hc)),?_⟩
  intro x;rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)

theorem absolute (P:Profile) (i j:ℕ):Integrable (density i j) area:=by
  have A:=pair_data P (a:=9/8+i) (c:=3/8) (by positivity) (by norm_num)
  have E:=pair_data P (a:=1/8+j) (c:=3/8) (by positivity) (by norm_num)
  have B:=pair_data P (a:=1/4) (c:=1/4) (by norm_num) (by norm_num)
  apply ((E.1.norm.mul_prod A.1.norm).mul_const
    (‖(Gamma (1/4+1/4):ℂ)‖*(∫u,‖P.h (1/4) (1/4) u‖))).mono'
  · exact ((E.2.1.comp continuous_fst).mul ((A.2.1.comp continuous_snd).mul
      (B.2.1.comp (continuous_snd.add continuous_fst)))).aestronglyMeasurable
  · filter_upwards with w
    unfold density
    simp only [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (B.2.2 _) (norm_nonneg _))
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm

theorem projected_monomial (P:Profile) (i j:ℕ):
    project (density i j)=((basis i j:ℝ)*π^2:ℝ):=by
  rw [←MellinContactSphereBetaTriangle.physical P]
  unfold project six
  rw [integral_prod _ (absolute P i j)]
  simp only [density,integral_const_mul]

def weighted (xs:List Slot) (w:ℝ×ℝ):ℂ:=
  newton (mom w.2) (mom w.1) xs * density 0 0 w
def actual (c:Term) (w:ℝ×ℝ):ℂ:=
  monomials (mom w.2) (mom w.1) (original c) /
    ((2-mom w.1)*(mom w.2+mom w.1-2))*density 0 0 w

theorem distributed (i j:ℕ) (c:ℚ) (xs:List Slot):
    weighted ((i,j,c)::xs)=(fun w=>(c:ℂ)*density i j w+weighted xs w):=by
  funext w
  unfold weighted
  rw [newton,(legs w.2 w.1).1,(legs w.2 w.1).2]
  unfold density
  rw [shift_pair (a:=1/8) (by norm_num) (3/8) w.1 j,
      shift_pair (a:=9/8) (by norm_num) (3/8) w.2 i]
  simp only [Nat.cast_zero,add_zero]
  ring

theorem evaluated (P:Profile) (xs:List Slot):
    Integrable (weighted xs) area ∧
    project (weighted xs)=((MellinContactSpherePolynomialProjection.integrate xs:ℝ)*π^2:ℝ):=by
  induction xs with
  | nil=>
    have Z:weighted []=(fun _=>0):=by funext w;simp [weighted,newton]
    rw [Z];simp [project,MellinContactSpherePolynomialProjection.integrate]
  | cons e xs ih=>
    rcases e with ⟨i,j,c⟩
    rw [distributed]
    have I:= (absolute P i j).const_mul (c:ℂ)
    refine ⟨I.add ih.1,?_⟩
    have hm:=projected_monomial P i j
    have hx:=ih.2
    unfold project at hm hx ⊢
    rw [integral_add I ih.1,integral_const_mul,MellinContactSpherePolynomialProjection.integrate]
    push_cast at hm hx ⊢
    linear_combination (c:ℂ)*hm+hx

theorem no_apparent_poles (x y:ℝ):(2-mom y)*(mom x+mom y-2)≠0:=by
  apply mul_ne_zero <;> intro h <;> have H:=congrArg Complex.re h <;>
    simp [mom_re,Complex.sub_re,Complex.add_re] at H <;> norm_num at H

theorem true_sphere (P:Profile) (c:Term):
    Integrable (actual c) area ∧ project (actual c)=((published c:ℝ)*π^2:ℝ):=by
  have E:actual c=weighted (subtracted c):=by
    funext w;unfold actual weighted
    rw [MellinContactSpherePolynomialProjection.remove_poles]
    rw [mul_div_cancel_left₀ _ (no_apparent_poles w.2 w.1)]
  rw [E,←MellinContactSpherePolynomialProjection.sphere_responses]
  exact evaluated P _
#print axioms gamma_shift
#print axioms true_sphere
end
end AdS4CFT3.MellinContactSphereOriginalIntegral
