import AdS4CFT3.RankOneMassWard
import AdS4CFT3.ScalarContact
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Independent free-field normalization of the rank-one stress check

At unit axial separation the conformal shear correlator T₁₂T₁₂ equals C_T/2.
We evaluate the connected Wick contractions of the improved free real scalar
using actual coordinate derivatives of the Green kernel (4π|x|)⁻¹. The
Gaussian Wick rule and its improvement are the defining free-field inputs. -/
noncomputable section
namespace AdS4CFT3.FreeStress
open Real AdS4CFT3.CFT.Spin

def amp : ℝ := 1/(4*π)
def rad (s p x : ℝ) := (s+x^2)^p

lemma rad_has {s : ℝ} (hs : 0<s) (p x : ℝ) :
    HasDerivAt (rad s p) (2*p*x*rad s (p-1) x) x := by
  have hh : HasDerivAt (fun t:ℝ => s+t^2) (2*x) x := by
    convert ((hasDerivAt_id' x).fun_pow 2).const_add s using 1; simp
  apply (hh.rpow_const (p:=p) (Or.inl (show s+x^2≠0 by positivity))).congr_deriv
  dsimp only [rad]; ring

lemma radial_first {s : ℝ} (hs : 0<s) (p : ℝ) : iteratedDeriv 1 (rad s p) 0=0 := by
  rw [iteratedDeriv_one,(rad_has hs p 0).deriv]; ring

lemma radial_second {s : ℝ} (hs : 0<s) (p : ℝ) :
    iteratedDeriv 2 (rad s p) 0=2*p*s^(p-1) := by
  have hf : deriv (rad s p)=(fun x : ℝ => (2*p*x)*rad s (p-1) x) := funext fun x => (rad_has hs p x).deriv
  rw [show 2=1+(1:ℕ) by decide,iteratedDeriv_succ,iteratedDeriv_one,hf]
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul (2*p)).fun_mul (rad_has hs (p-1) 0)).deriv
  simpa [rad] using h

/-- Numerator-free axial jet of |x|^{2p} at unit axial separation,
where nₓ,nᵧ count derivatives in the two transverse coordinates. -/
def jet (p : ℝ) (nx ny : ℕ) :=
  iteratedDeriv ny (fun y : ℝ => iteratedDeriv nx (rad (1+y^2) p) 0) 0

lemma jet0 (p : ℝ) (n : ℕ) : jet p 0 n = iteratedDeriv n (rad 1 p) 0 := by
  simp [jet,rad]; rfl

lemma jet1 (p : ℝ) (n : ℕ) : jet p 1 n=0 := by
  unfold jet
  rw [show (fun y : ℝ => iteratedDeriv 1 (rad (1+y^2) p) 0)=(fun _ => (0:ℝ)) by
    funext y; apply radial_first; positivity]
  simp

lemma jet2 (p : ℝ) (n : ℕ) : jet p 2 n=2*p*iteratedDeriv n (rad 1 (p-1)) 0 := by
  unfold jet
  rw [show (fun y : ℝ => iteratedDeriv 2 (rad (1+y^2) p) 0)=(fun y : ℝ => 2*p*rad 1 (p-1) y) by
    funext y; exact radial_second (by positivity) p,iteratedDeriv_const_mul_field]


/-- The scalar jets used in Wick are restrictions of the normalized flat
Green representative on the full unit-separation transverse plane. -/
def plane (x y : ℝ) : CFT.E3 := WithLp.toLp 2 ![x,y,1]
lemma plane_propagator (x y : ℝ) :
    amp*rad (1+y^2) (-1/2) x = (4*π*‖plane x y‖)⁻¹ := by
  have hs : ‖plane x y‖^2=1+y^2+x^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]; simp [plane]; ring
  simp only [amp,rad]
  rw [show (-1/2:ℝ) = -(1/2:ℝ) by norm_num,←hs,Real.rpow_neg (sq_nonneg _),←Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]
  ring

inductive Mark | scalar | dx | dy | xy
def degrees : Mark → ℕ×ℕ
  | .scalar => (0,0)
  | .dx => (1,0)
  | .dy => (0,1)
  | .xy => (1,1)

/-- Each derivative at the second insertion acts on the separation with
an extra minus sign. -/
def cov (a b : Mark) := (-1:ℝ)^((degrees b).1+(degrees b).2)*amp*
  jet (-1/2) ((degrees a).1+(degrees b).1) ((degrees a).2+(degrees b).2)
def wick (a b c d : Mark) := cov a c*cov b d+cov a d*cov b c
/-- Off-diagonal canonical stress improved by −∂₁∂₂φ²/8 is
3(∂₁φ)(∂₂φ)/4−φ∂₁∂₂φ/4. -/
def scalarShear :=
  (3/4:ℝ)^2*wick .dx .dy .dx .dy -
  (3/4:ℝ)*(1/4)*(wick .dx .dy .scalar .xy+wick .scalar .xy .dx .dy) +
  (1/4:ℝ)^2*wick .scalar .xy .scalar .xy

theorem scalar_shear : scalarShear=3/4*amp^2 := by
  norm_num [scalarShear,wick,cov,degrees,jet0,jet1,jet2,radial_first (by norm_num : (0:ℝ)<1),
    radial_second (by norm_num : (0:ℝ)<1),rad]
  ring

def point : X := ![0,0,1]
theorem unit_shear : tensorTwo 3 point 0 1 0 1=1/2 := by
  norm_num [tensorTwo,shape,reflection,sqr,dot,Fin.sum_univ_three,point,δ]

/-- The free real scalar contributes exactly one bootstrap unit under the
position normalization, independently of a mass Ward identity. -/
theorem scalar_position : scalarShear=(3/(32*π^2))*tensorTwo 3 point 0 1 0 1 := by
  rw [scalar_shear,unit_shear,amp]
  ring

end AdS4CFT3.FreeStress
