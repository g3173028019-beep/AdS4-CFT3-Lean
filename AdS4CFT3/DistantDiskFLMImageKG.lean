import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Actual Euclidean KG equation for the two AdS₄ conformally coupled image kernels

For a tangential boundary radius r>0 the flat four-dimensional
Laplacian contains ∂ᵣ²+2∂ᵣ/r. The Euclidean AdS KG operator at
m²L²=−2 acting on z times a flat image pole reduces to z³ times that
Laplacian. We differentiate the rational kernels themselves and keep
the stripped Neumann versus Dirichlet boundary condition separate.
The normalization of the delta function at coincidence is standard
free-field input; this file proves the off-source equations.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.Images

def denom (r z a : ℝ) := r^2+(z-a)^2
def pole (r z a : ℝ) := (denom r z a)⁻¹
def first (v D : ℝ) := -2*v/D^2
def second (v D : ℝ) := -2/D^2+8*v^2/D^3
def flatImage (σ a r z : ℝ) := pole r z a+σ*pole r z (-a)
def withDepth (σ a r z : ℝ) := z*flatImage σ a r z

theorem denominator_pos {r : ℝ} (rp : 0<r) (z a : ℝ) : 0<denom r z a :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos rp) (sq_nonneg _)

theorem inverse_jet {F : ℝ→ℝ} {x v D : ℝ} (J : HasDerivAt F (2*v) x) (id : F x=D) (p : D≠0) :
    HasDerivAt (fun t=>(F t)⁻¹) (first v D) x := by
  apply (J.inv (id ▸ p)).congr_deriv
  rw [id]; unfold first; ring

theorem slope_jet {F V : ℝ→ℝ} {x v D : ℝ} (J : HasDerivAt F (2*v) x) (id : F x=D)
    (K : HasDerivAt V 1 x) (val : V x=v) (p : D≠0) :
    HasDerivAt (fun t=>first (V t) (F t)) (second v D) x := by
  apply ((K.const_mul (-2)).fun_div (J.fun_pow 2) (by rw [id]; exact pow_ne_zero 2 p)).congr_deriv
  rw [id,val]; unfold second; field_simp [p] <;> ring

theorem radial_denom (r z a : ℝ) : HasDerivAt (fun x=>denom x z a) (2*r) r := by
  apply (((hasDerivAt_id' r).fun_pow 2).add_const ((z-a)^2)).congr_deriv; ring

theorem normal_denom (r z a : ℝ) : HasDerivAt (fun x=>denom r x a) (2*(z-a)) z := by
  apply ((((hasDerivAt_id' z).sub_const a).fun_pow 2).const_add (r^2)).congr_deriv; ring

theorem radial_pole {r : ℝ} (rp : 0<r) (z a : ℝ) :
    HasDerivAt (fun x=>pole x z a) (first r (denom r z a)) r ∧
    HasDerivAt (fun x=>first x (denom x z a)) (second r (denom r z a)) r :=
  ⟨inverse_jet (radial_denom r z a) rfl (denominator_pos rp z a).ne',
    slope_jet (radial_denom r z a) rfl (hasDerivAt_id' r) rfl (denominator_pos rp z a).ne'⟩

theorem normal_pole {r : ℝ} (rp : 0<r) (z a : ℝ) :
    HasDerivAt (fun x=>pole r x a) (first (z-a) (denom r z a)) z ∧
    HasDerivAt (fun x=>first (x-a) (denom r x a)) (second (z-a) (denom r z a)) z :=
  ⟨inverse_jet (normal_denom r z a) rfl (denominator_pos rp z a).ne',
    slope_jet (normal_denom r z a) rfl ((hasDerivAt_id' z).sub_const a) rfl (denominator_pos rp z a).ne'⟩

theorem flat_harmonic {r : ℝ} (rp : 0<r) (z a : ℝ) :
    second r (denom r z a)+2/r*first r (denom r z a)+second (z-a) (denom r z a)=0 := by
  have P:=(denominator_pos rp z a).ne'
  unfold first second; field_simp [rp.ne',P]; unfold denom; ring

def fpR (σ a r z : ℝ) := first r (denom r z a)+σ*first r (denom r z (-a))
def fpZ (σ a r z : ℝ) := first (z-a) (denom r z a)+σ*first (z-(-a)) (denom r z (-a))
def ppR (σ a r z : ℝ) := second r (denom r z a)+σ*second r (denom r z (-a))
def ppZ (σ a r z : ℝ) := second (z-a) (denom r z a)+σ*second (z-(-a)) (denom r z (-a))

theorem image_radial_jets (σ a : ℝ) {r : ℝ} (rp : 0<r) (z : ℝ) :
    HasDerivAt (fun x=>flatImage σ a x z) (fpR σ a r z) r ∧
    HasDerivAt (fun x=>fpR σ a x z) (ppR σ a r z) r :=
  ⟨(radial_pole rp z a).1.fun_add ((radial_pole rp z (-a)).1.const_mul σ),
   (radial_pole rp z a).2.fun_add ((radial_pole rp z (-a)).2.const_mul σ)⟩

theorem image_normal_jets (σ a : ℝ) {r : ℝ} (rp : 0<r) (z : ℝ) :
    HasDerivAt (flatImage σ a r) (fpZ σ a r z) z ∧ HasDerivAt (fpZ σ a r) (ppZ σ a r z) z :=
  ⟨(normal_pole rp z a).1.fun_add ((normal_pole rp z (-a)).1.const_mul σ),
   (normal_pole rp z a).2.fun_add ((normal_pole rp z (-a)).2.const_mul σ)⟩

def kg (f : ℝ→ℝ→ℝ) (r z : ℝ) :=
  z^2*(deriv (fun x=>deriv (fun y=>f y z) x) r+2/r*deriv (fun x=>f x z) r+
    deriv (fun x=>deriv (f r) x) z)-2*z*deriv (f r) z+2*f r z

theorem actual_KG_image (σ a : ℝ) {r : ℝ} (rp : 0<r) (z : ℝ) : kg (withDepth σ a) r z=0 := by
  have R (x:ℝ) (hx:0<x) : HasDerivAt (fun y=>withDepth σ a y z) (z*fpR σ a x z) x :=
    ((image_radial_jets σ a hx z).1).const_mul z
  have RR : HasDerivAt (fun x=>deriv (fun y=>withDepth σ a y z) x) (z*ppR σ a r z) r := by
    apply (((image_radial_jets σ a rp z).2).const_mul z).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds rp] with x h using (R x h).deriv
  have Z (x:ℝ) : HasDerivAt (withDepth σ a r) (flatImage σ a r x+x*fpZ σ a r x) x := by
    apply ((hasDerivAt_id' x).fun_mul (image_normal_jets σ a rp x).1).congr_deriv; ring
  have ZZ : HasDerivAt (fun x=>deriv (withDepth σ a r) x) (2*fpZ σ a r z+z*ppZ σ a r z) z := by
    have E : (fun x=>deriv (withDepth σ a r) x)=(fun x=>flatImage σ a r x+x*fpZ σ a r x) := funext (fun x=>(Z x).deriv)
    rw [E]; apply ((image_normal_jets σ a rp z).1.fun_add ((hasDerivAt_id' z).fun_mul (image_normal_jets σ a rp z).2)).congr_deriv; ring
  unfold kg; rw [RR.deriv,(R r rp).deriv,ZZ.deriv,(Z z).deriv]
  unfold withDepth ppR ppZ fpR
  have H:=flat_harmonic rp z (-a)
  linear_combination z^3*flat_harmonic rp z a+(z^3*σ)*H

theorem reflection_conditions {r : ℝ} (rp : 0<r) (a : ℝ) :
    flatImage (-1) a r 0=0 ∧ deriv (flatImage 1 a r) 0=0 := by
  rw [(image_normal_jets 1 a rp 0).1.deriv]
  simp [flatImage,fpZ,first,pole,denom]; ring

#print axioms actual_KG_image
#print axioms reflection_conditions
end AdS4CFT3.DistantDiskFLM.Images
