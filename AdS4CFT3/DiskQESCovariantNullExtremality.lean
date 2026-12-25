import AdS4CFT3.DiskQESCovariantArea

/-!
# Extremality on the vacuum null cone is not automatic area invariance

Every cut of the cone has the same area element in the angular
chart, but only the extremal cut also has vanishing *transverse*
first variation. The exact pointwise derivative of Lorentzian area
under temporal deformation is the Jacobi flux of the reciprocal
radius f=e⁻ʰ, not of h itself. This is the linear field on the cone
(cf. Casini–Testé–Torroba, arXiv:1802.04278).
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def polarProduct (t p q a b : ℝ) := ang t*p*a+q*b/ang t
def derivativeTest (t u h τ φ p q A B c d η : ℝ) :=
  surfaceArea t u h τ φ p q (A+η*c) (B+η*d)

theorem affine_K (t A B c d : ℝ) :
    HasDerivAt (fun η=>K t (A+η*c) (B+η*d)) (2*polarProduct t A B c d) 0 := by
  have C:=((hasDerivAt_id' (0:ℝ)).mul_const c).const_add A
  have D:=((hasDerivAt_id' (0:ℝ)).mul_const d).const_add B
  apply (((C.fun_pow 2).const_mul (ang t)).fun_add ((D.fun_pow 2).div_const (ang t))).congr_deriv
  unfold polarProduct; ring

theorem squared_minor_at_null (σ h p q c d : ℝ) :
    HasDerivAt (fun η=>(minor p q (σ*exp h*p+η*c) (σ*exp h*q+η*d))^2) 0 0 := by
  let m:=fun η:ℝ=>minor p q (σ*exp h*p+η*c) (σ*exp h*q+η*d)
  have M : DifferentiableAt ℝ m 0 := by unfold m minor; fun_prop
  have z : m 0=0 := by unfold m minor; ring
  apply (M.hasDerivAt.fun_pow 2).congr_deriv; rw [z]; ring

theorem null_determinant {σ : ℝ} (unit : σ^2=1) (t h p q : ℝ) :
    determinant t h p q (σ*exp h*p) (σ*exp h*q)=1 := by
  have A:=null_isometry unit h p p; have B:=null_isometry unit h q q
  unfold determinant K minor
  rw [show p*(σ*exp h*q)-q*(σ*exp h*p)=0 by ring,zero_pow two_ne_zero,mul_zero,sub_zero]
  linear_combination -(ang t)*A-(1/ang t)*B

theorem transverse_gram_jet (σ t h p q c d : ℝ) :
    HasDerivAt (fun η=>determinant t h p q (σ*exp h*p+η*c) (σ*exp h*q+η*d))
      (-2*σ*exp (-h)*polarProduct t p q c d) 0 := by
  have Kd:=affine_K t (σ*exp h*p) (σ*exp h*q) c d
  have Md:=squared_minor_at_null σ h p q c d
  apply (((Kd.const_mul (redshift h)).const_sub (1+K t p q)).fun_sub (Md.const_mul (redshift h))).congr_deriv
  unfold redshift polarProduct; rw [exp_neg]; field_simp [(exp_pos h).ne'] <;> ring

theorem true_transverse_area_jet {σ t : ℝ} (unit : σ^2=1) (I : t∈Ioo (0:ℝ) 1) (u h τ φ p q c d : ℝ) :
    HasDerivAt (derivativeTest t u h τ φ p q (σ*exp h*p) (σ*exp h*q) c d)
      ((-σ*exp (-h))*polarProduct t p q c d/t^2) 0 := by
  let B:=fun η=>determinant t h p q (σ*exp h*p+η*c) (σ*exp h*q+η*d)
  have J:=transverse_gram_jet σ t h p q c d
  have b0 : B 0=1 := by simpa [B] using null_determinant unit t h p q
  have C : HasDerivAt B (-2*σ*exp (-h)*polarProduct t p q c d) 0 := J
  have V : HasDerivAt (fun x=>sqrt (B x)/t^2) ((-σ*exp (-h))*polarProduct t p q c d/t^2) 0 := by
    apply ((C.sqrt (by rw [b0]; norm_num)).div_const (t^2)).congr_deriv
    rw [b0,sqrt_one]; ring
  apply V.congr_of_eventuallyEq
  filter_upwards [C.continuousAt.eventually (Ioi_mem_nhds (show 0<B 0 by rw [b0]; norm_num))] with η e
  exact true_area I _ _ _ _ _ _ _ _ e.le

def inverseRadius (h : ℝ) := exp (-h)

theorem inverse_radius_jet {f : ℝ→ℝ} {x k : ℝ} (D : HasDerivAt f k x) :
    HasDerivAt (fun s=>inverseRadius (f s)) (-inverseRadius (f x)*k) x := by
  apply D.neg.exp.congr_deriv; unfold inverseRadius; simp only [Pi.neg_apply]; ring

theorem transverse_flux (t h p q c d σ : ℝ) :
    ((-σ*exp (-h))*polarProduct t p q c d/t^2)=
      σ*(radialWeight t*(-inverseRadius h*p)*c+angularWeight t*(-inverseRadius h*q)*d) := by
  unfold polarProduct inverseRadius radialWeight angularWeight; ring

#print axioms true_transverse_area_jet
#print axioms transverse_flux
end AdS4CFT3.DiskQES.Covariant
