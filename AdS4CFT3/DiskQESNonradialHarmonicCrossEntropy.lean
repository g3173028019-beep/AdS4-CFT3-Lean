import AdS4CFT3.DiskQESNonradialCorrectedEntropy
import AdS4CFT3.DiskQESAngularWeakSmoothSource

/-!
# The cubic harmonic correction's actual integrated cross and source terms

For h₀=u(t)cos(nφ) and h₃=v(t)cos(nφ)+z(t)cos(3nφ),
the true Jacobi cross form projects only onto v. The 3n
mode is orthogonal in both its radial and angular derivatives.
The entropy source j(t)cos(nφ) has exactly the same projection,
with the correct π rather than 2π normalization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Harmonic

theorem nonzero_cosine_mean {n : ℕ} (N : 0<n):
    ∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ)=0 := by
  have P:(n:ℝ)≠0:=by exact_mod_cast N.ne'
  have D (φ:ℝ):HasDerivAt (fun φ=>sin ((n:ℝ)*φ)/(n:ℝ)) (cos ((n:ℝ)*φ)) φ:=by
    apply (((hasDerivAt_id' φ).const_mul (n:ℝ)).sin.div_const (n:ℝ)).congr_deriv
    field_simp [P]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _=>D φ) ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have E:sin ((n:ℝ)*(2*π))=0:=by simpa only [zero_add,sin_zero] using sin_add_nat_mul_two_pi 0 n
  simp [E]

theorem odd_harmonic_products (n φ : ℝ):
    cos (n*φ)*cos (3*n*φ)=(cos (4*n*φ)+cos (2*n*φ))/2 ∧
    sin (n*φ)*sin (3*n*φ)=(cos (2*n*φ)-cos (4*n*φ))/2 := by
  have A:4*n*φ=n*φ+3*n*φ:=by ring
  have B:2*n*φ=3*n*φ-n*φ:=by ring
  rw [A,B,cos_add,cos_sub]
  constructor <;>ring

theorem cosine_third_orthogonal {n : ℕ} (N : 0<n):
    ∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ)*cos (3*n*φ)=0 := by
  have E:(fun φ:ℝ=>cos ((n:ℝ)*φ)*cos (3*n*φ))=
      fun φ=>(cos (((4*n:ℕ):ℝ)*φ)+cos (((2*n:ℕ):ℝ)*φ))/2:=by
    funext φ;push_cast;exact (odd_harmonic_products n φ).1
  have A:Continuous (fun x:ℝ=>cos (((4*n:ℕ):ℝ)*x)):=by fun_prop
  have B:Continuous (fun x:ℝ=>cos (((2*n:ℕ):ℝ)*x)):=by fun_prop
  rw [E,intervalIntegral.integral_div,intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
    nonzero_cosine_mean (by omega : 0<4*n),nonzero_cosine_mean (by omega : 0<2*n),add_zero,zero_div]

theorem sine_third_orthogonal {n : ℕ} (N : 0<n):
    ∫φ in (0:ℝ)..2*π,sin ((n:ℝ)*φ)*sin (3*n*φ)=0 := by
  have E:(fun φ:ℝ=>sin ((n:ℝ)*φ)*sin (3*n*φ))=
      fun φ=>(cos (((2*n:ℕ):ℝ)*φ)-cos (((4*n:ℕ):ℝ)*φ))/2:=by
    funext φ;push_cast;exact (odd_harmonic_products n φ).2
  have A:Continuous (fun x:ℝ=>cos (((2*n:ℕ):ℝ)*x)):=by fun_prop
  have B:Continuous (fun x:ℝ=>cos (((4*n:ℕ):ℝ)*x)):=by fun_prop
  rw [E,intervalIntegral.integral_div,intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
    nonzero_cosine_mean (by omega : 0<2*n),nonzero_cosine_mean (by omega : 0<4*n),sub_self,zero_div]

theorem cosine_square_mean {n : ℕ} (N : 0<n):
    (∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ)^2)=π := by
  simpa [wave] using square_integral N 1 0

theorem sine_square_mean {n : ℕ} (N : 0<n):
    (∫φ in (0:ℝ)..2*π,sin ((n:ℝ)*φ)^2)=π := by
  simpa [wave] using square_integral N 0 1

def crossModeR (n : ℝ) (v z : ℝ→ℝ) (x : ℝ×ℝ) :=
  v x.1*cos (n*x.2)+z x.1*cos (3*n*x.2)
def crossModeA (n : ℝ) (v z : ℝ→ℝ) (x : ℝ×ℝ) :=
  -n*v x.1*sin (n*x.2)-3*n*z x.1*sin (3*n*x.2)

theorem actual_cross_projection {n : ℕ} (N : 0<n) (t u du v dv z dz : ℝ):
    (∫φ in (0:ℝ)..2*π,crossDensity t (du*cos ((n:ℝ)*φ)) (-n*u*sin ((n:ℝ)*φ))
      (dv*cos (n*φ)+dz*cos (3*n*φ)) (-n*v*sin (n*φ)-3*n*z*sin (3*n*φ))) =
      π*(radialWeight t*du*dv+(n:ℝ)^2*angularWeight t*u*v) := by
  let f:=fun φ:ℝ=>(radialWeight t*du*dv)*cos ((n:ℝ)*φ)^2
  let g:=fun φ:ℝ=>(radialWeight t*du*dz)*(cos ((n:ℝ)*φ)*cos (3*n*φ))
  let h:=fun φ:ℝ=>((n:ℝ)^2*angularWeight t*u*v)*sin ((n:ℝ)*φ)^2
  let k:=fun φ:ℝ=>(3*(n:ℝ)^2*angularWeight t*u*z)*(sin ((n:ℝ)*φ)*sin (3*n*φ))
  have C1 : Continuous f:=by unfold f;fun_prop
  have C2 : Continuous g:=by unfold g;fun_prop
  have C3 : Continuous h:=by unfold h;fun_prop
  have C4 : Continuous k:=by unfold k;fun_prop
  have E : (fun φ:ℝ=>crossDensity t (du*cos ((n:ℝ)*φ)) (-n*u*sin ((n:ℝ)*φ))
      (dv*cos (n*φ)+dz*cos (3*n*φ)) (-n*v*sin (n*φ)-3*n*z*sin (3*n*φ)))=
      fun φ=>f φ+g φ+h φ+k φ:=by
    funext φ; unfold f g h k crossDensity;ring
  rw [E]
  have A4 := intervalIntegral.integral_add (μ:=volume) (((C1.add C2).add C3).intervalIntegrable (0:ℝ) (2*π)) (C4.intervalIntegrable _ _)
  change (∫φ in (0:ℝ)..2*π,f φ+g φ+h φ+k φ)=
    (∫φ in (0:ℝ)..2*π,f φ+g φ+h φ)+(∫φ in (0:ℝ)..2*π,k φ) at A4
  have A3 := intervalIntegral.integral_add (μ:=volume) ((C1.add C2).intervalIntegrable (0:ℝ) (2*π)) (C3.intervalIntegrable _ _)
  change (∫φ in (0:ℝ)..2*π,f φ+g φ+h φ)=
    (∫φ in (0:ℝ)..2*π,f φ+g φ)+(∫φ in (0:ℝ)..2*π,h φ) at A3
  have A2 := intervalIntegral.integral_add (μ:=volume) (C1.intervalIntegrable (0:ℝ) (2*π)) (C2.intervalIntegrable _ _)
  rw [A4,A3,A2]
  unfold f g h k
  simp only [intervalIntegral.integral_const_mul,cosine_square_mean N,sine_square_mean N,
    cosine_third_orthogonal N,sine_third_orthogonal N,mul_zero,add_zero]
  ring

theorem actual_source_projection {n : ℕ} (N : 0<n) (j v z : ℝ):
    (∫φ in (0:ℝ)..2*π,j*cos ((n:ℝ)*φ)*(v*cos (n*φ)+z*cos (3*n*φ)))=π*j*v := by
  have E:(fun φ:ℝ=>j*cos ((n:ℝ)*φ)*(v*cos (n*φ)+z*cos (3*n*φ)))=
      fun φ=>j*v*cos ((n:ℝ)*φ)^2+j*z*(cos ((n:ℝ)*φ)*cos (3*n*φ)):=by funext φ;ring
  rw [E,intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,cosine_square_mean N,cosine_third_orthogonal N,mul_zero,add_zero]
    ring
  · exact (by fun_prop : Continuous (fun φ:ℝ=>j*v*cos ((n:ℝ)*φ)^2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun φ:ℝ=>j*z*(cos ((n:ℝ)*φ)*cos (3*n*φ)))).intervalIntegrable _ _

#print axioms actual_cross_projection
end AdS4CFT3.DiskQES.Harmonic
