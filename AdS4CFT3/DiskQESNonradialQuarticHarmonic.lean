import AdS4CFT3.DiskQESNonradialAreaQuartic
import AdS4CFT3.DiskQESAngularProjection

/-!
# Actual quartic geometric angular coefficient of a nonzero disk harmonic

For a real mode h=u(t)cos(nφ), the true spatial Gram quadratic
is A cos²(nφ)+B sin²(nφ), A=a u'² and B=n²u²/a.
Its fourth area variation measures the full square of this quantity.
The exact angular normalization is π(3A²+2AB+3B²)/4,
not a product of separately averaged radial and angular energies.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Harmonic
open AnnularRT

theorem integrated_cos_nat {n : ℕ} (N : 0<n) :
    (∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ))=0 := by
  have nz : (n:ℝ)≠0:=by exact_mod_cast N.ne'
  have D (φ : ℝ) : HasDerivAt (fun x:ℝ=>sin ((n:ℝ)*x)/n) (cos ((n:ℝ)*φ)) φ := by
    apply (((hasDerivAt_id' φ).const_mul (n:ℝ)).sin.div_const _).congr_deriv
    field_simp [nz]
  have C : Continuous (fun φ:ℝ=>cos ((n:ℝ)*φ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _=>D φ) (C.intervalIntegrable ..)]
  have S : sin ((n:ℝ)*(2*Real.pi))=0 := by simpa only [zero_add,sin_zero] using sin_add_nat_mul_two_pi 0 n
  simp [S]

theorem cos_sq_mean_integral {n : ℕ} (N : 0<n) :
    (∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ)^2)=π := by
  simpa [wave] using square_integral N 1 0

def harmonicPower (n A B φ : ℝ) := A*cos (n*φ)^2+B*sin (n*φ)^2

theorem power_decompose (n A B φ : ℝ) :
    harmonicPower n A B φ=(A+B)/2+(A-B)/2*cos (2*n*φ) := by
  unfold harmonicPower; rw [mul_assoc (2:ℝ) n φ,cos_two_mul]
  linear_combination B*(sin_sq_add_cos_sq (n*φ))

theorem harmonic_power_square {n : ℕ} (N : 0<n) (A B : ℝ) :
    (∫φ in (0:ℝ)..2*π,harmonicPower n A B φ^2)=π*(3*A^2+2*A*B+3*B^2)/4 := by
  let C:=(A+B)/2; let D:=(A-B)/2
  have E (φ : ℝ) : harmonicPower n A B φ^2=
      C^2+2*C*D*cos (((2*n:ℕ):ℝ)*φ)+D^2*cos (((2*n:ℕ):ℝ)*φ)^2 := by
    rw [power_decompose]; push_cast; unfold C D; ring
  have F : Continuous (fun φ:ℝ=>cos (((2*n:ℕ):ℝ)*φ)) := by fun_prop
  have I : IntervalIntegrable (fun φ=>C^2+2*C*D*cos (((2*n:ℕ):ℝ)*φ)) volume 0 (2*π) :=
    (continuous_const.add (F.const_mul (2*C*D))).intervalIntegrable .. 
  have J : IntervalIntegrable (fun φ=>D^2*cos (((2*n:ℕ):ℝ)*φ)^2) volume 0 (2*π):=
    ((F.pow 2).const_mul (D^2)).intervalIntegrable ..
  simp_rw [E]
  rw [intervalIntegral.integral_add I J,intervalIntegral.integral_add intervalIntegrable_const
    ((F.const_mul (2*C*D)).intervalIntegrable ..),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integrated_cos_nat (by omega : 0<2*n),cos_sq_mean_integral (by omega : 0<2*n)]
  unfold C D; simp [smul_eq_mul]; ring

theorem modeK_exact (n t u v φ : ℝ) :
    K t (wave n v 0 φ) (waveFlux n u 0 φ)=
      harmonicPower n (ang t*v^2) (n^2*u^2/ang t) φ := by
  unfold K waveFlux wave harmonicPower; ring

def harmonicQuartic (n t u v : ℝ) :=
  let A:=ang t*v^2
  let B:=n^2*u^2/ang t
  π*(3*A^2+2*A*B+3*B^2)/(32*t^2)

theorem actual_harmonic_quartic {n : ℕ} (N : 0<n) (t u v : ℝ) :
    (∫φ in (0:ℝ)..2*π,quartic t (wave n v 0 φ) (waveFlux n u 0 φ))=
      harmonicQuartic n t u v := by
  unfold quartic harmonicQuartic
  simp_rw [modeK_exact,intervalIntegral.integral_div]
  rw [harmonic_power_square N]; ring

#print axioms harmonic_power_square
#print axioms actual_harmonic_quartic
end AdS4CFT3.DiskQES.Harmonic
