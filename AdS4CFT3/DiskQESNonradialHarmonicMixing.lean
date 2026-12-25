import AdS4CFT3.DiskQESNonradialDivergenceCore
import AdS4CFT3.DiskQESNonradialQuarticHarmonic

/-!
# Genuine third-harmonic mixing in the nonlinear disk extremality current

The normal graph h=u(t)cos(nφ) has linear weights in n and geometric
norm containing zero and 2n harmonics. Its actual cubic current,
previously derived from the full pullback area, contains exactly n
and 3n. Compute both radial cosine coefficients and angular sine
coefficients including their relative signs. The third harmonic is
nonzero whenever A≠B and the corresponding slope is nonzero.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic
open AnnularRT

def modeRadialEnergy (v : ℝ→ℝ) (t : ℝ) := ang t*(v t)^2
def modeAngularEnergy (n : ℝ) (u : ℝ→ℝ) (t : ℝ) := n^2*(u t)^2/ang t
def modeLinearR (n : ℝ) (v : ℝ→ℝ) (t φ : ℝ) := radialWeight t*v t*cos (n*φ)
def modeLinearA (n : ℝ) (u : ℝ→ℝ) (t φ : ℝ) := -n*angularWeight t*u t*sin (n*φ)
def modeNorm (n : ℝ) (u v : ℝ→ℝ) (t φ : ℝ) :=
  harmonicPower n (modeRadialEnergy v t) (modeAngularEnergy n u t) φ

def radOne (n : ℝ) (u v : ℝ→ℝ) (t : ℝ) :=
  -radialWeight t*v t*(3*modeRadialEnergy v t+modeAngularEnergy n u t)/8
def radThree (n : ℝ) (u v : ℝ→ℝ) (t : ℝ) :=
  -radialWeight t*v t*(modeRadialEnergy v t-modeAngularEnergy n u t)/8
def angOne (n : ℝ) (u v : ℝ→ℝ) (t : ℝ) :=
  n*angularWeight t*u t*(modeRadialEnergy v t+3*modeAngularEnergy n u t)/8
def angThree (n : ℝ) (u v : ℝ→ℝ) (t : ℝ) :=
  n*angularWeight t*u t*(modeRadialEnergy v t-modeAngularEnergy n u t)/8

theorem cosine_cubic_decompose (A B φ : ℝ) :
    cos φ*(A*cos φ^2+B*sin φ^2)=
      (3*A+B)/4*cos φ+(A-B)/4*cos (3*φ) := by
  rw [cos_three_mul]
  linear_combination (B*cos φ)*(sin_sq_add_cos_sq φ)

theorem sine_cubic_decompose (A B φ : ℝ) :
    sin φ*(A*cos φ^2+B*sin φ^2)=
      (A+3*B)/4*sin φ+(A-B)/4*sin (3*φ) := by
  rw [sin_three_mul]
  linear_combination (A*sin φ)*(sin_sq_add_cos_sq φ)

theorem radial_cubic_harmonics (n : ℝ) (u v : ℝ→ℝ) (t φ : ℝ) :
    cubicProfile (fun φ=>modeLinearR n v t φ) (fun φ=>modeNorm n u v t φ) φ=
      radOne n u v t*cos (n*φ)+radThree n u v t*cos (3*n*φ) := by
  unfold cubicProfile modeLinearR modeNorm harmonicPower radOne radThree
  rw [mul_assoc (3:ℝ) n φ]
  have E:=cosine_cubic_decompose (modeRadialEnergy v t) (modeAngularEnergy n u t) (n*φ)
  linear_combination -(radialWeight t*v t/2)*E

theorem angular_cubic_harmonics (n : ℝ) (u v : ℝ→ℝ) (t φ : ℝ) :
    cubicProfile (fun φ=>modeLinearA n u t φ) (fun φ=>modeNorm n u v t φ) φ=
      angOne n u v t*sin (n*φ)+angThree n u v t*sin (3*n*φ) := by
  unfold cubicProfile modeLinearA modeNorm harmonicPower angOne angThree
  rw [mul_assoc (3:ℝ) n φ]
  have E:=sine_cubic_decompose (modeRadialEnergy v t) (modeAngularEnergy n u t) (n*φ)
  linear_combination (n*angularWeight t*u t/2)*E

theorem radial_third_harmonic_nonzero {n : ℝ} (u v : ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (V : v t≠0) (A : modeRadialEnergy v t≠modeAngularEnergy n u t) :
    radThree n u v t≠0 := by
  have P : 0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  unfold radThree
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr P.ne') V) (sub_ne_zero.mpr A)) (by norm_num)

theorem angular_third_harmonic_nonzero {n : ℝ} (u v : ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (N : n≠0) (U : u t≠0) (A : modeRadialEnergy v t≠modeAngularEnergy n u t) :
    angThree n u v t≠0 := by
  have P : 0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  unfold angThree
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero N P.ne') U) (sub_ne_zero.mpr A)) (by norm_num)

def sourceOne (n : ℝ) (u v : ℝ→ℝ) (t : ℝ) :=
  deriv (radOne n u v) t+n*angOne n u v t
def sourceThree (n : ℝ) (u v : ℝ→ℝ) (t : ℝ) :=
  deriv (radThree n u v) t+3*n*angThree n u v t

theorem radial_cubic_divergence (n : ℝ) (u v : ℝ→ℝ) {t : ℝ}
    (D1 : DifferentiableAt ℝ (radOne n u v) t) (D3 : DifferentiableAt ℝ (radThree n u v) t)
    (φ : ℝ) :
    deriv (cubicProfile (fun t=>modeLinearR n v t φ) (fun t=>modeNorm n u v t φ)) t=
      deriv (radOne n u v) t*cos (n*φ)+deriv (radThree n u v) t*cos (3*n*φ) := by
  have E : cubicProfile (fun t=>modeLinearR n v t φ) (fun t=>modeNorm n u v t φ)=
      (fun t=>radOne n u v t*cos (n*φ)+radThree n u v t*cos (3*n*φ)) := by
    funext x
    have Q:=radial_cubic_harmonics n u v x φ
    unfold cubicProfile at Q ⊢
    exact Q
  rw [E]
  have D:=((D1.hasDerivAt.mul_const (cos (n*φ))).fun_add (D3.hasDerivAt.mul_const (cos (3*n*φ))))
  exact D.deriv

theorem angular_cubic_divergence (n : ℝ) (u v : ℝ→ℝ) (t φ : ℝ) :
    deriv (cubicProfile (fun φ=>modeLinearA n u t φ) (fun φ=>modeNorm n u v t φ)) φ=
      n*angOne n u v t*cos (n*φ)+3*n*angThree n u v t*cos (3*n*φ) := by
  have E : cubicProfile (fun φ=>modeLinearA n u t φ) (fun φ=>modeNorm n u v t φ)=
    (fun φ=>angOne n u v t*sin (n*φ)+angThree n u v t*sin (3*n*φ)) :=
    funext (angular_cubic_harmonics n u v t)
  rw [E]
  have A:=((hasDerivAt_id' φ).const_mul n).sin.const_mul (angOne n u v t)
  have B:=((hasDerivAt_id' φ).const_mul (3*n)).sin.const_mul (angThree n u v t)
  rw [(A.fun_add B).deriv]; ring

theorem cubic_euler_harmonics (n : ℝ) (u v : ℝ→ℝ) {t : ℝ}
    (D1 : DifferentiableAt ℝ (radOne n u v) t) (D3 : DifferentiableAt ℝ (radThree n u v) t)
    (φ : ℝ) :
    deriv (cubicProfile (fun t=>modeLinearR n v t φ) (fun t=>modeNorm n u v t φ)) t+
    deriv (cubicProfile (fun φ=>modeLinearA n u t φ) (fun φ=>modeNorm n u v t φ)) φ=
      sourceOne n u v t*cos (n*φ)+sourceThree n u v t*cos (3*n*φ) := by
  rw [radial_cubic_divergence n u v D1 D3,angular_cubic_divergence]; unfold sourceOne sourceThree; ring

#print axioms radial_cubic_harmonics
#print axioms angular_cubic_harmonics
#print axioms cubic_euler_harmonics
end AdS4CFT3.DiskQES.Harmonic
