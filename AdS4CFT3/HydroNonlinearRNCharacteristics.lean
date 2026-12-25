import AdS4CFT3.HydroNonlinearRNComovingCharge
import AdS4CFT3.HydroNonlinearRNEulerFields

/-!
# Characteristic observables and causal velocities of charged RN flow

The neutral conformal sound slope c²=1/2 does not cease to be causal
at finite background velocity or charge. The two logarithmic Riemann
invariants are transported along their Doppler-shifted characteristic
families; the actual horizon charge tag travels on the third family.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 510000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def invariant (c p y : ℝ) := y+(2*c/3)*Real.log p
def invariantGrad (c p : ℝ) (dy dp : Covector) := combine 1 dy (2*c/(3*p)) dp

def characteristic (c y : ℝ) (d : Covector) := along y d+c*across y d
def velocity (c y : ℝ) := (Real.sinh y+c*Real.cosh y)/(Real.cosh y+c*Real.sinh y)

theorem differentiated_invariant {x c : ℝ} {p y : ℝ → ℝ} {p' y' : ℝ} (hp : HasDerivAt p p' x)
    (hy : HasDerivAt y y' x) (pp : 0<p x) :
    HasDerivAt (fun t=>invariant c (p t) (y t)) (y'+2*c/(3*p x)*p') x := by
  apply (hy.fun_add ((hp.log pp.ne').const_mul (2*c/3))).congr_deriv; ring

theorem invariant_identity {c p : ℝ} (pc : 0<p) (cs : c^2=1/2) (y : ℝ) (dp dy : Covector) :
    3*p*characteristic c y (invariantGrad c p dy dp)=
      (across y dp+3*p*along y dy)+c*(2*along y dp+3*p*across y dy) := by
  unfold characteristic invariantGrad; rw [along_combine,across_combine]
  field_simp [pc.ne']
  linear_combination (norm:=ring) (2*across y dp)*cs

theorem characteristic_pair_iff {c p : ℝ} (pc : 0<p) (cp : 0<c) (cs : c^2=1/2)
    (y : ℝ) (dp dy : Covector) :
    (energyWard p y dp dy=0 ∧ momentumWard p y dp dy=0) ↔
    (characteristic c y (invariantGrad c p dy dp)=0 ∧
     characteristic (-c) y (invariantGrad (-c) p dy dp)=0) := by
  rw [energy_momentum_iff]
  have a:=invariant_identity pc cs y dp dy
  have b:=invariant_identity (c:=-c) pc (by simpa only [neg_sq] using cs) y dp dy
  have pn:3*p≠0 := by positivity
  constructor
  · rintro ⟨e,m⟩; rw [e,m,mul_zero,add_zero] at a b
    exact ⟨(mul_eq_zero.mp a).resolve_left pn,(mul_eq_zero.mp b).resolve_left pn⟩
  · rintro ⟨e,m⟩; rw [e,mul_zero] at a; rw [m,mul_zero] at b
    have u:c*(2*along y dp+3*p*across y dy)=0 := by linarith only [a,b]
    exact ⟨(mul_eq_zero.mp u).resolve_left cp.ne',by linarith only [a,u]⟩

theorem timelike_prefactor {c : ℝ} (bound : |c|<1) (y : ℝ) : 0<Real.cosh y+c*Real.sinh y := by
  have e:|Real.sinh y|<Real.cosh y := by
    rw [abs_lt]; constructor
    · linarith only [show 0<Real.cosh y+Real.sinh y by rw [Real.cosh_add_sinh]; positivity]
    · linarith only [show 0<Real.cosh y-Real.sinh y by rw [Real.cosh_sub_sinh]; positivity]
  have h:|c*Real.sinh y|≤|Real.sinh y| := by
    rw [abs_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right bound.le (abs_nonneg (Real.sinh y))
  linarith only [neg_abs_le (c*Real.sinh y),h,e]

theorem causal_velocity {c : ℝ} (bound : |c|<1) (y : ℝ) : |velocity c y|<1 := by
  have p:=timelike_prefactor bound y
  have hi:0<(1-c)*(Real.cosh y-Real.sinh y) := by
    rw [Real.cosh_sub_sinh]; exact mul_pos (sub_pos.mpr (abs_lt.mp bound).2) (Real.exp_pos _)
  have lo:0<(1+c)*(Real.cosh y+Real.sinh y) := by
    rw [Real.cosh_add_sinh]; exact mul_pos (by linarith only [(abs_lt.mp bound).1]) (Real.exp_pos _)
  unfold velocity; rw [abs_lt,lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith only [lo,hi]

theorem velocity_order {c d : ℝ} (sc : |c|<1) (sd : |d|<1) (lt : c<d) (y : ℝ) :
    velocity c y<velocity d y := by
  unfold velocity; rw [div_lt_div_iff₀ (timelike_prefactor sc y) (timelike_prefactor sd y)]
  have id:(Real.sinh y+d*Real.cosh y)*(Real.cosh y+c*Real.sinh y)-
      (Real.sinh y+c*Real.cosh y)*(Real.cosh y+d*Real.sinh y)=d-c := by
    linear_combination (norm:=ring) (d-c)*Real.cosh_sq_sub_sinh_sq y
  linarith only [id,lt]

theorem lab_transport {c : ℝ} (bound : |c|<1) (y : ℝ) (d : Covector) :
    characteristic c y d=0 ↔ d.1+velocity c y*d.2=0 := by
  have H:=timelike_prefactor bound y
  have id:characteristic c y d=(Real.cosh y+c*Real.sinh y)*(d.1+velocity c y*d.2) := by
    have V:(Real.cosh y+c*Real.sinh y)*velocity c y=Real.sinh y+c*Real.cosh y := by
      rw [mul_comm]; exact div_mul_cancel₀ _ H.ne'
    unfold characteristic along across; linear_combination (norm:=ring) -d.2*V
  rw [id,mul_eq_zero]; simp [H.ne']

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
