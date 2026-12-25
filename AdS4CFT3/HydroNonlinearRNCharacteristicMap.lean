import AdS4CFT3.HydroNonlinearRNSimpleWaves
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Genuine nonlinearity and the characteristic coordinate of sound waves

A change in fluid rapidity changes the sound family's direction even
though the rest-frame sound speed is constant. The characteristic
map and its Jacobian determine precisely when a compressive label
loses local invertibility; a nonzero initial slope cannot continue
through a zero Jacobian as a differentiable single-valued wave.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def velocitySlope (c y : ℝ) := (1-c^2)/(Real.cosh y+c*Real.sinh y)^2

theorem velocity_gradient {c : ℝ} (b : |c|<1) (y : ℝ) :
    HasDerivAt (velocity c) (velocitySlope c y) y := by
  have D:=timelike_prefactor b y
  have s:=Real.hasDerivAt_sinh y
  have h:=Real.hasDerivAt_cosh y
  apply ((s.fun_add (h.const_mul c)).fun_div (h.fun_add (s.const_mul c)) D.ne').congr_deriv
  unfold velocitySlope; congr 1
  linear_combination (norm:=ring) (1-c^2)*Real.cosh_sq_sub_sinh_sq y

theorem sound_genuinely_nonlinear {c : ℝ} (b : |c|<1) (y : ℝ) : 0<velocitySlope c y := by
  have k:0<1-c^2 := by have a:=abs_lt.mp b; nlinarith [mul_pos (sub_pos.mpr a.2) (show 0<1+c by linarith only [a.1])]
  exact div_pos k (sq_pos_of_pos (timelike_prefactor b y))

theorem sound_velocity_as_rapidity (u y : ℝ) : velocity (Real.tanh u) y=Real.tanh (y+u) := by
  have b:|Real.tanh u|<1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
  unfold velocity; rw [Real.tanh_eq_sinh_div_cosh (y+u),div_eq_div_iff (timelike_prefactor b y).ne' (Real.cosh_pos _).ne']
  rw [Real.sinh_add,Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos u).ne']

/-- At fixed rest sound direction c, the inverse map from lab signal
speed to physical fluid rapidity is an ordinary rapidity subtraction. -/
def signalRapidity (c w : ℝ) := Real.artanh w-Real.artanh c

theorem inverse_signal_speed {c w : ℝ} (sc : |c|<1) (sw : |w|<1) :
    velocity c (signalRapidity c w)=w := by
  have C:=Real.tanh_artanh (abs_lt.mp sc)
  have W:=sound_velocity_as_rapidity (Real.artanh c) (signalRapidity c w)
  rw [C] at W; rw [W]; unfold signalRapidity; rw [sub_add_cancel,Real.tanh_artanh (abs_lt.mp sw)]

theorem artanh_gradient {w : ℝ} (sw : |w|<1) : HasDerivAt Real.artanh (1/(1-w^2)) w := by
  have m:w∈Ioo (-1) 1 := abs_lt.mp sw
  have n:0<1+w := by linarith only [m.1]
  have d:0<1-w := sub_pos.mpr m.2
  have s:1-w^2≠0 := by rw [show 1-w^2=(1-w)*(1+w) by ring]; positivity
  have e:Real.artanh=ᶠ[𝓝 w] (fun x=>(1/2)*Real.log ((1+x)/(1-x))) := by
    filter_upwards [Ioo_mem_nhds m.1 m.2] with x H using Real.artanh_eq_half_log ⟨H.1.le,H.2.le⟩
  have X:=hasDerivAt_id' w
  have q:=((X.const_add 1).fun_div (X.const_sub 1) d.ne').log (div_pos n d).ne'
  apply ((q.const_mul (1/2:ℝ)).congr_of_eventuallyEq e).congr_deriv
  field_simp [n.ne',d.ne',s]; ring

def characteristicMap (c : ℝ) (Y : ℝ → ℝ) (t ξ : ℝ) := ξ+t*velocity c (Y ξ)
def initialSteepness (c : ℝ) (Y : ℝ → ℝ) (ξ : ℝ) := velocitySlope c (Y ξ)*deriv Y ξ

theorem characteristic_jacobian {c ξ : ℝ} (b : |c|<1) {Y : ℝ → ℝ} {Y' : ℝ}
    (H : HasDerivAt Y Y' ξ) (t : ℝ) : HasDerivAt (characteristicMap c Y t)
      (1+t*velocitySlope c (Y ξ)*Y') ξ := by
  apply ((hasDerivAt_id' ξ).fun_add (((velocity_gradient b (Y ξ)).comp ξ H).const_mul t)).congr_deriv
  ring

/-- The existence test at a fold only differentiates the stipulated
physical characteristic identity. It does not presume that a weak
solution beyond the fold remains single-valued on characteristic labels. -/
theorem gradient_transport {c t ξ D g : ℝ} (b : |c|<1) {Y V : ℝ → ℝ}
    (H : HasDerivAt Y D ξ) (S : HasDerivAt V g (characteristicMap c Y t ξ))
    (advected : (V ∘ characteristicMap c Y t)=ᶠ[𝓝 ξ] Y) :
    g*(1+t*velocitySlope c (Y ξ)*D)=D := by
  have w:=S.comp ξ (characteristic_jacobian b H t)
  exact (w.congr_of_eventuallyEq advected.symm).unique H

theorem no_smooth_fold {c t ξ D : ℝ} (b : |c|<1) {Y V : ℝ → ℝ}
    (H : HasDerivAt Y D ξ) (Dn : D≠0) (fold : 1+t*velocitySlope c (Y ξ)*D=0)
    (advected : (V ∘ characteristicMap c Y t)=ᶠ[𝓝 ξ] Y) :
    ¬DifferentiableAt ℝ V (characteristicMap c Y t ξ) := by
  intro d; have w:=gradient_transport b H d.hasDerivAt advected
  rw [fold,mul_zero] at w; exact Dn w.symm

theorem first_label_fold {c ξ D : ℝ} (b : |c|<1) {Y : ℝ → ℝ} (H : HasDerivAt Y D ξ) (neg : D<0) :
    let T:= -1/(velocitySlope c (Y ξ)*D)
    0<T ∧ deriv (characteristicMap c Y T) ξ=0 ∧
      ∀t:ℝ,t<T → 0<deriv (characteristicMap c Y t) ξ := by
  let s:=velocitySlope c (Y ξ)*D
  have sn:s<0 := mul_neg_of_pos_of_neg (sound_genuinely_nonlinear b _) neg
  have e:(-1/s)*s= -1 := div_mul_cancel₀ _ sn.ne
  dsimp only
  refine ⟨div_pos_of_neg_of_neg (by norm_num) sn,?_,?_⟩
  · rw [(characteristic_jacobian b H _).deriv,mul_assoc]; change 1+(-1/s)*s=0; linarith
  · intro t lt; have h:=mul_lt_mul_of_neg_right lt sn
    rw [(characteristic_jacobian b H _).deriv,mul_assoc]; change 0<1+t*s; linarith only [h,e]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
