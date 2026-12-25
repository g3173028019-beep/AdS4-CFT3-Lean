import AdS4CFT3.HydroElectricRNDyonicEquilibriumPressure
/-!
# The grand-canonical dyonic horizon is a genuine single-valued state function

The control variables are the boundary temperature, electric chemical
potential and magnetic induction. Eliminating the horizon charge n=μh
must be done before differentiating magnetic observables. Strict radial
monotonicity proves global uniqueness, not merely invertibility of an
algebraic Jacobian at a hand-picked brane.
-/
noncomputable section
set_option maxHeartbeats 345000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium

def chart (μ b h:ℝ):ℝ:=(3*h-μ^2/(4*h)-b^2/(4*h^3))/(4*Real.pi)
def slope (μ b h:ℝ):ℝ:=3+μ^2/(4*h^2)+3*b^2/(4*h^4)
def floorH (t:ℝ):ℝ:=4*Real.pi*t/3

theorem chart_matches {h:ℝ} (hp:0<h) (μ b:ℝ):
    chart μ b h=temperature h (μ*h) b ∧ chemical h (μ*h)=μ:=by
  unfold chart temperature chemical;constructor <;>field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem chart_jet {h:ℝ} (hp:0<h) (μ b:ℝ):
    HasDerivAt (chart μ b) (slope μ b h/(4*Real.pi)) h:=by
  have H:=hasDerivAt_id' h
  apply ((((H.const_mul (3:ℝ)).fun_sub ((hasDerivAt_const h (μ^2)).fun_div (H.const_mul 4) (by positivity))).fun_sub
    ((hasDerivAt_const h (b^2)).fun_div ((H.fun_pow 3).const_mul 4) (by positivity))).div_const (4*Real.pi)).congr_deriv
  unfold slope;field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem slope_lower {h:ℝ} (hp:0<h) (μ b:ℝ):3≤slope μ b h:=by
  unfold slope;have u:0≤μ^2/(4*h^2):=by positivity
  have v:0≤3*b^2/(4*h^4):=by positivity
  linarith
theorem chart_monotone (μ b:ℝ):StrictMonoOn (chart μ b) (Ioi 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun h hp=>(chart_jet hp μ b).continuousAt.continuousWithinAt)
  intro h hh;have hp:0<h:=interior_subset hh
  rw [(chart_jet hp μ b).deriv];exact div_pos (lt_of_lt_of_le (by norm_num) (slope_lower hp μ b)) (by positivity)

theorem floor_positive {t:ℝ} (tp:0<t):0<floorH t:=by unfold floorH;positivity
theorem charge_depression {h:ℝ} (hp:0<h) (μ b:ℝ):chart μ b h≤3*h/(4*Real.pi):=by
  unfold chart;apply div_le_div_of_nonneg_right _ (by positivity);have m:0≤μ^2/(4*h):=by positivity
  have B:0≤b^2/(4*h^3):=by positivity
  linarith only [m,B]

theorem unique_hot_horizon {t:ℝ} (tp:0<t) (μ b:ℝ):
    ∃!h:ℝ,0<h ∧ chart μ b h=t:=by
  let lo:=floorH t;let hi:=1+4*Real.pi*t+μ^2+b^2
  have lp:0<lo:=floor_positive tp
  have th:0<4*Real.pi*t:=by positivity
  have H1:1≤hi:=by dsimp [hi];linarith only [th,sq_nonneg μ,sq_nonneg b]
  have hp:0<hi:=zero_lt_one.trans_le H1
  have good:lo<hi:=by dsimp [lo,hi,floorH];linarith only [th,sq_nonneg μ,sq_nonneg b]
  have lower:chart μ b lo≤t:=(charge_depression lp μ b).trans_eq (by dsimp [lo,floorH];field_simp [Real.pi_ne_zero])
  have upper:t<chart μ b hi:=by
    have u:μ^2/(4*hi)≤μ^2:=div_le_self (sq_nonneg μ) (by linarith)
    have pow:1≤hi^3:=one_le_pow₀ H1
    have v:b^2/(4*hi^3)≤b^2:=div_le_self (sq_nonneg b) (by linarith)
    unfold chart;apply (lt_div_iff₀ (by positivity)).mpr
    dsimp only [hi] at u v ⊢;nlinarith only [th,sq_nonneg μ,sq_nonneg b,u,v]
  have co:ContinuousOn (chart μ b) (Icc lo hi):=fun h hh=>(chart_jet (lp.trans_le hh.1) μ b).continuousAt.continuousWithinAt
  obtain ⟨h,hr,eq⟩:=intermediate_value_Icc good.le co (show t∈Icc (chart μ b lo) (chart μ b hi) from ⟨lower,upper.le⟩)
  have hz:=lp.trans_le hr.1
  exact ⟨h,⟨hz,eq⟩,fun w hw=>(chart_monotone μ b).injOn hw.1 hz (hw.2.trans eq.symm)⟩

def horizon (t μ b:ℝ):ℝ:=if tp:0<t then Classical.choose (unique_hot_horizon tp μ b).exists else 0

theorem horizon_spec {t:ℝ} (tp:0<t) (μ b:ℝ):0<horizon t μ b ∧ chart μ b (horizon t μ b)=t:=by
  unfold horizon;rw [dif_pos tp];exact Classical.choose_spec (unique_hot_horizon tp μ b).exists

theorem lower_radius {t:ℝ} (tp:0<t) (μ b:ℝ):floorH t≤horizon t μ b:=by
  obtain ⟨hp,e⟩:=horizon_spec tp μ b
  have h:=charge_depression hp μ b;rw [e] at h
  have G:=(le_div_iff₀ (by positivity : 0<4*Real.pi)).mp h
  unfold floorH;linarith only [G]

def chord (μ b h g:ℝ):ℝ:=3+μ^2/(4*h*g)+b^2*(g^2+g*h+h^2)/(4*h^3*g^3)

theorem exact_chord {h g:ℝ} (hp:0<h) (gp:0<g) (μ μ' b b':ℝ):
    4*Real.pi*(chart μ' b' g-chart μ b h)=(g-h)*chord μ b h g-
    (μ'^2-μ^2)/(4*g)-(b'^2-b^2)/(4*g^3):=by
  unfold chart chord;field_simp [hp.ne',gp.ne',Real.pi_ne_zero] <;>ring

theorem chord_bound {h g:ℝ} (hp:0<h) (gp:0<g) (μ b:ℝ):3≤chord μ b h g:=by
  unfold chord
  have u:0≤μ^2/(4*h*g):=by positivity
  have v:0≤b^2*(g^2+g*h+h^2)/(4*h^3*g^3):=by positivity
  linarith

theorem tangent_chord {h:ℝ} (hp:0<h) (μ b:ℝ):chord μ b h h=slope μ b h:=by
  unfold chord slope;field_simp [hp.ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
