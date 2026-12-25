import AdS4CFT3.HydroElectricRNDyonicMagnetizationFlow
/-!
# Compact radial chart for the hot dyonic exterior

u=h⁻¹−r⁻¹ equals zero on the future horizon, and h⁻¹ at conformal
infinity. Dividing U by r² gives a quartic f with one simple horizon
zero. Its positive remaining factor has no singularity anywhere on the
closed interval, including at the conformal boundary.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Flow

def x (h u:ℝ):ℝ:=h⁻¹-u
def ell (h n b u:ℝ):ℝ:=h+h^2*x h u+h^3*(x h u)^2-(n^2+b^2)/4*(x h u)^3
def ell₁ (h n b u:ℝ):ℝ:= -h^2-2*h^3*x h u+3*(n^2+b^2)/4*(x h u)^2
def f (h n b u:ℝ):ℝ:=u*ell h n b u
def κ (h n b:ℝ):ℝ:=4*Real.pi*temperature h n b
def Qn (n b:ℝ):ℝ:=n^2+b^2
def ellC (h n b u:ℝ):ℂ:=ell h n b u

theorem coordinate_ends {h:ℝ} (hp:0<h):
    distance h h=0 ∧ Tendsto (distance h) atTop (𝓝 h⁻¹) ∧
    ∀r:ℝ,h≤r → distance h r∈Icc 0 h⁻¹:=by
  refine ⟨by simp [distance],?_,?_⟩
  · change Tendsto (fun r:ℝ=>h⁻¹-r⁻¹) atTop (𝓝 h⁻¹)
    simpa only [sub_zero] using (tendsto_const_nhds (x:=h⁻¹)).sub (tendsto_inv_atTop_zero (𝕜:=ℝ))
  · intro r hr
    exact ⟨sub_nonneg.mpr (inv_anti₀ hp hr),sub_le_self _ (inv_nonneg.mpr (hp.trans_le hr).le)⟩

theorem quartic (h n b u:ℝ) (hn:h≠0):
    f h n b u=1-mass h n b*(x h u)^3+Qn n b/4*(x h u)^4:=by
  unfold f ell mass Qn x;field_simp [hn] <;>ring

theorem actual_lapse {h r:ℝ} (hp:0<h) (rp:0<r) (n b:ℝ):
    r^2*f h n b (distance h r)=black h n b r:=by
  rw [quartic _ _ _ _ hp.ne'];simp only [x,distance,sub_sub_cancel]
  unfold black Qn;field_simp [rp.ne'] <;>ring

theorem endpoint_lapse {h:ℝ} (hp:0<h) (n b:ℝ):
    ell h n b 0=κ h n b ∧ ell h n b h⁻¹=h ∧ f h n b 0=0 ∧ f h n b h⁻¹=1 ∧
    h^2*κ h n b=temperature h n b*entropy h:=by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>simp [f,ell,κ,temperature,entropy,x,hp.ne'] <;>field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem derivative_ell (h n b u:ℝ):HasDerivAt (ell h n b) (ell₁ h n b u) u:=by
  have X:HasDerivAt (x h) (-1) u:=(hasDerivAt_id' u).const_sub _
  apply ((((hasDerivAt_const u h).fun_add (X.const_mul (h^2))).fun_add ((X.fun_pow 2).const_mul (h^3))).fun_sub
    ((X.fun_pow 3).const_mul ((n^2+b^2)/4))).congr_deriv
  unfold ell₁;ring

theorem hot_bound {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    Qn n b<12*h^4 ∧ 0<κ h n b:=by
  have p:0<4*Real.pi:=by positivity
  have H:=((div_pos_iff_of_pos_right p).mp hot)
  have D:Qn n b<3*h*(4*h^3):=(div_lt_iff₀ (by positivity)).mp (sub_pos.mp H)
  exact ⟨by convert D using 1 <;>ring,mul_pos p hot⟩

/-- The strict bound is needed only for u=0. All inequalities hold
uniformly for any electric/magnetic charge direction. -/
theorem ell_pos {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {u:ℝ} (hu:u∈Icc 0 h⁻¹):
    0<ell h n b u:=by
  let y:=h*x h u
  have xp:0≤x h u:=sub_nonneg.mpr hu.2
  have yp:0≤y:=mul_nonneg hp.le xp
  have y1:y≤1:=by dsimp [y,x];rw [mul_sub,mul_inv_cancel₀ hp.ne'];nlinarith [mul_nonneg hp.le hu.1]
  have A:0≤1-y^3:=sub_nonneg.mpr (by simpa using pow_le_pow_left₀ yp y1 3)
  have B:0≤y-y^3:=by nlinarith [mul_nonneg yp (sub_nonneg.mpr (show y^2≤1 by simpa using pow_le_pow_left₀ yp y1 2))]
  have C:0≤y^2-y^3:=by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr y1)]
  have eq:ell h n b u=h*((1-y^3)+(y-y^3)+(y^2-y^3)+(3-Qn n b/(4*h^4))*y^3):=by
    dsimp [ell,y,Qn];field_simp [hp.ne'] <;>ring
  rw [eq];apply mul_pos hp
  rcases eq_or_lt_of_le yp with p|p
  · rw [←p];norm_num
  · have D:Qn n b/(4*h^4)<3:=(div_lt_iff₀ (by positivity)).mpr (by nlinarith [(hot_bound hp hot).1])
    linarith [mul_pos (sub_pos.mpr D) (pow_pos p 3)]

@[fun_prop] theorem analytic_realCast (y:ℝ):AnalyticAt ℝ (fun u:ℝ=>(u:ℂ)) y:=
  Complex.ofRealCLM.analyticAt y

theorem analytic_ell (h n b u:ℝ):AnalyticAt ℝ (ellC h n b) u:=by
  unfold ellC ell x;fun_prop

theorem two_horizon_coefficients {h:ℝ} (hp:0<h) (n b:ℝ):
    2*h^3*κ h n b+2*h^2*ell₁ h n b 0=Qn n b:=by
  unfold κ temperature ell₁ x Qn;field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem inverse_coordinate {h:ℝ} (hp:0<h) {u:ℝ} (hu:u∈Ico 0 h⁻¹):
    0<x h u ∧ h≤(x h u)⁻¹ ∧ distance h (x h u)⁻¹=u:=by
  have X:0<x h u:=sub_pos.mpr hu.2
  refine ⟨X,?_,by simp [x,distance]⟩
  have Y:x h u≤h⁻¹:=sub_le_self _ hu.1
  simpa using inv_anti₀ X Y

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
