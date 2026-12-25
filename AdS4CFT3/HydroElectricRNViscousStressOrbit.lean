import AdS4CFT3.HydroElectricRNViscousSoundFront

/-!
# Exact finite-amplitude stationary viscous stress orbit of a planar CFT

In the Landau frame let b=η θ, with θ the longitudinal expansion and
one independent transverse direction. Stress conservation fixes both
local pressure and b as functions of the physical velocity. In a
viscosity-weighted spatial coordinate the entire orbit is logistic,
without expanding either the Lorentz factor or the pressure jump.
This is a constitutive-fluid theorem, not an exact bulk metric.
-/
noncomputable section
set_option maxHeartbeats 460000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady

/-- The normal stress anisotropy is b, so the two rest-frame principal
pressures are p−b and p+b. The two-dimensional spatial trace stays 2p. -/
def energyFlux (p b v : ℝ) := v*(3*p-b)/(1-v^2)
def normalFlux (p b v : ℝ) := (p*(1+2*v^2)-b)/(1-v^2)
def pressureAt (A B v : ℝ) := (A/v-B)/2
def stressAt (A B v : ℝ) := A*(v+1/(2*v))-3*B/2

/-- The stationary 2×2 stress inversion is nonsingular everywhere
along a strictly positive, subluminal wave. -/
theorem conserved_iff {v : ℝ} (vp : 0<v) (sub : v<1) (p b A B : ℝ) :
    (energyFlux p b v=A ∧ normalFlux p b v=B) ↔
      (p=pressureAt A B v ∧ b=stressAt A B v) := by
  have d:1-v^2≠0 := by nlinarith [mul_pos (sub_pos.mpr sub) (show 0<1+v by positivity)]
  constructor
  · rintro ⟨x,y⟩; unfold energyFlux at x; unfold normalFlux at y
    have X:=(div_eq_iff d).mp x; have Y:=(div_eq_iff d).mp y
    constructor
    · unfold pressureAt; field_simp [vp.ne']; apply mul_left_cancel₀ d
      linear_combination (norm:=ring) X-v*Y
    · unfold stressAt; field_simp [vp.ne']; apply mul_left_cancel₀ d
      linear_combination (norm:=ring) (1+2*v^2)*X-3*v*Y
  · rintro ⟨rfl,rfl⟩; unfold pressureAt stressAt energyFlux normalFlux
    constructor <;> field_simp [d,vp.ne'] <;> ring

/-- The two ideal end states are the two nonzero roots of a common
quadratic. This derives the velocity product from the conserved fluxes. -/
theorem endpoint_product {A B L R : ℝ} (ap : 0<A) (rp : 0<R) (rl : R<L)
    (l : stressAt A B L=0) (r : stressAt A B R=0) : L*R=1/2 ∧ 2*A*(L+R)=3*B := by
  have lp:0<L := rp.trans rl
  have X:2*A*L^2-3*B*L+A=0 := by unfold stressAt at l; field_simp [lp.ne'] at l; linear_combination (norm:=ring) l
  have Y:2*A*R^2-3*B*R+A=0 := by unfold stressAt at r; field_simp [rp.ne'] at r; linear_combination (norm:=ring) r
  have e:(L-R)*(2*A*(L+R)-3*B)=0 := by linear_combination (norm:=ring) X-Y
  have s:=sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_pos.mpr rl).ne')
  refine ⟨?_,s⟩; apply mul_left_cancel₀ (a:=2*A) (by positivity)
  linear_combination (norm:=ring) -X+L*(s)

theorem stress_factor {A B L R v : ℝ} (vn : v≠0)
    (pr : L*R=1/2) (su : 2*A*(L+R)=3*B) :
    stressAt A B v=A*(v-L)*(v-R)/v := by
  unfold stressAt; field_simp [vn]
  linear_combination (norm:=ring) v*su-2*A*pr

def flow (L R z : ℝ) := R+(L-R)*occupation ((L-R)*z)

theorem flow_inside {L R : ℝ} (rl : R<L) (z : ℝ) : flow L R z∈Ioo R L := by
  obtain ⟨p,u⟩:=occupation_range ((L-R)*z)
  unfold flow; constructor
  · exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr rl) p)
  · nlinarith only [mul_pos (sub_pos.mpr rl) (sub_pos.mpr u)]

theorem flow_ode (L R z : ℝ) : HasDerivAt (flow L R) ((flow L R z-L)*(flow L R z-R)) z := by
  apply ((((occupation_deriv _).comp z ((hasDerivAt_id' z).const_mul (L-R))).const_mul (L-R)).const_add R).congr_deriv
  unfold flow; ring

theorem flow_limits {L R : ℝ} (rl : R<L) : Tendsto (flow L R) atBot (𝓝 L) ∧ Tendsto (flow L R) atTop (𝓝 R) := by
  have p:0<L-R := sub_pos.mpr rl
  have b:=(occupation_limits.2.comp (tendsto_id.const_mul_atBot p)).const_mul (L-R)
  have t:=(occupation_limits.1.comp (tendsto_id.const_mul_atTop p)).const_mul (L-R)
  constructor
  · have h:=b.const_add R; rw [mul_one,show R+(L-R)=L by ring] at h; exact h
  · have h:=t.const_add R; rw [mul_zero,add_zero] at h; exact h

/-- The viscous stress strictly opposes the entire compressive orbit;
pressure rises from left to right as the fluid decelerates. -/
theorem admissible_orbit {A B L R : ℝ} (ap : 0<A) (rp : 0<R) (rl : R<L) (lp : L<1)
    (left : stressAt A B L=0) (right : stressAt A B R=0) (z : ℝ) :
    let v:=flow L R z; let p:=pressureAt A B v; let b:=stressAt A B v
    energyFlux p b v=A ∧ normalFlux p b v=B ∧ b<0 ∧ pressureAt A B L<p := by
  let v:=flow L R z; obtain ⟨vr,vl⟩:=flow_inside rl z
  have vp:0<v := rp.trans vr
  have bal:=(conserved_iff vp (vl.trans lp) (pressureAt A B v) (stressAt A B v) A B).2 ⟨rfl,rfl⟩
  obtain ⟨pr,su⟩:=endpoint_product ap rp rl left right
  refine ⟨bal.1,bal.2,?_,?_⟩
  · rw [stress_factor vp.ne' pr su]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ap (sub_neg.mpr vl)) (sub_pos.mpr vr)) vp
  · unfold pressureAt; gcongr

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady
