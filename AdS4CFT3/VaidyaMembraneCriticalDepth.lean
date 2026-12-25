import AdS4CFT3.VaidyaMembraneScaling
import AdS4CFT3.VaidyaDynamicalHorizon

/-!
# Holographic membrane tension from the unique depth extremum in AdS₄

The positive-depth extremum of √(ζ³−1+v²)/ζ² is derived globally by
an exact factored gap. For |v|<1 it is attained at ζ³=4(1−v²); the
spacelike domain is enforced before comparing squared areas. At
v²=3/4 the stationary depth reaches the horizon. If ζ is constrained
to the black-hole interior, faster slopes attain their maximum on
the horizon; this constrained result must not be mistaken for the
unconstrained, continued membrane tension outside that range.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.VaidyaMembrane
open AdS4CFT3.VaidyaGeometry

def criticalDepth (v : ℝ) := trappingRadius (4*(1-v^2))
def membraneTension (v : ℝ) := localRate (criticalDepth v) v
def spacelikeDepths (v : ℝ) := {x:ℝ | 0<x ∧ 0≤x^3-1+v^2}

theorem speed_sq_formula {x v : ℝ} (Q : 0≤x^3-1+v^2) :
    localRate x v^2=(x^3-1+v^2)/x^4 := by unfold localRate; rw [div_pow,sq_sqrt Q]; ring

theorem critical_geometry {v : ℝ} (V : v^2<1) :
    0<criticalDepth v ∧ (criticalDepth v)^3=4*(1-v^2) ∧
      (criticalDepth v)^3-1+v^2=3*(1-v^2) := by
  have p : 0<4*(1-v^2) := by linarith only [V]
  refine ⟨positive_radius p,radius_cubed p.le,?_⟩
  rw [show criticalDepth v^3=4*(1-v^2) from radius_cubed p.le]; ring

theorem critical_admissible {v : ℝ} (V : v^2<1) : criticalDepth v∈spacelikeDepths v := by
  obtain ⟨p,_,F⟩ := critical_geometry V
  exact ⟨p,by rw [F]; linarith only [V]⟩

theorem exact_depth_gap {v x : ℝ} (V : v^2<1) (X : x∈spacelikeDepths v) :
    (membraneTension v)^2-(localRate x v)^2=
      (x-criticalDepth v)^2*(3*x^2+2*x*criticalDepth v+(criticalDepth v)^2)/(4*criticalDepth v*x^4) := by
  obtain ⟨y0,ye,_⟩ := critical_geometry V
  have C : v^2=1-(criticalDepth v)^3/4 := by linarith only [ye]
  rw [membraneTension,speed_sq_formula (critical_admissible V).2,speed_sq_formula X.2]
  generalize criticalDepth v=y at C y0 ⊢
  rw [C]; field_simp [X.1.ne',y0.ne']; ring

theorem critical_strict_maximum {v x : ℝ} (V : v^2<1) (X : x∈spacelikeDepths v) (ne : x≠criticalDepth v) :
    localRate x v<membraneTension v := by
  have y := (critical_geometry V).1; have x0 := X.1
  have k : 0<(x-criticalDepth v)^2*(3*x^2+2*x*criticalDepth v+criticalDepth v^2)/(4*criticalDepth v*x^4) := by
    have a := sq_pos_of_ne_zero (sub_ne_zero.mpr ne); positivity
  rw [←exact_depth_gap V X] at k
  have u : 0≤localRate x v := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  have p : 0≤membraneTension v := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  nlinarith only [k,u,p]

theorem exact_local_plateau {v : ℝ} (V : v^2<1) :
    IsGreatest ((fun x=>localRate x v) '' spacelikeDepths v) (membraneTension v) := by
  refine ⟨⟨criticalDepth v,critical_admissible V,rfl⟩,?_⟩
  rintro _ ⟨x,X,rfl⟩; by_cases E : x=criticalDepth v
  · exact E ▸ le_rfl
  · exact (critical_strict_maximum V X E).le

theorem tension_sq {v : ℝ} (V : v^2<1) : (membraneTension v)^2=3/(4*criticalDepth v) := by
  obtain ⟨p,Q,E⟩ := critical_geometry V
  rw [membraneTension,speed_sq_formula (critical_admissible V).2,E]
  have c : 1-v^2=criticalDepth v^3/4 := by linarith only [Q]
  rw [c]; field_simp [p.ne']

theorem critical_inside_iff {v : ℝ} (V : v^2<1) : 1≤criticalDepth v ↔ v^2≤3/4 := by
  obtain ⟨p,q,_⟩ := critical_geometry V
  constructor
  · intro L; have A := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) L 3
    norm_num at A; linarith only [A,q]
  · intro L; by_contra H; have k : criticalDepth v<1 := lt_of_not_ge H
    have A := pow_lt_pow_left₀ k p.le (by norm_num : (3:ℕ)≠0)
    norm_num at A; linarith only [A,L,q]

theorem horizon_rate (v : ℝ) : localRate 1 v=|v| := by simp [localRate,sqrt_sq_eq_abs]

theorem interior_admissible (v : ℝ) {x : ℝ} (X : 1≤x) : x∈spacelikeDepths v := by
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) X 3
  norm_num at p; exact ⟨by linarith,by nlinarith only [p,sq_nonneg v]⟩

theorem exact_horizon_gap {v x : ℝ} (X : 1≤x) :
    (localRate 1 v)^2-(localRate x v)^2=
      (x-1)^2*(3*x^2+2*x+1)/(4*x^4)+(v^2-3/4)*(1-1/x^4) := by
  rw [horizon_rate,sq_abs,speed_sq_formula (interior_admissible v X).2]
  field_simp [show x≠0 by linarith only [X]]; ring

theorem interior_fast_strict {v x : ℝ} (V : 3/4≤v^2) (X : 1<x) : localRate x v < |v| := by
  have H := exact_horizon_gap (v:=v) X.le
  have p : 0<x := by linarith only [X]
  have x4 : 1≤x^4 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) X.le 4
  have C : 0≤1-1/x^4 := sub_nonneg.mpr ((div_le_iff₀ (pow_pos p _)).mpr (by simpa using x4))
  have D : 0≤(v^2-3/4)*(1-1/x^4) := mul_nonneg (sub_nonneg.mpr V) C
  have S : 0<(x-1)^2*(3*x^2+2*x+1)/(4*x^4) := by have t := sq_pos_of_pos (sub_pos.mpr X); positivity
  rw [horizon_rate] at H
  have B : 0≤localRate x v := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  nlinarith only [H,S,D,B,abs_nonneg v]

#print axioms exact_depth_gap
#print axioms exact_local_plateau
#print axioms interior_fast_strict
end AdS4CFT3.VaidyaMembrane
