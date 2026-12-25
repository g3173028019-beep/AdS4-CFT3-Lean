import AdS4CFT3.VaidyaMembraneTension

/-!
# Charged CFT₃ membrane from the physical RN–AdS₄ background

Restore the neutral result's charge dependence in the *final static*
RN geometry. This is not a claim about collapse of charged null dust.
The horizon-normalized inverse radius ζ=1/r converts the repository's
Einstein–Maxwell lapse U into f=1−(1+α)ζ³+αζ⁴. Its last term drops
out of the depth-variation equation in four dimensions, but survives
in the area and affects the entanglement speed. All horizons, including
the charged inner horizon, are allowed only where the sheet is spacelike.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.VaidyaMembrane.Charged
open AdS4CFT3.VaidyaGeometry AdS4CFT3.AnnularHRT

def f (α ζ : ℝ) := 1-(1+α)*ζ^3+α*ζ^4
def rnInner (α ζ : ℝ) (a b : Event) :=
  (a.spatial.x*b.spatial.x+a.spatial.y*b.spatial.y-f α ζ*a.time*b.time-
    a.time*b.spatial.z-a.spatial.z*b.time)/ζ^2
def localDensity (α ζ v : ℝ) := sqrt (v^2-f α ζ)/ζ^2
def rationalSquare (α ζ v : ℝ) := (v^2-f α ζ)/ζ^4
def critical (α v : ℝ) := trappingRadius (4*(1-v^2)/(1+α))
def tension (α v : ℝ) := localDensity α (critical α v) v

theorem actual_RN_lapse (α : ℝ) {ζ : ℝ} (Z : ζ≠0) :
    ζ^2*AdS4CFT3.Planar.BG.U α (1/ζ)=f α ζ := by
  unfold AdS4CFT3.Planar.BG.U f; field_simp [Z]

theorem charged_slab_density (α ζ v : ℝ) :
    sqrt (rnInner α ζ (vector 1 v 0 0) (vector 1 v 0 0)*rnInner α ζ (vector 0 0 1 0) (vector 0 0 1 0)-
      rnInner α ζ (vector 1 v 0 0) (vector 0 0 1 0)^2)=localDensity α ζ v := by
  have E : rnInner α ζ (vector 1 v 0 0) (vector 1 v 0 0)*rnInner α ζ (vector 0 0 1 0) (vector 0 0 1 0)-
      rnInner α ζ (vector 1 v 0 0) (vector 0 0 1 0)^2=(1/ζ^2)^2*(v^2-f α ζ) := by
    unfold rnInner vector; dsimp; ring
  rw [E,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0≤1/ζ^2)]
  unfold localDensity; ring

theorem charged_speed_sq {α x v : ℝ} (P : 0≤v^2-f α x) : localDensity α x v^2=rationalSquare α x v := by
  unfold localDensity rationalSquare; rw [div_pow,sq_sqrt P]; ring

theorem neutral_limit (ζ v : ℝ) : localDensity 0 ζ v=localRate ζ v := by
  unfold localDensity localRate f; congr 3; ring

theorem cdepth_properties {α v : ℝ} (A : 0≤α) (V : v^2<1) :
    0<critical α v ∧ (1+α)*(critical α v)^3=4*(1-v^2) := by
  have a : 0<1+α := by linarith only [A]
  have m : 0<4*(1-v^2)/(1+α) := div_pos (mul_pos (by norm_num) (sub_pos.mpr V)) a
  exact ⟨positive_radius m,by unfold critical; rw [radius_cubed m.le]; field_simp [a.ne']⟩

theorem quartic_gap {α v x : ℝ} (A : 0≤α) (V : v^2<1) (X : 0<x) :
    rationalSquare α (critical α v) v-rationalSquare α x v=
      (1+α)*(x-critical α v)^2*(3*x^2+2*x*critical α v+(critical α v)^2)/(4*critical α v*x^4) := by
  obtain ⟨p,Y⟩ := cdepth_properties A V
  have E : v^2=1-(1+α)*(critical α v)^3/4 := by linarith only [Y]
  unfold rationalSquare f
  generalize critical α v=y at p E ⊢
  rw [E]; field_simp [p.ne',X.ne']; ring

theorem attained_squared_value {α v : ℝ} (A : 0≤α) (V : v^2<1) :
    rationalSquare α (critical α v) v=3*(1+α)/(4*critical α v)-α := by
  obtain ⟨p,Y⟩ := cdepth_properties A V
  have E : v^2=1-(1+α)*(critical α v)^3/4 := by linarith only [Y]
  unfold rationalSquare f; generalize critical α v=y at p E ⊢
  rw [E]; field_simp [p.ne']; ring

theorem horizon_value (α v : ℝ) : rationalSquare α 1 v=v^2 := by simp [rationalSquare,f]

theorem critical_spacelike {α v : ℝ} (A : 0≤α) (V : v^2<1) : 0≤v^2-f α (critical α v) := by
  have h := quartic_gap A V zero_lt_one
  have y := (cdepth_properties A V).1
  rw [horizon_value] at h
  have B : 0≤rationalSquare α (critical α v) v := by
    have P : 0≤(1+α)*(1-critical α v)^2*(3*1^2+2*1*critical α v+critical α v^2)/(4*critical α v*1^4) := by positivity
    linarith only [h,P,sq_nonneg v]
  simpa only [zero_mul] using (le_div_iff₀ (pow_pos y 4)).mp B

theorem global_depth_max {α v : ℝ} (A : 0≤α) (V : v^2<1) :
    IsGreatest ((fun x=>localDensity α x v) '' {x:ℝ | 0<x ∧ 0≤v^2-f α x}) (tension α v) := by
  obtain ⟨p,_⟩ := cdepth_properties A V
  refine ⟨⟨critical α v,⟨p,critical_spacelike A V⟩,rfl⟩,?_⟩
  rintro _ ⟨x,⟨X,Q⟩,rfl⟩
  have B := quartic_gap A V X
  rw [←charged_speed_sq (critical_spacelike A V),←charged_speed_sq Q] at B
  have N : 0≤(1+α)*(x-critical α v)^2*(3*x^2+2*x*critical α v+critical α v^2)/(4*critical α v*x^4) := by positivity
  have Z : 0≤localDensity α (critical α v) v := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  change localDensity α x v≤localDensity α (critical α v) v
  nlinarith only [B,N,Z]

theorem horizon_coincides_with_shock {α : ℝ} (A : 0≤α) (S : α<3) :
    let b := AdS4CFT3.Planar.Hor.kap α/AdS4CFT3.Planar.Hor.screening α
    critical α b=1 ∧ tension α b=b := by
  dsimp only
  let b := AdS4CFT3.Planar.Hor.kap α/AdS4CFT3.Planar.Hor.screening α
  have D : 0<3-α := sub_pos.mpr S
  have p : 0<b := div_pos (by unfold AdS4CFT3.Planar.Hor.kap; positivity) (sqrt_pos.mpr D)
  have B : b^2=(3-α)/4 := by
    unfold b AdS4CFT3.Planar.Hor.kap AdS4CFT3.Planar.Hor.screening
    rw [div_pow,sq_sqrt D.le]; field_simp [D.ne']; ring
  have F : 4*(1-b^2)/(1+α)=1 := by rw [B]; field_simp [show 1+α≠0 by linarith only [A]]; ring
  have r : critical α b=1 := by unfold critical trappingRadius; rw [F]; simp
  change critical α b=1 ∧ localDensity α (critical α b) b=b
  rw [r]; simp [localDensity,f,sqrt_sq p.le]

#print axioms global_depth_max
#print axioms horizon_coincides_with_shock
end AdS4CFT3.VaidyaMembrane.Charged
