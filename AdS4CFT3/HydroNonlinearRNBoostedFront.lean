import AdS4CFT3.HydroNonlinearRNShockSpectroscopy

/-!
# Moving and reflected RN fronts in the boundary laboratory

Rather than declaring boost covariance of shock conditions, contract
the actual perfect-fluid current and stress with the moving front
normal. The contracted fluxes are linear combinations of the two
stationary stress rows, independent of the distinct upstream and
downstream states. The same calculation tracks entropy production
and its orientation under a spatial reflection.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def fluxRelative (speed density flux : ℝ) := flux-speed*density

structure LabFront (s p n a y P N A Y : ℝ) : Prop where
  energy : fluxRelative s (energyLab p y) (momentumLab p y)=
    fluxRelative s (energyLab P Y) (momentumLab P Y)
  momentum : fluxRelative s (momentumLab p y) (stressLab p y)=
    fluxRelative s (momentumLab P Y) (stressLab P Y)
  carrier : fluxRelative s (densityLab n y) (currentLab n y)=
    fluxRelative s (densityLab N Y) (currentLab N Y)
  entropy : fluxRelative s (densityLab a y) (currentLab a y)<
    fluxRelative s (densityLab A Y) (currentLab A Y)

theorem current_boost (b y n : ℝ) :
    Real.cosh b*fluxRelative (Real.tanh b) (densityLab n (y+b)) (currentLab n (y+b))=currentLab n y := by
  unfold fluxRelative densityLab currentLab
  rw [Real.tanh_eq_sinh_div_cosh,Real.cosh_add,Real.sinh_add]
  field_simp [(Real.cosh_pos b).ne']
  linear_combination (norm:=ring) (n*Real.sinh y)*Real.cosh_sq_sub_sinh_sq b

theorem boosted_energy_row (b y p : ℝ) :
    Real.cosh b*fluxRelative (Real.tanh b) (energyLab p (y+b)) (momentumLab p (y+b))=
    Real.cosh b*momentumLab p y+Real.sinh b*stressLab p y := by
  let C:=Real.cosh b; let S:=Real.sinh b
  let H:=Real.cosh y; let X:=Real.sinh y
  have h:C^2-S^2=1 := Real.cosh_sq_sub_sinh_sq b
  have den:C≠0 := (Real.cosh_pos _).ne'
  unfold fluxRelative energyLab momentumLab stressLab
  rw [Real.tanh_eq_sinh_div_cosh,Real.cosh_add,Real.sinh_add]
  change C*(3*p*(X*C+H*S)*(H*C+X*S)-(S/C)*(p*(3*(H*C+X*S)^2-1)))=
    C*(3*p*X*H)+S*(p*(3*X^2+1))
  field_simp [den]
  linear_combination (norm:=ring) (3*p*X*(H*C+X*S))*h

theorem boosted_stress_row (b y p : ℝ) :
    Real.cosh b*fluxRelative (Real.tanh b) (momentumLab p (y+b)) (stressLab p (y+b))=
    Real.sinh b*momentumLab p y+Real.cosh b*stressLab p y := by
  let C:=Real.cosh b; let S:=Real.sinh b
  let H:=Real.cosh y; let X:=Real.sinh y
  have h:C^2-S^2=1 := Real.cosh_sq_sub_sinh_sq b
  have den:C≠0 := (Real.cosh_pos _).ne'
  unfold fluxRelative momentumLab stressLab
  rw [Real.tanh_eq_sinh_div_cosh,Real.cosh_add,Real.sinh_add]
  change C*(p*(3*(X*C+H*S)^2+1)-(S/C)*(3*p*(X*C+H*S)*(H*C+X*S)))=
    S*(3*p*X*H)+C*(p*(3*X^2+1))
  field_simp [den]
  linear_combination (norm:=ring) (3*p*X*(X*C+H*S))*h

theorem boost_shock {Q r z P R : ℝ} (J : JumpSolution Q r z P R) (b : ℝ) :
    LabFront (Real.tanh b) (RN.pressure Q r) (RN.numberDensity Q r) (RN.entropyDensity r)
      (rapidity (leftStrain z)+b) (RN.pressure P R) (RN.numberDensity P R) (RN.entropyDensity R)
      (rapidity (rightStrain z)+b) := by
  have C:=Real.cosh_pos b
  constructor
  · apply mul_left_cancel₀ C.ne'; rw [boosted_energy_row,boosted_energy_row,J.energy_flux,J.normal_stress]
  · apply mul_left_cancel₀ C.ne'; rw [boosted_stress_row,boosted_stress_row,J.energy_flux,J.normal_stress]
  · apply mul_left_cancel₀ C.ne'; rw [current_boost,current_boost,J.carrier_flux]
  · apply lt_of_mul_lt_mul_left (a:=Real.cosh b) _ C.le
    rw [current_boost,current_boost]; exact J.entropy_growth

theorem reflect_front {s p n a y P N A Y : ℝ} (J : LabFront s p n a y P N A Y) :
    LabFront (-s) P N A (-Y) p n a (-y) := by
  obtain ⟨e,m,c,h⟩:=J
  unfold fluxRelative energyLab momentumLab stressLab densityLab currentLab at *
  constructor <;> simp only [fluxRelative,energyLab,momentumLab,stressLab,densityLab,currentLab,
    Real.cosh_neg,Real.sinh_neg,neg_sq] <;> linarith

/-- Contact waves may have unequal horizon charge, radii, and entropy
per carrier. They conserve both currents without *strict* entropy
growth: their normal entropy flux is identically zero. -/
theorem material_contact (p n N a A y : ℝ) :
    fluxRelative (Real.tanh y) (energyLab p y) (momentumLab p y)=p*Real.tanh y ∧
    fluxRelative (Real.tanh y) (momentumLab p y) (stressLab p y)=p ∧
    fluxRelative (Real.tanh y) (densityLab n y) (currentLab n y)=0 ∧
    fluxRelative (Real.tanh y) (densityLab N y) (currentLab N y)=0 ∧
    fluxRelative (Real.tanh y) (densityLab a y) (currentLab a y)=
      fluxRelative (Real.tanh y) (densityLab A y) (currentLab A y) := by
  unfold fluxRelative energyLab momentumLab stressLab densityLab currentLab
  rw [Real.tanh_eq_sinh_div_cosh]
  have C:Real.cosh y≠0 := (Real.cosh_pos _).ne'
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp [C] <;> ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
