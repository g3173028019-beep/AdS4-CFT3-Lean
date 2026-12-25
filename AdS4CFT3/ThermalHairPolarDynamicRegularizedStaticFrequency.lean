import AdS4CFT3.ThermalHairPolarDynamicPhysicalModeLinearity

/-!
# Original five-field equations without frequency division in ordinary exterior

The only divided-frequency coefficient of the true
original equation is J/z in the mixed Einstein row.
Write J=z j, keep H,C,V,N unchanged, and use q=z² as
the spectral parameter. The regularized five-field
velocity and constraint are affine in q, including q=0.
This is an exact original-field transformation for
z≠0, not a claim that physical horizon and BF readouts
already extend analytically to zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex
open scoped Topology

def scaleShift (z:ℂ) (u:Cell):Cell:=pack (u 0) (z*u 1) (u 2) (u 3) (u 4)
def unscaleShift (z:ℂ) (w:Cell):Cell:=pack (w 0) (w 1/z) (w 2) (w 3) (w 4)

theorem shift_left_inverse {z:ℂ} (zn:z≠0) (u:Cell):unscaleShift z (scaleShift z u)=u:=by
  funext i;fin_cases i <;> simp [scaleShift,unscaleShift,pack,zn]

theorem shift_right_inverse {z:ℂ} (zn:z≠0) (w:Cell):scaleShift z (unscaleShift z w)=w:=by
  funext i;fin_cases i <;> dsimp [scaleShift,unscaleShift,pack] <;> field_simp [zn]

def regularOffSlope (r d s Z p γ l:ℂ) (u:Cell):ℂ:=
  u 0/(2*r)+l*d*u 1/(4*r^2)+(Z/(2*s)-1/r)*u 2-γ*p*u 3

def regularHamiltonianLoad (r d s p b γ l q:ℂ) (u:Cell):ℂ:=
  (2*q/s+d*(l+2)/r^2)*u 2-(l*d/2-s*(1-γ*r^2*p^2))/r^2*u 0-
  q*u 1/r-(2*γ*d*b-4*γ*s*p/r)*u 3+2*γ*p*u 4/r^2

def regularConstraint (r d s Z p b γ l q:ℂ) (u:Cell):ℂ:=
  Z*regularOffSlope r d s Z p γ l u-regularHamiltonianLoad r d s p b γ l q u

def regularVelocity (r d s Z p b M γ l q:ℂ) (u:Cell):Cell:=
  let cp:=regularOffSlope r d s Z p γ l u
  pack (q*u 1/s+2*cp+4*γ*p*u 3-Z*u 0/s) ((u 0+2*u 2-Z*u 1)/s)
    cp (u 4/(r^2*s)) ((q*r^2/s+d*(l+r^2*M)+4*γ*r^2*s*p^2)*u 3-r^2*(p*Z-d*b)*u 0)

theorem offSlope_scaleShift {r z:ℂ} (zn:z≠0) (rn:r≠0) (d s Z p γ l:ℂ) (u:Cell):
    offSlope r d s Z p γ l z (scaleShift z u)=regularOffSlope r d s Z p γ l u:=by
  dsimp [offSlope,regularOffSlope,scaleShift,pack]
  field_simp [zn,rn] <;> ring

theorem load_scaleShift (r d s p b γ l z:ℂ) (u:Cell):
    hamiltonLoad r d s p b γ l z (scaleShift z u)=regularHamiltonianLoad r d s p b γ l (z^2) u:=by
  dsimp [hamiltonLoad,regularHamiltonianLoad,scaleShift,pack]
  ring

theorem diagonal_scaleShift {r z:ℂ} (zn:z≠0) (rn:r≠0) (d s Z p b γ l:ℂ) (u:Cell):
    diagonal r d s Z p b γ l z (scaleShift z u)=regularConstraint r d s Z p b γ l (z^2) u:=by
  unfold diagonal regularConstraint
  rw [offSlope_scaleShift zn rn,load_scaleShift]

theorem velocity_scaleShift {r z:ℂ} (zn:z≠0) (rn:r≠0) (d s Z p b M γ l:ℂ) (u:Cell):
    velocity r d s Z p b M γ l z (scaleShift z u)=scaleShift z (regularVelocity r d s Z p b M γ l (z^2) u):=by
  unfold velocity regularVelocity
  rw [offSlope_scaleShift zn rn]
  funext i;fin_cases i <;> dsimp [scaleShift,pack] <;> ring

def frequencyPart (r s:ℂ) (u:Cell):Cell:=pack (u 1/s) 0 0 0 (r^2*u 3/s)

theorem regular_velocity_affine (r d s Z p b M γ l q:ℂ) (u:Cell):
    regularVelocity r d s Z p b M γ l q u=
      regularVelocity r d s Z p b M γ l 0 u+q•frequencyPart r s u:=by
  funext i;fin_cases i <;> dsimp [regularVelocity,frequencyPart,pack] <;> ring

theorem regular_constraint_affine (r d s Z p b γ l q:ℂ) (u:Cell):
    regularConstraint r d s Z p b γ l q u=
      regularConstraint r d s Z p b γ l 0 u+q*(u 1/r-2*u 2/s):=by
  dsimp [regularConstraint,regularHamiltonianLoad]
  ring

theorem regular_velocity_entire (r d s Z p b M γ l:ℂ) (u:Cell):
    AnalyticOnNhd ℂ (fun z:ℂ=>regularVelocity r d s Z p b M γ l (z^2) u) univ:=by
  intro z _
  have E:(fun z:ℂ=>regularVelocity r d s Z p b M γ l (z^2) u)=
    (fun z:ℂ=>regularVelocity r d s Z p b M γ l 0 u+z^2•frequencyPart r s u):=
      funext (fun z=>regular_velocity_affine r d s Z p b M γ l (z^2) u)
  rw [E]
  exact analyticAt_const.add ((analyticAt_id.pow 2).smul analyticAt_const)

theorem regular_constraint_entire (r d s Z p b γ l:ℂ) (u:Cell):
    AnalyticOnNhd ℂ (fun z:ℂ=>regularConstraint r d s Z p b γ l (z^2) u) univ:=by
  intro z _
  have E:(fun z:ℂ=>regularConstraint r d s Z p b γ l (z^2) u)=
    (fun z:ℂ=>regularConstraint r d s Z p b γ l 0 u+z^2*(u 1/r-2*u 2/s)):=
      funext (fun z=>regular_constraint_affine r d s Z p b γ l (z^2) u)
  rw [E]
  exact analyticAt_const.add ((analyticAt_id.pow 2).mul analyticAt_const)

structure RegularizedOnShell (R:ℝ) (d s Z p b M:ℝ→ℂ) (γ l q:ℂ) (u:ℝ→Cell):Prop where
  wave : ∀r>R,HasDerivAt u (regularVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ l q (u r)) r
  constraint : ∀r>R,regularConstraint r (d r) (s r) (Z r) (p r) (b r) γ l q (u r)=0

theorem regularized_original_iff {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ l z:ℂ}
    (rn:∀r>R,(r:ℂ)≠0) (zn:z≠0) {u:ℝ→Cell}:
    RegularizedOnShell R d s Z p b M γ l (z^2) u↔
      OnShell R d s Z p b M γ l z (fun r=>scaleShift z (u r)):=by
  constructor
  · intro U
    constructor
    · intro r hr i
      have h:=hasDerivAt_pi.mp (U.wave r hr)
      rw [velocity_scaleShift zn (rn r hr)]
      fin_cases i
      · exact h 0
      · exact (h 1).const_mul z
      · exact h 2
      · exact h 3
      · exact h 4
    · intro r hr
      rw [diagonal_scaleShift zn (rn r hr)]
      exact U.constraint r hr
  · intro W
    refine ⟨?_,?_⟩
    · intro r hr
      apply hasDerivAt_pi.mpr
      have h:=W.wave r hr
      rw [velocity_scaleShift zn (rn r hr)] at h
      intro i;fin_cases i
      · exact h 0
      · have J:HasDerivAt (fun t:ℝ=>z*(u t) 1)
          (z*regularVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ l (z^2) (u r) 1) r:=h 1
        have E:=J.const_mul z⁻¹
        have F: (fun t:ℝ=>z⁻¹*(z*(u t) 1))=(fun t=>(u t) 1):=by funext t;rw [←mul_assoc,inv_mul_cancel₀ zn,one_mul]
        rw [F,←mul_assoc,inv_mul_cancel₀ zn,one_mul] at E
        exact E
      · exact h 2
      · exact h 3
      · exact h 4
    · intro r hr
      have h:=W.hamiltonian r hr
      rw [diagonal_scaleShift zn (rn r hr)] at h
      exact h

#print axioms regularized_original_iff
#print axioms regular_velocity_entire
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
