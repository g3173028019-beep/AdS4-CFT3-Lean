import AdS4CFT3.ThermalHairPolarIngoingDrives
import AdS4CFT3.ThermalHairPolarExteriorMatrix

/-!
# Projection of the global five-component evolution to the regular chart

A true constrained Cauchy trajectory and the constructed ingoing seed must
obey the same four-component ODE on any open subinterval away from the tip.
These identities directly differentiate the change of variables, retaining
the phase and radius derivatives. No master-field correspondence is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Hamilton

abbrev Quad := Fin 4→ℂ

/-- Physical chart order is (c,v,Y,u=v′). -/
def project (r s z h : ℂ) (w : Vec) : Quad :=
  ![w 2/h,w 3/h,(w 1-w 0)/(h*s),(w 4/(h*r^2)-z*w 3/h)/s]

def pullMetric (s h : ℂ) (w : Vec) := s*w 0/h

def unproject (r s z h X : ℂ) (w : Quad) : Vec :=
  h • staticState r s z (w 0) (w 1) (w 2) (w 3) X

theorem chart_rebuild {r s h : ℂ} (rn : r≠0) (sn : s≠0) (hn : h≠0) (z : ℂ) (w : Vec) :
    unproject r s z h (pullMetric s h w) (project r s z h w)=w := by
  funext i;fin_cases i <;> dsimp [unproject,pullMetric,project,staticState] <;> field_simp [rn,sn,hn] <;> ring

theorem chart_left_inverse {r s h : ℂ} (rn : r≠0) (sn : s≠0) (hn : h≠0) (z X : ℂ) (w : Quad) :
    project r s z h (unproject r s z h X w)=w ∧ pullMetric s h (unproject r s z h X w)=X := by
  constructor
  · funext i;fin_cases i <;> dsimp [unproject,pullMetric,project,staticState] <;> field_simp [rn,sn,hn] <;> ring
  · dsimp [unproject,pullMetric,staticState];field_simp [rn,sn,hn]

/-- Radius derivative of a projected five-field trajectory with tangent y. -/
def projectTangent (r s sp z h : ℂ) (w y : Vec) : Quad :=
  let q:=project r s z h w
  ![y 2/h-z/s*q 0,y 3/h-z/s*q 1,
    (y 1-y 0)/(h*s)-(z+sp)/s*q 2,
    (y 4/(h*r^2)-(z/s+2/r)*(w 4/(h*r^2))-z*(y 3/h-z/s*q 1)-sp*q 3)/s]

def chartDynamics (r d s Z p V U mix γ lam z : ℂ) (q : Quad) : Quad :=
  let src:=physicalDrives r d s Z p V U mix γ lam z (q 0) (q 1) (q 2) (q 3)
  let sp:=dSpeed r s Z p γ
  ![src 0,q 3,(src 2-(2*sp+s*γ*r*p^2+2*z)*q 2)/s,(src 1/r^2-(sp+2*s/r+2*z)*q 3)/s]

set_option maxHeartbeats 1000000 in
theorem projected_tangent {r s Z h : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0) (hn : h≠0)
    (d p V U mix γ lam z : ℂ) (q : Quad) (X b : ℂ)
    (coupling : s*mix=r^2*(p*Z-d*V))
    (angular : b+z*q 0/s=transverseSlope r d s Z p V γ lam z (staticState r s z (q 0) (q 1) (q 2) (q 3) X))
    (xval : X=solvedX r d s Z p V γ lam z (q 0) (q 1) (q 2) (q 3))
    (bval : b=solvedB r d s Z p V γ lam z (q 0) (q 1) (q 2) (q 3)) :
    let w:=unproject r s z h X q
    projectTangent r s (dSpeed r s Z p γ) z h w (vectorField r d s Z p V U γ lam z w)=
      chartDynamics r d s Z p V U mix γ lam z q := by
  dsimp only
  have lin:vectorField r d s Z p V U γ lam z (unproject r s z h X q)=
      h • vectorField r d s Z p V U γ lam z (staticState r s z (q 0) (q 1) (q 2) (q 3) X):=by
    change (linearModel r d s Z p V U γ lam z) (h • _)=_
    exact map_smul .. 
  rw [lin]
  unfold projectTangent
  rw [(chart_left_inverse rn sn hn z X q).1]
  dsimp only [chartDynamics,physicalDrives]
  rw [←xval,←bval]
  funext i;fin_cases i <;> dsimp [vectorField,unproject,Pi.smul_apply,smul_eq_mul]
  all_goals try simp only [←angular,←coupling]
  all_goals try dsimp [staticState,dSpeed,scalarMass]
  all_goals field_simp [rn,sn,hn,en] <;> ring

#print axioms projected_tangent
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
