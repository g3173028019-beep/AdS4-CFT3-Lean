import AdS4CFT3.ThermalHairBaldPolarMaster

/-!
# An explicit pair of damped scalar-type Einstein modes

On z(z+1)+λ=0 the master equation admits the elementary solution
P=z Ψ/r. This file reconstructs *all* original polar metric functions
and checks their vacuum mixed/diagonal Einstein equations using that
single first-order amplitude equation. No assumed hypergeometric
connection coefficients, spectral determinant, or reverse reconstruction
hypothesis is needed. The next boundary calculation selects the fixed
conformal metric rather than fixed master value.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Set Filter Complex
open scoped Topology

def branch (z : ℂ) := -z*(z+1)
def q (z : ℂ) := z/(z+2)
def frame (r z : ℂ) : Cell :=pack (-2*q z*(r+1/r)/f r) (-4*q z/f r) (q z/r) 0 0

def frameJet (r z : ℂ) : Cell :=
  pack (((-2*q z)*(1-1/r^2)*f r-(-2*q z)*(r+1/r)*(2*r))/(f r)^2)
   ((4*q z)*(2*r)/(f r)^2) (-q z/r^2) 0 0

def metric (z : ℂ) (A : ℝ→ℂ) (r : ℝ) : Cell := fun i=>A r*frame r z i

theorem frame_jet (z : ℂ) (r : ℝ) (e : 1<r) (i : Fin 5) :
    HasDerivAt (fun t : ℝ=>frame t z i) (frameJet r z i) r := by
  have rn:=nonzero_radius e;have F:=speed_nonzero e
  have idj:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have fj:HasDerivAt speed (2*(r:ℂ)) r:=by apply ((idj.fun_pow 2).sub_const 1).congr_deriv;ring
  have J:HasDerivAt (fun t : ℝ=>1/(t:ℂ)) (-1/(r:ℂ)^2) r:=by
    apply ((hasDerivAt_const r (1:ℂ)).fun_div idj rn).congr_deriv;ring
  fin_cases i
  · apply (((idj.fun_add J).const_mul (-2*q z)).fun_div fj F).congr_deriv;dsimp [frameJet,pack,speed];ring
  · apply ((hasDerivAt_const r (-4*q z)).fun_div fj F).congr_deriv;dsimp [frameJet,pack,speed];ring
  · apply ((hasDerivAt_const r (q z)).fun_div idj rn).congr_deriv;dsimp [frameJet,pack];ring
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

theorem fundamental_velocity {r z : ℂ} (rn : r≠0) (fnz : f r≠0) (zn : z≠0) (np : z+2≠0)
    (γ M A : ℂ) (i : Fin 5) :
    (z*A/(r*f r))*frame r z i+A*frameJet r z i=
    velocity r 1 (f r) (2*r) 0 0 M γ (branch z) z (fun i=>A*frame r z i) i := by
  fin_cases i <;> dsimp [frame,frameJet,velocity,offSlope,pack,branch,q] <;>
    field_simp [rn,fnz,zn,np] <;> dsimp [f] <;> ring

theorem fundamental_diagonal {r z : ℂ} (rn : r≠0) (fnz : f r≠0) (zn : z≠0) (np : z+2≠0)
    (γ A : ℂ) :
    diagonal r 1 (f r) (2*r) 0 0 γ (branch z) z (fun i=>A*frame r z i)=0 := by
  dsimp [frame,diagonal,offSlope,hamiltonLoad,pack,branch,q]
  field_simp [rn,fnz,zn,np] <;> dsimp [f] <;> ring

theorem fundamental_einstein {A : ℝ→ℂ} {z : ℂ} (zn : z≠0) (np : z+2≠0)
    (amp : ∀ r : ℝ,1<r → HasDerivAt A (z*A r/((r:ℂ)*f r)) r) (γ : ℂ) (M : ℝ→ℂ) :
    Einstein M γ (branch z) z (metric z A) := by
  refine ⟨?_,?_⟩
  · intro r e i
    apply ((amp r e).fun_mul (frame_jet z r e i)).congr_deriv
    exact fundamental_velocity (nonzero_radius e) (speed_nonzero e) zn np γ (M r) (A r) i
  · intro r e;exact fundamental_diagonal (nonzero_radius e) (speed_nonzero e) zn np γ (A r)

theorem master_of_frame {r z : ℂ} (rn : r≠0) (fnz : f r≠0) (zn : z≠0) (np : z+2≠0)
    (A : ℂ) :
    master r z (fun i=>A*frame r z i)=A ∧ impulse r (branch z) z (fun i=>A*frame r z i)=z*A/r := by
  constructor
  · dsimp [master,frame,pack,q];field_simp [rn,fnz,zn,np] <;> ring
  · dsimp [impulse,master,frame,pack,q,branch];field_simp [rn,fnz,zn,np] <;> ring

#print axioms fundamental_einstein
#print axioms master_of_frame
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
