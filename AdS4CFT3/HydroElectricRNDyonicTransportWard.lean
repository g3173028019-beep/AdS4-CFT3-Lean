import AdS4CFT3.HydroElectricRNDyonicMagneticPressureResponse
/-!
# Static dyonic Hall thermoelectric transport after magnetization subtraction

The force balance used below is the standard boundary Ward identity
for a stationary flat patch, not a claim about a finite-frequency heat
correlator. Spatial curls of the equilibrium magnetization belong to
the total current but are removed from transport. Omitting that term
would incorrectly leave gradM in the measured Hall current.
-/
noncomputable section
set_option maxHeartbeats 290000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
namespace Stationary

abbrev Plane:=ℂ
/-- R(vₓ,vᵧ)=(vᵧ,−vₓ); fixes the sign convention for the Hall components. -/
def rot (v:Plane):Plane:= -Complex.I*v

theorem twice (v:Plane):rot (rot v)= -v:=by unfold rot;linear_combination (norm:=ring) Complex.I_sq*v
theorem components (v:Plane):(rot v).re=v.im ∧ (rot v).im= -v.re:=by
  simp [rot,Complex.mul_re,Complex.mul_im]

def localPressureGradient (s n b:ℝ) (gradT gradMu gradM:Plane):Plane:=(s:ℂ)*gradT+(n:ℂ)*gradMu-(b:ℂ)*gradM
def totalCurrent (J gradM:Plane):Plane:=J+rot gradM
def Ward (s n b:ℝ) (gradT gradMu gradM E J:Plane):Prop:=
  localPressureGradient s n b gradT gradMu gradM=(n:ℂ)*E+(b:ℂ)*rot (totalCurrent J gradM)

theorem pressure_gradient_from_grand {h n b:ℝ→ℝ} {x dh dn db:ℝ} (H:HasDerivAt h dh x)
    (N:HasDerivAt n dn x) (B:HasDerivAt b db x) (hp:0<h x):
    let T:=fun t=>temperature (h t) (n t) (b t);let μ:=fun t=>chemical (h t) (n t);let M:=fun t=>magnetization (h t) (b t)
    HasDerivAt (fun t=>stress (h t) (n t) (b t)) (entropy (h x)*deriv T x+n x*deriv μ x-b x*deriv M x) x:=by
  let T:=fun t=>temperature (h t) (n t) (b t);let μ:=fun t=>chemical (h t) (n t);let M:=fun t=>magnetization (h t) (b t)
  have d:=gibbs_duhem H N B hp
  have m:DifferentiableAt ℝ M x:=B.differentiableAt.neg.div H.differentiableAt hp.ne'
  apply ((d.fun_sub (m.hasDerivAt.fun_mul B)).congr_of_eventuallyEq ?_).congr_deriv
  · dsimp only [T,μ,M];ring
  · filter_upwards [H.continuousAt.eventually (Ioi_mem_nhds hp)] with t ht using (grand_and_mechanical ht (n t) (b t)).2.1

theorem transport_only (s n b:ℝ) (gradT gradMu gradM E J:Plane):
    Ward s n b gradT gradMu gradM E J ↔ (b:ℂ)*rot J=(s:ℂ)*gradT-(n:ℂ)*(E-gradMu):=by
  have expansion:rot (totalCurrent J gradM)=rot J-gradM:=by
    unfold totalCurrent;rw [show rot (J+rot gradM)=rot J+rot (rot gradM) by unfold rot;ring,twice];ring
  unfold Ward localPressureGradient;rw [expansion];constructor <;>intro e <;>linear_combination (norm:=ring) -e

theorem solve_transport {b:ℝ} (bn:b≠0) (s n:ℝ) (gradT gradMu gradM E J:Plane):
    Ward s n b gradT gradMu gradM E J ↔
      J=(n/b:ℝ)*rot (E-gradMu)+(s/b:ℝ)*rot (-gradT):=by
  rw [transport_only];push_cast;unfold rot;have c:=Complex.ofReal_ne_zero.mpr bn
  constructor
  · intro e;field_simp [c];linear_combination (norm:=ring) Complex.I*e+(b:ℂ)*J*Complex.I_sq
  · intro e;field_simp [c] at e
    linear_combination (norm:=ring) -Complex.I*e+((n:ℂ)*(E-gradMu)-(s:ℂ)*gradT)*Complex.I_sq

/-- The actual entropy is the horizon area density; chemical and magnetic
data are those of the uniquely selected hot grand-canonical state. -/
theorem hot_hall_readout {t b:ℝ} (tp:0<t) (bn:b≠0) (μ:ℝ) (dT dμ dM E J:Plane):
    let h:=horizon t μ b;let n:=μ*h
    Ward (entropy h) n b dT dμ dM E J ↔
      J=(n/b:ℝ)*rot (E-dμ)+(4*Real.pi*h^2/b:ℝ)*rot (-dT):=by
  exact solve_transport bn .. 

end Stationary
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
