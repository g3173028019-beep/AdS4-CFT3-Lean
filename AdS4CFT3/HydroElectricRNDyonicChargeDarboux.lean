import AdS4CFT3.HydroElectricRNDyonicChargeNeighborhood
import AdS4CFT3.HydroElectricRNDyonicDarbouxPhysicalTrace
/-!
# Full-charge Darboux readout in regular radial time

The seed equation near (3/5,−12/5,6/5) is now allowed to change its
principal part. The intertwiner still gives the exact UV Robin source
Z′(0)−s Z(0). Integrating one genuinely measured polar derivative
exposes an exact moving-chaos zero without assuming that the spectator
sheet has a zero of its own.
-/
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation
namespace Darboux
open DarbouxPhysical

def raw (a K c b s u Y P:ℂ):ℂ:=shift K c u*lapse a u*P-
  ((s+b)*shift K c u+c*lapse a u)*Y
def V (a K c u:ℂ):ℂ:=K-c*u+4*a*u^2

lemma expanded (a u:ℂ):lapse a u=1-(1+a)*u^3+a*u^4:=by unfold lapse g;ring
lemma lapseD (a:ℂ) (u:ℝ):HasDerivAt (fun v:ℝ=>lapse a v) (ds a u) u:=by
  have r:=((hasDerivAt_const (u:ℂ) (1:ℂ)).fun_sub
    ((hasDerivAt_pow 3 (u:ℂ)).const_mul (1+a))).fun_add ((hasDerivAt_pow 4 (u:ℂ)).const_mul a)
  have e:lapse a=fun u:ℂ=>1-(1+a)*u^3+a*u^4:=funext (expanded a)
  rw [e];apply r.comp_ofReal.congr_deriv;unfold ds;ring

theorem polar_derivative {a K c b s:ℂ} {Y P:ℝ→ℂ} {u:ℝ} {d:ℂ}
    (root:c^2=3*(1+a)*c+4*a*K) (alg:2*c*b=K^2)
    (y:HasDerivAt Y (P u) u) (p:HasDerivAt P d u)
    (ode:lapse a u*d+(ds a u-2*s)*P u-V a K c u*Y u=0):
    HasDerivAt (fun v:ℝ=>raw a K c b s v (Y v) (P v))
      (slope K c b s u (Y u) (P u)) u:=by
  apply ((((shiftD K c u).fun_mul (lapseD a u)).fun_mul p).fun_sub
    ((((shiftD K c u).const_mul (s+b)).fun_add ((lapseD a u).const_mul c)).fun_mul y)).congr_deriv
  rw [expanded] at ode ⊢;unfold DarbouxPhysical.slope ds shift V at *
  linear_combination (norm:=ring) (K+c*(u:ℂ))*ode-Y u*alg-(u:ℂ)^2*Y u*root

/-- The integration argument needs no generation of derivatives outside
the open exterior. In particular, a singular Schwarzschild-time
horizon derivative never becomes a hidden regularity hypothesis. -/
theorem endpoint {a K c b s:ℂ} {Y P:ℝ→ℂ}
    (root:c^2=3*(1+a)*c+4*a*K) (alg:2*c*b=K^2)
    (yc:ContinuousOn Y (Icc (0:ℝ) 1)) (pc:ContinuousOn P (Icc (0:ℝ) 1))
    (norm:Y 1=1)
    (strong:∀u∈Ioo (0:ℝ) 1,∃z:ℂ,HasDerivAt Y (P u) u ∧HasDerivAt P z u ∧
      lapse a u*z+(ds a u-2*s)*P u-V a K c u*Y u=0):
    raw a K c b s 0 (Y 0) (P 0)= -2*s*(K+c)+(s-b)*(K*Y 0+2*c*∫u in (0:ℝ)..1,Y u) ∧
      slope K c b s 0 (Y 0) (P 0)=(s-b)*(K*P 0-c*Y 0):=by
  let Z:=fun u:ℝ=>raw a K c b s u (Y u) (P u)
  let Q:=fun u:ℝ=>Z u-(s-b)*shift K c u*Y u
  have cq:ContinuousOn Q (Icc 0 1):=by
    have f:Continuous (fun v:ℝ=>lapse a (v:ℂ)):=
      continuous_iff_continuousAt.mpr (fun v=>(lapseD a v).continuousAt)
    have d:Continuous (fun v:ℝ=>shift K c (v:ℂ)):=
      continuous_iff_continuousAt.mpr (fun v=>(shiftD K c v).continuousAt)
    have x:=((d.continuousOn.mul f.continuousOn).mul pc)
    have y:ContinuousOn (fun u:ℝ=>((s+b)*shift K c u+c*lapse a u)*Y u) (Icc 0 1):=
      ((continuousOn_const.mul d.continuousOn).add (continuousOn_const.mul f.continuousOn)).mul yc
    exact (x.sub y).sub ((continuousOn_const.mul d.continuousOn).mul yc)
  have dQ:∀u∈Ioo (0:ℝ) 1,HasDerivAt Q ((-2*c*(s-b))*Y u) u:=by
    intro u hu;obtain ⟨d,dy,dp,ode⟩:=strong u hu
    have pp:=polar_derivative root alg dy dp ode
    apply (pp.fun_sub (((shiftD K c u).const_mul (s-b)).fun_mul dy)).congr_deriv
    unfold DarbouxPhysical.slope;ring
  have cY:ContinuousOn (fun v=>(-2*c*(s-b))*Y v) (Icc (0:ℝ) 1):=continuousOn_const.mul yc
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cq dQ
    (cY.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at I
  have tip:Q 1= -2*s*(K+c):=by dsimp [Q,Z,raw,shift,lapse];rw [norm];norm_num;ring
  have boundary:Q 0=raw a K c b s 0 (Y 0) (P 0)-(s-b)*K*Y 0:=by simp [Q,Z,shift]
  rw [tip,boundary] at I
  refine ⟨?_,by unfold DarbouxPhysical.slope shift;ring⟩
  linear_combination (norm:=ring) I

end Darboux
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation
