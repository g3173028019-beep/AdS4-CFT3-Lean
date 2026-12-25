import AdS4CFT3.HydroElectricRNPlanarShearJet
import AdS4CFT3.HydroElectricRNScalarCutoffGeometry
/-!
# Exact extrinsic-stress readout for an arbitrary two-dimensional velocity jet

At the radius of the point-centered frame the metric perturbation
vanishes, but its induced radial derivative and the tangential derivative
of gᵣᵢ both survive. The latter contributes the 1/√U term which cancels
the non-normalizable part of F′. Antisymmetric strain never contributes.
-/
noncomputable section
set_option maxHeartbeats 565000
open Real Matrix Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Shear.Cutoff
open AdS4CFT3.Graviton

def tilt (r U:ℝ) (i:I):ℝ:=if i=0 then -1 else if i=1 then U-r^2 else 0

def metricJet (r U P D s t w e:ℝ) (a i j:I):ℝ:=
  if a=0 then (if i=1 ∧ j=1 then -P else if (i=2 ∧ j=2) ∨ (i=3 ∧ j=3) then 2*r else 0)
    +2*e*r^2*D*shear s t i j
  else e*(tilt r U i*(gradients s t w).vel a j+tilt r U j*(gradients s t w).vel a i)

def connection (r U P D s t w e:ℝ) (i j:I):ℝ:=
  let d:=metricJet r U P D s t w e
  (∑k,Scalar.inverse U r 0 k*(d i k j+d j k i-d k i j))/2

def mixed (r U P D s t w e:ℝ) (i j:Plane):ℝ:=
  -connection r U P D s t w e (coord i) (coord j)/(r^2*Real.sqrt U)

theorem finite_spatial {r U:ℝ} (rp:0<r) (up:0<U) (P D s t w e:ℝ) (i j:Plane):
    mixed r U P D s t w e i j=(if i=j then Real.sqrt U/r else 0)+
      e*(1/Real.sqrt U+Real.sqrt U*D)*shear s t (coord i) (coord j):=by
  have n:=(Real.sqrt_pos_of_pos up).ne';have sq:=Real.sq_sqrt up.le
  fin_cases i <;>fin_cases j <;>
    norm_num [mixed,connection,metricJet,tilt,gradients,spin,shear,coord,Scalar.inverse,Fin.sum_univ_four] <;>
    field_simp [rp.ne',n] <;>generalize Real.sqrt U=z at * <;>rw [←sq] <;>ring

theorem time_connection (r U P D s t w e:ℝ):
    connection r U P D s t w e 1 1=U*P/2:=by
  norm_num [connection,metricJet,tilt,gradients,spin,shear,Scalar.inverse,Fin.sum_univ_four] <;>ring

def tr (r U P D s t w e:ℝ):ℝ:=
  connection r U P D s t w e 1 1/(U*Real.sqrt U)+
    mixed r U P D s t w e 0 0+mixed r U P D s t w e 1 1

theorem trace_constant {r U:ℝ} (rp:0<r) (up:0<U) (P D s t w e:ℝ):
    tr r U P D s t w e=P/(2*Real.sqrt U)+2*Real.sqrt U/r:=by
  unfold tr;rw [time_connection,finite_spatial rp up,finite_spatial rp up]
  norm_num [shear,coord];field_simp [up.ne',rp.ne',(Real.sqrt_pos_of_pos up).ne'] <;>ring

def extrinsicStress (r U P D s t w:ℝ) (i j:Plane) (e:ℝ):ℝ:=
  -2*r^3*(mixed r U P D s t w e i j-(if i=j then tr r U P D s t w e-2 else 0))

theorem actual_brown_york {r U:ℝ} (rp:0<r) (up:0<U) (P D s t w:ℝ) (i j:Plane):
    HasDerivAt (extrinsicStress r U P D s t w i j)
      (-2*r^3*(1/Real.sqrt U+Real.sqrt U*D)*shear s t (coord i) (coord j)) 0:=by
  let c:=1/Real.sqrt U+Real.sqrt U*D;let S:=shear s t (coord i) (coord j)
  let a:ℝ:=(if i=j then Real.sqrt U/r else 0)
  let b:ℝ:=(if i=j then P/(2*Real.sqrt U)+2*Real.sqrt U/r-2 else 0)
  have X:=((((((hasDerivAt_id' (0:ℝ)).mul_const c).mul_const S).const_add a).sub_const b).const_mul (-2*r^3))
  have eq:extrinsicStress r U P D s t w i j=ᶠ[𝓝 0](fun e:ℝ=> -2*r^3*(a+e*c*S-b)):=by
    filter_upwards with e;unfold extrinsicStress;rw [finite_spatial rp up,trace_constant rp up]
  apply (X.congr_of_eventuallyEq eq).congr_deriv;unfold S c;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Shear.Cutoff
