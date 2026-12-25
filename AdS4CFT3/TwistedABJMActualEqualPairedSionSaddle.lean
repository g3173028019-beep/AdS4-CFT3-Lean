import AdS4CFT3.TwistedABJMActualEqualPairedSaddleCoercivity
import Mathlib.Topology.Sion
/-! # Actual finite equal-angle paired saddle on controlled truncated boxes

Sion's finite continuous convex-concave saddle theorem is
applied to the actual odd radial and angular subspaces intersected
with norm balls. The explicit triangular phase-capacity trial gives
a radial threshold R independent of the angular cutoff. Choose an
actual strict angular cutoff A<π/2 with self logarithmic wall force
R(0,A)>kR. Then the saddle's radial point is in the strict interior
by its comparison against this one exact phase-capacity trial and
the zero radial point. The angular boundary will be excluded by
the actual self term and odd symmetry in the next endpoint.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Metric
variable {N k:ℕ}

def actualPairedOddBox(N:ℕ)(R:ℝ):Set (ActualPairedRealPoint N):=
  Metric.closedBall 0 R∩{x|actualPairedOdd x}

theorem actual_paired_odd_box_mem(R:ℝ)(x:ActualPairedRealPoint N):
    x∈actualPairedOddBox N R↔‖x‖≤R∧actualPairedOdd x:=by
  simp [actualPairedOddBox,Metric.mem_closedBall,dist_zero_right]

theorem actual_paired_odd_box_zero(N:ℕ){R:ℝ}(R0:0≤R):
    (0:ActualPairedRealPoint N)∈actualPairedOddBox N R:=
  (actual_paired_odd_box_mem _ _).mpr ⟨by rwa [norm_zero],by intro i;simp⟩

theorem actual_paired_odd_set_closed(N:ℕ):IsClosed {x:ActualPairedRealPoint N|actualPairedOdd x}:=by
  have E:{x:ActualPairedRealPoint N|actualPairedOdd x}=
      ⋂i:Fin N,{x:ActualPairedRealPoint N|x i.rev= -x i}:=by
    ext x; simp [actualPairedOdd]
  rw [E]
  exact isClosed_iInter (fun i=>isClosed_eq (continuous_apply i.rev) (continuous_apply i).neg)

theorem actual_paired_odd_set_convex(N:ℕ):Convex ℝ {x:ActualPairedRealPoint N|actualPairedOdd x}:=by
  intro x X y Y a b _ _ _ i
  change (a • x+b • y) i.rev= -((a • x+b • y) i)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [X i,Y i]
  ring

theorem actual_paired_odd_box_compact(N:ℕ)(R:ℝ):IsCompact (actualPairedOddBox N R):=
  (isCompact_closedBall (0:ActualPairedRealPoint N) R).inter_right (actual_paired_odd_set_closed N)

theorem actual_paired_odd_box_convex(N:ℕ)(R:ℝ):Convex ℝ (actualPairedOddBox N R):=
  (convex_closedBall _ _).inter (actual_paired_odd_set_convex N)

theorem actual_paired_odd_box_allowed(N:ℕ){A:ℝ}(H:A<Real.pi/2):
    actualPairedOddBox N A⊆actualPairedAllowed N:=by
  intro δ D i
  have E:=abs_le.mp (show |δ i|≤A from (Real.norm_eq_abs _ ▸ norm_le_pi_norm δ i).trans
    ((actual_paired_odd_box_mem A δ).mp D).1)
  rw [actual_equal_principal_allowed]
  exact ⟨by linarith [E.1],by linarith [E.2]⟩

structure ActualEqualPairedControlledSaddle(N k:ℕ) where
  radialBox:ℝ
  angleBox:ℝ
  x:ActualPairedRealPoint N
  δ:ActualPairedRealPoint N
  radialBox_pos:0<radialBox
  angleBox_lower:Real.pi/4<angleBox
  angleBox_upper:angleBox<Real.pi/2
  self_wall:(k:ℝ)*radialBox<actualPrincipalRealMatter actualEqualPrincipalAngles 0 angleBox
  x_mem:x∈actualPairedOddBox N radialBox
  δ_mem:δ∈actualPairedOddBox N angleBox
  x_interior:‖x‖<radialBox
  saddle:IsSaddlePointOn (actualPairedOddBox N radialBox) (actualPairedOddBox N angleBox) (actualEqualPairedEnergy k) x δ

set_option maxHeartbeats 600000 in
theorem actual_equal_paired_controlled_saddle_exists(hk:0<k)(hN:0<N):
    Nonempty (ActualEqualPairedControlledSaddle N k):=by
  obtain ⟨mix,L,U,Bound,Trial,Odd⟩:=actual_equal_paired_trial_angle_exists hk hN
  let δ0:=actualEqualPairedTrialAngle (N:=N) k mix
  let R:ℝ:=(2*(N:ℝ)^2-actualEqualPairedEnergy k 0 δ0)/mix+1
  have R0:0<R:=by
    have E:=actual_equal_paired_energy_zero_radial k δ0 Trial
    unfold R
    have B:0≤2*(N:ℝ)^2-actualEqualPairedEnergy k 0 δ0:=by nlinarith
    linarith [div_nonneg B L.le]
  obtain ⟨A,A1,A0,A2,Wall⟩:=actual_equal_angle_self_real_arbitrarily_large ((k:ℝ)*R) (Real.pi/4)
    (by linarith [Real.pi_pos])
  let X:=actualPairedOddBox N R
  let Y:=actualPairedOddBox N A
  have X0:(0:ActualPairedRealPoint N)∈X:=actual_paired_odd_box_zero N R0.le
  have Y0:(0:ActualPairedRealPoint N)∈Y:=actual_paired_odd_box_zero N A0.le
  have CX:Convex ℝ X:=actual_paired_odd_box_convex N R
  have CY:Convex ℝ Y:=actual_paired_odd_box_convex N A
  have KX:IsCompact X:=actual_paired_odd_box_compact N R
  have KY:IsCompact Y:=actual_paired_odd_box_compact N A
  have AY:Y⊆actualPairedAllowed N:=actual_paired_odd_box_allowed N A2
  have T0:δ0∈Y:=by
    apply (actual_paired_odd_box_mem A δ0).mpr
    refine ⟨(pi_norm_le_iff_of_nonneg A0.le).mpr ?_,Odd⟩
    intro i
    rw [Real.norm_eq_abs]
    exact (Bound i).trans A1.le
  have LY(y:ActualPairedRealPoint N)(Hy:y∈Y):
      LowerSemicontinuousOn (fun x=>actualEqualPairedEnergy k x y) X:=
    (actual_equal_paired_energy_radial_continuous k y (AY Hy)).continuousOn.lowerSemicontinuousOn
  have QY(y:ActualPairedRealPoint N)(Hy:y∈Y):
      QuasiconvexOn ℝ X (fun x=>actualEqualPairedEnergy k x y):=
    ((actual_equal_paired_energy_radial_convex k y (AY Hy)).subset (subset_univ _) CX).quasiconvexOn
  have LX(x:ActualPairedRealPoint N)(_Hx:x∈X):
      UpperSemicontinuousOn (actualEqualPairedEnergy k x) Y:=
    ((actual_equal_paired_energy_angle_continuous k x).mono AY).upperSemicontinuousOn
  have QX(x:ActualPairedRealPoint N)(_Hx:x∈X):
      QuasiconcaveOn ℝ Y (actualEqualPairedEnergy k x):=
    ((actual_equal_paired_energy_angle_concave k x).subset AY CY).quasiconcaveOn
  obtain ⟨x,XX,δ,DD,S⟩:=Sion.exists_isSaddlePointOn (f:=actualEqualPairedEnergy k) ⟨0,X0⟩ CX KX LY QY CY ⟨0,Y0⟩ KY LX QX
  have E:actualEqualPairedEnergy k x δ0≤0:=(S 0 X0 δ0 T0).trans
    (actual_equal_paired_energy_zero_radial k δ (AY DD))
  have Xodd:actualPairedOdd x:=((actual_paired_odd_box_mem R x).mp XX).2
  have B:=actual_equal_paired_trial_radial_sublevel hk L (show mix≤1 by linarith) Trial x Xodd E
  refine ⟨⟨R,A,x,δ,R0,A1,A2,Wall,XX,DD,?_,S⟩⟩
  unfold R
  linarith

#print axioms actual_equal_paired_controlled_saddle_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
