import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusExteriorMatrix
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusJointParameters
/-!
# Joint operator-norm continuity of the true exterior radial generator
For fixed a and strictly positive matching radius, the
physical RN generator is affine in K,c,s: the only
K,c dependence is V_h=K+(x−1)c+4a(1−x)^2, and the
linear s term appears in the first derivative force.
The affine decomposition is proved as equality of
continuous coefficient maps, not merely pointwise
entries. Thus parameter convergence is in the operator
sup norm used in the actual finite transfer.
-/
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

def rnJointMatrix (a r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r) (p:FrobParameter):Coeff r 1:=
  rnExteriorMatrix a p.1 p.2.1 r ha hot R p.2.2

theorem rnMatrix_joint_affine (a r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r) (K c:ℝ) (s:ℂ):
    rnExteriorMatrix a K c r ha hot R s=rnExteriorMatrix0 a 0 0 r ha hot R+
      (K:ℂ) • (rnExteriorMatrix0 a 1 0 r ha hot R-rnExteriorMatrix0 a 0 0 r ha hot R)+
      (c:ℂ) • (rnExteriorMatrix0 a 0 1 r ha hot R-rnExteriorMatrix0 a 0 0 r ha hot R)+
      s • rnExteriorMatrix1 a r ha hot R:=by
  ext x v i
  fin_cases i <;>
    simp [rnExteriorMatrix,rnExteriorMatrix0,rnExteriorMatrix1,rnMatrixEntry_apply,
      rnPolyPotential,horizonPotential,hotV₀,hotV₁,hotV₂] <;>ring

theorem rnJointMatrix_continuous (a r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r):
    Continuous (rnJointMatrix a r ha hot R):=by
  have E:rnJointMatrix a r ha hot R=(fun p:FrobParameter=>
    rnExteriorMatrix0 a 0 0 r ha hot R+
      (p.1:ℂ) • (rnExteriorMatrix0 a 1 0 r ha hot R-rnExteriorMatrix0 a 0 0 r ha hot R)+
      (p.2.1:ℂ) • (rnExteriorMatrix0 a 0 1 r ha hot R-rnExteriorMatrix0 a 0 0 r ha hot R)+
      p.2.2 • rnExteriorMatrix1 a r ha hot R):=by
    funext p
    exact rnMatrix_joint_affine a r ha hot R p.1 p.2.1 p.2.2
  rw [E]
  have K:Continuous (fun p:FrobParameter=>(p.1:ℂ)):=Complex.continuous_ofReal.comp continuous_fst
  have C:Continuous (fun p:FrobParameter=>(p.2.1:ℂ)):=Complex.continuous_ofReal.comp continuous_snd.fst
  have S:Continuous (fun p:FrobParameter=>p.2.2):=continuous_snd.snd
  have Z:Continuous (fun _:FrobParameter=>rnExteriorMatrix0 a 0 0 r ha hot R):=continuous_const
  have A:Continuous (fun _:FrobParameter=>rnExteriorMatrix0 a 1 0 r ha hot R-rnExteriorMatrix0 a 0 0 r ha hot R):=continuous_const
  have B:Continuous (fun _:FrobParameter=>rnExteriorMatrix0 a 0 1 r ha hot R-rnExteriorMatrix0 a 0 0 r ha hot R):=continuous_const
  have D:Continuous (fun _:FrobParameter=>rnExteriorMatrix1 a r ha hot R):=continuous_const
  exact ((Z.add (K.smul A)).add (C.smul B)).add (S.smul D)

def rnTimesCLM (r:ℝ):Coeff r 1→L[ℂ](Traj r 1→L[ℂ]Traj r 1):=
  (multiplyMatrixLinear (a:=r) (b:=1)).mkContinuous 1 (fun A=>multiplyMatrixLinear_bound A)

lemma rnTimesCLM_apply (r:ℝ) (M:Coeff r 1):rnTimesCLM r M=times M:=rfl

theorem rnJointTimes_continuous (a r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r):
    Continuous (fun p=>times (rnJointMatrix a r ha hot R p)):=
  by
    change Continuous (fun p=>rnTimesCLM r (rnJointMatrix a r ha hot R p))
    exact (rnTimesCLM r).continuous.comp (rnJointMatrix_continuous a r ha hot R)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
