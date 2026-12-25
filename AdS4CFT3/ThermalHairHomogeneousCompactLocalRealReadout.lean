import AdS4CFT3.ThermalHairHomogeneousLocalUniformParameterReadout
import AdS4CFT3.ThermalHairHomogeneousMovingArealCompactCoordinate

/-! # Uniform real compact local parameter readouts and their window transport

The original compact Banach space consists of continuous
profiles on [0,1]. A physical coefficient may be singular
at u=0, so require its representation only on a small
interior window. This equivalent form of the local
uniform readout uses the *same* global Banach space
for all multiplications and additions, without assuming
global continuity of the physical coefficient at either end.
It permits direct algebra on genuine compact on-shell
profiles and a future exact old QParamRep adapter.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

abbrev RealCompactProfile:=C(PhysicalCompactInterval,ℝ)

structure CompactLocalRealReadout (t u:ℝ) (F:ℝ→ℝ→ℝ) : Prop where
  rep:∃l h:ℝ,0≤l∧h≤1∧u∈Ioo l h∧∃Q:ℝ→RealCompactProfile,
    DifferentiableAt ℝ Q t∧
    (∀ᶠ s in 𝓝 t,∀x∈Ioo l h,F s x=Q s (clampedPhysicalCompactCoordinate x))

theorem clampedPhysicalCompactCoordinate_val {u:ℝ} (U:u∈Icc (0:ℝ) 1):
    (clampedPhysicalCompactCoordinate u:ℝ)=u:=by
  change max 0 (min u 1)=u
  rw [min_eq_left U.2,max_eq_right U.1]

theorem LocalUniformParameterReadout.compact_real_readout
    {t u:ℝ} {F:ℝ→ℝ→ℝ} (A:LocalUniformParameterReadout t u F)
    (U:u∈Ioo (0:ℝ) 1):CompactLocalRealReadout t u F:=by
  obtain ⟨a,b,W,Q,Q1,D,E⟩:=A.rep
  let l:=max a 0
  let h:=min b 1
  have Z:u∈Ioo l h:=⟨max_lt W.1 U.1,lt_min W.2 U.2⟩
  let k:PhysicalCompactInterval→Icc a b:=fun x=>uniformRadialClamp (W.1.trans W.2).le x.1
  have kc:Continuous k:=(uniformRadialClamp_continuous _).comp continuous_subtypeVal
  let X:C(Icc a b,ℝ)→L[ℝ] RealCompactProfile:=ContinuousMap.compCLM ℝ ℝ ⟨k,kc⟩
  refine ⟨⟨l,h,le_max_right _ _,min_le_right _ _,Z,fun s=>X (Q s),X.differentiableAt.comp t D.differentiableAt,?_⟩⟩
  filter_upwards [E] with s Es x Xs
  have v:x∈Ioo a b:=⟨(le_max_left a 0).trans_lt Xs.1,Xs.2.trans_le (min_le_left b 1)⟩
  have p:x∈Icc (0:ℝ) 1:=⟨(le_max_right a 0).trans Xs.1.le,Xs.2.le.trans (min_le_right b 1)⟩
  rw [Es x v]
  change Q s (uniformRadialClamp (W.1.trans W.2).le x)=
    Q s (uniformRadialClamp (W.1.trans W.2).le (clampedPhysicalCompactCoordinate x:ℝ))
  rw [clampedPhysicalCompactCoordinate_val p]

namespace CompactLocalRealReadout
variable {t u:ℝ} {F:ℝ→ℝ→ℝ} (A:CompactLocalRealReadout t u F)
include A

theorem local_uniform_readout:LocalUniformParameterReadout t u F:=by
  obtain ⟨l,h,lp,hp,U,Q,D,E⟩:=A.rep
  let k:Icc l h→PhysicalCompactInterval:=fun x=>⟨x.1,lp.trans x.2.1,x.2.2.trans hp⟩
  have kc:Continuous k:=continuous_subtypeVal.subtype_mk _
  let X:RealCompactProfile→L[ℝ] C(Icc l h,ℝ):=ContinuousMap.compCLM ℝ ℝ ⟨k,kc⟩
  have DD:DifferentiableAt ℝ (fun s=>X (Q s)) t:=X.differentiableAt.comp t D
  refine ⟨⟨l,h,U,fun s=>X (Q s),_,DD.hasDerivAt,?_⟩⟩
  filter_upwards [E] with s Es x Xs
  rw [Es x Xs]
  change Q s (clampedPhysicalCompactCoordinate x)=Q s (k (uniformRadialClamp (U.1.trans U.2).le x))
  apply congrArg (Q s)
  apply Subtype.ext
  change (clampedPhysicalCompactCoordinate x:ℝ)=(uniformRadialClamp (U.1.trans U.2).le x:ℝ)
  rw [clampedPhysicalCompactCoordinate_val ⟨lp.trans Xs.1.le,Xs.2.le.trans hp⟩,
    uniformRadialClamp_interior _ (Ioo_subset_Icc_self Xs)]

end CompactLocalRealReadout

#print axioms LocalUniformParameterReadout.compact_real_readout
#print axioms CompactLocalRealReadout.local_uniform_readout
end AdS4CFT3.Scalar.Thermal.Homogeneous
