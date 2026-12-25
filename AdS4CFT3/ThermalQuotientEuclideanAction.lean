import AdS4CFT3.ThermalQuotientEuclideanMetric
import AdS4CFT3.ThermalQuotientGibbs

/-! The complete Euclidean thermal probe action, averaged over the finite
transverse volume. No restriction to homogeneous or time-independent trial
fields. The compact surface and thermal circle enter via their normalized
volume, pointwise unit-frame curves and full support. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qTransverseEnergy {X:Type*}(c:QFrame X)(v:X→ℝ→ℝ)(p:X):ℝ:=∫u in (0:ℝ)..1,qTangential c v p u
def qEuclideanEnergy {X:Type*}[MeasurableSpace X](ν:Measure X)(c:QFrame X)(μ κ g j:ℝ)(v:X→ℝ→ℝ):ℝ:=
  (∫p,qDrivenEnergy μ κ g j (v p) ∂ν)+∫p,qTransverseEnergy c v p ∂ν
structure QEuclideanAdmissible {X:Type*}[MeasurableSpace X](ν:Measure X)(c:QFrame X)(μ κ g j:ℝ)(v:X→ℝ→ℝ):Prop where
  fibre:∀ᵐ p ∂ν,QAdmissible (v p)
  frame:∀ᵐ p ∂ν,∀u∈Ioo (0:ℝ) 1,∀i:Fin 3,DifferentiableAt ℝ (fun z=>v (c.curve p i z) u) 0
  finiteTransverse:∀ᵐ p ∂ν,IntervalIntegrable (qTangential c v p) volume 0 1
  radialIntegral:Integrable (fun p=>qDrivenEnergy μ κ g j (v p)) ν
  transverseIntegral:Integrable (qTransverseEnergy c v) ν
lemma qDriven_congr {h k:ℝ→ℝ}(E:EqOn h k (Icc 0 1))(μ κ g j:ℝ):qDrivenEnergy μ κ g j h=qDrivenEnergy μ κ g j k:=by rw[qDrivenEnergy,qDrivenEnergy,qEnergy_congr E,E (left_mem_Icc.mpr zero_le_one)]
lemma qTransverseEnergy_pos {X:Type*}(c:QFrame X)(v:X→ℝ→ℝ)(p:X):0≤qTransverseEnergy c v p:=qNonnegSlab (fun _ U=>qTangential_nonneg c v p U)
lemma qEuclidean_const {X:Type*}[MeasurableSpace X](ν:Measure X)[IsProbabilityMeasure ν](c:QFrame X)(μ κ g j:ℝ)(v:ℝ→ℝ):
    qEuclideanEnergy ν c μ κ g j (fun _=>v)=qDrivenEnergy μ κ g j v:=by simp[qEuclideanEnergy,qTransverseEnergy,qTangential_const]
lemma qEuclidean_congr {X:Type*}[MeasurableSpace X](ν:Measure X)(c:QFrame X)(μ κ g j:ℝ){v w:X→ℝ→ℝ}(E:∀p,EqOn (v p) (w p) (Icc 0 1)):
    qEuclideanEnergy ν c μ κ g j v=qEuclideanEnergy ν c μ κ g j w:=by
  unfold qEuclideanEnergy;congr 1
  · apply integral_congr_ae;filter_upwards with p using qDriven_congr (E p) μ κ g j
  · apply integral_congr_ae;filter_upwards with p;unfold qTransverseEnergy
    rw[intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae;filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
    have M(i:Fin 3):qPartial c v p i u=qPartial c w p i u:=by
      unfold qPartial;congr 1;funext z;exact E _ (Ioo_subset_Icc_self U)
    simp only[qTangential,qAngular,M]
theorem euclidean_slicing {X:Type*}[MeasurableSpace X]{ν:Measure X}[IsProbabilityMeasure ν]{c:QFrame X}{μ κ g j L:ℝ}{v:X→ℝ→ℝ}
    (F:QEuclideanAdmissible ν c μ κ g j v)(H:∀h,QAdmissible h→L≤qDrivenEnergy μ κ g j h):
    L≤qEuclideanEnergy ν c μ κ g j v ∧
    (qEuclideanEnergy ν c μ κ g j v=L→∀ᵐ p ∂ν,qDrivenEnergy μ κ g j (v p)=L):=by
  have J:∀ᵐ p ∂ν,0≤qDrivenEnergy μ κ g j (v p)-L:=by filter_upwards[F.fibre] with p V using sub_nonneg.mpr (H _ V)
  have I:=F.radialIntegral.sub (integrable_const (μ:=ν) L)
  have N:0≤∫p,qDrivenEnergy μ κ g j (v p)-L ∂ν:=integral_nonneg_of_ae J
  have P:0≤∫p,qTransverseEnergy c v p ∂ν:=integral_nonneg (qTransverseEnergy_pos c v)
  have E:qEuclideanEnergy ν c μ κ g j v-L=(∫p,qDrivenEnergy μ κ g j (v p)-L ∂ν)+∫p,qTransverseEnergy c v p ∂ν:=by
    rw[qEuclideanEnergy,integral_sub F.radialIntegral (integrable_const _),integral_const,probReal_univ,one_smul];ring
  constructor
  · linarith
  · intro Z;rw[Z,sub_self] at E;have Y:(∫p,qDrivenEnergy μ κ g j (v p)-L ∂ν)=0:=by linarith
    filter_upwards[(integral_eq_zero_iff_of_nonneg_ae J I).mp Y] with p V using sub_eq_zero.mp V
lemma qTrivial_admissible:QAdmissible 0:=by
  refine ⟨continuousOn_const,fun _ _=>differentiableAt_const _,?_⟩
  rw[show qKinetic 0=(fun _=>0) by funext u;simp[qKinetic]];exact intervalIntegrable_const
lemma qRatio_admissible (α t:ℝ):QAdmissible (qRatioField α t):=⟨qRatio_cont α t,fun _ U=>(qRatio_jet α t ⟨U.1,U.2.le⟩).differentiableAt,qKinetic_int α t⟩
lemma qEuclidean_admissible_const {X:Type*}[MeasurableSpace X](ν:Measure X)[IsProbabilityMeasure ν](c:QFrame X)(μ κ g j:ℝ){v:ℝ→ℝ}(F:QAdmissible v):QEuclideanAdmissible ν c μ κ g j (fun _=>v):=by
  refine ⟨.of_forall (fun _=>F),.of_forall (fun _ _ _ _=>differentiableAt_const _),.of_forall (fun p=>?_ ),integrable_const _,?_⟩
  · rw[show qTangential c (fun _=>v) p=(fun _=>0) from funext (qTangential_const c v p)];exact intervalIntegrable_const
  · rw[show qTransverseEnergy c (fun _=>v)=(fun _=>0) by funext p;simp[qTransverseEnergy,qTangential_const]];exact integrable_const _
#print axioms euclidean_slicing
end
end AdS4CFT3.Scalar.Thermal
