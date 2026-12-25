import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarTipAnalytic
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundQNM
/-!
# The actual sound normal mode is genuinely analytic at the EF horizon
The common shear chart used for the verified sound pole
equals the general analytic crossing chart specialized to
(K*,c*)=(0,c₀). Thus the actual Darboux sound partner
agrees with the real-analytic horizon extension. This
ties the exact source zero, real-analytic horizon
regularity and original polar equation to one field.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotDarboux Polar

lemma shear_partner_tip_extension {a:ℝ} (ha:0<a) (hot:a<3)
    {K:ℝ} (K0:0<K) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot):
    let p:=shearPhysicalP a K s
    AnalyticAt ℝ (polarLocalTip a K (rootP a K) s) 1∧
    EqOn (partnerY a K (rootP a K) s (shearJointY a ha.le hot p) (shearJointD a ha.le hot p))
      (polarLocalTip a K (rootP a K) s) (Icc (1-shearMatch a) 1):=by
  dsimp only
  refine ⟨polar_local_tip_analytic ha hot K0 (roots ha.le K0.le).1 P.1.1,?_⟩
  intro u U
  let p:=shearPhysicalP a K s
  have L:1-u≤shearMatch a:=by linarith [U.1]
  have E:=shear_joint_local_formula ha.le hot p L
  have F:shearJointD a ha.le hot p u= -frobFirst a p.1 p.2.1 p.2.2 1 ((1-u:ℝ):ℂ):=by
    unfold shearJointD reverseSlope gluedHorizonSlope
    rw [joinRadial_eq_left L]
    rfl
  change partnerY a K (rootP a K) s (shearJointY a ha.le hot p) (shearJointD a ha.le hot p) u=_
  unfold polarLocalTip partnerY
  rw [E,F]
  rfl

theorem actual_sound_analytic_partner {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot):
    ∃Y D:ℝ→ℂ,Polar.Regular a K (rootP a K) s Y D∧
      Y 0=soundRobinValue a K ha.le hot s∧
      robin K (rootP a K) s Y D=soundRobinSource a K ha.le hot s∧
      AnalyticAt ℝ (polarLocalTip a K (rootP a K) s) 1∧
      EqOn Y (polarLocalTip a K (rootP a K) s) (Icc (1-shearMatch a) 1):=by
  let p:=shearPhysicalP a K s
  let y:=shearJointY a ha.le hot p
  let q:=shearJointD a ha.le hot p
  let Y:=partnerY a K (rootP a K) s y q
  let D:=partnerD a K (rootP a K) s y q
  have A:=actual_shear_joint_regular ha.le hot P
  have B:Polar.Regular a K (rootP a K) s Y D:=actual_hot_dynamic_partner ha hot K0 (roots ha.le K0.le).1 A.1
  obtain ⟨F,G⟩:=shear_partner_tip_extension ha hot K0 P
  have X:=actual_partner_UV ha K0 (roots ha.le K0.le).1 s y q
  have U:y 0=shearContinuedU a K ha.le hot s:=A.2.2.1
  have C:canonical s y q=shearContinuedC a K ha.le hot s:=A.2.2.2
  have Q:q 0=shearContinuedC a K ha.le hot s+s*y 0:=by
    unfold canonical at C;exact eq_add_of_sub_eq C
  have L:(b K (rootP a K):ℂ)*((rootP a K/K:ℝ):ℂ)=(K:ℂ)/2:=by
    unfold b;push_cast
    field_simp [ofReal_ne_zero.mpr K0.ne',ofReal_ne_zero.mpr (root_nonzero ha K0 (roots ha.le K0.le).1)]
  refine ⟨Y,D,B,?_,?_,F,G⟩
  · unfold Y soundRobinValue
    rw [X.1,Q,U];ring
  · unfold Y D soundRobinSource
    rw [X.2,Q,U]
    linear_combination (norm:=ring) -shearContinuedU a K ha.le hot s*L

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
