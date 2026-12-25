import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundAxialScale
import AdS4CFT3.HydroElectricRNFiniteKHotDynamicDarboux
import AdS4CFT3.HydroElectricRNFiniteKHotDarbouxGreenIdentity
/-!
# Actual continued polar sound partner and Robin source
The true axial branch in the complex crossing disk maps
through the exact Darboux intertwiner to a true regular
polar solution for every complex s. Its actual Robin source
and boundary value are affine in the same continued axial
UV data. No retarded denominator division is used to
construct this field; a vanishing Robin source with nonzero
value is a genuine polar normalizable mode.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotDarboux Polar

def soundRobinSource (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  (b K (rootP a K):ℂ)*shearContinuedC a K ha hot s-
    ((K:ℂ)/2+s^2)*shearContinuedU a K ha hot s

def soundRobinValue (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  ((b K (rootP a K):ℂ)+(rootP a K/K:ℝ))*shearContinuedU a K ha hot s-
    shearContinuedC a K ha hot s

def soundContinuedPolar (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  -soundRobinValue a K ha hot s/soundRobinSource a K ha hot s

theorem actual_sound_continued_partner {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot):
    ∃Y D:ℝ→ℂ,Polar.Regular a K (rootP a K) s Y D∧
      Y 0=soundRobinValue a K ha.le hot s∧
      robin K (rootP a K) s Y D=soundRobinSource a K ha.le hot s:=by
  let p:=shearPhysicalP a K s
  let Y:=shearJointY a ha.le hot p
  let D:=shearJointD a ha.le hot p
  have A:=actual_shear_joint_regular ha.le hot P
  have R:rootEq a K (rootP a K):=(roots ha.le K0.le).1
  have B:=actual_hot_dynamic_partner ha hot K0 R A.1
  have N:=actual_partner_UV ha K0 R s Y D
  have U:Y 0=shearContinuedU a K ha.le hot s:=A.2.2.1
  have C:canonical s Y D=shearContinuedC a K ha.le hot s:=A.2.2.2
  have D0:D 0=shearContinuedC a K ha.le hot s+s*Y 0:=by
    unfold canonical at C
    exact eq_add_of_sub_eq C
  have L:(b K (rootP a K):ℂ)*((rootP a K/K:ℝ):ℂ)=(K:ℂ)/2:=by
    unfold b
    push_cast
    field_simp [ofReal_ne_zero.mpr K0.ne',ofReal_ne_zero.mpr (root_nonzero ha K0 R)]
  refine ⟨partnerY a K (rootP a K) s Y D,partnerD a K (rootP a K) s Y D,B,?_,?_⟩
  · rw [N.1,D0,U]
    unfold soundRobinValue
    ring
  · rw [N.2,D0,U]
    unfold soundRobinSource
    linear_combination (norm:=ring) -shearContinuedU a K ha.le hot s*L

theorem actual_sound_continued_causal {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot) (S:s∈closedRight)
    (N:soundRobinSource a K ha.le hot s≠0):
    soundContinuedPolar a K ha.le hot s=Polar.response ha.le hot K0 (roots ha.le K0.le).1 S:=by
  obtain ⟨Y,D,B,V,U⟩:=actual_sound_continued_partner ha hot K0 P
  have E:=Polar.response_actual ha.le hot K0 (roots ha.le K0.le).1 S B
  rw [V,U] at E
  unfold soundContinuedPolar
  apply (div_eq_iff N).mpr
  rw [mul_comm]
  exact E

theorem sound_robin_analytic {a K:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha hot):
    AnalyticAt ℂ (soundRobinSource a K ha hot) s∧AnalyticAt ℂ (soundRobinValue a K ha hot) s:=by
  have AU:AnalyticAt ℂ (shearContinuedU a K ha hot) s:=shear_joint_frequency_analytic ha hot P
  have AC:AnalyticAt ℂ (shearContinuedC a K ha hot) s:=shear_joint_canonical_analytic ha hot P
  constructor
  · exact (analyticAt_const.mul AC).sub ((analyticAt_const.add (analyticAt_id.pow 2)).mul AU)
  · exact (analyticAt_const.mul AU).sub AC

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
