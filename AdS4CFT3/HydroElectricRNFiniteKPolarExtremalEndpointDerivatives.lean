import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularInverse
import Mathlib.Analysis.Calculus.FDeriv.Extend
/-!
# True closed-endpoint first derivatives at the extremal horizon

The Regular predicate supplies continuous slope but initially
only ordinary open-exterior derivative identities. The
one-sided derivative extension theorem makes the slope into the
actual UV and horizon derivative. The globally unique extremal
causal solution then has the exact physical indicial slope for
every true strong representative, not just for a chosen integral
construction.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma actual_regular_endpoint_derivatives {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:Polar.Regular a K c s Y D):
    HasDerivWithinAt Y (D 0) (Ici 0) 0∧HasDerivWithinAt Y (D 1) (Iic 1) 1:=by
  have F:∀x∈Ioo (0:ℝ) 1,HasDerivAt Y (D x) x:=fun x X=>(A.equation x X).choose_spec.1
  constructor
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
      (fun x X=>(F x X).differentiableAt.differentiableWithinAt)
      ((A.fieldC 0 (by norm_num)).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))
    apply (end_left A.slopeC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    exact (F x X).deriv.symm
  · apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
      (fun x X=>(F x X).differentiableAt.differentiableWithinAt)
      ((A.fieldC 1 (by norm_num)).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num))
    apply (end_right A.slopeC).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
    exact (F x X).deriv.symm

lemma equal_regular_slope {a K c:ℝ} {s:ℂ} {Y D Z Q:ℝ→ℂ}
    (A:Polar.Regular a K c s Y D) (B:Polar.Regular a K c s Z Q)
    (E:EqOn Y Z (Icc 0 1)):EqOn D Q (Icc 0 1):=by
  have F:∀u∈Ioo (0:ℝ) 1,D u=Q u:=by
    intro u U
    obtain ⟨D2,P,_,_⟩:=A.equation u U
    obtain ⟨Q2,R,_,_⟩:=B.equation u U
    apply P.unique (R.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact E ⟨X.1.le,X.2.le⟩
  intro u U
  rcases U.1.eq_or_lt with h|h
  · subst u
    apply tendsto_nhds_unique (end_left A.slopeC)
    apply (end_left B.slopeC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    exact (F x X).symm
  rcases U.2.eq_or_lt with h1|h1
  · subst u
    apply tendsto_nhds_unique (end_right A.slopeC)
    apply (end_right B.slopeC).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
    exact (F x X).symm
  · exact F u ⟨h,h1⟩

theorem arbitrary_extremal_indicial {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:Polar.Regular 3 K c s Y D):
    D 1=-(loadP 3 K c 0*Y 1/(2*s))∧
      HasDerivWithinAt Y (-(loadP 3 K c 0*Y 1/(2*s))) (Iic 1) 1:=by
  let R:=D 0+((c/K:ℝ)-s)*Y 0
  obtain ⟨H,Z,Q,B,Rsrc,Z1,Q1⟩:=ext_actual_global_regular K0 rt S s0 R
  have E:=arbitrary_extremal_regular_unique K0 rt S s0 A B Rsrc.symm
  have D1:=equal_regular_slope A B E (show (1:ℝ)∈Icc 0 1 by norm_num)
  have Y1:=E (show (1:ℝ)∈Icc 0 1 by norm_num)
  have e:D 1=-(loadP 3 K c 0*Y 1/(2*s)):=by rw [D1,Q1,Y1,Z1]
  exact ⟨e,e ▸ (actual_regular_endpoint_derivatives A).2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
