import AdS4CFT3.DiskQESAngularDualInverseFiniteAreaL1

/-!
# Actual angular primitive of an independently supplied periodic mean-zero state
For a given jointly continuous physical source F with
literal angular periodicity and zero circular integral
at every depth, the primitive K(t,φ)=s∫₀^φ F(t,η)dη
is a genuinely continuous periodic physical current.
Its actual angular derivative is sF, and radial
support is inherited exactly. Joint continuity follows
from rescaling the true finite interval integral to
[0,1] and compact parametric integration. This
constructs a broad independent nonuniform state
comparison without manufacturing an unknown graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def prescribedMeanZeroAngularCurrent (F : ℝ×ℝ→ℝ) (s t φ : ℝ):ℝ:=
  s*(∫η in (0:ℝ)..φ,F (t,η))

theorem actual_prescribed_angular_primitive_continuous {F : ℝ×ℝ→ℝ} (C : Continuous F) (s : ℝ):
    Continuous (fun x:ℝ×ℝ=>prescribedMeanZeroAngularCurrent F s x.1 x.2) := by
  have G:Continuous (fun p:(ℝ×ℝ)×ℝ=>F (p.1.1,p.2*p.1.2)):=
    C.comp (by fun_prop)
  have P:Continuous (fun x:ℝ×ℝ=>∫η in Icc (0:ℝ) 1,F (x.1,η*x.2)):=
    continuous_parametric_integral_of_continuous (f:=fun x:ℝ×ℝ=>fun η:ℝ=>F (x.1,η*x.2)) G isCompact_Icc
  have E:(fun x:ℝ×ℝ=>prescribedMeanZeroAngularCurrent F s x.1 x.2)=
      fun x=>s*(x.2*∫η in Icc (0:ℝ) 1,F (x.1,η*x.2)):=by
    funext x
    unfold prescribedMeanZeroAngularCurrent
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
    have A:=intervalIntegral.smul_integral_comp_mul_right (f:=fun η=>F (x.1,η)) (a:=(0:ℝ)) (b:=1) x.2
    simp only [smul_eq_mul,zero_mul,one_mul] at A
    rw [A]
  rw [E]
  exact (continuous_snd.mul P).const_mul s

theorem actual_prescribed_angular_primitive_derivative {F : ℝ×ℝ→ℝ} (C : Continuous F) (s t φ : ℝ):
    HasDerivAt (prescribedMeanZeroAngularCurrent F s t) (s*F (t,φ)) φ := by
  have A:Continuous (fun η:ℝ=>F (t,η)):=C.comp (continuous_const.prodMk continuous_id)
  have H:=intervalIntegral.integral_hasDerivAt_right (A.intervalIntegrable 0 φ)
    A.stronglyMeasurable.stronglyMeasurableAtFilter A.continuousAt
  exact H.const_mul s

theorem actual_prescribed_angular_primitive_divergence {F : ℝ×ℝ→ℝ} (C : Continuous F) (s : ℝ):
    compactCurrentAngularDiv (prescribedMeanZeroAngularCurrent F s)=fun x=>s*F x :=
  funext fun x=>(actual_prescribed_angular_primitive_derivative C s x.1 x.2).deriv

theorem actual_prescribed_angular_primitive_periodic {F : ℝ×ℝ→ℝ} (C : Continuous F)
    (P : CirclePeriodicGraph (compactChartGraph F)) (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0)
    (s t φ : ℝ):
    prescribedMeanZeroAngularCurrent F s t (φ+2*π)=prescribedMeanZeroAngularCurrent F s t φ := by
  have A:Continuous (fun η:ℝ=>F (t,η)):=C.comp (continuous_const.prodMk continuous_id)
  have B: (∫η in (2*π)..φ+2*π,F (t,η))=(∫η in (0:ℝ)..φ,F (t,η)):=by
    have E:=intervalIntegral.integral_comp_add_right (f:=fun η=>F (t,η)) (a:=(0:ℝ)) (b:=φ) (2*π)
    simp only [zero_add] at E
    have L:(fun η:ℝ=>F (t,η+2*π))=fun η=>F (t,η):=funext fun η=>P t η
    rw [L] at E
    exact E.symm
  have D:(∫η in (0:ℝ)..2*π,F (t,η))+(∫η in (2*π)..φ+2*π,F (t,η))=
      (∫η in (0:ℝ)..φ+2*π,F (t,η)):=intervalIntegral.integral_add_adjacent_intervals (A.intervalIntegrable 0 (2*π))
    (A.intervalIntegrable (2*π) (φ+2*π))
  rw [Z t,B,zero_add] at D
  unfold prescribedMeanZeroAngularCurrent
  rw [←D]

theorem actual_prescribed_angular_primitive_support {F : ℝ×ℝ→ℝ} {a b : ℝ}
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→F x=0) {t : ℝ} (T : t∉Icc a b) (s φ : ℝ):
    prescribedMeanZeroAngularCurrent F s t φ=0 := by
  have E:(fun η:ℝ=>F (t,η))=fun _=>0:=funext fun η=>S (t,η) T
  unfold prescribedMeanZeroAngularCurrent
  rw [E,intervalIntegral.integral_zero,mul_zero]

#print axioms actual_prescribed_angular_primitive_continuous
#print axioms actual_prescribed_angular_primitive_periodic
end AdS4CFT3.DiskQES.Angular
