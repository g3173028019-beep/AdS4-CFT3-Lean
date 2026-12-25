import AdS4CFT3.DiskQESAngularPrescribedNoncompactMeanModel

/-!
# Actual orthogonal radial/angular dual-current sum and source superposition
Current balancing against the actual full periodic
gradient space is linear even though the area is not.
For a pure radial certificate and pure angular
certificate their measured weighted squared norms
add exactly pointwise AE. Hence their actual
saturation bounds add, and if the total is below
one their sum is a strict feasible certificate
for the summed physical state forces. This is
a genuine dual superposition statement, not
superposition of nonlinear primal QES surfaces.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_radial_angular_dual_current_sum_certificate {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {F G : DiskGradientL2} (eps : ℝ)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P F eps j)
    (K : PhysicalAffineQESDualCertificate H P G eps k)
    (JA : (j 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] fun _=>0)
    (KR : (k 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] fun _=>0)
    {a b : ℝ} (A : ∀ᵐx ∂diskMeasure,x.1^2*((j 0 x)^2+(j 1 x)^2)≤a)
    (B : ∀ᵐx ∂diskMeasure,x.1^2*((k 0 x)^2+(k 1 x)^2)≤b) (E : a+b≤1):
    PhysicalAffineQESDualCertificate H P (F+G) eps (j+k) ∧
      ∀ᵐx ∂diskMeasure,1-(a+b)≤actualWeakDualGap (j+k) x := by
  have U:∀ᵐx ∂diskMeasure,x.1^2*(((j+k) 0 x)^2+((j+k) 1 x)^2)≤a+b:=by
    filter_upwards [A,B,JA,KR,Lp.coeFn_add (j 0) (k 0),Lp.coeFn_add (j 1) (k 1)] with x R T X Y Z V
    change x.1^2*(((j 0+k 0:DiskGradientL2) x)^2+((j 1+k 1:DiskGradientL2) x)^2)≤a+b
    rw [Z,V,Pi.add_apply,Pi.add_apply,X,Y,add_zero,zero_add]
    rw [X,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at R
    rw [Y,zero_pow (by norm_num : (2:ℕ)≠0),zero_add] at T
    linarith only [R,T]
  refine ⟨⟨?_,?_⟩,?_⟩
  · filter_upwards [U] with x X
    exact X.trans E
  · intro v
    rw [inner_add_left,inner_add_left]
    linarith only [J.2 v,K.2 v]
  · filter_upwards [U] with x X
    exact sub_le_sub_left X 1

#print axioms actual_radial_angular_dual_current_sum_certificate
end AdS4CFT3.DiskQES.Angular
