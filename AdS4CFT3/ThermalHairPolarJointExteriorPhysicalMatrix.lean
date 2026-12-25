import AdS4CFT3.ThermalHairPolarFinitePhysicalFlow
import AdS4CFT3.ThermalHairPolarJointCompactSlabProfiles

/-! # Joint continuity of the actual exterior physical five-cell matrix

The Hamiltonian row removes the fictitious spectral
1/z denominator. The actual matrix is the same physical
polynomial velocity sampled on the five standard basis
columns. On a closed nonsingular radial slab joint
continuity of the true radius and six other background
functions yields joint continuity in the sup operator
norm of exactly the original finite Cauchy matrix.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Filter Set Complex Flux Frequency
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a b:ℝ}

structure JointExteriorChartContinuity (H:X→ExteriorChart a b) (x0:X):Prop where
  radius : ∀t:Icc a b,ContinuousAt (fun w:X×Icc a b=>(H w.1).radius w.2) (x0,t)
  lapse : ∀t:Icc a b,ContinuousAt (fun w:X×Icc a b=>(H w.1).lapse w.2) (x0,t)
  speed : ∀t:Icc a b,ContinuousAt (fun w:X×Icc a b=>(H w.1).speed w.2) (x0,t)
  redshift : ∀t:Icc a b,ContinuousAt (fun w:X×Icc a b=>(H w.1).redshift w.2) (x0,t)
  slope : ∀t:Icc a b,ContinuousAt (fun w:X×Icc a b=>(H w.1).slope w.2) (x0,t)
  potential : ∀t:Icc a b,ContinuousAt (fun w:X×Icc a b=>(H w.1).potential w.2) (x0,t)
  mass : ∀t:Icc a b,ContinuousAt (fun w:X×Icc a b=>(H w.1).mass w.2) (x0,t)

theorem joint_exterior_physical_velocity (H:X→ExteriorChart a b) (C:JointExteriorChartContinuity H x0)
    (γ lam z:X→ℂ) (G:ContinuousAt γ x0) (L:ContinuousAt lam x0) (Z:ContinuousAt z x0)
    (t:Icc a b) (v:V):
    ContinuousAt (fun w:X×Icc a b=>(H w.1).atFrequency (γ w.1) (lam w.1) (z w.1) w.2 v) (x0,t):=by
  have r:=C.radius t
  have d:=C.lapse t
  have s:=C.speed t
  have red:=C.redshift t
  have p:=C.slope t
  have pot:=C.potential t
  have mass:=C.mass t
  have g:ContinuousAt (fun w:X×Icc a b=>γ w.1) (x0,t):=G.comp continuous_fst.continuousAt
  have l:ContinuousAt (fun w:X×Icc a b=>lam w.1) (x0,t):=L.comp continuous_fst.continuousAt
  have zc:ContinuousAt (fun w:X×Icc a b=>z w.1) (x0,t):=Z.comp continuous_fst.continuousAt
  have rn:(H x0).radius t≠0:=(H x0).radiusNZ t
  have sn:(H x0).speed t≠0:=(H x0).speedNZ t
  have zn:(H x0).redshift t≠0:=(H x0).redshiftNZ t
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> dsimp only [ExteriorChart.atFrequency,polynomialVelocity,hamiltonLoad,pack] <;>
    fun_prop (disch:=first | assumption | positivity | exact mul_ne_zero (pow_ne_zero _ rn) sn)

theorem joint_exterior_matrix_true_sample (H:ExteriorChart a b) (γ lam z:ℂ):
    actualMatrix H γ lam z=matSample H γ lam z:=by
  ext t v j
  rw [matrix_exterior_actual,matSample_actual]

theorem joint_exterior_physical_matrix_continuity (H:X→ExteriorChart a b) (C:JointExteriorChartContinuity H x0)
    (γ lam z:X→ℂ) (G:ContinuousAt γ x0) (L:ContinuousAt lam x0) (Z:ContinuousAt z x0):
    ContinuousAt (fun x=>actualMatrix (H x) (γ x) (lam x) (z x)) x0:=by
  simp_rw [joint_exterior_matrix_true_sample]
  apply joint_compact_profile_norm_continuity
  intro t
  change ContinuousAt (fun w:X×Icc a b=>∑i:Fin 5,lineSlot i ((H w.1).atFrequency (γ w.1) (lam w.1) (z w.1) w.2 (Pi.single i 1))) (x0,t)
  have J(i:Fin 5):ContinuousAt (fun w:X×Icc a b=>lineSlot i ((H w.1).atFrequency (γ w.1) (lam w.1) (z w.1) w.2 (Pi.single i 1))) (x0,t):=
    (lineSlot i).continuous.continuousAt.comp (joint_exterior_physical_velocity H C γ lam z G L Z t (Pi.single i 1))
  classical
  generalize (Finset.univ:Finset (Fin 5))=S
  induction S using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using (continuousAt_const (y:=(0:Mat)) (x:=(x0,t)))
  | insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    exact (J i).add ih

#print axioms joint_exterior_physical_matrix_continuity
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
