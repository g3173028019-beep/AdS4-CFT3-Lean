import AdS4CFT3.DiskQESAngularCubicPhysicalEnergyLipschitz
import AdS4CFT3.DiskQESAngularLeadingSourceLipschitz
import AdS4CFT3.DiskQESAngularThirdFeedbackLipschitz

/-!
# Actual full state-feedback energy stability under leading geometry changes
On the common reference-independent physical weak completion,
vary the true leading Jacobi source, hence the leading graph.
Keep a supplied bounded Hessian and third-force map fixed.
The second response changes by the actual force of the
leading height difference. The full third response also
retains the genuine nonlinear cubic geometric difference,
and the quadratic state third-force difference. All energy
estimates are in the actual measured gradient Hilbert space.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_force_ambient_reference_difference {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (F J : DiskGradientL2):
    (periodicHeightForce H P F).1-(periodicHeightForce G Q J).1=
      (periodicHeightForce H P (F-J)).1 := by
  have E:=congrArg Subtype.val (periodic_force_reference_independent G Q H P J)
  change (periodicHeightForce G Q J).1=(periodicHeightForce H P J).1 at E
  rw [E,periodic_height_force_sub]
  rfl

theorem actual_force_ambient_reference_lipschitz {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (F J : DiskGradientL2):
    ‖(periodicHeightForce H P F).1-(periodicHeightForce G Q J).1‖≤‖F-J‖ := by
  rw [actual_force_ambient_reference_difference H P G Q]
  exact periodic_height_force_energy_bound H P (F-J)

theorem periodic_second_state_force_exact {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (K : DiskStateHessian):
    periodicStateSecondCorrection H P K= -periodicHeightForce H P (K (diskPhysicalHeightL2 H)) := by
  unfold periodicStateSecondCorrection
  change -periodicHeightForce H P (K (periodicHeightOperator H P (periodicLeadingVector H P)))=_
  rw [show periodicHeightOperator H P (periodicLeadingVector H P)=diskPhysicalHeightL2 H
    from periodic_height_operator_actual H P H P]

theorem actual_varying_leading_second_energy_lipschitz {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (K : DiskStateHessian):
    ‖(periodicStateSecondCorrection H P K).1-(periodicStateSecondCorrection G Q K).1‖≤
      ‖K‖*‖diskPhysicalHeightL2 H-diskPhysicalHeightL2 G‖ := by
  rw [periodic_second_state_force_exact,periodic_second_state_force_exact]
  change ‖-(periodicHeightForce H P (K (diskPhysicalHeightL2 H))).1-
      -(periodicHeightForce G Q (K (diskPhysicalHeightL2 G))).1‖≤_
  rw [show -(periodicHeightForce H P (K (diskPhysicalHeightL2 H))).1-
    -(periodicHeightForce G Q (K (diskPhysicalHeightL2 G))).1=
    -((periodicHeightForce H P (K (diskPhysicalHeightL2 H))).1-
      (periodicHeightForce G Q (K (diskPhysicalHeightL2 G))).1) by abel,norm_neg]
  apply (actual_force_ambient_reference_lipschitz H P G Q _ _).trans
  rw [←map_sub]
  exact K.le_opNorm _

theorem periodic_height_cross_reference_dist_bound {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (u : periodicPhysicalClosure H P) (v : periodicPhysicalClosure G Q):
    ‖periodicHeightOperator H P u-periodicHeightOperator G Q v‖≤‖u.1-v.1‖ := by
  rw [←periodic_height_reference_independent G Q H P v,←map_sub]
  exact periodic_height_operator_norm_bound H P (u-periodicPhysicalReferenceTransport G Q H P v)

theorem actual_state_third_force_shape_lipschitz (T : DiskStateThirdForce) (x y : DiskGradientL2):
    ‖T x x-T y y‖≤‖T‖*(‖x‖+‖y‖)*‖x-y‖ := by
  have E:T x x-T y y=T (x-y) x+T y (x-y):=by
    rw [map_sub]
    change _=T x x-T y x+T y (x-y)
    rw [map_sub]
    abel
  rw [E]
  have A:‖T (x-y) x‖≤‖T‖*‖x-y‖*‖x‖:=
    ((T (x-y)).le_opNorm x).trans (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _))
  have B:‖T y (x-y)‖≤‖T‖*‖y‖*‖x-y‖:=
    ((T y).le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add A B).trans_eq (by ring))

theorem actual_varying_leading_third_energy_lipschitz {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (E : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR g) (measuredGraphA g) x≤B)
    (K : DiskStateHessian) (T : DiskStateThirdForce):
    ‖(periodicStateThirdCorrection H P B0 D K T).1-(periodicStateThirdCorrection G Q B0 E K T).1‖≤
      5*B*‖diskEnergyVector H-diskEnergyVector G‖+
      (‖K‖^2+‖T‖*(‖diskPhysicalHeightL2 H‖+‖diskPhysicalHeightL2 G‖)/2)*
        ‖diskPhysicalHeightL2 H-diskPhysicalHeightL2 G‖ := by
  let x:=periodicHeightOperator H P (periodicStateSecondCorrection H P K)
  let y:=periodicHeightOperator G Q (periodicStateSecondCorrection G Q K)
  let z:=diskPhysicalHeightL2 H
  let w:=diskPhysicalHeightL2 G
  let a:=periodicCubicWeakCorrection H P B0 D
  let b:=periodicCubicWeakCorrection G Q B0 E
  let i:=(periodicHeightForce H P (K x)).1
  let j:=(periodicHeightForce G Q (K y)).1
  let k:=(periodicHeightForce H P (T z z)).1
  let l:=(periodicHeightForce G Q (T w w)).1
  have A:‖a-b‖≤5*B*‖diskEnergyVector H-diskEnergyVector G‖:=actual_periodic_geometric_cubic_energy_lipschitz H P G Q B0 D E
  have X:‖x-y‖≤‖K‖*‖z-w‖:=
    (periodic_height_cross_reference_dist_bound H P G Q _ _).trans
      (actual_varying_leading_second_energy_lipschitz H P G Q K)
  have I:‖i-j‖≤‖K‖^2*‖z-w‖:=by
    apply (actual_force_ambient_reference_lipschitz H P G Q _ _).trans
    rw [←map_sub]
    exact ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left X (norm_nonneg _))).trans_eq (by ring)
  have J:‖k-l‖≤‖T‖*(‖z‖+‖w‖)*‖z-w‖:=
    (actual_force_ambient_reference_lipschitz H P G Q _ _).trans (actual_state_third_force_shape_lipschitz T z w)
  change ‖a-i-(1/2:ℝ) • k-(b-j-(1/2:ℝ) • l)‖≤_
  have O:a-i-(1/2:ℝ) • k-(b-j-(1/2:ℝ) • l)=(a-b)-(i-j)-(1/2:ℝ) • (k-l):=by module
  rw [O]
  have N:= (norm_sub_le ((a-b)-(i-j)) ((1/2:ℝ) • (k-l))).trans
    (add_le_add (norm_sub_le (a-b) (i-j)) le_rfl)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at N
  exact N.trans ((add_le_add (add_le_add A I) (mul_le_mul_of_nonneg_left J (by norm_num))).trans_eq (by ring))

#print axioms actual_varying_leading_second_energy_lipschitz
#print axioms actual_varying_leading_third_energy_lipschitz
end AdS4CFT3.DiskQES.Angular
