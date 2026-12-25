import AdS4CFT3.DiskQESCovariantRadialWeakJacobiMatrix
import AdS4CFT3.DiskQESCovariantRadialJacobiCoercivity
import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity

/-! # Actual completed nonradial Jacobi saddle estimate

The two true periodic weak physical gradients carry the
physical Poincaré/Hardy height reconstruction. Reversing
only the temporal test normal cancels exact mixed
Hessian terms. Integrating the proven variable coefficient
inequality and absorbing the sole negative height term
gives a uniform coercive estimate on the true full Hilbert
pair, with no restrictions on angular modes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.signed_weak_jacobi_point_lower {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : SmallRadialWeakNormal S)
    {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    (1/2)*((S.jacobiComponent 1 u x)^2+(S.jacobiComponent 2 u x)^2)+
      (1/3)*((S.jacobiComponent 3 u x)^2+(S.jacobiComponent 4 u x)^2)-
      (1/4)*(S.jacobiComponent 0 u x)^2≤
      radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
        (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x) (scaledTimeFlip (S.jacobiPointJet u x)) := by
  have X0:=Ioo_subset_Icc_self X
  have H:|S.height x.1|≤1/16:=by
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ X0]
    exact (radial_small_box_bounds S.pair ⟨x.1,X0⟩).1
  obtain ⟨P,A⟩:=S.actual_slope_bounds ⟨x.1,X0⟩
  have P0:|radialClosedHeightExtension S.spaceSlope x.1|≤x.1^2/8:=by
    rw [radial_closed_height_extension_eq _ X0];exact P
  have A0:|radialClosedHeightExtension S.timeSlope x.1|≤x.1^2/4:=by
    rw [radial_closed_height_extension_eq _ X0];exact A
  exact radial_scaled_signed_hessian_lower X H P0 A0 (S.jacobiPointJet u x)

theorem SmallActualCovariantRadialSolution.signed_weak_jacobi_component_lower {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : SmallRadialWeakNormal S):
    (1/2)*(‖S.jacobiComponent 1 u‖^2+‖S.jacobiComponent 2 u‖^2)+
      (1/3)*(‖S.jacobiComponent 3 u‖^2+‖S.jacobiComponent 4 u‖^2)-
      (1/4)*‖S.jacobiComponent 0 u‖^2≤S.signedWeakJacobi u u := by
  have I (i:Fin 5):Integrable (fun x=>(S.jacobiComponent i u x)^2) diskMeasure:=
    (Lp.memLp (S.jacobiComponent i u)).integrable_sq
  have R:Integrable (fun x=>(1/2)*((S.jacobiComponent 1 u x)^2+(S.jacobiComponent 2 u x)^2)) diskMeasure:=
    ((I 1).add (I 2)).const_mul _
  have T:Integrable (fun x=>(1/3)*((S.jacobiComponent 3 u x)^2+(S.jacobiComponent 4 u x)^2)) diskMeasure:=
    ((I 3).add (I 4)).const_mul _
  have H:Integrable (fun x=>(1/4)*(S.jacobiComponent 0 u x)^2) diskMeasure:=(I 0).const_mul _
  have E:=integral_mono_ae ((R.add T).sub H) (S.signed_weak_jacobi_integrable u u)
    (by filter_upwards [ae_actual_depth] with x X;exact S.signed_weak_jacobi_point_lower u X)
  change (∫x,(1/2)*((S.jacobiComponent 1 u x)^2+(S.jacobiComponent 2 u x)^2)+
      (1/3)*((S.jacobiComponent 3 u x)^2+(S.jacobiComponent 4 u x)^2)-
      (1/4)*(S.jacobiComponent 0 u x)^2 ∂diskMeasure)≤_ at E
  have W:=integral_sub (R.add T) H
  simp only [Pi.add_apply] at W
  rw [W,integral_add R T,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add (I 1) (I 2),integral_add (I 3) (I 4)] at E
  rw [←S.signed_weak_jacobi_integral] at E
  simpa only [←disk_L2_norm_sq_integral] using E

theorem SmallActualCovariantRadialSolution.signed_weak_jacobi_block_lower {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : SmallRadialWeakNormal S):
    (1/4)*‖u 0‖^2+(1/3)*‖u 1‖^2≤S.signedWeakJacobi u u := by
  have E:=S.signed_weak_jacobi_component_lower u
  unfold SmallActualCovariantRadialSolution.jacobiComponent at E
  rw [weak_normal_spatial_component_norm_sq,weak_normal_temporal_component_norm_sq] at E
  have H:=pow_le_pow_left₀ (norm_nonneg _)
    (weak_normal_height_component_norm S.finite_graphs.1 S.finite_graphs.2.2.1 u) 2
  linarith only [E,H]

theorem SmallActualCovariantRadialSolution.signed_weak_jacobi_coercive {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : SmallRadialWeakNormal S):
    (1/4)*‖u‖^2≤S.signedWeakJacobi u u := by
  have E:=S.signed_weak_jacobi_block_lower u
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  linarith only [E,sq_nonneg ‖u 1‖]

#print axioms SmallActualCovariantRadialSolution.signed_weak_jacobi_coercive
end AdS4CFT3.DiskQES.Covariant
