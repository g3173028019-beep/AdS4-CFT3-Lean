import AdS4CFT3.DiskQESAngularMeasuredModeMomentL2
import AdS4CFT3.DiskQESAngularPhysicalSignedModeEnergy

/-!
# Uniqueness of the actual measured physical height by all real Fourier moments
The genuine Mathlib product Parseval theorem implies that
two physical L² heights whose actual full signed or real
phase moments agree are equal a.e. on the actual disk.
This is sufficient to identify a uniformly reconstructed
closed continuous height with the true weak height even
when its higher weak derivatives need not converge
uniformly. No spectral completeness postulate is added.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_zero_signed_moment_height_rigid {z : DiskGradientL2}
    (Z : ∀m:ℤ,physicalSignedCosMoment z m=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0 ∧
      physicalSignedSinMoment z m=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0):
    z=0 := by
  have E:=actual_physical_product_parseval (Lp.memLp z)
  have H:∀m:ℤ,(∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity z m t)=0:=by
    intro m
    have A:(physicalSignedMomentDensity z m)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0:=by
      filter_upwards [(Z m).1,(Z m).2] with t X Y
      unfold physicalSignedMomentDensity
      rw [X,Y]
      simp
    rw [integral_congr_ae A]
    simp
  have L:(∑'m:ℤ,∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity z m t)=0:=by simp only [H,tsum_zero]
  have K:=E.tsum_eq
  rw [L,←disk_L2_norm_sq_integral] at K
  have A:‖z‖^2=0:=(mul_eq_zero.mp K.symm).resolve_left (by positivity)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp A)

theorem actual_real_phase_moment_height_unique (z w : DiskGradientL2)
    (E : ∀q:ℕ,actualMeasuredModeL2 q 0 z=actualMeasuredModeL2 q 0 w ∧
      actualMeasuredModeL2 q (0-π/2) z=actualMeasuredModeL2 q (0-π/2) w):
    z=w := by
  have C:∀q:ℕ,∀β:ℝ,actualMeasuredModeL2 q β z=actualMeasuredModeL2 q β w→weakPointwiseCosMoment (z-w:DiskGradientL2) q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0:=by
    intro q β E0
    have B:= (actual_cos_moment_memLp (Lp.memLp (z-w)) q β).coeFn_toLp
    have L:actualMeasuredModeL2 q β (z-w)=0:=by rw [actual_measured_mode_sub,E0,sub_self]
    change (actualMeasuredModeL2 q β (z-w):PhysicalRadialL2)=ᵐ[_] weakPointwiseCosMoment (z-w:DiskGradientL2) q β at B
    rw [L] at B
    exact B.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0:ℝ) 1)))
  apply sub_eq_zero.mp
  apply actual_zero_signed_moment_height_rigid
  intro m
  have A:physicalSignedCosMoment (z-w:DiskGradientL2) (m.natAbs:ℤ)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0:=by
    rw [physical_signed_cos_nat]
    exact C m.natAbs 0 (E m.natAbs).1
  have B:physicalSignedSinMoment (z-w:DiskGradientL2) (m.natAbs:ℤ)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0:=by
    rw [physical_signed_sin_nat,actual_global_sin_moment_eq_cos]
    exact C m.natAbs (0-π/2) (E m.natAbs).2
  rcases Int.natAbs_eq m with S|S
  · rw [←S] at A B
    exact ⟨A,B⟩
  · have A' : physicalSignedCosMoment (z-w:DiskGradientL2) (-(m.natAbs:ℤ))=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0:=by
      rw [physical_signed_cos_neg]
      exact A
    have B' : physicalSignedSinMoment (z-w:DiskGradientL2) (-(m.natAbs:ℤ))=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0:=by
      rw [physical_signed_sin_neg]
      filter_upwards [B] with t T
      change -(physicalSignedSinMoment (z-w:DiskGradientL2) (m.natAbs:ℤ) t)=0
      rw [T]
      norm_num
    rw [←S] at A' B'
    exact ⟨A',B'⟩

#print axioms actual_real_phase_moment_height_unique
end AdS4CFT3.DiskQES.Angular
