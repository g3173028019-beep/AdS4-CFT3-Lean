import AdS4CFT3.DiskQESAngularPhysicalDualSaturationMass

/-!
# A strict actual feasible comparison forces positive gap almost everywhere at the optimal dual current
Suppose an affine physical state has a current with a
strict uniform positive saturation gap. Blending any
optimal current toward it is an admissible affine
variation. The genuine square-root boundary gain
overwhelms its linear cost at positive-measure
saturation, forcing the saturation mass to be zero.
Hence the unique optimal current has positive gap AE.
This does not assert uniform gap, L² inverse gradient,
or unregularized primal existence. It proves one
specific required reconstruction condition for a broad
class of independently given small sources.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_optimal_dual_positive_gap_of_strict_feasible {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j k : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (K : PhysicalAffineQESDualCertificate H P F eps k)
    (M : ∀w,PhysicalAffineQESDualCertificate H P F eps w→actualWeakAreaDualCost j≤actualWeakAreaDualCost w)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap k x):
    ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x := by
  let ρ:=min 1 (δ/4)
  let m:=actualDualSaturationMass j
  let C:=actualWeakAreaDualCost k-actualWeakAreaDualCost j
  have ρ0:0<ρ:=lt_min zero_lt_one (by positivity)
  have m0:0≤m:=actual_dual_saturation_mass_nonneg j
  have S0:0<sqrt (ρ*δ):=sqrt_pos.mpr (mul_pos ρ0 D)
  have A (n : ℕ):sqrt (ρ*δ)*m/2≤ρ*C/((n:ℝ)+1) := by
    let N:ℝ:=(n:ℝ)+1
    let s:ℝ:=ρ/N^2
    have N0:0<N:=by unfold N;positivity
    have N1:1≤N:=by unfold N;linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have S:0<s:=div_pos ρ0 (sq_pos_of_pos N0)
    have Sρ:s≤ρ:=div_le_self ρ0.le (by nlinarith only [N1,sq_nonneg (N-1)])
    have S1:s≤1:=Sρ.trans (min_le_left _ _)
    have S2:s≤δ/4:=Sρ.trans (min_le_right _ _)
    have B:=actual_weak_dual_cost_saturation_gain J.1 K.1 D G S S1 S2
    have V:=M (physicalDualBlend j k s) (actual_affine_dual_blend_certificate H P F eps J K S.le S1)
    have E:sqrt (s*δ)/2*m≤s*C:=by unfold m C;linarith only [B,V]
    have R:sqrt (s*δ)=sqrt (ρ*δ)/N:=by
      unfold s
      rw [show ρ/N^2*δ=ρ*δ/N^2 by ring,sqrt_div (mul_nonneg ρ0.le D.le),sqrt_sq N0.le]
    rw [R] at E
    have E0:=mul_le_mul_of_nonneg_right E N0.le
    have L0:sqrt (ρ*δ)/N/2*m*N=sqrt (ρ*δ)*m/2:=by
      field_simp [N0.ne'] <;> ring
    have L1:s*C*N=ρ*C/N:=by
      unfold s
      field_simp [N0.ne'] <;> ring
    rw [L0,L1] at E0
    exact E0
  have L:Tendsto (fun n:ℕ=>ρ*C/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)):=by
    have A:=((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (ρ*C))
    rw [mul_zero] at A
    exact A.congr (fun n=>by ring)
  have R:sqrt (ρ*δ)*m/2≤0:=ge_of_tendsto L (Eventually.of_forall A)
  have Q:sqrt (ρ*δ)*m≤0:=by linarith only [R]
  have Z:m=0:=le_antisymm (nonpos_of_mul_nonpos_right Q S0) m0
  exact actual_dual_positive_gap_of_zero_saturation_mass J.1 Z

#print axioms actual_optimal_dual_positive_gap_of_strict_feasible
end AdS4CFT3.DiskQES.Angular
