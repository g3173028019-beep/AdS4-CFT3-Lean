import AdS4CFT3.DiskQESAngularRegularOptimumUVLeadingCoefficient

/-! # Exact holographic UV normalizable coefficient and finite radial momentum

For the regular strong Euler QES the true cubic logarithmic-height
coefficient is one third of the finite radial momentum at the
conformal boundary. The exact nonlinear normalization Γ→1 is
derived from actual energy-forced zero inverse slopes, not a
linearized-area approximation. This fixes the normalization of
the boundary response in the original physical chart.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_regular_inverse_radial_momentum_uv_limit {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R) (CA : ContDiff ℝ 2 A)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0) (φ : ℝ):
    Tendsto (fun t=>regularInverseRadialMomentum R A (t,φ)) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedDeriv 2 (fun t=>R (t,φ)) 0/2)) := by
  have RZ:=actual_regular_inverse_radial_rim_zero CR.continuous S.radialPeriodic S.radialRep φ
  have AZ:=actual_regular_inverse_angular_rim_zero CA.continuous S.angularPeriodic S.angularRep φ
  have W:regularRimGramRoot R A (0,φ)=1:=by
    unfold regularRimGramRoot ang;rw [RZ,AZ];norm_num
  have C1:ContinuousAt (fun t:ℝ=>(t,φ)) 0:=(continuous_id.prodMk continuous_const).continuousAt
  have C0:ContinuousAt (fun t:ℝ=>regularRimGramRoot R A (t,φ)) 0:=
    ContinuousAt.comp (g:=regularRimGramRoot R A) (f:=fun t:ℝ=>(t,φ)) (x:=0)
      (regular_rim_gram_root_contDiffAt CR CA (x:=(0,φ)) (by norm_num)).continuousAt C1
  have F0:Tendsto (fun t:ℝ=>ang t/regularRimGramRoot R A (t,φ)) (𝓝[>] 0) (𝓝 1):=by
    have L:ContinuousAt (fun t:ℝ=>ang t/regularRimGramRoot R A (t,φ)) 0:=
      (show Continuous (fun t:ℝ=>ang t) by unfold ang;fun_prop).continuousAt.div C0 (by rw [W];norm_num)
    have Q:=L.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    simpa only [W,div_one,ang,zero_pow (by decide : (2:ℕ)≠0),sub_zero] using Q
  have B:=actual_regular_inverse_radial_uv_coefficient S CR Z φ
  have E:=F0.mul B
  rw [one_mul] at E
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  change (ang t/regularRimGramRoot R A (t,φ))*(R (t,φ)/t^2)=regularInverseRadialMomentum R A (t,φ)
  unfold regularInverseRadialMomentum radialMomentum radialWeight
  rw [←regular_rim_gram_root_physical (x:=(t,φ)) T]
  have E:regularRimGramRoot R A (t,φ)≠0:=(regular_rim_gram_root_positive
    (by rw [abs_of_pos T.1];exact T.2 : |(t,φ).1|<1)).ne'
  field_simp [T.1.ne',E]

theorem actual_regular_inverse_uv_momentum_height_factor_three {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R) (CA : ContDiff ℝ 2 A)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0) (φ : ℝ):
    Tendsto (fun t=>regularInverseRadialMomentum R A (t,φ)-3*anchoredRegularPhysicalPrimitive R t φ/t^3)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have B:=actual_regular_inverse_radial_momentum_uv_limit S CR CA Z φ
  have H:=actual_regular_inverse_primitive_uv_coefficient S CR Z φ
  have G:=B.sub (H.const_mul 3)
  have E:iteratedDeriv 2 (fun t=>R (t,φ)) 0/2-
      3*(iteratedDeriv 2 (fun t=>R (t,φ)) 0/6)=0:=by ring
  rw [E] at G
  exact G.congr fun t=>by ring

#print axioms actual_regular_inverse_uv_momentum_height_factor_three
end AdS4CFT3.DiskQES.Angular
