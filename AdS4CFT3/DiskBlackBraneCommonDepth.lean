import AdS4CFT3.DiskBlackBraneProperStarCut

/-!
# Same proper UV depth for every azimuth of a deformed disk

The radial angular parameter at fixed physical cutoff depth ζ need
not be constant around a nonsymmetric surface. A regular cutoff chart
specifies that intersection, and that the retained side is the segment
from it to the cap. The per-ray estimate gives an integrable angular
majorant entirely in terms of actual finite area. Dominated convergence
then proves the 2π/ζ subtraction yields exactly the subtracted star
area minus 2π; the nonaxisymmetric minimum is in the same physical
renormalization convention as the holographic disk.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def sampledRenormalized (m : ℝ) (u p h e : ℝ→ℝ→ℝ) (ζ φ : ℝ) :=
  rayCountertermCut m (u φ) (p φ) (h φ) (e ζ φ)

def rawAzimuthCut (m : ℝ) (u p h e : ℝ→ℝ→ℝ) (ζ φ : ℝ) :=
  ∫t in (e ζ φ)..1, fullRadialDensity m (u φ) (p φ) (h φ) t

def rawStarCut (m : ℝ) (u p h e : ℝ→ℝ→ℝ) (ζ : ℝ) :=
  ∫φ in (0:ℝ)..(2*π), rawAzimuthCut m u p h e ζ φ

/-- A geometric, single-intersection proper-depth cutoff chart. The
two measurability/integrability clauses concern ordinary finite cutoffs
rather than the renormalized limit. -/
structure ProperCutChart (m : ℝ) (u p h e : ℝ→ℝ→ℝ) : Prop where
  small : ∀ᶠ ζ in 𝓝[>] (0:ℝ), ∀φ∈Icc 0 (2*π), 0<e ζ φ ∧ e ζ φ≤1/2 ∧ |u φ (e ζ φ)|≤1
  depth : ∀ᶠ ζ in 𝓝[>] (0:ℝ), ∀φ∈Icc 0 (2*π), exp (u φ (e ζ φ))*e ζ φ=ζ
  retained : ∀ᶠ ζ in 𝓝[>] (0:ℝ), ∀φ∈Icc 0 (2*π), ∀t∈Icc (0:ℝ) 1,
    ζ≤exp (u φ t)*t ↔ e ζ φ≤t
  measurableSample : ∀ᶠ ζ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (sampledRenormalized m u p h e ζ)
    (volume.restrict (Ι (0:ℝ) (2*π)))
  finiteRaw : ∀ᶠ ζ in 𝓝[>] (0:ℝ), IntervalIntegrable (rawAzimuthCut m u p h e ζ) volume 0 (2*π)

theorem cut_angle_vanishes {m φ : ℝ} {u p h e : ℝ→ℝ→ℝ} (K : ProperCutChart m u p h e)
    (hφ : φ∈Icc 0 (2*π)) : Tendsto (fun ζ=>e ζ φ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have L : Tendsto (fun ζ:ℝ=>exp 1*ζ) (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using uv_id.const_mul (exp 1)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨squeeze_zero' ?_ ?_ L,?_⟩
  · filter_upwards [K.small] with ζ small; exact (small φ hφ).1.le
  · filter_upwards [K.small,K.depth,self_mem_nhdsWithin] with ζ small depth positive
    have pos : 0<ζ := positive
    obtain ⟨ep,_,su⟩ := small φ hφ
    have uv := (abs_le.mp su).1
    have eq : e ζ φ=exp (-u φ (e ζ φ))*ζ := by
      calc
        e ζ φ = exp (-u φ (e ζ φ))*(exp (u φ (e ζ φ))*e ζ φ) := by rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul]
        _ = exp (-u φ (e ζ φ))*ζ := by rw [depth φ hφ]
    rw [eq]; apply mul_le_mul_of_nonneg_right _ pos.le
    exact exp_le_exp.mpr (by linarith)
  · filter_upwards [K.small] with ζ small; exact (small φ hφ).1

theorem sampled_meridian_limit {m φ : ℝ} (hm : 0≤m) {u p h e : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h)
    (K : ProperCutChart m u p h e) (hφ : φ∈Icc 0 (2*π)) :
    Tendsto (fun ζ=>sampledRenormalized m u p h e ζ φ) (𝓝[>] (0:ℝ)) (𝓝 (azimuthArea m u p h φ-1)) :=
  (rayCut_limit hm (T.meridian φ hφ) (T.finiteRay φ hφ)).comp (cut_angle_vanishes K hφ)

theorem sampled_star_limit {m : ℝ} (hm : 0≤m) {u p h e : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h)
    (K : ProperCutChart m u p h e) :
    Tendsto (fun ζ=>∫φ in (0:ℝ)..(2*π),sampledRenormalized m u p h e ζ φ) (𝓝[>] (0:ℝ))
      (𝓝 (starArea m u p h-2*π)) := by
  let B (φ : ℝ) := 5*(1+azimuthArea m u p h φ)
  have I : IntervalIntegrable B volume 0 (2*π) := (intervalIntegrable_const.add T.finiteTotal).const_mul _
  have bound : ∀ᶠ ζ in 𝓝[>] (0:ℝ), ∀ᵐ φ ∂volume, φ∈Ι (0:ℝ) (2*π) →
      ‖sampledRenormalized m u p h e ζ φ‖≤B φ := by
    filter_upwards [K.small] with ζ small
    apply Eventually.of_forall; intro φ hφ
    rw [uIoc_of_le (by positivity : (0:ℝ)≤2*π)] at hφ
    have inside := Ioc_subset_Icc_self hφ
    obtain ⟨ep,es,ub⟩ := small φ inside
    exact cut_uniform_domination hm T inside ep es ub
  have H := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (f:=fun φ=>azimuthArea m u p h φ-1) B K.measurableSample bound I
    (Eventually.of_forall fun φ hφ=>sampled_meridian_limit hm T K (by
      rw [uIoc_of_le (by positivity : (0:ℝ)≤2*π)] at hφ
      exact Ioc_subset_Icc_self hφ))
  have value : (∫φ in (0:ℝ)..(2*π),azimuthArea m u p h φ-1)=starArea m u p h-2*π := by
    rw [intervalIntegral.integral_sub T.finiteTotal intervalIntegrable_const]; simp [starArea]
  rwa [value] at H

theorem same_height_star_counterterm {m : ℝ} (hm : 0≤m) {u p h e : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h)
    (K : ProperCutChart m u p h e) :
    Tendsto (fun ζ=>rawStarCut m u p h e ζ-2*π/ζ) (𝓝[>] (0:ℝ)) (𝓝 (starArea m u p h-2*π)) := by
  apply (sampled_star_limit hm T K).congr'
  filter_upwards [K.depth,K.small,K.finiteRaw,self_mem_nhdsWithin] with ζ depth small fin hp
  have pos : 0<ζ := hp
  have sub : EqOn (sampledRenormalized m u p h e ζ) (fun φ=>rawAzimuthCut m u p h e ζ φ-1/ζ) (uIcc 0 (2*π)) := by
    rw [uIcc_of_le (by positivity : (0:ℝ)≤2*π)]
    intro φ hφ; unfold sampledRenormalized rayCountertermCut rawAzimuthCut
    congr 1
    rw [exp_neg,div_eq_mul_inv,←mul_inv,depth φ hφ,one_div]
  rw [intervalIntegral.integral_congr sub,intervalIntegral.integral_sub fin intervalIntegrable_const]
  simp [rawStarCut,div_eq_mul_inv]

theorem proper_renormalized_star_minimum {m : ℝ} (hm : 0≤m) {u p h e : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h)
    (K : ProperCutChart m u p h e) {A : ℝ}
    (lim : Tendsto (fun ζ=>rawStarCut m u p h e ζ-2*π/ζ) (𝓝[>] (0:ℝ)) (𝓝 A)) :
    2*π*(onShellArea m-1)≤A := by
  rw [tendsto_nhds_unique lim (same_height_star_counterterm hm T K)]
  linarith only [azimuthal_least_area hm T]

#print axioms same_height_star_counterterm
#print axioms proper_renormalized_star_minimum
end AdS4CFT3.DiskThermal.BlackBrane
