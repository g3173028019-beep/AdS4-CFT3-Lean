import AdS4CFT3.DiskBlackBraneResponse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Boundary momentum equals integrated thermal sensitivity

The canonical momentum is singular as a *formula* at the conformal
boundary. Its value by totalized division at `t=0` is not the physical
limit. The strong radial equation gives a cap-to-cutoff integral and
therefore an unambiguous finite boundary momentum. Its approach to
that limit is controlled to (O(t^2)).
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def sensitivity (m : ℝ) (u p : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, probeResponse m u p t

/-- Physical one-sided boundary momentum, not `radialFlux ... 0`. -/
def boundaryMomentum (m : ℝ) (u p : ℝ → ℝ) : ℝ := -3*m*sensitivity m u p

theorem response_integrable {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (probeResponse m u p) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (response_cont s hm).mono (fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩)

theorem sensitivity_pos {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m) :
    0 < sensitivity m u p := by
  obtain ⟨δ,d,D⟩ := positive_clearance s
  exact intervalIntegral.integral_pos zero_lt_one (response_cont s hm)
    (fun _ ht => (response_majorant s hm d D (Ioc_subset_Icc_self ht)).1)
    ⟨1/2,by norm_num, probeResponse_pos s (by norm_num : (1/2:ℝ) ∈ Ioo 0 1)⟩

theorem boundaryMomentum_neg {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 < m) :
    boundaryMomentum m u p < 0 :=
  mul_neg_of_neg_of_pos (by linarith : -3*m<0) (sensitivity_pos s hm.le)

theorem cutoff_flux {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m)
    {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    radialFlux m u p a = -3*m*(∫ t in a..1,probeResponse m u p t) := by
  have C := (flux_continuous s).mono
    (show Icc a 1 ⊆ Ioc (0:ℝ) 1 from fun t h => ⟨ha.1.trans_le h.1,h.2⟩)
  have d (t : ℝ) (ht : t ∈ Ioo a 1) :
      HasDerivAt (radialFlux m u p) (3*m*probeResponse m u p t) t := by
    have e := s.equation t ⟨ha.1.trans ht.1,ht.2⟩
    rwa [force_ward (ha.1.trans ht.1).ne'] at e
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2 C d
    ((response_integrable s hm ha.1.le ha.2 le_rfl).const_mul (3*m))
  rw [intervalIntegral.integral_const_mul,
    show radialFlux m u p 1=0 from axis_momentum _ _] at H
  linarith

theorem radialFlux_boundary_tail {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    radialFlux m u p t - boundaryMomentum m u p =
      3*m*(∫ x in (0:ℝ)..t,probeResponse m u p x) := by
  rw [cutoff_flux s hm ht]
  unfold boundaryMomentum sensitivity
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (response_integrable s hm le_rfl ht.1.le ht.2)
    (response_integrable s hm ht.1.le ht.2 le_rfl)]
  ring

theorem sensitivity_bound {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {δ : ℝ} (d : 0<δ) (D : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ 1-load m t (u t))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (∫ x in (0:ℝ)..t, probeResponse m u p x) ∧
    (∫ x in (0:ℝ)..t, probeResponse m u p x) ≤ t^2/(4*δ^2) := by
  have sub : Icc 0 t ⊆ Icc (0:ℝ) 1 := fun x h => ⟨h.1,h.2.trans ht.2⟩
  constructor
  · exact intervalIntegral.integral_nonneg ht.1 (fun _ h => (response_majorant s hm d D (sub h)).1)
  · have hi := intervalIntegral.integral_mono_on ht.1 (response_integrable s hm le_rfl ht.1 ht.2)
      ((continuous_id.div_const (2*δ^2)).intervalIntegrable 0 t)
      (fun x h => (response_majorant s hm d D (sub h)).2)
    simp only [intervalIntegral.integral_div, id_eq, integral_id] at hi
    convert hi using 1 <;> ring

theorem radialFlux_boundary_rate {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m)
    {δ : ℝ} (d : 0<δ) (D : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ 1-load m t (u t))
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    0 ≤ radialFlux m u p t-boundaryMomentum m u p ∧
    radialFlux m u p t-boundaryMomentum m u p ≤ (3*m/(4*δ^2))*t^2 := by
  rw [radialFlux_boundary_tail s hm ht]
  obtain ⟨L,H⟩ := sensitivity_bound s hm d D (Ioc_subset_Icc_self ht)
  refine ⟨mul_nonneg (by linarith) L,?_⟩
  convert mul_le_mul_of_nonneg_left H (by linarith : 0 ≤ 3*m) using 1 <;> ring

theorem radialFlux_boundary_limit {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (radialFlux m u p) (𝓝[>] (0:ℝ)) (𝓝 (boundaryMomentum m u p)) := by
  obtain ⟨δ,d,D⟩ := positive_clearance s
  have b : Tendsto (fun t:ℝ => (3*m/(4*δ^2))*t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have T : Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((T.pow 2).const_mul (3*m/(4*δ^2)))
  have z : Tendsto (fun t=>radialFlux m u p t-boundaryMomentum m u p)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero' _ _ b
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      exact (radialFlux_boundary_rate s hm d D ⟨ht.1,ht.2.le⟩).1
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      exact (radialFlux_boundary_rate s hm d D ⟨ht.1,ht.2.le⟩).2
  simpa using z.add_const (boundaryMomentum m u p)

#print axioms cutoff_flux
#print axioms radialFlux_boundary_limit
#print axioms sensitivity_pos
end AdS4CFT3.DiskThermal.BlackBrane
