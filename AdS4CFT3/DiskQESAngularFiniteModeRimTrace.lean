import AdS4CFT3.DiskQESAngularPhysicalRadialHardyCore

/-!
# A finite-energy classical radial mode has an actual rim limit

The physical Jacobi weight is degenerate at the disk axis,
but grows like t⁻² near its conformal rim. The previously
proved actual compact weighted Cauchy estimate forces a
finite real rim limit for any classical interior mode with
integrable radial energy, without postulating boundary
regularity. When the height has an additional finite
nonzero-frequency angular energy this rim limit must be
zero, as the next endpoint theorem will use.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem finite_radial_energy_uniform_rim_cauchy {u : ℝ→ℝ} (U : radialC2 u)
    (I : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    {ε : ℝ} (E : 0<ε):
    ∃d:ℝ,0<d ∧ d<1 ∧ ∀r∈Ioo (0:ℝ) d,∀t∈Ioo (0:ℝ) d,dist (u r) (u t)<ε := by
  let V:=∫t in Ioo (0:ℝ) 1,radialWeight t*(deriv u t)^2
  have VN:0≤V:=setIntegral_nonneg measurableSet_Ioo fun t T=>
    mul_nonneg (div_pos (ang_pos T) (sq_pos_of_pos T.1)).le (sq_nonneg _)
  have C:ContinuousAt (fun t:ℝ=>V*(-log (1-t))) 0:=by
    have P:ContinuousAt (fun t:ℝ=>1-t) 0:=by fun_prop
    exact ((P.log (by norm_num)).neg).const_mul _
  have C0:Tendsto (fun t:ℝ=>V*(-log (1-t))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [sub_zero,log_one,neg_zero,mul_zero] using C.tendsto.mono_left nhdsWithin_le_nhds
  have T:∀ᶠt:ℝ in 𝓝[>] (0:ℝ),V*(-log (1-t))<ε^2:=
    C0.eventually (gt_mem_nhds (sq_pos_of_pos E))
  obtain ⟨d,D,Td⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp T
  let c:=min d (1/2)
  have CP:0<c:=lt_min D (by norm_num)
  have C1:c<1:=(min_le_right _ _).trans_lt (by norm_num)
  refine ⟨c,CP,C1,?_⟩
  intro r R t S
  have R1:r∈Ioo (0:ℝ) 1:=⟨R.1,R.2.trans C1⟩
  have S1:t∈Ioo (0:ℝ) 1:=⟨S.1,S.2.trans C1⟩
  rcases lt_trichotomy r t with L|L|L
  · have Q:=radial_compact_weighted_cauchy U R1 S1 L I
    have H:=Q.trans_lt (Td ⟨S.1,S.2.trans_le (min_le_left _ _)⟩)
    rw [Real.dist_eq]
    rw [←sq_abs] at H
    have W:|u t-u r|<ε:=(sq_lt_sq₀ (abs_nonneg _) E.le).mp H
    rwa [abs_sub_comm]
  · subst t;simp [E]
  · have Q:=radial_compact_weighted_cauchy U S1 R1 L I
    have H:=Q.trans_lt (Td ⟨R.1,R.2.trans_le (min_le_left _ _)⟩)
    rw [Real.dist_eq]
    rw [←sq_abs] at H
    exact (sq_lt_sq₀ (abs_nonneg _) E.le).mp H

theorem finite_radial_energy_actual_rim_limit {u : ℝ→ℝ} (U : radialC2 u)
    (I : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume):
    ∃a:ℝ,Tendsto u (𝓝[>] (0:ℝ)) (𝓝 a) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε E
  obtain ⟨d,D,_,W⟩:=finite_radial_energy_uniform_rim_cauchy U I E
  refine ⟨u '' Ioo (0:ℝ) d,?_,?_⟩
  · exact image_mem_map (Ioo_mem_nhdsGT D)
  · rintro x ⟨r,R,rfl⟩ y ⟨t,T,rfl⟩
    exact W r R t T

#print axioms finite_radial_energy_actual_rim_limit
end AdS4CFT3.DiskQES.Angular
