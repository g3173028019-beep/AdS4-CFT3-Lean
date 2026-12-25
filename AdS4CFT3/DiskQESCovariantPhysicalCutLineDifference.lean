import AdS4CFT3.DiskQESCovariantPhysicalTwoNormalLine

/-! # Compact two-normal variation at the actual physical-z regulator

The spatial height changes under the spatial normal, so its
literal retained set z=R t exp(h)≥ε cannot be held fixed in
general. For a compactly supported physical chart variation
away from the rim, a common sufficiently small cutoff retains
the entire changed collar for both shapes; outside that collar
the true retained sets and measured area density coincide.
This proves the regulated covariant area *difference* is the
integral of the changed compact collar, exactly, rather than
assuming coordinate cutoffs or neglecting a cutoff boundary term.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def weakTemporalPhysicalCutDensity (p : ℝ) (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  (fullRetained p (measuredGraphHeight h)).indicator (weakTemporalCovariantAreaDensity h u) x

theorem actual_weak_temporal_cut_density_integrable {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert} (U : u∈weakTemporalSpacelikeDomain h)
    {p : ℝ} (P : 0<p):
    Integrable (weakTemporalPhysicalCutDensity p h u) diskMeasure := by
  let H:=S.shape
  have L:=actual_weak_temporal_loss_integrable S U
  obtain ⟨m,M,K⟩:=H.uvCubic
  have W:∀φ,∀t∈Ioo (0:ℝ) 1,exp (-m)≤exp (-measuredGraphHeight h (t,φ)):=by
    intro φ t T
    have A:|h t φ|≤m:=(K t (Ioo_subset_Icc_self T) φ).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ T.1.le T.2.le) M)
    change exp (-m)≤exp (-(h t φ))
    exact exp_le_exp.mpr (by linarith only [(abs_le.mp A).2])
  have A:=vacuum_cut_integrable P (exp_pos (-m)) H.measuredHeight W
  have AI:IntegrableOn (fun x:ℝ×ℝ=>1/x.1^2) (fullRetained p (measuredGraphHeight h)) diskMeasure :=
    (integrable_indicator_iff (full_retained_measurable p H.measuredHeight)).mp A
  have D:IntegrableOn (fun x:ℝ×ℝ=>subDensity x.1 (measuredGraphR h x) (measuredGraphA h x))
      (fullRetained p (measuredGraphHeight h)) diskMeasure:=by
    simpa only [one_mul] using (exact_full_area_integrable H.finiteQuad 1).integrableOn (s:=fullRetained p (measuredGraphHeight h))
  have B0:IntegrableOn (fun x:ℝ×ℝ=>density x.1 (measuredGraphR h x) (measuredGraphA h x))
      (fullRetained p (measuredGraphHeight h)) diskMeasure:=by
    apply (AI.add D).congr
    exact ae_of_all _ fun x=>by
      change 1/x.1^2+subDensity x.1 (measuredGraphR h x) (measuredGraphA h x)=
        density x.1 (measuredGraphR h x) (measuredGraphA h x)
      simp only [subDensity,density,base_root]
      ring
  unfold weakTemporalPhysicalCutDensity
  apply (integrable_indicator_iff (full_retained_measurable p H.measuredHeight)).mpr
  apply (B0.sub L.integrableOn).congr
  exact ae_of_all _ fun x=>(weak_temporal_area_loss_split h u x).symm

theorem covariant_uniform_compact_collar_retained {h : ℝ→ℝ→ℝ} {H ψ : ℝ×ℝ→ℝ}
    (CH : Continuous H) (Cψ : Continuous ψ) (R : measuredGraphHeight h=ᵐ[diskMeasure] H)
    {a b δ : ℝ} (A : 0<a) (δ0 : 0<δ):
    ∃p0>0,∀s∈Icc (-δ) δ,∀p∈Ioo (0:ℝ) p0,∀ᵐx ∂diskMeasure,
      x∈Icc a b×ˢIcc (0:ℝ) (2*π)→
      x∈fullRetained p (measuredGraphHeight (physicalCovariantSpatialLine h ψ s)) ∧
      x∈fullRetained p (measuredGraphHeight h) := by
  let K:=Icc (-δ) δ
  let S:=Icc a b×ˢIcc (0:ℝ) (2*π)
  have C:=covariant_varied_chart_continuous CH Cψ
  obtain ⟨M,MB⟩:=(isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact (K×ˢS)).exists_bound_of_continuousOn C.continuousOn
  let m:=max 0 M
  let p0:=a/exp m
  have p0pos:0<p0:=div_pos A (exp_pos _)
  refine ⟨p0,p0pos,?_⟩
  intro s S0 p P
  filter_upwards [R] with x X T
  have M1:|H x+s*ψ x|≤m:=by
    have E:|covariantVariedChart H ψ (s,x)|≤M:=by simpa only [Real.norm_eq_abs] using MB (s,x) ⟨S0,T⟩
    exact E.trans (le_max_right _ _)
  have M0:|H x|≤m:=by
    have E:|covariantVariedChart H ψ (0,x)|≤M:=by
      simpa only [Real.norm_eq_abs] using MB (0,x) ⟨⟨(neg_neg_of_pos δ0).le,δ0.le⟩,T⟩
    unfold covariantVariedChart at E
    simp only [zero_mul,add_zero] at E
    exact E.trans (le_max_right _ _)
  have R0:p*exp m≤a:=((lt_div_iff₀ (exp_pos m)).mp P.2).le
  constructor
  · change p*exp (-(measuredGraphHeight h x+s*ψ x))≤x.1
    rw [X]
    have E:exp (-(H x+s*ψ x))≤exp m:=exp_le_exp.mpr (by linarith only [(abs_le.mp M1).1])
    exact ((mul_le_mul_of_nonneg_left E P.1.le).trans R0).trans T.1.1
  · change p*exp (-measuredGraphHeight h x)≤x.1
    rw [X]
    have E:exp (-H x)≤exp m:=exp_le_exp.mpr (by linarith only [(abs_le.mp M0).1])
    exact ((mul_le_mul_of_nonneg_left E P.1.le).trans R0).trans T.1.1

theorem actual_covariant_base_chart_area_exact {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert}
    {H P Q R A ψ χ : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A):
    weakTemporalCovariantAreaDensity h u=ᵐ[diskMeasure] fun x=>covariantChartLineArea H P Q R A ψ χ (0,x) := by
  filter_upwards [regular_temporal_chart_determinant_rep M] with x X
  unfold weakTemporalCovariantAreaDensity
  rw [X]
  unfold covariantChartLineArea covariantVariedChart temporalFixedSpatialAreaDensity regularTemporalDeterminant
  simp

theorem actual_covariant_compact_cut_line_density_difference {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {ψ χ : ℝ×ℝ→ℝ} (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    (G : PhysicalFiniteGraph (compactChartGraph χ)) {a b p s : ℝ}
    (Zψ : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (Zχ : ∀x:ℝ×ℝ,x.1∉Icc a b→χ x=0)
    (E : ∀ᵐx ∂diskMeasure,x∈Icc a b×ˢIcc (0:ℝ) (2*π)→
      x∈fullRetained p (measuredGraphHeight (physicalCovariantSpatialLine h ψ s)) ∧ x∈fullRetained p (measuredGraphHeight h)):
    let S:=Icc a b×ˢIcc (0:ℝ) (2*π)
    (fun x=>weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s) x-
      weakTemporalPhysicalCutDensity p h u x)=ᵐ[diskMeasure]
      S.indicator (fun x=>covariantChartLineArea H P Q R A ψ χ (s,x)-covariantChartLineArea H P Q R A ψ χ (0,x)) := by
  dsimp only
  let S:=Icc a b×ˢIcc (0:ℝ) (2*π)
  filter_upwards [E,actual_covariant_physical_line_area_exact H0 M Cψ Cχ G s,
    actual_covariant_base_chart_area_exact (ψ:=ψ) (χ:=χ) M,ae_actual_angular_chart] with x X L B0 T
  change weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s) x-
      weakTemporalPhysicalCutDensity p h u x=S.indicator _ x
  by_cases V:x∈S
  · obtain ⟨Y,Z⟩:=X V
    unfold weakTemporalPhysicalCutDensity
    rw [indicator_of_mem Y,indicator_of_mem Z,indicator_of_mem V,L,B0]
  · have N:x.1∉Icc a b:=fun A=>V ⟨A,Ioc_subset_Icc_self T⟩
    have H1:measuredGraphHeight (physicalCovariantSpatialLine h ψ s) x=measuredGraphHeight h x:=by
      change measuredGraphHeight h x+s*ψ x=measuredGraphHeight h x
      rw [Zψ x N,mul_zero,add_zero]
    have F0:x∈fullRetained p (measuredGraphHeight (physicalCovariantSpatialLine h ψ s)) ↔
      x∈fullRetained p (measuredGraphHeight h):=by unfold fullRetained;change (p*exp (-measuredGraphHeight (physicalCovariantSpatialLine h ψ s) x)≤x.1)↔_;rw [H1];rfl
    have A0:= (actual_covariant_chart_line_outside_support Cψ Cχ Zψ Zχ N H P Q R A s).2
    rw [indicator_of_notMem V]
    unfold weakTemporalPhysicalCutDensity
    by_cases W:x∈fullRetained p (measuredGraphHeight h)
    · rw [indicator_of_mem W,indicator_of_mem (F0.mpr W),L,B0,A0,sub_self]
    · rw [indicator_of_notMem W,indicator_of_notMem (fun K=>W (F0.mp K)),sub_self]

#print axioms covariant_uniform_compact_collar_retained
#print axioms actual_covariant_compact_cut_line_density_difference
end AdS4CFT3.DiskQES.Covariant
