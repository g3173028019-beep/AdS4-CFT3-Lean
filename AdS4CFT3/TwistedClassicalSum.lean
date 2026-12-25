import AdS4CFT3.TwistedMicroscopic
/-! # Exact branch-integer and classical Chern--Simons pieces of the Bethe potential
In the ΣΔ=2π chamber the ordered branch integers are n_i=−i,
ñ_j=−(N−1−j) in zero-based indexing. Their finite triangular correction is
exactly the ordered sum; no remaining logarithm branches are silently discarded. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Set Finset Filter MeasureTheory Complex
open scoped Topology
private theorem triangles (N:ℕ)(v:ℕ→ℂ):
    (∑i∈Finset.range N,∑j∈Finset.range i,v j)=
    ∑j∈Finset.range N,((N:ℂ)-1-j)*v j:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]
    simp only [Nat.cast_succ];rw [show (N:ℂ)+1-1-N=0 by ring,zero_mul,add_zero,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
theorem ordered_branch_integers (N:ℕ)(u v:ℕ→ℂ):
    (∑i∈Finset.range N,∑j∈Finset.range i,(v j-u i))=
      ∑i∈Finset.range N,(((N:ℂ)-1-i)*v i-(i:ℂ)*u i):=by
  simp_rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [triangles]
theorem left_quantile_riemann {f:ℝ→ℝ}(hf:ContinuousOn f (Set.Icc 0 1)):
    Tendsto (fun N:ℕ=>(1/(N:ℝ))*∑i∈Finset.range N,f (origin N i)) atTop
      (𝓝 (∫t:ℝ in Set.Ico 0 1,f t)):=by
  obtain ⟨B,hB⟩:=isCompact_Icc.bddAbove_image hf.norm
  have Hmeas (N:ℕ):Measurable (fun t:ℝ=>f (origin N (bin N t))):=by
    have hb:Measurable (bin N):=Nat.measurable_floor.comp (measurable_const.mul measurable_id)
    exact (measurable_from_nat (f:=fun i=>f (origin N i))).comp hb
  have hh:Tendsto (fun N=>∫t:ℝ in Set.Ico 0 1,f (origin N (bin N t))) atTop (𝓝 (∫t:ℝ in Set.Ico 0 1,f t)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun _=>B)
      (.of_forall fun N=>(Hmeas N).aestronglyMeasurable) ?_ (integrableOn_const (by finiteness)) ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ico] with t ht
      exact hB ⟨_,origin_valid (bin_bounds hN ht).1,rfl⟩
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ico] with t ht
      apply (hf.continuousWithinAt ⟨ht.1,ht.2.le⟩).tendsto.comp
      apply tendsto_nhdsWithin_iff.2;refine ⟨origin_limit ht,?_⟩
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN;exact origin_valid (bin_bounds hN ht).1
  apply hh.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact exact_cell_quadrature hN (fun i=>f (origin N i))
def holonomy (N:ℕ)(X v:ℝ→ℝ)(q:ℝ):ℂ:=⟨v q,Real.sqrt N*X q⟩
def csNormalized (N:ℕ)(X u v:ℝ→ℝ):ℝ:=(1/((N:ℝ)*Real.sqrt N))*
  ∑i∈Finset.range N,((holonomy N X v (origin N i)^2-holonomy N X u (origin N i)^2)/2).im
theorem cs_im (N:ℕ)(X u v:ℝ→ℝ)(q:ℝ):
    ((holonomy N X v q^2-holonomy N X u q^2)/2).im=
      Real.sqrt N*(X q*(v q-u q)):=by
  simp [holonomy,pow_two];ring
theorem cs_mean {N:ℕ}(hN:0<N)(X u v:ℝ→ℝ):csNormalized N X u v=
    (1/(N:ℝ))*∑i∈Finset.range N,X (origin N i)*(v (origin N i)-u (origin N i)):=by
  have hr:0<Real.sqrt N:=by positivity
  unfold csNormalized;simp_rw [cs_im];rw [←Finset.mul_sum];field_simp
theorem cs_limit {X u v:ℝ→ℝ}(hX:ContinuousOn X (Set.Icc 0 1))(hu:ContinuousOn u (Set.Icc 0 1))
    (hv:ContinuousOn v (Set.Icc 0 1)):
    Tendsto (fun N=>csNormalized N X u v) atTop (𝓝 (∫t:ℝ in Set.Ico 0 1,X t*(v t-u t))):=by
  apply (left_quantile_riemann (hX.mul (hv.sub hu))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN;exact (cs_mean hN _ _ _).symm
#print axioms cs_limit
#print axioms ordered_branch_integers
end AdS4CFT3.Twisted

