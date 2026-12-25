import AdS4CFT3.RankOneBFRegulator
/-! Positive, unit-mass common-flux regularization gives the root-of-unity
projection of every continuous relative matter factor, without assuming a
formal delta function or exchanging a conditionally convergent series. -/
noncomputable section
namespace AdS4CFT3.RankOneBF
open MeasureTheory Complex Filter
open scoped BigOperators Topology
theorem wt_int (k M:ℕ) (u:T) (f:C(T,ℂ)):
    Integrable (fun t:T=>(fejer k M u t:ℂ)*f t) μ:=
  ((Complex.continuous_ofReal.comp (cont_kernel k M u)).mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def projL (k M:ℕ) (u:T):C(T,ℂ)→ₗ[ℂ]ℂ where
  toFun:=project k M u
  map_add' f g:=by unfold project;simp only [ContinuousMap.add_apply,mul_add,integral_add (wt_int k M u f) (wt_int k M u g)]
  map_smul' c f:=by unfold project;simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply];simp_rw [mul_left_comm _ c];rw [integral_const_mul]
def meanL (k:ℕ) (u:T):C(T,ℂ)→ₗ[ℂ]ℂ where
  toFun:=fun f=>rootMean k u f
  map_add' f g:=by simp only [rootMean,ContinuousMap.add_apply,Finset.sum_add_distrib,mul_add]
  map_smul' c f:=by simp only [rootMean,ContinuousMap.smul_apply,smul_eq_mul,←Finset.mul_sum,RingHom.id_apply];ring
theorem project_bound (k M:ℕ) [NeZero k] (u:T) (f:C(T,ℂ)):‖projL k M u f‖≤‖f‖:=by
  have h:Integrable (fun t=>fejer k M u t*‖f‖) μ:=
    ((cont_kernel k M u).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _≤∫t:T,fejer k M u t*‖f‖ ∂μ:=by
      apply norm_integral_le_of_norm_le h (Filter.Eventually.of_forall _)
      intro t;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (positive_kernel ..)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (positive_kernel ..)
    _=_:=by rw [integral_mul_const,unit_mass,one_mul]
theorem mean_bound (k:ℕ) [NeZero k] (u:T) (f:C(T,ℂ)):‖meanL k u f‖≤‖f‖:=by
  change ‖(k:ℂ)⁻¹*∑j∈Finset.range k,f (roots k u j)‖≤_
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have hk:(0:ℝ)<k:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  calc
    _≤(k:ℝ)⁻¹*∑j∈Finset.range k,‖f (roots k u j)‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _≤(k:ℝ)⁻¹*∑_j∈Finset.range k,‖f‖:=by apply mul_le_mul_of_nonneg_left _ (by positivity);exact Finset.sum_le_sum fun j _=>f.norm_coe_le_norm _
    _=_:=by simp [hk.ne',NeZero.ne k]
def convergenceSpace (k:ℕ) (u:T):Submodule ℂ C(T,ℂ) where
  carrier:={f | Tendsto (fun M=>projL k M u f) atTop (𝓝 (meanL k u f))}
  zero_mem':=by simp
  add_mem' {f g} hf hg:=by simpa only [Set.mem_setOf_eq,map_add] using (show Tendsto _ _ _ from hf.add hg)
  smul_mem' c f hf:=by simpa only [Set.mem_setOf_eq,map_smul] using (show Tendsto _ _ _ from hf.const_smul c)
theorem weak_limit (k:ℕ) [NeZero k] (u:T) (f:C(T,ℂ)):
    Tendsto (fun M=>project k M u f) atTop (𝓝 (rootMean k u f)):=by
  let S:=convergenceSpace k u
  have hsp:Submodule.span ℂ (Set.range (ch))≤S:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩;exact mode_limit k u n
  have hd:(S.topologicalClosure)=⊤:=by
    apply top_unique;rw [←AddCircle.span_fourier_closure_eq_top (T:=(1:ℝ))]
    exact Submodule.topologicalClosure_mono hsp
  have hf:f∈closure (S:Set C(T,ℂ)):=by change f∈S.topologicalClosure;rw [hd];trivial
  rw [Metric.mem_closure_iff] at hf
  apply Metric.tendsto_nhds.mpr;intro ε hε
  obtain ⟨g,hg,hfg⟩:=hf (ε/3) (by positivity)
  have Tlim:=Metric.tendsto_nhds.mp (show Tendsto (fun M=>projL k M u g) atTop (𝓝 (meanL k u g)) from hg) (ε/3) (by positivity)
  filter_upwards [Tlim] with M hM
  change dist (projL k M u f) (meanL k u f)<ε
  have A:dist (projL k M u f) (projL k M u g)≤dist f g:=by simpa only [dist_eq_norm,map_sub] using project_bound k M u (f-g)
  have B:dist (meanL k u f) (meanL k u g)≤dist f g:=by simpa only [dist_eq_norm,map_sub] using mean_bound k u (f-g)
  linarith [dist_triangle (projL k M u f) (projL k M u g) (meanL k u f),dist_triangle (projL k M u g) (meanL k u g) (meanL k u f),dist_comm (meanL k u f) (meanL k u g)]

/-- Finite common flux m=a-b, triangular weights; d=m-m̃ is cut on any
finite set containing zero. The topological fugacity is χ_{−km}(u).
All integrals are ordinary compact normalized holonomy integrals. -/
def rawProject (k M:ℕ) (u:T) (D:Finset ℤ) (F:ℤ→C(T,ℂ)):ℂ:=
  ∫t:T,((M:ℂ)+1)⁻¹*
    ∑a∈Finset.range (M+1),∑b∈Finset.range (M+1),∑d∈D,
       let m:ℤ:=a-b
       ch (-(k*m:ℤ)) u*(∫s:T,cs k m (m-d) s t*F (m-(m-d)) t ∂μ) ∂μ
theorem raw_finite (k M:ℕ) [NeZero k] (u:T) (D:Finset ℤ) (hD:0∈D) (F:ℤ→C(T,ℂ)):
    rawProject k M u D F=project k M u (F 0):=by
  unfold rawProject project;apply integral_congr_ae;filter_upwards with t
  dsimp only
  have cell (m:ℤ): (∑d∈D,ch (-(k*m:ℤ)) u*(∫s:T,cs k m (m-d) s t*F (m-(m-d)) t ∂μ))=ch (k*m) (t-u)*F 0 t:=by
    simp_rw [common_holonomy k _ _ (fun n=>(F n:T→ℂ))]
    have e (d:ℤ):(m=m-d)↔d=0:=by omega
    simp only [e,mul_ite,mul_zero,Finset.sum_ite_eq',hD,if_true,ch_sub];ring
  simp_rw [cell];rw [finite_flux_sum,mul_assoc];simp only [Finset.sum_mul]
theorem rank_one_bf (k:ℕ) [NeZero k] (u:T) (D:ℕ→Finset ℤ) (hD:∀M,0∈D M) (F:ℤ→C(T,ℂ)):
    Tendsto (fun M=>rawProject k M u (D M) F) atTop (𝓝 (rootMean k u (F 0))):=by
  simp_rw [raw_finite k _ u _ (hD _)];exact weak_limit k u _
end AdS4CFT3.RankOneBF
#print axioms AdS4CFT3.RankOneBF.rank_one_bf
