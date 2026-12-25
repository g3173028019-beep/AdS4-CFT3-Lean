import AdS4CFT3.ThermalBFSpectrum

/-! A true finite BF unstable band, together with the marginal running
boundary coupling and its transmuted scale. The threshold only depends
on Λ=μe^(−κ), with the horizon scale fixed to one (β=2π). -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def bfScale (μ κ:ℝ):ℝ:=μ*Real.exp (-κ)
lemma bfScale_invariant {μ ν:ℝ}(M:0<μ)(V:0<ν)(κ:ℝ):
    bfScale ν (κ+Real.log (ν/μ))=bfScale μ κ:=by
  rw[bfScale,bfScale,neg_add_rev,Real.exp_add,Real.exp_neg,Real.exp_log (div_pos V M)];field_simp[M.ne',V.ne']
lemma bfScale_threshold {μ κ:ℝ}(M:0<μ):
    κ<2*Real.log 2+Real.log μ ↔ (1/4:ℝ)<bfScale μ κ:=by
  have E:2*Real.log 2=Real.log 4:=by rw[show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)];ring
  rw[E,←Real.log_mul (by norm_num) M.ne',←Real.exp_lt_exp,Real.exp_log (by positivity),bfScale,Real.exp_neg]
  have Q:=Real.exp_pos κ;rw[←div_eq_mul_inv,lt_div_iff₀ Q];constructor <;> intro h <;> linarith
lemma bfEuclid_origin : bfEuclid 0 0=2*Real.log 2:=by
  have V:=bf_static_origin 1
  rw[bfScheme,Real.log_one,Complex.ofReal_zero,add_zero,add_zero] at V
  have T:=bf_imaginary 0 0;simp only[imaginaryMode,Complex.ofReal_zero,mul_zero] at T
  exact Complex.ofReal_injective (T.symm.trans V)
lemma bf_stride_top (g:ℝ):Tendsto (fun k=>bfStride k g) atTop (𝓝 0):=
  (tendsto_atTop_add_const_left atTop ((1+g)^2) (tendsto_pow_atTop (by norm_num : 2≠0))).const_div_atTop _
lemma bfIterate (k:ℝ){g:ℝ}(G:0≤g)(n:ℕ):
    bfEuclid k g=bfEuclid k (g+2*n)+∑j∈Finset.range n,bfStride k (g+2*j):=by
  induction n with
  | zero=>simp
  | succ n H=>
    have V:=bfEuclid_shift k (show 0≤g+2*(n:ℝ) by positivity)
    rw[Nat.cast_succ,Finset.sum_range_succ,show g+2*((n:ℝ)+1)=g+2*n+2 by ring];linarith only[H,V]
lemma bfSpace_cont (k:ℝ){g:ℝ}(G:0≤g):ContinuousAt (fun q=>bfEuclid q g) k:=by
  have X:0<(bfZ k g).re:=by rw[bfZ_re];linarith
  have V:ContinuousAt (fun q=>bfZ q g) k:=by unfold bfZ vertical;fun_prop
  exact continuousAt_const.sub (Complex.continuous_re.continuousAt.comp (f:=fun q=>Complex.digamma (bfZ q g)) ((dg_analytic X).continuousAt.comp (f:=fun q=>bfZ q g) V))
theorem bf_space_top {g:ℝ}(G:0≤g):Tendsto (fun k=>bfEuclid k g) atTop atBot:=by
  have T:Tendsto (fun n:ℕ=>g+2*(n:ℝ)) atTop atTop:=tendsto_atTop_add_const_left atTop _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  apply tendsto_atBot.mpr;intro b
  obtain ⟨n,N⟩:=(((bf_time_top 0).comp T).eventually_lt_atBot (b-1)).exists
  have Z:Tendsto (fun k:ℝ=>∑j∈Finset.range n,bfStride k (g+2*j)) atTop (𝓝 0):=by
    simpa only[Finset.sum_const_zero] using (tendsto_finsetSum (Finset.range n) (fun j _=>bf_stride_top (g+2*(j:ℝ))))
  filter_upwards [eventually_ge_atTop (0:ℝ),Z.eventually_lt_const zero_lt_one] with k K H
  have R:=bf_space_anti (show 0≤g+2*n by positivity) (show 0∈Ici (0:ℝ) from le_refl (0:ℝ)) K K
  change bfEuclid 0 (g+2*n)<b-1 at N;dsimp only at R;rw[bfIterate k G n];linarith
lemma bf_cut_exists {μ κ:ℝ}(M:0<μ)(H:1/4<bfScale μ κ):
    ∃!p:ℝ,0<p ∧ bfEuclid p 0+Real.log μ=κ:=by
  have V:= (bfScale_threshold M).mpr H;rw[←bfEuclid_origin] at V
  obtain ⟨p,P,Q⟩:=((eventually_gt_atTop (0:ℝ)).and ((bf_space_top (g:=0) le_rfl).eventually_lt_atBot (κ-Real.log μ))).exists
  obtain ⟨q,K,E⟩:=intermediate_value_Icc' P.le (f:=fun k=>bfEuclid k 0) (fun k _=>(bfSpace_cont k (g:=0) le_rfl).continuousWithinAt) (show κ-Real.log μ∈Icc (bfEuclid p 0) (bfEuclid 0 0) from ⟨Q.le,by linarith⟩)
  have F:0<q:=lt_of_le_of_ne K.1 (by rintro rfl;linarith)
  refine ⟨q,⟨F,by linarith⟩,?_⟩;rintro t ⟨H,J⟩;exact (bf_space_strict (g:=0) le_rfl).injOn H.le F.le (by linarith)

/-- In the scale-dependent BF conventions, the physical threshold is
Λ=1/4. On the unstable side all and only the open finite H² momenta
k<p have exactly one positive imaginary-frequency mixed mode. -/
theorem bf_marginal_band {μ κ:ℝ}(M:0<μ):
    ((∃g:ℝ,0<g ∧ bfScheme 0 (imaginaryMode g) μ=(κ:ℂ)) ↔ 1/4<bfScale μ κ) ∧
    (1/4<bfScale μ κ→∃p:ℝ,0<p ∧ bfEuclid p 0+Real.log μ=κ ∧
      ∀k≥0,((∃!g:ℝ,0<g ∧ bfScheme k (imaginaryMode g) μ=(κ:ℂ)) ↔ k<p)):=by
  have R:((∃!g:ℝ,0<g ∧ bfScheme 0 (imaginaryMode g) μ=(κ:ℂ)) ↔ 1/4<bfScale μ κ):=by rw[bf_imaginary_root M,bfEuclid_origin,bfScale_threshold M]
  refine ⟨⟨?_,fun H=>(R.mpr H).exists⟩,?_⟩
  · rintro ⟨g,G,J⟩;apply R.mp;refine ⟨g,⟨G,J⟩,?_⟩;rintro h ⟨H,Q⟩
    have E:=Q.trans J.symm;rw[bfScheme,bfScheme,bf_imaginary,bf_imaginary,add_left_inj,Complex.ofReal_inj] at E
    exact (bf_time_strict 0).injOn H.le G.le E
  · intro H;obtain ⟨p,⟨P,Q⟩,_⟩:=bf_cut_exists M H;refine ⟨p,P,Q,?_⟩;intro k K
    rw[bf_imaginary_root M,←Q,add_lt_add_iff_right];exact (bf_space_strict (g:=0) le_rfl).lt_iff_gt P.le K
#print axioms bf_marginal_band
end
end AdS4CFT3.Scalar.Thermal
