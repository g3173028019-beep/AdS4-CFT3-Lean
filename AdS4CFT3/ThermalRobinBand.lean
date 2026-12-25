import AdS4CFT3.ThermalRobinMomentum

/-! A unique finite physical momentum cutoff, the complete unstable band,
and the ordering of growth rates within that band. The high-momentum
estimate follows from finite gamma recurrences and beta positivity;
no complex Stirling expansion is assumed. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

lemma vertFactor_top {s x:ℝ}(S:0<s)(X:0<x):Tendsto (vertFactor s x) atTop (𝓝 1):=by
  have T:Tendsto (fun y:ℝ=>(x+s)^2+y^2) atTop atTop:=tendsto_atTop_add_const_left atTop _ (tendsto_pow_atTop (by norm_num:2≠0))
  have V:Tendsto (fun y:ℝ=>(vertFactor s x y)^2) atTop (𝓝 1):=by
    have F:= tendsto_const_nhds.add (T.const_div_atTop (x^2-(x+s)^2)) (a:=1)
    simp only[add_zero] at F;apply F.congr;intro y;rw[vertFactor_sq];field_simp [show 0<(x+s)^2+y^2 by positivity] <;> ring
  have Q:=Real.continuous_sqrt.continuousAt.tendsto.comp V
  simp only[Real.sqrt_one] at Q;apply Q.congr;intro y;exact Real.sqrt_sq (vertFactor_pos S X y).le
lemma vertProd_top {s:ℝ}(S:0<s)(n:ℕ){x:ℝ}(X:0<x):Tendsto (fun y:ℝ=>‖interlaceProd s (vertical x y) n‖) atTop (𝓝 1):=by
  induction n generalizing x with
  | zero=>simp [interlaceProd]
  | succ n IH=>
    have V:=(vertFactor_top S X).mul (IH (add_pos X zero_lt_one));simp only[one_mul] at V
    apply V.congr;intro y;rw[interlace_next,norm_mul,vertical_add,vertical_one,vertFactor]
lemma vertProd_ratio {s:ℝ}(S:0<s)(n:ℕ){x:ℝ}(X:0<x)(y:ℝ):
    ‖ratioC s (vertical x y)‖=‖interlaceProd s (vertical x y) n‖*‖ratioC s (vertical (x+n) y)‖:=by
  induction n generalizing x with
  | zero=>simp [interlaceProd]
  | succ n IH=>
    rw[vertical_ratio_step S X y,IH (add_pos X zero_lt_one),interlace_next,norm_mul,vertical_add,vertical_one,vertFactor,Nat.cast_succ]
    rw[show x+(n+1 :ℝ)=x+1+n by ring];ring
theorem vertical_ratio_top {s x:ℝ}(S:0<s)(X:0<x):Tendsto (fun y=>‖ratioC s (vertical x y)‖) atTop atTop:=by
  apply tendsto_atTop.mpr;intro b
  have T:Tendsto (fun n:ℕ=>x+(n:ℝ)) atTop atTop:=tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  obtain ⟨n,N⟩:=((ratioR_top S).comp T |>.eventually_gt_atTop (2*max b 0)).exists
  have P:0<x+(n:ℝ):=by positivity
  filter_upwards [(vertProd_top S n X).eventually_const_lt (by norm_num:(1/2:ℝ)<1)] with y Y
  rw[vertProd_ratio S n X y]
  have R:ratioR s (x+n)≤‖ratioC s (vertical (x+n) y)‖:=by simpa only[vertical_re] using ratioC_mod (z:=vertical (x+n) y) (by rwa[vertical_re]) S
  have B:2*max b 0<ratioR s (x+n):=N
  have E:=mul_le_mul_of_nonneg_right Y.le (ratioR_pos S P).le
  have F:=mul_le_mul_of_nonneg_left R (norm_nonneg (interlaceProd s (vertical x y) n))
  exact (show b≤(1/2:ℝ)*ratioR s (x+n) by linarith [le_max_left b 0]).trans (E.trans F)

lemma shifted_vert (s xi γ:ℝ):shiftedPoint s xi γ=vertical (abscissa s γ) (xi/2):=by unfold shiftedPoint vertical;push_cast;ring
lemma euclid_even (s xi γ:ℝ):euclidRobin s (-xi) γ=euclidRobin s xi γ:=by
  rw[euclidRobin,euclidRobin,shifted_vert,shifted_vert]
  have V:vertical (abscissa s γ) (-xi/2)=conj (vertical (abscissa s γ) (xi/2)):=by unfold vertical;push_cast;simp only[map_add,map_mul,map_div₀,map_ofNat,Complex.conj_ofReal,Complex.conj_I];ring
  rw[V,ratioC_conj,Complex.norm_conj]
lemma euclid_abs (s xi γ:ℝ):euclidRobin s |xi| γ=euclidRobin s xi γ:=by
  rcases le_total 0 xi with H|H
  · rw[abs_of_nonneg H]
  · rw[abs_of_nonpos H,euclid_even]
lemma momentum_strict {s γ:ℝ}(S:0<s)(U:s<1)(Y:0≤γ):StrictAntiOn (fun xi=>euclidRobin s xi γ) (Ici 0):=by
  intro x X y H M;have P:0<abscissa s γ:=by unfold abscissa;linarith
  change euclidRobin s y γ<euclidRobin s x γ
  rw[euclidRobin,euclidRobin,shifted_vert,shifted_vert];apply mul_lt_mul_of_neg_left _ (mixedPref_neg S U)
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr;exact vertical_ratio_strict S P (by change 0≤x at X;linarith) (by linarith)
lemma momentum_top {s γ:ℝ}(S:0<s)(U:s<1)(Y:0≤γ):Tendsto (fun xi=>euclidRobin s xi γ) atTop atBot:=by
  have P:0<abscissa s γ:=by unfold abscissa;linarith
  have I:Tendsto (fun y:ℝ=>y/2) atTop atTop:=tendsto_id.atTop_div_const (by norm_num)
  have V:=(tendsto_pow_atTop (by norm_num:2≠0)).comp ((vertical_ratio_top S P).comp I)
  simpa only[euclidRobin,shifted_vert,Function.comp_apply] using V.const_mul_atTop_of_neg (mixedPref_neg S U)
lemma momentum_cross {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    ∃!k:ℝ,0<k ∧ euclidRobin s k 0=κ:=by
  have B:κ<euclidRobin s 0 0:=by rwa[euclid_edge]
  obtain ⟨p,P,V⟩:=((eventually_gt_atTop (0:ℝ)).and ((momentum_top S U (le_refl 0)).eventually_lt_atBot κ)).exists
  obtain ⟨q,H,E⟩:=intermediate_value_Icc' P.le (f:=fun k=>euclidRobin s k 0) (fun k _=>(euclid_xi_cont S U k (le_refl 0)).continuousWithinAt) (show κ∈Icc (euclidRobin s p 0) (euclidRobin s 0 0) from ⟨V.le,B.le⟩)
  have Q:0<q:=lt_of_le_of_ne H.1 (by rintro rfl;exact B.ne' E)
  refine ⟨q,⟨Q,E⟩,?_⟩;rintro t ⟨T,J⟩;exact (momentum_strict S U (le_refl 0)).injOn T.le Q.le (J.trans E.symm)

/-- All and only generalized H² momenta strictly inside the finite band
are unstable; its endpoints carry the already-proved static simple pole. -/
theorem exact_unstable_band {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    ∃k:ℝ,0<k ∧ euclidRobin s k 0=κ ∧ ∀xi:ℝ,
      (∃ω:ℂ,0<ω.im ∧ meromorphicOrderAt (mixedThermalGreen s κ xi) ω<0) ↔ |xi|<k:=by
  obtain ⟨k,⟨P,E⟩,_⟩:=momentum_cross S U K;refine ⟨k,P,E,?_⟩;intro xi
  rw[fixed_momentum_threshold S U,←E,←euclid_abs s xi 0]
  exact (momentum_strict S U (le_refl 0)).lt_iff_gt P.le (abs_nonneg xi)

/-- Spatial growth spectrum is strictly ordered by |ξ| in the unstable
band: arbitrarily nearby low momenta grow faster than higher ones. -/
theorem growth_rate_order {s κ xi eta γ δ:ℝ}(S:0<s)(U:s<1)(X: |xi| < |eta|)(G:0<γ)(D:0<δ)
    (H:robinDen s κ xi (imaginaryMode γ)=0)(K:robinDen s κ eta (imaginaryMode δ)=0):δ<γ:=by
  have A:=(mode_root_iff S U G).mp H;have B:=(mode_root_iff S U D).mp K
  have C:=momentum_strict S U D.le (abs_nonneg xi) (abs_nonneg eta) X
  simp only[euclid_abs] at C
  by_contra! Z;have V:=(mode_euclid_strict S U xi).antitoneOn G.le D.le Z
  linarith

#print axioms exact_unstable_band
#print axioms growth_rate_order
end
end AdS4CFT3.Scalar.Thermal
