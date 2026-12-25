import AdS4CFT3.ThermalHairHomogeneousTipFluxQuotientDerivative

/-! # Joint moving-tip derivative of a family of physical flux quotients

Pointwise horizon regularity is not enough for a
parameter-uniform estimate. Joint vanishing of the
true numerator derivative and its radial derivative,
together with the positive denominator slope and finite
second slope, give a uniform neighborhood in parameter
and moving horizon distance. The common-zero mean value
proof then gives the joint derivative limit without
assuming any extra horizon second derivative of φ.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology

theorem joint_near_tip_flux_quotient_derivative
    {X:Type*} [TopologicalSpace X] {b:X} {a g0 g1:ℝ}
    (ap:0<a) (g0p:0<g0)
    {A B f g df dg:X→ℝ→ℝ}
    (C:∀ᶠ x in 𝓝 b,
      ContinuousOn (A x) (Icc 0 a)∧ContinuousOn (B x) (Icc 0 a)∧A x 0=0∧B x 0=0∧
      (∀t∈Ioo (0:ℝ) a,HasDerivAt (A x) (f x t) t)∧
      (∀t∈Ioo (0:ℝ) a,HasDerivAt (B x) (g x t) t)∧
      (∀t∈Ioo (0:ℝ) a,HasDerivAt (f x) (df x t) t)∧
      (∀t∈Ioo (0:ℝ) a,HasDerivAt (g x) (dg x t) t))
    (F:Tendsto (fun w:X×ℝ=>f w.1 w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0))
    (DF:Tendsto (fun w:X×ℝ=>df w.1 w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0))
    (G:Tendsto (fun w:X×ℝ=>g w.1 w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 g0))
    (DG:Tendsto (fun w:X×ℝ=>dg w.1 w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 g1)):
    Tendsto (fun w:X×ℝ=>deriv (fun t=>A w.1 t/B w.1 t) w.2)
      (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0):=by
  let L:Filter (X×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  let c:=g0/2
  let K:=max 1 (max (|g0|+1) (|g1|+1))
  have cp:0<c:=half_pos g0p
  have Kp:0<K:=zero_lt_one.trans_le (le_max_left _ _)
  have gb:∀ᶠ w:X×ℝ in L,|g w.1 w.2|≤K:=by
    have h:|g0|<K:=(lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
    exact (G.abs.eventually (Iio_mem_nhds h)).mono fun _ v=>v.le
  have dgb:∀ᶠ w:X×ℝ in L,|dg w.1 w.2|≤K:=by
    have h:|g1|<K:=(lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
    exact (DG.abs.eventually (Iio_mem_nhds h)).mono fun _ v=>v.le
  have gl:∀ᶠ w:X×ℝ in L,c≤g w.1 w.2:=
    (G.eventually (Ioi_mem_nhds (half_lt_self g0p))).mono fun _ v=>v.le
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ:=ε*c^2/(4*K^2)
  have δp:0<δ:=by dsimp [δ];positivity
  have fb:∀ᶠ w:X×ℝ in L,|f w.1 w.2|≤K*δ:=by
    simpa only [abs_zero] using (F.abs.eventually (Iio_mem_nhds (mul_pos Kp δp))).mono (fun _ h=>h.le)
  have dfb:∀ᶠ w:X×ℝ in L,|df w.1 w.2|≤K*δ:=by
    simpa only [abs_zero] using (DF.abs.eventually (Iio_mem_nhds (mul_pos Kp δp))).mono (fun _ h=>h.le)
  have H:∀ᶠ w:X×ℝ in L,|f w.1 w.2|≤K*δ∧|df w.1 w.2|≤K*δ∧
      |g w.1 w.2|≤K∧|dg w.1 w.2|≤K∧c≤g w.1 w.2:=fb.and (dfb.and (gb.and (dgb.and gl)))
  obtain ⟨U,UN,V,VN,rectangle⟩:=Filter.mem_prod_iff.mp H
  obtain ⟨v,vp,vi⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp VN
  let q:=min a v
  have qp:0<q:=lt_min ap vp
  have C0:∀ᶠ w:X×ℝ in L,
      ContinuousOn (A w.1) (Icc 0 a)∧ContinuousOn (B w.1) (Icc 0 a)∧A w.1 0=0∧B w.1 0=0∧
      (∀t∈Ioo (0:ℝ) a,HasDerivAt (A w.1) (f w.1 t) t)∧
      (∀t∈Ioo (0:ℝ) a,HasDerivAt (B w.1) (g w.1 t) t)∧
      (∀t∈Ioo (0:ℝ) a,HasDerivAt (f w.1) (df w.1 t) t)∧
      (∀t∈Ioo (0:ℝ) a,HasDerivAt (g w.1) (dg w.1 t) t):=tendsto_fst.eventually C
  have U0:∀ᶠ w:X×ℝ in L,w.1∈U:=tendsto_fst.eventually UN
  have V0:∀ᶠ w:X×ℝ in L,w.2∈Ioo (0:ℝ) q:=tendsto_snd.eventually (Ioo_mem_nhdsGT qp)
  filter_upwards [C0,U0,V0] with w ⟨AC,BC,A0,B0,AJ,BJ,FJ,GJ⟩ wu wt
  have ic:Icc (0:ℝ) q⊆Icc (0:ℝ) a:=fun t ht=>⟨ht.1,ht.2.trans (min_le_left a v)⟩
  have io:Ioo (0:ℝ) q⊆Ioo (0:ℝ) a:=fun t ht=>⟨ht.1,ht.2.trans_le (min_le_left a v)⟩
  have bd(t:ℝ)(ht:t∈Ioo (0:ℝ) q): |f w.1 t|≤K*δ∧|df w.1 t|≤K*δ∧|g w.1 t|≤K∧|dg w.1 t|≤K∧c≤g w.1 t:=
    rectangle (show (w.1,t)∈U×ˢV from ⟨wu,vi ⟨ht.1,ht.2.trans_le (min_le_right a v)⟩⟩)
  have FF:∀u∈Ioo (0:ℝ) q,∀v∈Ioo (0:ℝ) q,u≤v→|f w.1 v-f w.1 u|≤K*δ*|v-u|:=by
    intro u hu v hv h
    exact real_tip_flux_lipschitz_from_derivative (fun t ht=>FJ t (io ht)) (fun t ht=>(bd t ht).2.1) hu hv h
  have GG:∀u∈Ioo (0:ℝ) q,∀v∈Ioo (0:ℝ) q,u≤v→|g w.1 v-g w.1 u|≤K*|v-u|:=by
    intro u hu v hv h
    exact real_tip_flux_lipschitz_from_derivative (fun t ht=>GJ t (io ht)) (fun t ht=>(bd t ht).2.2.2.1) hu hv h
  have J:=common_tip_flux_derivative_small δp.le Kp.le cp (AC.mono ic) (BC.mono ic) A0 B0
    (fun t ht=>AJ t (io ht)) (fun t ht=>BJ t (io ht))
    (fun t ht=>(bd t ht).1) (fun t ht=>(bd t ht).2.2.1) (fun t ht=>(bd t ht).2.2.2.2) FF GG w.2 wt
  rw [Real.dist_eq,sub_zero]
  refine J.2.trans_lt ?_
  have e:2*K^2*δ/c^2=ε/2:=by dsimp [δ];field_simp [Kp.ne',cp.ne'] <;> ring
  rw [e]
  exact half_lt_self ep

#print axioms joint_near_tip_flux_quotient_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous

