import AdS4CFT3.ThermalHairPolarDynamicUVWeightedBound

/-!
# Global spectral comparison from both regular ends of the exterior

Finite continuous normalized potential coefficients cannot
develop an unbounded negative direction between controlled
tip and UV neighborhoods. The completed-square physical
spectral weight has a uniformly positive smallest quadratic
bound as long as its positive leading coefficient has
positive end limits and its mixing coefficient has finite
end limits. The result proves a finite bound, not positivity
of the potential or absence of all pure real growth.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem finite_endpoint_bound {f:ℝ→ℝ} {a:ℝ}
    (H:Tendsto f atTop (𝓝 a)):
    ∃ K:ℝ,0≤K ∧ ∀ᶠ r in atTop,‖f r‖≤K:=by
  refine ⟨‖a‖+1,by positivity,?_⟩
  exact (H.norm.eventually (Iio_mem_nhds (lt_add_one ‖a‖))).mono (fun r h=>h.le)

theorem radial_global_bound {R:ℝ} {f:ℝ→ℝ} {a:ℝ}
    (C:ContinuousOn f (Ioi R)) (tip:Tendsto f (𝓝[>]R) (𝓝 a))
    (uv:∃ B:ℝ,0≤B ∧ ∀ᶠ r in atTop,‖f r‖≤B):
    ∃ K:ℝ,0≤K ∧ ∀r>R,‖f r‖≤K:=by
  let A:=‖a‖+1
  have A0:0≤A:=by dsimp [A]; positivity
  have N:∀ᶠ r in 𝓝[>]R,‖f r‖<A:=tip.norm.eventually (Iio_mem_nhds (lt_add_one ‖a‖))
  obtain ⟨c,hc,hN⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp N
  obtain ⟨B,bp,Bt⟩:=uv
  obtain ⟨b,Bb⟩:=eventually_atTop.mp (Bt.and (eventually_ge_atTop c))
  have cb:c≤b:=(Bb b le_rfl).2
  exact compact_radial_coefficient_bound hc cb C A0 bp
    (fun r h=>(hN h).le) (fun r h=>(Bb r h).1)

/-- A positive leading-weight factor with positive end limits
has a positive uniform lower bound over the full exterior. -/
theorem global_positive_weight_floor {R:ℝ} {A:ℝ→ℝ} {atip auv:ℝ}
    (C:ContinuousOn A (Ioi R)) (P:∀r>R,0<A r)
    (tip:Tendsto A (𝓝[>]R) (𝓝 atip)) (tp:0<atip)
    (uv:Tendsto A atTop (𝓝 auv)) (up:0<auv):
    ∃ m:ℝ,0 < m ∧ ∀r>R,m ≤ A r:=by
  have I:ContinuousOn (fun r=>(A r)⁻¹) (Ioi R):=C.inv₀ (fun r hr=>(P r hr).ne')
  have t:=tip.inv₀ tp.ne'
  have u:=uv.inv₀ up.ne'
  obtain ⟨K,k,H⟩:=radial_global_bound I t (finite_endpoint_bound u)
  have kp:0<K+1:=by linarith
  refine ⟨(K+1)⁻¹,inv_pos.mpr kp,?_⟩
  intro r hr
  have e: (A r)⁻¹≤K+1:=by
    have q:=H r hr
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (P r hr).le)] at q
    linarith
  have h:(1:ℝ)≤(K+1)*A r:=(div_le_iff₀ (P r hr)).mp (by simpa [one_div] using e)
  rw [←one_div]
  apply (div_le_iff₀ kp).mpr
  nlinarith

structure TwoEndedPotential (R:ℝ) (a b c:ℝ→ℝ):Prop where
  aCont : ContinuousOn a (Ioi R)
  bCont : ContinuousOn b (Ioi R)
  cCont : ContinuousOn c (Ioi R)
  aTip : Tendsto a (𝓝[>]R) (𝓝 0)
  bTip : Tendsto b (𝓝[>]R) (𝓝 0)
  cTip : Tendsto c (𝓝[>]R) (𝓝 0)
  aUV : ∃ aUVlim:ℝ,Tendsto a atTop (𝓝 aUVlim)
  bUV : Tendsto b atTop (𝓝 0)
  cUV : ∃ K:ℝ,0≤K ∧ ∀ᶠ r in atTop,‖c r‖≤K

structure TwoEndedWeight (R:ℝ) (A eta:ℝ→ℝ):Prop where
  leadingCont : ContinuousOn A (Ioi R)
  mixingCont : ContinuousOn eta (Ioi R)
  positive : ∀r>R,0<A r
  leadingTip : ∃ x:ℝ,0<x ∧ Tendsto A (𝓝[>]R) (𝓝 x)
  leadingUV : ∃ x:ℝ,0<x ∧ Tendsto A atTop (𝓝 x)
  mixingTip : ∃ x:ℝ,Tendsto eta (𝓝[>]R) (𝓝 x)
  mixingUV : ∃ x:ℝ,Tendsto eta atTop (𝓝 x)

theorem global_weighted_potential_lower {R G:ℝ} {a b c A eta:ℝ→ℝ}
    (U:TwoEndedPotential R a b c) (W:TwoEndedWeight R A eta) (gp:0<G):
    ∃ C:ℝ,0≤C ∧ ∀r>R,∀X Y:ℂ,
      -C*(A r*normSq X+G*normSq (Y+(eta r:ℂ)*X))≤twoPotential (a r) (b r) (c r) X Y:=by
  obtain ⟨aUVlim,At⟩:=U.aUV
  obtain ⟨aB,ap,BA⟩:=radial_global_bound U.aCont U.aTip (finite_endpoint_bound At)
  obtain ⟨bB,bp,BB⟩:=radial_global_bound U.bCont U.bTip (finite_endpoint_bound U.bUV)
  obtain ⟨cB,cp,BC⟩:=radial_global_bound U.cCont U.cTip U.cUV
  let K:=max (max aB bB) cB
  have k:0≤K:=cp.trans (le_max_right _ _)
  have ba:∀r>R,|a r|≤K:=fun r h=>(BA r h).trans ((le_max_left aB bB).trans (le_max_left _ _))
  have bb:∀r>R,|b r|≤K:=fun r h=>(BB r h).trans ((le_max_right aB bB).trans (le_max_left _ _))
  have bc:∀r>R,|c r|≤K:=fun r h=>(BC r h).trans (le_max_right _ _)
  obtain ⟨t,tp,T⟩:=W.leadingTip
  obtain ⟨u,up,UV⟩:=W.leadingUV
  obtain ⟨m,mp,M⟩:=global_positive_weight_floor W.leadingCont W.positive T tp UV up
  obtain ⟨e0,E0⟩:=W.mixingTip
  obtain ⟨eUVlim,EUVlim⟩:=W.mixingUV
  obtain ⟨eB,ep,EB⟩:=radial_global_bound W.mixingCont E0 (finite_endpoint_bound EUVlim)
  let delta:=min (m/(1+2*eB^2)) (G/2)
  have denom:0<1+2*eB^2:=by positivity
  have dp:0<delta:=lt_min (div_pos mp denom) (half_pos gp)
  have d1:delta*(1+2*eB^2) ≤ m:=
    (le_div_iff₀ denom).mp (min_le_left _ _)
  have d2:2*delta≤G:=by
    have j:=min_le_right (m/(1+2*eB^2)) (G/2)
    dsimp [delta];linarith
  refine ⟨2*K/delta,by positivity,?_⟩
  intro r hr X Y
  exact normalized_potential_weight_comparison k (ba r hr) (bb r hr) (bc r hr)
    (W.positive r hr) gp ep (EB r hr) dp (d1.trans (M r hr)) d2 X Y

#print axioms radial_global_bound
#print axioms global_weighted_potential_lower
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
