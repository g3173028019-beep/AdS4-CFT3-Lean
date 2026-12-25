import AdS4CFT3.TwistedABJMPrincipalGeneralNonzeroLimit
import AdS4CFT3.TwistedABJMPrincipalActiveBranchWeight
/-! # Uniform vanishing of extra true orbital weights at any positive rank
Under actual finite chiral and nonzero-det pure-Weyl boundary
exclusions, all nonzero limiting weights persist on unique
regular quotient branches. A hypothetical sequence of other
orbits with weights bounded away from zero contradicts local
uniqueness. This is the uniform signed-sum ingredient of
full active-index continuity at general rank and g≥2. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
set_option maxHeartbeats 600000 in
theorem general_residual_orbital_weights_vanish
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:pureWeylBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val))
    (G:PrincipalActivePoint N k τ θ₀→PrincipalAnglePoint→CoeffPoint N)
    (U:∀a:PrincipalActivePoint N k τ θ₀,
      ∀ᶠq:PrincipalAnglePoint×CoeffPoint N in 𝓝 (θ₀,a.val),
      quotientRows k τ (phaseFugacity q.1.val) q.2=0↔G a q.1=q.2):
    ∀δ:ℝ,0<δ→∀ᶠθ in 𝓝 θ₀,∀c∈principalActiveFinset N k τ θ,
      (∀a,c≠G a θ)→‖principalCoefficientWeight g n N k τ θ c‖<δ:=by
  obtain ⟨ε,ep,H⟩:=general_nonzero_weight_subsequence_persists g hg n Bn hN hk nt θ₀.property NR Ch No
  have yc:Continuous (fun θ:PrincipalAnglePoint=>phaseFugacity θ.val):=
    phase_fugacity_continuous.comp continuous_subtype_val
  have near:∀ᶠθ in 𝓝 θ₀,‖phaseFugacity θ.val-phaseFugacity θ₀.val‖<ε:=
    (yc.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ ep)).mono
      (fun θ h=>by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  obtain ⟨e,e₀,closeY⟩:=Metric.eventually_nhds_iff.mp near
  intro δ dp
  by_contra Hbad
  have seq(m:ℕ):∃θ:PrincipalAnglePoint,∃c:CoeffPoint N,
      dist θ θ₀<min e (1/((m:ℝ)+1))∧c∈principalActiveFinset N k τ θ∧
      (∀a,c≠G a θ)∧δ≤‖principalCoefficientWeight g n N k τ θ c‖:=by
    by_contra! bad
    apply Hbad
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨min e (1/((m:ℝ)+1)),lt_min e₀ (by positivity),?_⟩
    intro θ d c mem diff
    exact bad θ c d mem diff
  choose θ c close mem diff W using seq
  have T:Tendsto θ atTop (𝓝 θ₀):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun m=>dist_nonneg) (fun m=>(close m).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat)
  let A(m:ℕ):PrincipalActivePoint N k τ (θ m):=⟨c m,mem_principalActiveFinset.mp (mem m)⟩
  let z(m:ℕ):CoeffPoint N:=(activeQuotientRepresentative (phaseFugacity_nonzero (θ m).val)
    (phaseFugacity_balanced (θ m).property) (A m)).val
  have Az(m:ℕ):ActiveOriginalVacuum k τ (phaseFugacity (θ m).val) (z m):=
    (activeQuotientRepresentative (phaseFugacity_nonzero (θ m).val)
      (phaseFugacity_balanced (θ m).property) (A m)).property
  have Cz(m:ℕ):coefficientMap (z m)=c m:=
    activeQuotientRepresentative_spec (phaseFugacity_nonzero (θ m).val)
      (phaseFugacity_balanced (θ m).property) (A m)
  have Wz(m:ℕ):δ≤‖principalGeneralRootWeight g n k τ (θ m).val (z m)‖:=by
    change δ≤‖rootRepresentativeWeight g n k τ _ _ (z m)‖
    rw [←principalCoefficientWeight_eq_original g n Bn (θ m) (Az m),Cz]
    exact W m
  obtain ⟨φ,w,mono,V,ZT,WT⟩:=H (fun m=>(θ m).val) z (fun m=>(θ m).property)
    (continuous_subtype_val.continuousAt.tendsto.comp T)
    (fun m=>closeY ((close m).trans_le (min_le_left _ _))) (fun m=>(Az m).1) δ dp Wz
  let a:PrincipalActivePoint N k τ θ₀:=⟨coefficientMap w,
    activeOriginal_to_quotient (phaseFugacity_nonzero θ₀.val) (phaseFugacity_balanced θ₀.property)
      (⟨w,V⟩:ActiveOriginalPoint N k τ (phaseFugacity θ₀.val))⟩
  have CT:Tendsto (fun m=>c (φ m)) atTop (𝓝 a.val):=
    ((coefficient_map_contDiff N).continuous.continuousAt.tendsto.comp ZT).congr (fun m=>Cz (φ m))
  have P:Tendsto (fun m=>(θ (φ m),c (φ m))) atTop (𝓝 (θ₀,a.val)):=
    (T.comp mono.tendsto_atTop).prodMk_nhds CT
  have E:∀ᶠm:ℕ in atTop, G a (θ (φ m))=c (φ m):=
    (P.eventually (U a)).mono (fun m h=>h.mp (A (φ m)).property.1.2)
  obtain ⟨m,eq⟩:=E.exists
  exact diff (φ m) a eq.symm

#print axioms general_residual_orbital_weights_vanish
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
