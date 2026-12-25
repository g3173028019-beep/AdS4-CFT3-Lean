import AdS4CFT3.TwistedABJMRankTwoNonzeroLimit
import AdS4CFT3.TwistedABJMPrincipalActiveBranchWeight
/-! # Vanishing residual physical orbital weights at rank two
Choose the local persistent regular branches at a nonresonant
principal base angle. On the explicit pure-Weyl-boundary exclusion
hypothesis, any new active orbit with weight bounded away from zero
has an extracted actual active base limit. Local quotient uniqueness
then identifies it with a persistent branch, contradiction. This
proves uniform disappearance of the remaining signed orbital weights
at g≥2, without presupposing the entire active count is constant. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
set_option maxHeartbeats 600000 in
theorem rank_two_residual_orbital_weights_vanish
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k 2)
    (No:pureWeylBoundaryExcluded k τ (phaseFugacity θ₀.val))
    (G:PrincipalActivePoint 2 k τ θ₀→PrincipalAnglePoint→CoeffPoint 2)
    (U:∀a:PrincipalActivePoint 2 k τ θ₀,
      ∀ᶠq:PrincipalAnglePoint×CoeffPoint 2 in 𝓝 (θ₀,a.val),
      quotientRows k τ (phaseFugacity q.1.val) q.2=0↔G a q.1=q.2):
    ∀δ:ℝ,0<δ→∀ᶠθ in 𝓝 θ₀,∀c∈principalActiveFinset 2 k τ θ,
      (∀a,c≠G a θ)→‖principalCoefficientWeight g n 2 k τ θ c‖<δ:=by
  obtain ⟨ε,ep,H⟩:=rank_two_nonzero_weight_subsequence_persists g hg n Bn hk nt θ₀.property NR No
  have yc:Continuous (fun θ:PrincipalAnglePoint=>phaseFugacity θ.val):=
    phase_fugacity_continuous.comp continuous_subtype_val
  have near:∀ᶠθ in 𝓝 θ₀,‖phaseFugacity θ.val-phaseFugacity θ₀.val‖<ε:=
    (yc.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ ep)).mono
      (fun θ h=>by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  obtain ⟨e,e₀,closeY⟩:=Metric.eventually_nhds_iff.mp near
  intro δ dp
  by_contra Hbad
  have seq(m:ℕ):∃θ:PrincipalAnglePoint,∃c:CoeffPoint 2,
      dist θ θ₀<min e (1/((m:ℝ)+1))∧c∈principalActiveFinset 2 k τ θ∧
      (∀a,c≠G a θ)∧δ≤‖principalCoefficientWeight g n 2 k τ θ c‖:=by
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
  let A(m:ℕ):PrincipalActivePoint 2 k τ (θ m):=⟨c m,mem_principalActiveFinset.mp (mem m)⟩
  let z(m:ℕ):CoeffPoint 2:=(activeQuotientRepresentative (phaseFugacity_nonzero (θ m).val)
    (phaseFugacity_balanced (θ m).property) (A m)).val
  have Az(m:ℕ):ActiveOriginalVacuum k τ (phaseFugacity (θ m).val) (z m):=
    (activeQuotientRepresentative (phaseFugacity_nonzero (θ m).val)
      (phaseFugacity_balanced (θ m).property) (A m)).property
  have Cz(m:ℕ):coefficientMap (z m)=c m:=
    activeQuotientRepresentative_spec (phaseFugacity_nonzero (θ m).val)
      (phaseFugacity_balanced (θ m).property) (A m)
  have Wz(m:ℕ):δ≤‖principalRootWeight g n k τ (θ m).val (z m)‖:=by
    change δ≤‖rootRepresentativeWeight g n k τ _ _ (z m)‖
    rw [←principalCoefficientWeight_eq_original g n Bn (θ m) (Az m),Cz]
    exact W m
  obtain ⟨φ,w,mono,V,ZT,WT⟩:=H (fun m=>(θ m).val) z (fun m=>(θ m).property)
    (continuous_subtype_val.continuousAt.tendsto.comp T)
    (fun m=>closeY ((close m).trans_le (min_le_left _ _))) (fun m=>(Az m).1) δ dp Wz
  let a:PrincipalActivePoint 2 k τ θ₀:=⟨coefficientMap w,
    activeOriginal_to_quotient (phaseFugacity_nonzero θ₀.val) (phaseFugacity_balanced θ₀.property)
      (⟨w,V⟩:ActiveOriginalPoint 2 k τ (phaseFugacity θ₀.val))⟩
  have CT:Tendsto (fun m=>c (φ m)) atTop (𝓝 a.val):=
    ((coefficient_map_contDiff 2).continuous.continuousAt.tendsto.comp ZT).congr (fun m=>Cz (φ m))
  have P:Tendsto (fun m=>(θ (φ m),c (φ m))) atTop (𝓝 (θ₀,a.val)):=
    (T.comp mono.tendsto_atTop).prodMk_nhds CT
  have E:∀ᶠm:ℕ in atTop, G a (θ (φ m))=c (φ m):=
    (P.eventually (U a)).mono (fun m h=>h.mp (A (φ m)).property.1.2)
  obtain ⟨m,eq⟩:=E.exists
  exact diff (φ m) a eq.symm

#print axioms rank_two_residual_orbital_weights_vanish
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
