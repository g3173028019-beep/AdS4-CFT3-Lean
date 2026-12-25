import AdS4CFT3.TwistedABJMStrictPhysicalBoundary
import AdS4CFT3.TwistedABJMPrincipalActiveBranchWeight
/-! # Exhaustion of the genuine local rank-two active spectrum
On the strict matter-regular quotient-boundary exclusion,
every nearby active orbit lies on one persistent active branch.
The finite-box safe principal compactness and local quotient
uniqueness rule out all unexpected branches, not only those
whose weights fail to vanish. Hence the local finite active
orbit spectrum is in bijection with the base spectrum. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

set_option maxHeartbeats 500000 in
theorem rank_two_strict_no_additional_orbit
    {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k 2)
    (No:strictPhysicalBoundaryExcluded k τ (phaseFugacity θ₀.val))
    (G:PrincipalActivePoint 2 k τ θ₀→PrincipalAnglePoint→CoeffPoint 2)
    (U:∀a:PrincipalActivePoint 2 k τ θ₀,
      ∀ᶠq:PrincipalAnglePoint×CoeffPoint 2 in 𝓝 (θ₀,a.val),
      quotientRows k τ (phaseFugacity q.1.val) q.2=0↔G a q.1=q.2):
    ∀ᶠθ in 𝓝 θ₀,∀c∈principalActiveFinset 2 k τ θ,∃a,G a θ=c:=by
  obtain ⟨ε,ep,H⟩:=compact_principal_active_rank_two_subsequence hk nt θ₀.property NR
  have yc:Continuous (fun θ:PrincipalAnglePoint=>phaseFugacity θ.val):=
    phase_fugacity_continuous.comp continuous_subtype_val
  have near:∀ᶠθ in 𝓝 θ₀,‖phaseFugacity θ.val-phaseFugacity θ₀.val‖<ε:=
    (yc.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ ep)).mono
      (fun θ h=>by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  obtain ⟨e,e₀,closeY⟩:=Metric.eventually_nhds_iff.mp near
  by_contra Hbad
  have seq(m:ℕ):∃θ:PrincipalAnglePoint,∃c:CoeffPoint 2,
      dist θ θ₀<min e (1/((m:ℝ)+1))∧c∈principalActiveFinset 2 k τ θ∧
      ∀a,c≠G a θ:=by
    by_contra! bad
    apply Hbad
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨min e (1/((m:ℝ)+1)),lt_min e₀ (by positivity),?_⟩
    intro θ d c mem
    obtain ⟨a,h⟩:=bad θ c d mem
    exact ⟨a,h.symm⟩
  choose θ c close mem diff using seq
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
  obtain ⟨φ,w,mono,nx,ny,R,Q,ZT⟩:=H (fun m=>(θ m).val) z (fun m=>(θ m).property)
    (continuous_subtype_val.continuousAt.tendsto.comp T)
    (fun m=>closeY ((close m).trans_le (min_le_left _ _))) (fun m=>(Az m).1)
  have V:=strict_boundary_limit_is_actual (phaseFugacity_nonzero θ₀.val) (phaseFugacity_balanced θ₀.property)
    No w nx ny R Q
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

theorem rank_two_strict_local_active_spectrum
    {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k 2)
    (No:strictPhysicalBoundaryExcluded k τ (phaseFugacity θ₀.val)):
    ∃G:PrincipalActivePoint 2 k τ θ₀→PrincipalAnglePoint→CoeffPoint 2,
      (∀a,G a θ₀=a.val)∧(∀a,ContinuousAt (G a) θ₀)∧
      (∀ᶠθ in 𝓝 θ₀,Function.Injective (fun a=>G a θ)∧
        (∀a,G a θ∈principalActiveFinset 2 k τ θ)∧
        (∀c∈principalActiveFinset 2 k τ θ,∃a,G a θ=c)):=by
  let A:=PrincipalActivePoint 2 k τ θ₀
  letI:Fintype A:=@Fintype.ofFinite _ (finite_active_quotient_spectrum 2 k τ (phaseFugacity θ₀.val))
  choose G G₀ Gc GM GT GU using fun a:A=>principal_active_branch_weight_limit 1 (fun _=>0) (by simp) θ₀ a
  have I:∀ᶠθ in 𝓝 θ₀,Function.Injective (fun a:A=>G a θ):=by
    have pair:∀ᶠθ in 𝓝 θ₀,∀a b:A,a≠b→G a θ≠G b θ:=by
      apply eventually_all.mpr;intro a
      apply eventually_all.mpr;intro b
      by_cases eq:a=b
      · exact .of_forall (fun _ h=>False.elim (h eq))
      · have D:ContinuousAt (fun θ:PrincipalAnglePoint=>G a θ-G b θ) θ₀:=(Gc a).sub (Gc b)
        have nonzero:G a θ₀-G b θ₀≠0:=by
          rw [G₀ a,G₀ b]
          exact sub_ne_zero.mpr (fun h=>eq (Subtype.ext h))
        exact (D.eventually_ne nonzero).mono (fun θ h _ eq=>h (sub_eq_zero.mpr eq))
    filter_upwards [pair] with θ h
    intro a b eq
    by_contra ne
    exact h a b ne eq
  exact ⟨G,G₀,Gc,I.and ((eventually_all.mpr GM).and (rank_two_strict_no_additional_orbit hk nt θ₀ NR No G GU))⟩

#print axioms rank_two_strict_local_active_spectrum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
