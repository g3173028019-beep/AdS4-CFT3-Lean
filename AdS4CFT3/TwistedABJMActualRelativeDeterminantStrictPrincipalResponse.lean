import AdS4CFT3.TwistedABJMActualRelativeDeterminantPrincipalSource
import AdS4CFT3.TwistedABJMActualRelativeDeterminantLocalSourceResponse
/-! # Actual determinant-resolved strict principal directional derivatives

The previously established strict principal spectral boundary conditions
give an exhaustive *real* principal active Weyl enumeration near
the base. Each analytic original branch admits local continuation
and has locally constant discrete determinant label. Thus all true
determinant sector projectors and determinant moments inherit the
microscopic physical orbital source derivatives without derivatives
of the projectors themselves. The same complete signed result
holds for a jointly varying real topological source through its
exact relative chemical absorption with matched normalization.
No claim of unrestricted boundary regularity or large-N limit
interchange is made. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

set_option maxHeartbeats 600000 in
theorem strict_principal_full_det_inserted_directional_response
    {N k:ℕ}(hN:0<N)(hk:0<k){τ a:ℂ}(nt:τ≠0)(A:a^k=τ)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:strictPhysicalBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val))
    (v:Angles)(VB:∑b:Fin 4,v b=0)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑b:Fin 4,n b=2*(1-(g:ℤ)))(F:ℂ→ℂ):
    let Y:=phaseFugacity θ₀.val
    let H:=principalHalfFugacity θ₀.val
    let ny:=phaseFugacity_nonzero θ₀.val
    let B:=phaseFugacity_balanced θ₀.property
    let Q:=PrincipalActivePoint N k τ θ₀
    letI:Fintype Q:=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
    let h:=principalDirectionLogSource v
    HasDerivAt (fun t:ℝ=>principalDeterminantInsertedIndex g n Bn N k τ (principalAngleRealGerm θ₀ v t) a F)
      (∑q:Q,let z:=activeQuotientRepresentative ny B q
        F (actualRootNormalizedDet a z.val)*
          (rootRepresentativeWeight g n k τ Y H z.val*
            actualAllGenusOrbitalLogRate g n k Y H z.val (actualChemicalHolonomyDrift z.property h 0) h)) 0:=by
  dsimp only
  let Y:=phaseFugacity θ₀.val
  let H:=principalHalfFugacity θ₀.val
  let ny:=phaseFugacity_nonzero θ₀.val
  let B:=phaseFugacity_balanced θ₀.property
  let Q:=PrincipalActivePoint N k τ θ₀
  letI:Fintype Q:=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  let h:=principalDirectionLogSource v
  let z(q:Q):ActiveOriginalPoint N k τ Y:=activeQuotientRepresentative ny B q
  obtain ⟨G,G₀,Gs,GA,GE⟩:=general_strict_principal_smooth_original_enumeration hN hk nt θ₀ NR Ch No
  let Yt:=actualExponentialChemicalSource Y h
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  let Zt(q:Q)(t:ℂ):CoeffPoint N:=G q (Yt t)
  let Θ:=principalAngleRealGerm θ₀ v
  have Y0:Yt 0=Y:=actual_exponential_chemical_source_at_zero Y h
  have YD:∀b:Fin 4,HasDerivAt (fun t=>Yt t b) (Y b*h b) 0:=
    actual_exponential_chemical_source_derivative Y h
  have YDiff:HasDerivAt Yt (fun b=>Y b*h b) 0:=hasDerivAt_pi.mpr YD
  have Z0(q:Q):Zt q 0=(z q).val:=by unfold Zt;rw [Y0,G₀ q]
  have ZD(q:Q):DifferentiableAt ℂ (Zt q) 0:=by
    have E:DifferentiableAt ℂ (G q) (Yt 0):=by rw [Y0];exact (Gs q).differentiableAt (by norm_num)
    exact E.comp 0 YDiff.differentiableAt
  let w(q:Q)(i:CoeffIndex N):ℂ:=deriv (Zt q) 0 i/(z q).val i
  have ZV(q:Q)(i:CoeffIndex N):HasDerivAt (fun t=>Zt q t i) ((z q).val i*w q i) 0:=by
    have E:=(hasDerivAt_pi.mp (ZD q).hasDerivAt) i
    apply E.congr_deriv
    have nz:(z q).val i≠0:=by
      rcases i with i|j
      · exact (z q).property.1.2.2.1.1 i
      · exact (z q).property.1.2.2.1.2.1 j
    unfold w
    field_simp [nz]
  have ZA(q:Q):∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k τ (Yt t) (Zt q t):=by
    have T:Tendsto Yt (𝓝 0) (𝓝 Y):=by simpa only [Y0] using YDiff.continuousAt.tendsto
    exact (T.eventually (GA q)).mono (fun t E=>
      E (actual_exponential_chemical_source_balanced B (principal_direction_log_source_balanced VB) t))
  have ZS(q:Q):∀ᶠt:ℂ in 𝓝 0,solutions k τ (Yt t) (lowerTuple (Zt q t)) (upperTuple (Zt q t)):=
    (ZA q).mono fun t E=>E.1.2.2.2
  have Charge(q:Q):∀ᶠt:ℂ in 𝓝 0,actualRootNormalizedDet a (Zt q t)=actualRootNormalizedDet a (z q).val:=by
    have R0:configurationRegular (Yt 0) (lowerTuple (Zt q 0)) (upperTuple (Zt q 0)):=by
      rw [Y0,Z0 q]
      exact (z q).property.1.2.2.1
    have E:=actual_root_normalized_det_branch_constant (τt:=fun _=>τ) (αt:=fun _=>a) (Yt:=Yt) hk
      continuousAt_const (ZD q).continuousAt R0 (.of_forall fun _=>A)
      ((ZA q).mono fun t E=>E.1.2.2)
    exact E.mono fun t F=>by simpa only [Z0 q] using F
  let f(q:Q)(t:ℂ):ℂ:=F (actualRootNormalizedDet a (Zt q t))*
    rootRepresentativeWeight g n k τ (Yt t) (Ht t) (Zt q t)
  let D(q:Q):ℂ:=F (actualRootNormalizedDet a (z q).val)*
    (rootRepresentativeWeight g n k τ Y H (z q).val*
      actualAllGenusOrbitalLogRate g n k Y H (z q).val (actualChemicalHolonomyDrift (z q).property h 0) h)
  have FD(q:Q):HasDerivAt (f q) (D q) 0:=by
    have E:=actual_active_chemical_holonomy_orbital_response (u:=0) Y0 (Z0 q) (τt:=fun _=>τ) rfl ny
      (principal_half_fugacity_valid θ₀.property) YD (ZV q)
      (by simpa only [mul_zero] using hasDerivAt_const (0:ℂ) τ) (z q).property (ZS q) g n Bn
    apply (E.const_mul (F (actualRootNormalizedDet a (z q).val))).congr_of_eventuallyEq
    filter_upwards [Charge q] with t C
    change F (actualRootNormalizedDet a (Zt q t))*_=_
    rw [C]
  have RE(q:Q):HasDerivAt (fun t:ℝ=>f q (t:ℂ)) (D q) 0:=by
    have C:HasDerivAt (f q) (D q) ((0:ℝ):ℂ):=by simpa only [Complex.ofReal_zero] using FD q
    exact C.comp_ofReal
  have Sum:HasDerivAt (fun t:ℝ=>∑q:Q,f q (t:ℂ)) (∑q:Q,D q) 0:=
    HasDerivAt.fun_sum (u:=(univ:Finset Q)) (fun q _=>RE q)
  apply Sum.congr_of_eventuallyEq
  have Θc:ContinuousAt Θ 0:=principal_angle_real_germ_continuousAt θ₀ VB
  have ΘT:Tendsto Θ (𝓝 0) (𝓝 θ₀):=by simpa only [Θ,principal_angle_real_germ_at_zero] using Θc.tendsto
  filter_upwards [ΘT.eventually GE,principal_real_germ_fugacity_eventual θ₀ VB,
    principal_real_germ_half_lift_eventual θ₀ VB] with t Enum YE HE
  obtain ⟨I,R,Surj⟩:=Enum
  have bij:=principal_original_coefficient_enumeration_weyl_bijective (fun q:Q=>G q (phaseFugacity (Θ t).val)) R I Surj
  let X:=Quotient (activeWeylSetoid N k τ (phaseFugacity (Θ t).val))
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ
    (phaseFugacity_nonzero (Θ t).val) (phaseFugacity_balanced (Θ t).property))
  let e:Q≃X:=Equiv.ofBijective _ bij
  let w':X→ℂ:=physicalWeylOrbitalWeight g n Bn (phaseFugacity_nonzero (Θ t).val)
    (phaseFugacity_balanced (Θ t).property) (principalHalfFugacity (Θ t).val)
  let f':X→ℂ:=fun o=>F (actualNormalizedRelativeDet a o)*w' o
  unfold principalDeterminantInsertedIndex actualAllGenusInsertedIndex
  change (∑o:X,f' o)=∑q:Q,f q (t:ℂ)
  calc
    _=∑q:Q,f' (e q):=(Equiv.sum_comp e f').symm
    _=_:=by
      apply sum_congr rfl
      intro q _
      change F (actualRootNormalizedDet a (G q (phaseFugacity (Θ t).val)))*
        rootRepresentativeWeight g n k τ (phaseFugacity (Θ t).val) (principalHalfFugacity (Θ t).val)
          (G q (phaseFugacity (Θ t).val))=f q (t:ℂ)
      exact congrArg₂ (fun Y' H'=>F (actualRootNormalizedDet a (G q Y'))*
        rootRepresentativeWeight g n k τ Y' H' (G q Y')) YE HE

theorem strict_principal_joint_det_inserted_directional_response
    {N k:ℕ}(hN:0<N)(hk:0<k){τ a:ℂ}(nt:τ≠0)(A:a^k=τ)(θ:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ.val)
    (No:strictPhysicalBoundaryExcludedAtRank N k τ (phaseFugacity θ.val))
    (v:Angles)(VB:∑b:Fin 4,v b=0)(u:ℝ)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑b:Fin 4,n b=2*(1-(g:ℤ)))(F:ℂ→ℂ):
    let Y:=phaseFugacity θ.val
    let H:=principalHalfFugacity θ.val
    let ny:=phaseFugacity_nonzero θ.val
    let B:=phaseFugacity_balanced θ.property
    let Q:=PrincipalActivePoint N k τ θ
    letI:Fintype Q:=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
    let h:=principalDirectionLogSource (relativeEffectiveDirection k v u)
    HasDerivAt (fun t:ℝ=>principalDeterminantInsertedIndex g n Bn N k (τ*relativeUnitPhase (u*t))
      (principalAngleRealGerm θ v t) (a*relativeUnitPhase (t*(u/(k:ℝ)))) F)
      (∑q:Q,let z:=activeQuotientRepresentative ny B q
        F (actualRootNormalizedDet a z.val)*
          (rootRepresentativeWeight g n k τ Y H z.val*
            actualAllGenusOrbitalLogRate g n k Y H z.val (actualChemicalHolonomyDrift z.property h 0) h)) 0:=by
  have D:=strict_principal_full_det_inserted_directional_response hN hk nt A θ NR Ch No
    (relativeEffectiveDirection k v u) (relative_effective_direction_balance VB u) g n Bn F
  exact D.congr_of_eventuallyEq (relative_principal_joint_det_germ_identity hk θ v VB u g n Bn N τ a F)

#print axioms strict_principal_full_det_inserted_directional_response
#print axioms strict_principal_joint_det_inserted_directional_response
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
