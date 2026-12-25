import AdS4CFT3.TwistedABJMStrictPrincipalSmoothOriginalEnumeration
import AdS4CFT3.TwistedABJMPrincipalPhysicalDirectionalSource
import Mathlib.Analysis.Complex.RealDeriv
/-! # Actual full physical index directional derivative under strict boundaries

At fixed positive level and rank, fixed nonzero τ, an
integer-independent nonresonant principal chamber point
with genuine finite chiral and strict quotient boundary
exclusions has the complete active structure needed for a
real chemical derivative. The verified strict spectrum
exhaustion and analytic ordered-root branch theorem provide
a bijection to the full active Weyl spectrum near the base.

For any zero-sum real angle direction v, use h=2π i v, and
differentiate each true original orbital term using the
microscopic Cartan drift Jw=b, actual unsquared determinant,
both vector Weyl products and all physical Ramond products.
The sum of those exact derivatives is the derivative of
the complete **signed** physical index. The source is
restricted to the real physical principal germ, so the
strict boundary theorem need not be upgraded to an
unproved global complex-parameter compactness assertion.
No claim that the boundary exclusions hold automatically. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

theorem strict_principal_full_index_directional_response
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:strictPhysicalBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val))
    (v:Angles)(VB:∑a:Fin 4,v a=0)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let Y:=phaseFugacity θ₀.val
    let H:=principalHalfFugacity θ₀.val
    let ny:=phaseFugacity_nonzero θ₀.val
    let B:=phaseFugacity_balanced θ₀.property
    let A:=PrincipalActivePoint N k τ θ₀
    letI:Fintype A:=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
    let h:=principalDirectionLogSource v
    HasDerivAt (fun t:ℝ=>principalActiveIndex g n N k τ (principalAngleRealGerm θ₀ v t))
      (∑a:A,let z:=activeQuotientRepresentative ny B a
        rootRepresentativeWeight g n k τ Y H z.val*
          actualAllGenusOrbitalLogRate g n k Y H z.val (actualChemicalHolonomyDrift z.property h 0) h) 0:=by
  dsimp only
  let Y:=phaseFugacity θ₀.val
  let H:=principalHalfFugacity θ₀.val
  let ny:=phaseFugacity_nonzero θ₀.val
  let B:=phaseFugacity_balanced θ₀.property
  let A:=PrincipalActivePoint N k τ θ₀
  letI:Fintype A:=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  let h:=principalDirectionLogSource v
  let z(a:A):ActiveOriginalPoint N k τ Y:=activeQuotientRepresentative ny B a
  obtain ⟨G,G₀,Gs,GA,GE⟩:=general_strict_principal_smooth_original_enumeration hN hk nt θ₀ NR Ch No
  let Yt:=actualExponentialChemicalSource Y h
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  let Zt(a:A)(t:ℂ):CoeffPoint N:=G a (Yt t)
  let Θ:=principalAngleRealGerm θ₀ v
  have Y0:Yt 0=Y:=actual_exponential_chemical_source_at_zero Y h
  have YD:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0:=
    actual_exponential_chemical_source_derivative Y h
  have YDiff:HasDerivAt Yt (fun a=>Y a*h a) 0:=hasDerivAt_pi.mpr YD
  have Z0(a:A):Zt a 0=(z a).val:=by unfold Zt;rw [Y0,G₀ a]
  have ZD(a:A):DifferentiableAt ℂ (Zt a) 0:=by
    have F:DifferentiableAt ℂ (G a) (Yt 0):=by rw [Y0];exact (Gs a).differentiableAt (by norm_num)
    exact F.comp 0 YDiff.differentiableAt
  let w(a:A)(i:CoeffIndex N):ℂ:=deriv (Zt a) 0 i/(z a).val i
  have ZV(a:A)(i:CoeffIndex N):HasDerivAt (fun t=>Zt a t i) ((z a).val i*w a i) 0:=by
    have F:=(hasDerivAt_pi.mp (ZD a).hasDerivAt) i
    apply F.congr_deriv
    have nz:(z a).val i≠0:=by
      rcases i with i|j
      · exact (z a).property.1.2.2.1.1 i
      · exact (z a).property.1.2.2.1.2.1 j
    unfold w
    field_simp [nz]
  have ZS(a:A):∀ᶠt:ℂ in 𝓝 0,solutions k τ (Yt t) (lowerTuple (Zt a t)) (upperTuple (Zt a t)):=by
    have T:Tendsto Yt (𝓝 0) (𝓝 Y):=by simpa only [Y0] using YDiff.continuousAt.tendsto
    exact (T.eventually (GA a)).mono (fun t E=>
      (E (actual_exponential_chemical_source_balanced B (principal_direction_log_source_balanced VB) t)).1.2.2.2)
  let f(a:A)(t:ℂ):ℂ:=rootRepresentativeWeight g n k τ (Yt t) (Ht t) (Zt a t)
  let D(a:A):ℂ:=rootRepresentativeWeight g n k τ Y H (z a).val*
    actualAllGenusOrbitalLogRate g n k Y H (z a).val (actualChemicalHolonomyDrift (z a).property h 0) h
  have FD(a:A):HasDerivAt (f a) (D a) 0:=
    actual_active_chemical_holonomy_orbital_response Y0 (Z0 a) (τt:=fun _=>τ) rfl ny
      (principal_half_fugacity_valid θ₀.property) YD (ZV a)
      (by simpa only [mul_zero] using hasDerivAt_const (0:ℂ) τ) (z a).property (ZS a) g n Bn
  have RE(a:A):HasDerivAt (fun t:ℝ=>f a (t:ℂ)) (D a) 0:=by
    have C:HasDerivAt (f a) (D a) ((0:ℝ):ℂ):=by simpa only [Complex.ofReal_zero] using FD a
    exact C.comp_ofReal
  have Sum:HasDerivAt (fun t:ℝ=>∑a:A,f a (t:ℂ)) (∑a:A,D a) 0:=HasDerivAt.fun_sum (u:=(univ:Finset A)) (fun a _=>RE a)
  apply Sum.congr_of_eventuallyEq
  have Θc:ContinuousAt Θ 0:=principal_angle_real_germ_continuousAt θ₀ VB
  have ΘT:Tendsto Θ (𝓝 0) (𝓝 θ₀):=by
    simpa only [Θ,principal_angle_real_germ_at_zero] using Θc.tendsto
  filter_upwards [ΘT.eventually GE,principal_real_germ_fugacity_eventual θ₀ VB,
    principal_real_germ_half_lift_eventual θ₀ VB] with t Enum YE HE
  obtain ⟨I,R,Surj⟩:=Enum
  have bij:=principal_original_coefficient_enumeration_weyl_bijective (fun a:A=>G a (phaseFugacity (Θ t).val)) R I Surj
  let Q:=Quotient (activeWeylSetoid N k τ (phaseFugacity (Θ t).val))
  letI:Fintype Q:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ
    (phaseFugacity_nonzero (Θ t).val) (phaseFugacity_balanced (Θ t).property))
  let e:A≃Q:=Equiv.ofBijective _ bij
  let F:Q→ℂ:=physicalWeylOrbitalWeight g n Bn (phaseFugacity_nonzero (Θ t).val)
    (phaseFugacity_balanced (Θ t).property) (principalHalfFugacity (Θ t).val)
  rw [principal_active_index_is_original g n Bn N k τ]
  unfold originalActiveAllGenusIndex
  change (∑q:Q,F q)=∑a:A,f a (t:ℂ)
  calc
    _=∑a:A,F (e a):=(Equiv.sum_comp e F).symm
    _=_:=by
      apply sum_congr rfl
      intro a _
      change rootRepresentativeWeight g n k τ (phaseFugacity (Θ t).val) (principalHalfFugacity (Θ t).val)
        (G a (phaseFugacity (Θ t).val))=f a (t:ℂ)
      exact congrArg₂ (fun Y' H'=>rootRepresentativeWeight g n k τ Y' H' (G a Y')) YE HE

#print axioms strict_principal_full_index_directional_response
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
