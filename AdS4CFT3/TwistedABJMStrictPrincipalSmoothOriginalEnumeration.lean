import AdS4CFT3.TwistedABJMPrincipalGeneralStrictSpectrum
/-! # Complete principal active enumeration by smooth original Cartan germs

The existing strict physical boundary theorem establishes
local exhaustion of the symmetric quotient spectrum.
Here the enumerating maps are specifically the holomorphic
original ordered Cartan germs furnished by the actual
inverse root chart and active quotient implicit theorem.
On the fixed τ balanced chemical torus each branch is
active near the base. On the principal angle subtype their
true original Weyl classes are locally a bijection onto the
ENTIRE active original spectrum, under the actual radial,
finite chiral and strict quotient boundary exclusions.
This supplies the exact regularity/coverage premise needed
for local differentiation of the physical finite index. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

set_option maxHeartbeats 600000 in
theorem general_strict_principal_smooth_original_enumeration
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:strictPhysicalBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val)):
    let Y:=phaseFugacity θ₀.val
    let ny:=phaseFugacity_nonzero θ₀.val
    let B:=phaseFugacity_balanced θ₀.property
    let A:=PrincipalActivePoint N k τ θ₀
    ∃G:A→Flavors→CoeffPoint N,
      (∀a,G a Y=(activeQuotientRepresentative ny B a).val)∧
      (∀a,ContDiffAt ℂ 2 (G a) Y)∧
      (∀a,∀ᶠy in 𝓝 Y,balanced y→ActiveOriginalVacuum k τ y (G a y))∧
      (∀ᶠθ in 𝓝 θ₀,
        Function.Injective (fun a:A=>coefficientMap (G a (phaseFugacity θ.val)))∧
        (∀a:A,ActiveOriginalVacuum k τ (phaseFugacity θ.val) (G a (phaseFugacity θ.val)))∧
        (∀c∈principalActiveFinset N k τ θ,∃a:A,coefficientMap (G a (phaseFugacity θ.val))=c)):=by
  dsimp only
  let Y:=phaseFugacity θ₀.val
  let ny:=phaseFugacity_nonzero θ₀.val
  let B:=phaseFugacity_balanced θ₀.property
  let A:=PrincipalActivePoint N k τ θ₀
  letI:Finite A:=finite_active_quotient_spectrum N k τ Y
  let v(a:A):ActiveOriginalPoint N k τ Y:=activeQuotientRepresentative ny B a
  choose G G₀ Gs GA GU using fun a:A=>active_original_continuous_branch ny B (v a).val (v a).property
  refine ⟨G,G₀,Gs,GA,?_⟩
  let y:PrincipalAnglePoint→Flavors:=phaseFugacity∘Subtype.val
  let c(a:A)(θ:PrincipalAnglePoint):CoeffPoint N:=coefficientMap (G a (y θ))
  have yc:Continuous y:=phase_fugacity_continuous.comp continuous_subtype_val
  have yT:Tendsto y (𝓝 θ₀) (𝓝 Y):=yc.continuousAt.tendsto
  have c0(a:A):c a θ₀=a.val:=by
    change coefficientMap (G a Y)=a.val
    rw [G₀ a]
    exact activeQuotientRepresentative_spec ny B a
  have cc(a:A):ContinuousAt (c a) θ₀:=
    (coefficient_map_contDiff N).continuous.continuousAt.comp
      (ContinuousAt.comp' (f:=y) (Gs a).continuousAt yc.continuousAt)
  have J:∀ᶠθ in 𝓝 θ₀,∀a:A,ActiveOriginalVacuum k τ (y θ) (G a (y θ)):=by
    apply eventually_all.mpr
    intro a
    exact (yT.eventually (GA a)).mono (fun θ Vak=>Vak (phaseFugacity_balanced θ.property))
  have U(a:A):∀ᶠq:PrincipalAnglePoint×CoeffPoint N in 𝓝 (θ₀,a.val),
      quotientRows k τ (phaseFugacity q.1.val) q.2=0↔c a q.1=q.2:=by
    have C:Continuous (fun q:PrincipalAnglePoint×CoeffPoint N=>(y q.1,q.2)):=
      (yc.comp continuous_fst).prodMk continuous_snd
    have E:Tendsto (fun q:PrincipalAnglePoint×CoeffPoint N=>(y q.1,q.2))
        (𝓝 (θ₀,a.val)) (𝓝 (Y,coefficientMap (v a).val)):=by
      rw [activeQuotientRepresentative_spec ny B a]
      exact C.continuousAt.tendsto
    exact E.eventually (GU a)
  have inj:∀ᶠθ in 𝓝 θ₀,Function.Injective (fun a:A=>c a θ):=by
    have pair:∀ᶠθ in 𝓝 θ₀,∀a b:A,a≠b→c a θ≠c b θ:=by
      apply eventually_all.mpr
      intro a
      apply eventually_all.mpr
      intro b
      by_cases eq:a=b
      · exact .of_forall (fun _ h=>False.elim (h eq))
      · have D:ContinuousAt (fun θ:PrincipalAnglePoint=>c a θ-c b θ) θ₀:=(cc a).sub (cc b)
        have nonzero:c a θ₀-c b θ₀≠0:=by
          rw [c0 a,c0 b]
          exact sub_ne_zero.mpr (fun h=>eq (Subtype.ext h))
        exact (D.eventually_ne nonzero).mono (fun θ h _ eq=>h (sub_eq_zero.mpr eq))
    filter_upwards [pair] with θ h
    intro a b eq
    by_contra ne
    exact h a b ne eq
  have Surj:=general_strict_no_additional_orbit hN hk nt θ₀ NR Ch No c U
  exact inj.and (J.and Surj)

theorem principal_original_coefficient_enumeration_weyl_bijective
    {N k:ℕ}{τ:ℂ}{θ:PrincipalAnglePoint}{A:Type*}(G:A→CoeffPoint N)
    (V:∀a:A,ActiveOriginalVacuum k τ (phaseFugacity θ.val) (G a))
    (I:Function.Injective (fun a=>coefficientMap (G a)))
    (S:∀c∈principalActiveFinset N k τ θ,∃a:A,coefficientMap (G a)=c):
    Function.Bijective (fun a:A=>Quotient.mk (activeWeylSetoid N k τ (phaseFugacity θ.val))
      (⟨G a,V a⟩:ActiveOriginalPoint N k τ (phaseFugacity θ.val))):=by
  refine ⟨?_,?_⟩
  · intro a b E
    apply I
    exact Quotient.exact E
  · intro q
    let o:=q.out
    let c':CoeffPoint N:=coefficientMap o.val
    have M:c'∈principalActiveFinset N k τ θ:=mem_principalActiveFinset.mpr
      (activeOriginal_to_quotient (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property) o)
    obtain ⟨a,E⟩:=S c' M
    refine ⟨a,?_⟩
    have H:(Quotient.mk (activeWeylSetoid N k τ (phaseFugacity θ.val))
      (⟨G a,V a⟩:ActiveOriginalPoint N k τ (phaseFugacity θ.val)))=Quotient.mk _ o:=Quotient.sound E
    exact H.trans (Quotient.out_eq' q)

#print axioms general_strict_principal_smooth_original_enumeration
#print axioms principal_original_coefficient_enumeration_weyl_bijective
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
