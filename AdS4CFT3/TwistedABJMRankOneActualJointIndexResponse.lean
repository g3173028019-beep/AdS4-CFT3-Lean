import AdS4CFT3.TwistedABJMRankOneJointActiveSpectrum
/-! # Complete abelian joint chemical/topological index response

For rank one at a saturated base with k² actual regular
active roots, the proven local joint spectrum exhaustion
removes every extra branch-enumeration assumption from the
actual full finite signed index derivative. With arbitrary
balanced chemical log direction h and arbitrary topological
log source u, propagate each real original root along its
actual analytic germ, then use the checked J-determined
physical full orbital response and exact sum over the full
Weyl spectrum. The generic principal finite-order τ
condition realizes saturation as a previously verified
physical theorem, so this genuinely gives the complete
local complex response on that family, not merely a
conditional selected branch derivative. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneActiveOriginalFinite(ny:∀a,Y a≠0)(B:balanced Y):Finite (ActiveOriginalPoint 1 k τ Y):=by
  letI:Finite (ActiveQuotientPoint 1 k τ Y):=finite_active_quotient_spectrum 1 k τ Y
  exact Finite.of_injective _ (rank_one_active_original_to_quotient_bijective ny B).1

def rankOnePhysicalJointSourceIndex
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))) (k:ℕ)(τ:ℂ)
    (ny:∀a,Y a≠0)(B:balanced Y)(H h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(t:ℂ):ℂ:=
  originalActiveAllGenusIndex g n Bn 1 k (actualExponentialTopologicalSource τ u t)
    (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced B HB t)
    (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t)

theorem rank_one_saturated_full_physical_joint_source_response
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (C:Nat.card (ActiveOriginalPoint 1 k τ Y)=k^2)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let A:=ActiveOriginalPoint 1 k τ Y
    letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
    HasDerivAt (rankOnePhysicalJointSourceIndex g n Bn k τ ny B H h HB u)
      (∑a:A,rootRepresentativeWeight g n k τ Y H a.val*
        actualAllGenusOrbitalLogRate g n k Y H a.val (actualChemicalHolonomyDrift a.property h u) h) 0:=by
  dsimp only
  let A:=ActiveOriginalPoint 1 k τ Y
  letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
  obtain ⟨G,G₀,Gs,Enum⟩:=rank_one_joint_active_local_spectrum hk nt ny B C
  let Yt:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  let p(t:ℂ):JointFlavorHolonomyParam:=(Yt t,τt t)
  let zt(a:A)(t:ℂ):CoeffPoint 1:=G a (p t)
  have Y0:Yt 0=Y:=actual_exponential_chemical_source_at_zero Y h
  have τ0:τt 0=τ:=actual_exponential_topological_source_at_zero τ u
  have p0:p 0=(Y,τ):=by simp only [p,Y0,τ0]
  have Z0(a:A):zt a 0=a.val:=by change G a (p 0)=a.val;rw [p0,G₀ a]
  have YD:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0:=actual_exponential_chemical_source_derivative Y h
  have UD:HasDerivAt τt (τ*u) 0:=actual_exponential_topological_source_derivative τ u
  have YDiff:HasDerivAt Yt (fun a=>Y a*h a) 0:=hasDerivAt_pi.mpr YD
  have pd:HasDerivAt p ((fun a=>Y a*h a),τ*u) 0:=YDiff.prodMk UD
  have zd(a:A):DifferentiableAt ℂ (zt a) 0:=by
    have gd:DifferentiableAt ℂ (G a) (p 0):=by rw [p0];exact (Gs a).differentiableAt (by norm_num)
    exact gd.comp 0 pd.differentiableAt
  let w(a:A)(i:CoeffIndex 1):ℂ:=deriv (zt a) 0 i/a.val i
  have V(a:A)(i:CoeffIndex 1):HasDerivAt (fun t=>zt a t i) (a.val i*w a i) 0:=by
    have F:=(hasDerivAt_pi.mp (zd a).hasDerivAt) i
    apply F.congr_deriv
    have nz:a.val i≠0:=by
      rcases i with i|j
      · exact a.property.1.2.2.1.1 i
      · exact a.property.1.2.2.1.2.1 j
    unfold w
    field_simp [nz]
  have pt:Tendsto p (𝓝 0) (𝓝 (Y,τ)):=by simpa only [p0] using pd.continuousAt.tendsto
  have BY(t:ℂ):balanced (Yt t):=actual_exponential_chemical_source_balanced B HB t
  have NY(t:ℂ):∀a,Yt t a≠0:=actual_exponential_chemical_source_nonzero ny t
  have E:∀ᶠt:ℂ in 𝓝 0,∃R:∀a:A,ActiveOriginalVacuum k (τt t) (Yt t) (zt a t),
      Function.Bijective (fun a:A=>Quotient.mk (activeWeylSetoid 1 k (τt t) (Yt t))
        (⟨zt a t,R a⟩:ActiveOriginalPoint 1 k (τt t) (Yt t))):=
    (pt.eventually Enum).mono (fun t E=>by
      obtain ⟨I,R⟩:=E (BY t)
      exact ⟨R,rank_one_saturated_injective_active_family_bijective hk
        (mul_ne_zero nt (Complex.exp_ne_zero _)) (NY t) (BY t) C (zt · t) I R⟩)
  exact (actual_complete_local_index_source_response Y0 τ0 L NY BY YD UD (fun a:A=>a.val) w zt Z0 V
    (fun a=>a.property) E g n Bn).2

theorem rank_one_generic_principal_joint_source_response
    {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ){r:ℕ}
    (hk:0<k)(hr:0<r)(T:τ^r=1)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let Y:=phaseFugacity θ
    let H:=principalHalfFugacity θ
    let ny:=phaseFugacity_nonzero θ
    let B:=phaseFugacity_balanced P
    let A:=ActiveOriginalPoint 1 k τ Y
    letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
    HasDerivAt (rankOnePhysicalJointSourceIndex g n Bn k τ ny B H h HB u)
      (∑a:A,rootRepresentativeWeight g n k τ Y H a.val*
        actualAllGenusOrbitalLogRate g n k Y H a.val (actualChemicalHolonomyDrift a.property h u) h) 0:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow hr.ne'] at T;exact zero_ne_one T
  exact rank_one_saturated_full_physical_joint_source_response hk nt (phaseFugacity_nonzero θ)
    (phaseFugacity_balanced P) (principal_half_fugacity_valid P)
    (rank_one_generic_principal_original_count P I hk hr T) h HB u g n Bn

#print axioms rank_one_saturated_full_physical_joint_source_response
#print axioms rank_one_generic_principal_joint_source_response
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
