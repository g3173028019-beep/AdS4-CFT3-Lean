import AdS4CFT3.TwistedABJMActiveOriginalContinuation
import AdS4CFT3.TwistedABJMPrincipalActiveFiniteSum
/-! # The actual orbital term along each persistent physical branch
On the positive-principal chemical-angle subtype, an active base
quotient point has a smooth locally realized ordered-root branch.
Original active Weyl orbit weights tend to the actual base weight
along that branch, for every genus and balanced integral twist.
There is no sphere exception here because the base gauge factor is
nonzero. This is convergence of complex weights, not solely norms. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N:ℕ}

theorem principal_active_branch_weight_limit(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))){k:ℕ}{τ:ℂ}(θ:PrincipalAnglePoint)
    (a:PrincipalActivePoint N k τ θ):
    ∃G:PrincipalAnglePoint→CoeffPoint N,G θ=a.val∧ContinuousAt G θ∧
      (∀ᶠp in 𝓝 θ,G p∈principalActiveFinset N k τ p)∧
      Tendsto (fun p=>principalCoefficientWeight g n N k τ p (G p)) (𝓝 θ)
        (𝓝 (principalCoefficientWeight g n N k τ θ a.val))∧
      (∀ᶠq:PrincipalAnglePoint×CoeffPoint N in 𝓝 (θ,a.val),
        quotientRows k τ (phaseFugacity q.1.val) q.2=0↔G q.1=q.2):=by
  let Y:=phaseFugacity θ.val
  let ny:=phaseFugacity_nonzero θ.val
  let B:=phaseFugacity_balanced θ.property
  let v:=activeQuotientRepresentative ny B a
  have E:coefficientMap v.val=a.val:=activeQuotientRepresentative_spec ny B a
  obtain ⟨R,R0,Rs,RA,RU⟩:=active_original_continuous_branch ny B v.val v.property
  let y:PrincipalAnglePoint→Flavors:=phaseFugacity∘Subtype.val
  have Yc:Continuous y:=phase_fugacity_continuous.comp continuous_subtype_val
  have YT:Tendsto y (𝓝 θ) (𝓝 Y):=Yc.continuousAt.tendsto
  let z:=R∘y
  have z0:z θ=v.val:=R0
  have Rc:ContinuousAt R (y θ):=Rs.continuousAt
  have zc:ContinuousAt z θ:=ContinuousAt.comp' (f:=y) Rc (Yc.continuousAt (x:=θ))
  let G:=coefficientMap∘z
  have G0:G θ=a.val:=(congrArg coefficientMap z0).trans E
  have Gc:ContinuousAt G θ:=(coefficient_map_contDiff N).continuous.continuousAt.comp zc
  have A:∀ᶠp in 𝓝 θ,ActiveOriginalVacuum k τ (phaseFugacity p.val) (z p):=
    (YT.eventually RA).mono (fun p H=>H (phaseFugacity_balanced p.property))
  have Mem:∀ᶠp in 𝓝 θ,G p∈principalActiveFinset N k τ p:=A.mono (fun p H=>
    mem_principalActiveFinset.mpr (activeOriginal_to_quotient (phaseFugacity_nonzero p.val)
      (phaseFugacity_balanced p.property) (⟨z p,H⟩:ActiveOriginalPoint N k τ (phaseFugacity p.val))))
  have ZT:Tendsto z (𝓝 θ) (𝓝 v.val):=by simpa only [z0] using zc.tendsto
  have V:=v.property.1
  have W:=actual_principal_all_genus_limit g n Bn k τ Subtype.val z
    (fun p=>chosenLowerGaugeLift (z p)) (fun p=>chosenUpperGaugeLift (z p))
    θ.val v.val (chosenLowerGaugeLift v.val) (chosenUpperGaugeLift v.val)
    θ.property continuous_subtype_val.continuousAt.tendsto ZT
    (chosenLowerGaugeLift_square v.val) (chosenUpperGaugeLift_square v.val)
    V.2.2.1.1 V.2.2.1.2.1 (fun i j=>regular_homogeneous_edge (V.2.2.1.1 i) (V.2.2.1.2.2 i j))
    (Or.inl (by rw [←original_gauge_factor_quotient ny B V.1 V.2.1 V.2.2.1 V.2.2.2]
                exact active_physicalGaugeFactor_nonzero v.property))
    (.of_forall (fun p=>p.property)) (A.mono (fun _ h=>h.1.2.2.2))
    (A.mono (fun _ h=>h.1.2.2.1)) (A.mono (fun _ h=>⟨h.1.1,h.1.2.1⟩))
    (.of_forall (fun p=>⟨chosenLowerGaugeLift_square (z p),chosenUpperGaugeLift_square (z p)⟩))
  have EqLimit:extendedAllGenusLiftedTerm g n k τ Y (principalHalfFugacity θ.val) v.val
      (chosenLowerGaugeLift v.val) (chosenUpperGaugeLift v.val)=
      principalCoefficientWeight g n N k τ θ a.val:=by
    rw [←E,principalCoefficientWeight_eq_original g n Bn θ v.property]
    unfold rootRepresentativeWeight extendedAllGenusLiftedTerm actualAllGenusLiftedTerm
    rw [original_gauge_factor_quotient ny B V.1 V.2.1 V.2.2.1 V.2.2.2]
  have Wc:Tendsto (fun p=>principalCoefficientWeight g n N k τ p (G p)) (𝓝 θ)
      (𝓝 (principalCoefficientWeight g n N k τ θ a.val)):=by
    rw [←EqLimit]
    exact W.congr' (A.mono (fun p h=>(principalCoefficientWeight_eq_original g n Bn p h).symm))
  have Uc:Continuous (fun q:PrincipalAnglePoint×CoeffPoint N=>(y q.1,q.2)):=
    (Yc.comp continuous_fst).prodMk continuous_snd
  have UT:Tendsto (fun q:PrincipalAnglePoint×CoeffPoint N=>(y q.1,q.2)) (𝓝 (θ,a.val))
      (𝓝 (Y,coefficientMap v.val)):=by
    rw [E]
    change Tendsto _ (𝓝 (θ,a.val)) (𝓝 ((fun q:PrincipalAnglePoint×CoeffPoint N=>(y q.1,q.2)) (θ,a.val)))
    exact Uc.continuousAt.tendsto
  exact ⟨G,G0,Gc,Mem,Wc,UT.eventually RU⟩

#print axioms principal_active_branch_weight_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
