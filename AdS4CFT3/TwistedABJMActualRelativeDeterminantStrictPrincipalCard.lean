import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorLocalCard
import AdS4CFT3.TwistedABJMActualRelativeDeterminantPrincipalSource
/-! # Physical strict-principal sector populations are locally constant

The exact true regular-spectrum enumeration in the strict
principal real germ counts every original active Weyl orbit.
Its locally constant determinant charge gives a locally
constant actual population of every determinant sector.
Relative topology absorption preserves these populations
orbit by orbit with matched normalization. This does not assert
constancy on paths crossing a chiral, Weyl, escape or other
boundary excluded by the genuine strict spectrum theorem.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N k:ℕ}{τ c:ℂ}{Y:Flavors}

theorem actual_det_sector_card_relative_transport(nc:c≠0)(ny:∀b,Y b≠0)(a ρ:ℂ):
    Nat.card (ActualRelativeDeterminantSector N k (relativeTopologicalHolonomy k c τ)
      (relativeTopologicalFlavor c Y) (a/c) ρ)=
      Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ):=by
  let e:=relativeTopologicalOrbitEquiv (N:=N) (k:=k) (τ:=τ) nc ny
  let E:(ActualRelativeDeterminantSector N k τ Y a ρ)≃
    (ActualRelativeDeterminantSector N k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y) (a/c) ρ):=
    e.subtypeEquiv (fun o=>by
      change (actualNormalizedRelativeDet a o=ρ)↔(actualNormalizedRelativeDet (a/c) (e o)=ρ)
      rw [show actualNormalizedRelativeDet (a/c) (e o)=actualNormalizedRelativeDet a o from
        actual_normalized_relative_det_rescaling nc ny a o])
  exact (Nat.card_congr E).symm

theorem strict_principal_det_sector_population_germ_constant
    (hN:0<N)(hk:0<k){τ a:ℂ}(nt:τ≠0)(A:a^k=τ)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:strictPhysicalBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val))
    (v:Angles)(VB:∑b:Fin 4,v b=0)(ρ:ℂ):
    ∀ᶠt:ℝ in 𝓝 0,Nat.card (ActualRelativeDeterminantSector N k τ (phaseFugacity (principalAngleRealGerm θ₀ v t).val) a ρ)=
      Nat.card (ActualRelativeDeterminantSector N k τ (phaseFugacity θ₀.val) a ρ):=by
  let Q:=PrincipalActivePoint N k τ θ₀
  let Y:=phaseFugacity θ₀.val
  letI:Fintype Q:=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  obtain ⟨G,G₀,Gs,GA,GE⟩:=general_strict_principal_smooth_original_enumeration hN hk nt θ₀ NR Ch No
  let Θ:=principalAngleRealGerm θ₀ v
  let Yt(t:ℝ):Flavors:=phaseFugacity (Θ t).val
  let Zt(q:Q)(t:ℝ):CoeffPoint N:=G q (Yt t)
  have Θ0:Θ 0=θ₀:=principal_angle_real_germ_at_zero θ₀ v
  have Y0:Yt 0=Y:=by unfold Yt;rw [Θ0]
  have Θc:ContinuousAt Θ 0:=principal_angle_real_germ_continuousAt θ₀ VB
  have Yc:ContinuousAt Yt 0:=((phase_fugacity_continuous.comp continuous_subtype_val).continuousAt).comp Θc
  have Zc(q:Q):ContinuousAt (Zt q) 0:=by
    have E:ContinuousAt (G q) (Yt 0):=by
      rw [Y0]
      exact (Gs q).continuousAt
    exact E.comp Yc
  have ΘT:Tendsto Θ (𝓝 0) (𝓝 θ₀):=by simpa only [Θ0] using Θc.tendsto
  have Enum:∀ᶠt:ℝ in 𝓝 0,∃E:∀q:Q,ActiveOriginalVacuum k τ (Yt t) (Zt q t),
      Function.Bijective (fun q:Q=>(Quotient.mk (activeWeylSetoid N k τ (Yt t))
        (⟨Zt q t,E q⟩:ActiveOriginalPoint N k τ (Yt t)))):=by
    filter_upwards [ΘT.eventually GE] with t E
    obtain ⟨I,R,Surj⟩:=E
    exact ⟨R,principal_original_coefficient_enumeration_weyl_bijective (fun q:Q=>G q (phaseFugacity (Θ t).val)) R I Surj⟩
  have C:=actual_relative_determinant_sector_card_germ_constant (τt:=fun _=>τ) (Yt:=Yt) (αt:=fun _=>a)
    (t₀:=(0:ℝ)) hk Zt Zc continuousAt_const (.of_forall fun _=>A) Enum ρ
  unfold Yt at C
  rw [Θ0] at C
  exact C

#print axioms actual_det_sector_card_relative_transport
#print axioms strict_principal_det_sector_population_germ_constant
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
