import AdS4CFT3.D4FluxLensPhysicalTTCompletion
import AdS4CFT3.D4FluxRaritaHopfFischerRank
import AdS4CFT3.D4FluxRaritaHopfOrdinaryMultiplicity

/-! # Exact multiplicity of the actual complete lens TT eigenspaces

The polynomial-to-Hilbert map is injective in both branches:
full angular support prevents a nonzero continuous mode from
being erased by the L² quotient, and homogeneous restriction
already recovers the unique Cartesian kernel coefficient.
Thus the Hilbert eigenspace rank is exactly the independently
computed refined polynomial null-kernel rank. The ordinary
charge multiplicity is an explicit difference of homogeneous
monomial counts, and the three-term Fischer subtraction gives
the closed refined rank at every nonzero degree. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualLensPhysicalMultiplicity
open D4FluxRaritaActualPolynomialOps (actual)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaChiralKernelRank (CM_mem)
open D4FluxRaritaActualTowerRank (Kernel valueMap valueMap_inj)
open D4FluxRaritaActualTowerPhysicalResidual (coefficients positiveMap positiveMap_inj)
open D4FluxOrdinarySphereContinuousCore (Fun evF N N_eval N_at evF_apply)
open D4FluxOrdinarySphereHilbertCore (project Index)
open D4FluxOrdinarySmoothSpectralResolution (poly_support normal_support project_inj_supported)
open D4FluxOrdinaryPolynomialOrbit (atPoint at_evF)
open D4FluxWeakTTPhysicalTowerSpan (negativeRep positiveRep negative_apply positive_apply)
open D4FluxWeakTTActualHilbertReduction (hEquiv BV)
open D4FluxRaritaHopfPhysicalTower (K cartKernel cartKernel_inj)
open D4FluxRaritaHopfChargeKernelRank (NM mapT)
open D4FluxRaritaHopfOrdinaryMultiplicity (Allowed rank_zero rank_succ)
open D4FluxRaritaHopfFischerRank (refined_rank)
open D4FluxLensPhysicalTTCompletion
open D4FluxLensProjectedPhysicalKernel (admissible)
open D4FluxRaritaWeylCliffordAlgebra (slash Axis)

theorem negative_injective (p:ℕ) (b:Bool):Function.Injective (negativeRep p b):=by
  intro u v H
  apply valueMap_inj p b
  funext n a
  have E:project b (evF (coefficients p b u a))=project b (evF (coefficients p b v a)):=
    congrFun (congrArg hEquiv H) a
  have hu:=poly_support b _ ((CM_mem grading b _ _).mp (u.1 a).2).2
  have hv:=poly_support b _ ((CM_mem grading b _ _).mp (v.1 a).2).2
  have Z:=project_inj_supported b hu hv E
  have Q:=congrArg (fun f:Fun=>atPoint f n) Z
  rw [at_evF,at_evF] at Q
  exact Q

theorem positive_injective (p:ℕ) (b:Bool):Function.Injective (positiveRep p b):=by
  intro u v H
  apply positiveMap_inj p b
  funext n a
  have E:project b (evF (slash actual (coefficients p (!b) u a)))=
      project b (evF (slash actual (coefficients p (!b) v a))):=
    congrFun (congrArg hEquiv H) a
  rw [←N_eval,←N_eval] at E
  have hu:=normal_support b _ ((CM_mem grading (!b) _ _).mp (u.1 a).2).2
  have hv:=normal_support b _ ((CM_mem grading (!b) _ _).mp (v.1 a).2).2
  have Z:=project_inj_supported b hu hv E
  have Q:=congrArg (fun f:Fun=>atPoint f n) Z
  change atPoint (N (evF (coefficients p (!b) u a))) n=
    atPoint (N (evF (coefficients p (!b) v a))) n at Q
  rw [show atPoint (N (evF (coefficients p (!b) u a))) n=
    D4FluxAmbientSphereCliffordSplit.normal D4FluxRaritaPolynomialFieldJets.G
      (D4FluxRaritaHomogeneousSphereRestriction.complexify n.1)
      (atPoint (evF (coefficients p (!b) u a)) n) from N_at _ _,
    show atPoint (N (evF (coefficients p (!b) v a))) n=
    D4FluxAmbientSphereCliffordSplit.normal D4FluxRaritaPolynomialFieldJets.G
      (D4FluxRaritaHomogeneousSphereRestriction.complexify n.1)
      (atPoint (evF (coefficients p (!b) v a)) n) from N_at _ _,
    at_evF,at_evF] at Q
  exact Q

theorem negative_rank (k:ℕ) (m:ℤ) (p:ℕ) (b:Bool):
    Module.finrank ℂ (lensMode k m b (p,false))=
      Module.finrank ℂ (K (admissible k m) b p):=by
  change Module.finrank ℂ (LinearMap.range (negativeLens k m p b))=_
  exact LinearMap.finrank_range_of_inj ((negative_injective p b).comp (cartKernel_inj _ b p))
theorem positive_rank (k:ℕ) (m:ℤ) (p:ℕ) (b:Bool):
    Module.finrank ℂ (lensMode k m b (p,true))=
      Module.finrank ℂ (K (admissible k m) (!b) p):=by
  change Module.finrank ℂ (LinearMap.range (positiveLens k m p b))=_
  exact LinearMap.finrank_range_of_inj ((positive_injective p b).comp (cartKernel_inj _ (!b) p))

/-- Count the actual degree-p ordinary monogenic charge sector via
the verified finite chiral monomial sets. -/
def ordinaryCount (P:ℤ→Prop) [DecidablePred P] (b:Bool) (p:ℕ):ℕ:=
  if p=0 then Fintype.card (Allowed P b 0)
  else Fintype.card (Allowed P b p)-Fintype.card (Allowed P (!b) (p-1))
theorem ordinary_count (P:ℤ→Prop) [DecidablePred P] (b:Bool) (p:ℕ):
    Module.finrank ℂ (NM P b (p:ℂ))=ordinaryCount P b p:=by
  cases p with
  | zero=>rw [Nat.cast_zero];simpa [ordinaryCount] using rank_zero P b
  | succ p=>
    have H:=rank_succ P b p
    rw [ordinaryCount,if_neg (Nat.succ_ne_zero p),Nat.succ_sub_one]
    omega

def transverseCount (P:ℤ→Prop) [DecidablePred P] (b:Bool) (p:ℕ):ℕ:=
  4*ordinaryCount (fun q=>P (q+1)) b p+4*ordinaryCount (fun q=>P (q+(-1))) b p-
    (ordinaryCount P b (p+1)+ordinaryCount P (!b) p+ordinaryCount P b (p-1))
theorem kernel_count (P:ℤ→Prop) [DecidablePred P] (b:Bool) (p:ℕ) (hp:0<p):
    Module.finrank ℂ (K P b p)=transverseCount P b p:=by
  have plus:((p+1:ℕ):ℂ)=(p:ℂ)+1:=by push_cast;rfl
  have minus:((p-1:ℕ):ℂ)=(p:ℂ)-1:=by push_cast [show 1≤p by omega];rfl
  haveI:FiniteDimensional ℂ (NM P b ((p:ℂ)+1)):=by rw [←plus];infer_instance
  haveI:FiniteDimensional ℂ (NM P b ((p:ℂ)-1)):=by rw [←minus];infer_instance
  have R:=refined_rank P b p
  have H1:Module.finrank ℂ (NM P b ((p:ℂ)+1))=ordinaryCount P b (p+1):=by
    rw [←plus];exact ordinary_count P b (p+1)
  have H2:Module.finrank ℂ (NM P b ((p:ℂ)-1))=ordinaryCount P b (p-1):=by
    rw [←minus];exact ordinary_count P b (p-1)
  rw [H1,H2] at R
  simp only [ordinary_count] at R
  unfold transverseCount
  exact Nat.eq_sub_of_add_eq R

theorem actual_negative_count {k p:ℕ} (hk:0<k) (hp:0<p) (m:ℤ) (b:Bool):
    Module.finrank ℂ ↥(BV b (p,false)⊓lensTT k m b)=
      transverseCount (admissible k m) b p:=by
  rw [exact_lens_layer hk,negative_rank,kernel_count _ _ _ hp]
theorem actual_positive_count {k p:ℕ} (hk:0<k) (hp:0<p) (m:ℤ) (b:Bool):
    Module.finrank ℂ ↥(BV b (p,true)⊓lensTT k m b)=
      transverseCount (admissible k m) (!b) p:=by
  rw [exact_lens_layer hk,positive_rank,kernel_count _ _ _ hp]
end D4FluxActualLensPhysicalMultiplicity
#print axioms AdS4CFT3.D4FluxActualLensPhysicalMultiplicity.actual_negative_count
#print axioms AdS4CFT3.D4FluxActualLensPhysicalMultiplicity.actual_positive_count
