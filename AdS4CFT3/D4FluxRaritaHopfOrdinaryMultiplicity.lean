import AdS4CFT3.D4FluxRaritaHopfChargeKernelRank
import AdS4CFT3.D4FluxRaritaActualMonogenicRank

/-! # Exact ordinary charged monogenic shell ranks in the same basis

A chosen charge predicate restricts the actual monomial-spinor
coordinates of a homogeneous chiral shell. The remaining coordinates
are independent and finite. The actual Dirac is onto after imposing
the charge (transport its finite primitive to null coordinates,
then apply the coefficient mask). Rank-nullity therefore computes
the charged ordinary monogenic dimensions directly, furnishing
the inputs for the full transverse Hopf rank equation. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfOrdinaryMultiplicity
open D4FluxRaritaHopfChargeKernelRank
open D4FluxRaritaHopfPolynomialCharge
open D4FluxRaritaHopfPolynomialProjection
open D4FluxRaritaHopfPolynomialDirac
open D4FluxRaritaHopfVectorTransform
open D4FluxRaritaHopfTangencySurjectivity
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff actual_negative_zero)
open D4FluxRaritaActualChiralParity (grading actual_chiral_iff)
open D4FluxRaritaActualShellRank (Deg build build_coeff build_hom build_chiral)
open D4FluxRaritaActualMonogenicRank (actual_onto)
open D4FluxRaritaWeylCliffordAlgebra (D Euler)
open D4FluxRaritaPolynomialGrades (hom hom_D)
open D4FluxRaritaPolynomialChirality (chiral chiral_D)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
variable (P:ℤ→Prop) [DecidablePred P]
abbrev Allowed (b:Bool) (d:ℕ):={x:Ket×Deg d // P (totalWeight b x.1 x.2.1)}
def tab (b:Bool) (d:ℕ) (u:Allowed P b d→ℂ):F:=
  build d b fun s e=>if h:P (totalWeight b s e.1) then u ⟨(s,e),h⟩ else 0
theorem tab_mem (b:Bool) (d:ℕ) (u:Allowed P b d→ℂ):
    tab P b d u∈poly P b (d:ℂ):=by
  have H:hom actual (d:ℂ) (tab P b d u):=build_hom d b _
  have C:chiral grading b (tab P b d u):=build_chiral d b _
  refine (poly_mem P b _ _).mpr ⟨⟨H,C⟩,?_⟩
  intro c s e hn
  by_cases hc:c=b
  · subst c
    have he:e.degree=d:=by
      have E:=(actual_hom_iff _ _).mp H b s
      by_contra hne
      exact hn (E.coeff_eq_zero hne)
    rw [tab,build_coeff d b _ s ⟨e,he⟩] at hn
    by_contra hP
    exact hn (by simp [hP])
  · exact False.elim (hn (by rw [(actual_chiral_iff _ _).mp C c hc s];rfl))
def coordinates (b:Bool) (d:ℕ):poly P b (d:ℂ)≃ₗ[ℂ] (Allowed P b d→ℂ) where
  toFun f e:=(f.1 b e.1.1).coeff e.1.2.1
  invFun u:=⟨tab P b d u,tab_mem P b d u⟩
  left_inv f:=by
    apply Subtype.ext
    funext c s
    change tab P b d (fun e:Allowed P b d=>(f.1 b e.1.1).coeff e.1.2.1) c s=f.1 c s
    have H:=(poly_mem P b (d:ℂ) _).mp f.2
    by_cases hc:c=b
    · subst c;ext e
      by_cases he:e.degree=d
      · rw [tab,build_coeff d b _ s ⟨e,he⟩]
        split
        · rfl
        · symm;by_contra Z;exact ‹¬P (totalWeight b s e)› (H.2 b s e Z)
      · have a:=(actual_hom_iff _ _).mp (build_hom d b
          (fun s e=>if h:P (totalWeight b s e.1) then (f.1 b s).coeff e.1 else 0)) b s
        have z:=(actual_hom_iff _ _).mp H.1.1 b s
        unfold tab
        rw [a.coeff_eq_zero he,z.coeff_eq_zero he]
    · rw [show tab P b d _ c s=0 by simp [tab,build,hc],
        (actual_chiral_iff _ _).mp H.1.2 c hc s]
  right_inv u:=by
    funext e
    change (tab P b d u b e.1.1).coeff e.1.2.1=u e
    rw [tab,build_coeff]
    simp [e.2]
  map_add' f g:=by funext e;change (f.1 b e.1.1+g.1 b e.1.1).coeff e.1.2.1=_;simp [MvPolynomial.coeff_add]
  map_smul' r f:=by funext e;change (r • f.1 b e.1.1).coeff e.1.2.1=_;simp [MvPolynomial.coeff_smul]
instance (b:Bool) (d:ℕ):Module.Finite ℂ (poly P b (d:ℂ)):=Module.Finite.equiv (coordinates P b d).symm
theorem shell_rank (b:Bool) (d:ℕ):
    Module.finrank ℂ (poly P b (d:ℂ))=Fintype.card (Allowed P b d):=by
  rw [(coordinates P b d).finrank_eq,Module.finrank_fintype_fun_eq_card]

theorem charged_primitive (b:Bool) (d:ℕ) (f:F) (H:f∈poly P b (d:ℂ)):
    ∃u:F,u∈poly P (!b) ((d+1:ℕ):ℂ) ∧nullD u=f:=by
  have h:=(poly_mem P b _ _).mp H
  obtain ⟨w,hw,hc,hd⟩:=actual_onto d b (liftSubst f)
    (lift_hom _ _ h.1.1) (lift_chiral_pres _ _ h.1.2)
  let u:=unlift w
  have E:liftSubst u=w:=lift_unlift w
  have U:hom actual ((d+1:ℕ):ℂ) u:=by
    have K:Euler actual (liftSubst u)=((d+1:ℕ):ℂ) • liftSubst u:=by
      rw [E]
      change Euler actual w=((d:ℂ)+1) • w at hw
      simpa using hw
    change Euler actual u=((d+1:ℕ):ℂ) • u
    apply lift_injective
    rw [←Euler_intertwiner,map_smul,K]
  have B:chiral grading (!b) u:=by
    apply (actual_chiral_iff _ _).mpr
    intro c hc' s
    apply D4FluxRaritaHopfPolynomialCoordinates.injective
    have Z:=congrFun (congrFun E c) s
    rw [(actual_chiral_iff _ _).mp hc c hc' s] at Z
    simpa [lift_apply] using Z
  have R:nullD u=f:=by
    apply lift_injective
    rw [←D_intertwiner,E,hd]
  refine ⟨mask P u,(poly_mem P (!b) _ _).mpr
    ⟨⟨mask_hom P (d+1) u U,mask_chiral P (!b) u B⟩,mask_selected P u⟩,?_⟩
  rw [D_mask,R,mask_fixed P f h.2]

def cut (b:Bool) (d:ℕ):poly P b (d:ℂ)→ₗ[ℂ] F:=Dn.comp (poly P b (d:ℂ)).subtype
theorem range_succ (b:Bool) (d:ℕ):LinearMap.range (cut P b (d+1))=poly P (!b) (d:ℂ):=by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    have H:=(poly_mem P b _ _).mp f.2
    change nullD f.1∈poly P (!b) (d:ℂ)
    apply (poly_mem P (!b) _ _).mpr
    have U:hom actual (d:ℂ) (nullD f.1):=by
      change Euler actual (nullD f.1)=(d:ℂ) • nullD f.1
      apply lift_injective
      rw [←Euler_intertwiner,map_smul,←D_intertwiner]
      have K:=hom_D (lift_hom _ _ H.1.1)
      change Euler actual (D actual (liftSubst f.1))=(((d+1:ℕ):ℂ)-1) • D actual (liftSubst f.1) at K
      simpa using K
    have C:chiral grading (!b) (nullD f.1):=by
      apply (actual_chiral_iff _ _).mpr
      intro c hc s
      apply D4FluxRaritaHopfPolynomialCoordinates.injective
      have Z:=chiral_D (lift_chiral_pres b _ H.1.2)
      rw [D_intertwiner] at Z
      simpa [lift_apply] using (actual_chiral_iff _ _).mp Z c hc s
    exact ⟨⟨U,C⟩,D_preserves P _ H.2⟩
  · intro f H
    obtain ⟨u,hu,E⟩:=charged_primitive P (!b) d f H
    rw [Bool.not_not] at hu
    exact ⟨⟨u,hu⟩,E⟩
theorem range_zero (b:Bool):LinearMap.range (cut P b 0)=⊥:=by
  apply le_antisymm _ bot_le
  rintro _ ⟨f,rfl⟩
  have H:=(poly_mem P b _ _).mp f.2
  have E:=hom_D (lift_hom (0:ℂ) f.1 H.1.1)
  have Z:D actual (liftSubst f.1)=0:=actual_negative_zero _ (by simpa using E)
  have N:nullD f.1=0:=by
    apply lift_injective
    rw [←D_intertwiner,Z,map_zero]
  exact (Submodule.mem_bot ℂ).mpr N

def modeEquiv (b:Bool) (d:ℕ):LinearMap.ker (cut P b d)≃ₗ[ℂ] NM P b (d:ℂ) where
  toFun f:=⟨f.1.1,⟨f.1.2,f.2⟩⟩
  invFun f:=⟨⟨f.1,f.2.1⟩,f.2.2⟩
  left_inv f:=rfl
  right_inv f:=rfl
  map_add' f h:=rfl
  map_smul' r f:=rfl
instance (b:Bool) (d:ℕ):Module.Finite ℂ (NM P b (d:ℂ)):=
  Module.Finite.equiv (modeEquiv P b d)
theorem rank_zero (b:Bool):
    Module.finrank ℂ (NM P b (0:ℂ))=Fintype.card (Allowed P b 0):=by
  have E:=(cut P b 0).finrank_range_add_finrank_ker
  rw [range_zero,finrank_bot,zero_add,(modeEquiv P b 0).finrank_eq,shell_rank] at E
  exact E
theorem rank_succ (b:Bool) (d:ℕ):
    Module.finrank ℂ (NM P b ((d+1:ℕ):ℂ))+Fintype.card (Allowed P (!b) d)=
      Fintype.card (Allowed P b (d+1)):=by
  have E:=(cut P b (d+1)).finrank_range_add_finrank_ker
  rw [range_succ,(modeEquiv P b (d+1)).finrank_eq,shell_rank,shell_rank] at E
  omega
end AdS4CFT3.D4FluxRaritaHopfOrdinaryMultiplicity
#print axioms AdS4CFT3.D4FluxRaritaHopfOrdinaryMultiplicity.range_succ
#print axioms AdS4CFT3.D4FluxRaritaHopfOrdinaryMultiplicity.rank_succ
