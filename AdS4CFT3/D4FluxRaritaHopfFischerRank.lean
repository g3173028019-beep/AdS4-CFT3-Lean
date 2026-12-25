import AdS4CFT3.D4FluxRaritaHopfChargeKernelRank

/-! # Full charge-refined transverse polynomial multiplicity equation

In every character predicate P, the actual cubic-monogenic target
is linearly equivalent to M_(d+1)^b(P) ⊕ M_d^(!b)(P) ⊕ M_(d−1)^b(P).
Together with the genuine equivariant tangent surjection, this
subtracts those three ordinary spinor ranks from the four
weight+1 and four weight−1 vector source copies. The result applies
in particular to P(q): k∣(q−r), so the entire KK transverse
polynomial tower has the correct direct charge-refined rank
algorithm using ordinary monogenic character dimensions. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfFischerRank
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaActualChiralParity
open D4FluxRaritaHopfPolynomialDirac
open D4FluxRaritaHopfPolynomialCharge
open D4FluxRaritaHopfPolynomialFischer
open D4FluxRaritaHopfPolynomialSlash (slash_intertwiner)
open D4FluxRaritaHopfVectorTransform (Euler_intertwiner)
open D4FluxRaritaHopfTangencySurjectivity (lift_hom lift_chiral_pres)
open D4FluxRaritaHopfChargeKernelRank
open D4FluxRaritaHopfNullClifford (vectorWeight)
open D4FluxRaritaWeylCliffordAlgebra (D Euler slash radius2)
open D4FluxRaritaPolynomialGrades
open D4FluxRaritaPolynomialChirality
open D4FluxRaritaTangencyPreimages (a)
open D4FluxRaritaCubicFischerSplit (unique)
open D4FluxChiralRaritaTwoFormRank (Axis)

theorem hom_unlift {d:ℂ} {f:F} (h:hom actual d (liftSubst f)):hom actual d f:=by
  apply lift_injective
  change Euler actual (liftSubst f)=d • liftSubst f at h
  rw [map_smul,←Euler_intertwiner,h]
theorem chiral_unlift {b:Bool} {f:F} (h:chiral grading b (liftSubst f)):chiral grading b f:=by
  apply (actual_chiral_iff _ _).mpr
  intro c hc s
  have H:liftSubst f c s=0:=(actual_chiral_iff _ _).mp h c hc s
  apply D4FluxRaritaHopfPolynomialCoordinates.injective
  simpa [lift_apply] using H
theorem mono_unlift {d:ℂ} {f:F} (h:mono actual d (liftSubst f)):
    hom actual d f ∧nullD f=0:=by
  refine ⟨hom_unlift h.1,?_⟩
  apply lift_injective
  rw [←D_intertwiner,h.2,map_zero]
theorem mono_lift {d:ℂ} {f:F} (h:hom actual d f) (hD:nullD f=0):
    mono actual d (liftSubst f):=⟨lift_hom d f h,by rw [D_intertwiner,hD,map_zero]⟩
theorem selected_add (P:ℤ→Prop) (f g:F) (hf:selected P f) (hg:selected P g):
    selected P (f+g):=by
  have E:=selected_sub P f ((-1:ℂ) • g) hf (selected_smul P g hg (-1))
  simpa using E

variable (P:ℤ→Prop) [DecidablePred P]
abbrev Parts (b:Bool) (d:ℂ):=NM P b (d+1) × NM P (!b) d × NM P b (d-1)
def join (u v w:F):F:=u+nullSlash v+nullRadius w
theorem join_map (u v w:F):
    liftSubst (join u v w)=liftSubst u+slash actual (liftSubst v)+radius2 actual (liftSubst w):=by
  simp only [join,map_add,←slash_intertwiner,←radius_intertwiner]
theorem join_mem (b:Bool) (d:ℂ) (u:Parts P b d):join u.1.1 u.2.1.1 u.2.2.1∈NC P b (d+1):=by
  have U:=(NM_mem P b (d+1) _).mp u.1.2
  have V:=(NM_mem P (!b) d _).mp u.2.1.2
  have W:=(NM_mem P b (d-1) _).mp u.2.2.2
  have hu:=mono_lift U.1.1 U.2.2
  have hv:=mono_lift V.1.1 V.2.2
  have hw:=mono_lift W.1.1 W.2.2
  have Hdeg:=hom_radius hw.1
  rw [show d-1+2=d+1 by ring] at Hdeg
  have H:hom actual (d+1) (liftSubst (join u.1.1 u.2.1.1 u.2.2.1)):=by
    rw [join_map]
    exact hom_add (hom_add hu.1 (hom_slash hv.1)) Hdeg
  have C:=chiral_slash (lift_chiral_pres (!b) _ V.1.2)
  rw [Bool.not_not] at C
  have HC:chiral grading b (liftSubst (join u.1.1 u.2.1.1 u.2.2.1)):=by
    rw [join_map]
    exact chiral_add (chiral_add (lift_chiral_pres b _ U.1.2) C)
      (chiral_radius (lift_chiral_pres b _ W.1.2))
  refine (NC_mem P b (d+1) _).mpr ⟨⟨hom_unlift H,chiral_unlift HC⟩,?_,?_⟩
  · exact selected_add P _ _ (selected_add P _ _ U.2.1 (slash_preserves P _ V.2.1))
      (slash_preserves P _ (slash_preserves P _ W.2.1))
  · apply lift_injective
    rw [←D_intertwiner,←D_intertwiner,←D_intertwiner,map_zero,join_map]
    simp only [map_add,hu.2,map_zero,zero_add,slash_mono actual hv,map_smul,hv.2,smul_zero,
      D4FluxRaritaCubicFischerSplit.radius_D2 actual d _ hw,hw.2]

def fischer (b:Bool) (d:ℂ):Parts P b d→ₗ[ℂ] NC P b (d+1) where
  toFun u:=⟨join u.1.1 u.2.1.1 u.2.2.1,join_mem P b d u⟩
  map_add' u v:=by
    apply Subtype.ext
    apply lift_injective
    change liftSubst (join (u.1.1+v.1.1) (u.2.1.1+v.2.1.1) (u.2.2.1+v.2.2.1))=
      liftSubst (join u.1.1 u.2.1.1 u.2.2.1+join v.1.1 v.2.1.1 v.2.2.1)
    simp only [join_map,map_add];abel
  map_smul' r u:=by
    apply Subtype.ext
    apply lift_injective
    change liftSubst (join (r • u.1.1) (r • u.2.1.1) (r • u.2.2.1))=
      liftSubst (r • join u.1.1 u.2.1.1 u.2.2.1)
    simp only [join_map,map_smul,smul_add]
theorem fischer_surj (b:Bool) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0):
    Function.Surjective (fischer P b d):=by
  intro f
  have H:=(NC_mem P b _ _).mp f.2
  have T:=decomposition P d f.1 H.2.1 (lift_hom _ _ H.1.1) H.2.2 hd h8
  have C:=lift_chiral_pres b f.1 H.1.2
  have CA:chiral grading b (liftSubst (nullA d f.1)):=by
    rw [←A_intertwiner];exact A_chiral C d
  have CB:chiral grading (!b) (liftSubst (nullB d f.1)):=by
    rw [←B_intertwiner];exact B_chiral C d
  have CC:chiral grading b (liftSubst (nullC d f.1)):=by
    rw [←C_intertwiner];exact C_chiral C d
  have U:=mono_unlift T.1
  have V:=mono_unlift T.2.1
  have W:=mono_unlift T.2.2.1
  let u:NM P b (d+1):=⟨nullA d f.1,(NM_mem P b _ _).mpr
    ⟨⟨U.1,chiral_unlift CA⟩,T.2.2.2.1,U.2⟩⟩
  let v:NM P (!b) d:=⟨nullB d f.1,(NM_mem P (!b) _ _).mpr
    ⟨⟨V.1,chiral_unlift CB⟩,T.2.2.2.2.1,V.2⟩⟩
  let w:NM P b (d-1):=⟨nullC d f.1,(NM_mem P b _ _).mpr
    ⟨⟨W.1,chiral_unlift CC⟩,T.2.2.2.2.2.1,W.2⟩⟩
  exact ⟨(u,v,w),Subtype.ext T.2.2.2.2.2.2⟩
theorem fischer_inj (b:Bool) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0):
    Function.Injective (fischer P b d):=by
  intro u v H
  have U1:=(NM_mem P b (d+1) _).mp u.1.2
  have U2:=(NM_mem P (!b) d _).mp u.2.1.2
  have U3:=(NM_mem P b (d-1) _).mp u.2.2.2
  have V1:=(NM_mem P b (d+1) _).mp v.1.2
  have V2:=(NM_mem P (!b) d _).mp v.2.1.2
  have V3:=(NM_mem P b (d-1) _).mp v.2.2.2
  have U:=unique actual d _ _ _ (mono_lift U1.1.1 U1.2.2) (mono_lift U2.1.1 U2.2.2)
    (mono_lift U3.1.1 U3.2.2) hd h8
  have V:=unique actual d _ _ _ (mono_lift V1.1.1 V1.2.2) (mono_lift V2.1.1 V2.2.2)
    (mono_lift V3.1.1 V3.2.2) hd h8
  have E:=congrArg (fun x:NC P b (d+1)=>liftSubst x.1) H
  change liftSubst (join u.1.1 u.2.1.1 u.2.2.1)=liftSubst (join v.1.1 v.2.1.1 v.2.2.1) at E
  rw [join_map,join_map] at E
  dsimp only at U V
  apply Prod.ext
  · exact Subtype.ext (lift_injective (U.2.2.symm.trans ((congrArg (D4FluxRaritaCubicFischerSplit.Apart actual d) E).trans V.2.2)))
  · apply Prod.ext
    · exact Subtype.ext (lift_injective (U.2.1.symm.trans ((congrArg (D4FluxRaritaCubicFischerSplit.Bpart actual d) E).trans V.2.1)))
    · exact Subtype.ext (lift_injective (U.1.symm.trans ((congrArg (D4FluxRaritaCubicFischerSplit.Cpart actual d) E).trans V.1)))

def equiv (b:Bool) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0):Parts P b d≃ₗ[ℂ] NC P b (d+1):=
  LinearEquiv.ofBijective (fischer P b d) ⟨fischer_inj P b d hd h8,fischer_surj P b d hd h8⟩

theorem target_rank (b:Bool) (d:ℂ)
    [FiniteDimensional ℂ (NM P b (d+1))] [FiniteDimensional ℂ (NM P (!b) d)]
    [FiniteDimensional ℂ (NM P b (d-1))]
    (hd:a d≠0) (h8:8+2*d≠0):
    Module.finrank ℂ (NC P b (d+1))=Module.finrank ℂ (NM P b (d+1))+
      Module.finrank ℂ (NM P (!b) d)+Module.finrank ℂ (NM P b (d-1)):=by
  rw [←(equiv P b d hd h8).finrank_eq]
  simp [Module.finrank_prod,add_assoc]
theorem eight_weights (R:ℤ→ℕ):
    (∑i:Axis,R (vectorWeight i))=4*R 1+4*R (-1):=by
  have h0:vectorWeight (0:Fin 8)=1:=by decide
  have h1:vectorWeight ((0:Fin 7).succ)= -1:=by decide
  have h2:vectorWeight ((0:Fin 6).succ.succ)=1:=by decide
  have h3:vectorWeight ((0:Fin 5).succ.succ.succ)= -1:=by decide
  have h4:vectorWeight ((0:Fin 4).succ.succ.succ.succ)=1:=by decide
  have h5:vectorWeight ((0:Fin 3).succ.succ.succ.succ.succ)= -1:=by decide
  have h6:vectorWeight ((0:Fin 2).succ.succ.succ.succ.succ.succ)=1:=by decide
  have h7:vectorWeight ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ)= -1:=by decide
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,h0,h1,h2,h3,h4,h5,h6,h7]
  omega
theorem refined_rank (b:Bool) (d:ℕ)
    [FiniteDimensional ℂ (NM P b ((d:ℂ)+1))] [FiniteDimensional ℂ (NM P (!b) (d:ℂ))]
    [FiniteDimensional ℂ (NM P b ((d:ℂ)-1))]
    [∀i:Axis,FiniteDimensional ℂ (NM (fun q=>P (q+vectorWeight i)) b (d:ℂ))]:
    Module.finrank ℂ (LinearMap.ker (mapT P b d))+
      (Module.finrank ℂ (NM P b ((d:ℂ)+1))+Module.finrank ℂ (NM P (!b) (d:ℂ))+
        Module.finrank ℂ (NM P b ((d:ℂ)-1)))=
      4*Module.finrank ℂ (NM (fun q=>P (q+1)) b (d:ℂ))+
      4*Module.finrank ℂ (NM (fun q=>P (q+(-1))) b (d:ℂ)):=by
  have N:a (d:ℂ)≠0:=by unfold a;exact_mod_cast (by omega:6+2*d≠0)
  have N8:(8:ℂ)+2*(d:ℂ)≠0:=by exact_mod_cast (by omega:8+2*d≠0)
  have H:=charge_rank P b d
  rw [target_rank P b (d:ℂ) N N8] at H
  rw [H]
  let R:ℤ→ℕ:=fun w=>Module.finrank ℂ (NM (fun q=>P (q+w)) b (d:ℂ))
  simpa only [R] using eight_weights R
end AdS4CFT3.D4FluxRaritaHopfFischerRank
#print axioms AdS4CFT3.D4FluxRaritaHopfFischerRank.refined_rank
