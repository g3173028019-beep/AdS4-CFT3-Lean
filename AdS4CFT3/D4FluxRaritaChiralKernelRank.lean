import AdS4CFT3.D4FluxRaritaPolynomialKernelRank
import AdS4CFT3.D4FluxRaritaPolynomialChirality

/-! # Each actual chiral transverse polynomial kernel has its own rank

For chirality b, the source is eight copies of M_p^b and the
cubic-monogenic target is M_(p+1)^b ⊕ M_p^(!b) ⊕ M_(p−1)^b.
The explicit coordinate anticommutator preimage remains in
chirality b, hence the rank identity works before adding the
opposite branch. The ordinary monogenic dimensions have their
independent derivation in MonogenicMultiplicity. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaChiralKernelRank
open D4FluxRaritaWeylCliffordAlgebra D4FluxRaritaPolynomialGrades
open D4FluxRaritaTangencyPreimages D4FluxRaritaCubicFischerSplit
open D4FluxRaritaPolynomialKernelRank D4FluxRaritaPolynomialChirality
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
variable {A:Ops V}
def parity (g:Grading A) (b:Bool):Submodule ℂ V:=
  LinearMap.ker (g.P-sign b • LinearMap.id)
theorem parity_mem (g:Grading A) (b:Bool) (f:V):f∈parity g b ↔chiral g b f:=by
  change g.P f-sign b • f=0 ↔g.P f=sign b • f
  exact sub_eq_zero
def CM (g:Grading A) (b:Bool) (d:ℂ):Submodule ℂ V:=M A d ⊓ parity g b
theorem CM_mem (g:Grading A) (b:Bool) (d:ℂ) (f:V):
    f∈CM g b d ↔mono A d f ∧chiral g b f:=by
  change (f∈M A d ∧f∈parity g b) ↔_
  rw [M_mem,parity_mem]
def CC (g:Grading A) (b:Bool) (d:ℂ):Submodule ℂ V:=cubic A d ⊓ parity g b
theorem CC_mem (g:Grading A) (b:Bool) (d:ℂ) (f:V):
    f∈CC g b d ↔(hom A d f ∧D A (D A (D A f))=0) ∧chiral g b f:=by
  change (f∈cubic A d ∧f∈parity g b) ↔_
  rw [cubic_mem,parity_mem]
abbrev ChiralParts (g:Grading A) (b:Bool) (d:ℂ):=
  CM g b (d+1) × CM g (!b) d × CM g b (d-1)
def forget (g:Grading A) (b:Bool) (d:ℂ) (u:ChiralParts g b d):FParts A d:=
  (⟨u.1.1,u.1.2.1⟩,⟨u.2.1.1,u.2.1.2.1⟩,⟨u.2.2.1,u.2.2.2.1⟩)
theorem forget_inj (g:Grading A) (b:Bool) (d:ℂ):Function.Injective (forget g b d):=by
  intro u v H
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun x:FParts A d=>x.1.1) H)
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun x:FParts A d=>x.2.1.1) H)
    · exact Subtype.ext (congrArg (fun x:FParts A d=>x.2.2.1) H)

def fischerChiral (g:Grading A) (b:Bool) (d:ℂ):ChiralParts g b d→ₗ[ℂ] CC g b (d+1) where
  toFun u:=⟨(fischer A d (forget g b d u)).1,⟨(fischer A d (forget g b d u)).2,by
    apply (parity_mem g b _).mpr
    have hu:=((CM_mem g b (d+1) _).mp u.1.2).2
    have hv:=((CM_mem g (!b) d _).mp u.2.1.2).2
    have hw:=((CM_mem g b (d-1) _).mp u.2.2.2).2
    have H:=chiral_slash hv
    rw [Bool.not_not] at H
    exact chiral_add (chiral_add hu H) (chiral_radius hw)⟩⟩
  map_add' u v:=by
    apply Subtype.ext
    change (u.1.1+v.1.1)+slash A (u.2.1.1+v.2.1.1)+radius2 A (u.2.2.1+v.2.2.1)=
      (u.1.1+slash A u.2.1.1+radius2 A u.2.2.1)+(v.1.1+slash A v.2.1.1+radius2 A v.2.2.1)
    simp only [map_add,Submodule.coe_add,Submodule.coe_mk];abel
  map_smul' r u:=by
    apply Subtype.ext
    change r • u.1.1+slash A (r • u.2.1.1)+radius2 A (r • u.2.2.1)=
      r • (u.1.1+slash A u.2.1.1+radius2 A u.2.2.1)
    simp only [map_smul,smul_add,Submodule.coe_smul,Submodule.coe_mk,RingHom.id_apply]
theorem fischerChiral_inj (g:Grading A) (b:Bool) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0):
    Function.Injective (fischerChiral g b d):=by
  intro u v H
  apply forget_inj g b d
  apply fischer_inj A d hd h8
  apply Subtype.ext
  exact congrArg (fun x:CC g b (d+1)=>(x:V)) H
theorem fischerChiral_surj (g:Grading A) (b:Bool) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0):
    Function.Surjective (fischerChiral g b d):=by
  intro f
  have H:=(CC_mem g b (d+1) _).mp f.2
  let u:CM g b (d+1):=⟨Apart A d f.1,(CM_mem g b _ _).mpr
    ⟨A_mono A d _ H.1.1 H.1.2 hd h8,A_chiral H.2 d⟩⟩
  let v:CM g (!b) d:=⟨Bpart A d f.1,(CM_mem g (!b) _ _).mpr
    ⟨B_mono A d _ H.1.1 H.1.2 hd,B_chiral H.2 d⟩⟩
  let w:CM g b (d-1):=⟨Cpart A d f.1,(CM_mem g b _ _).mpr
    ⟨C_mono A d _ H.1.1 H.1.2,C_chiral H.2 d⟩⟩
  exact ⟨(u,v,w),Subtype.ext (reconstruction A d f.1)⟩
def fischerEquivChiral (g:Grading A) (b:Bool) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0):
    ChiralParts g b d≃ₗ[ℂ] CC g b (d+1):=
  LinearEquiv.ofBijective (fischerChiral g b d)
    ⟨fischerChiral_inj g b d hd h8,fischerChiral_surj g b d hd h8⟩

def chiralTangent (g:Grading A) (b:Bool) (d:ℂ):(Axis→CM g b d)→ₗ[ℂ] CC g b (d+1) where
  toFun w:=⟨tangency A (fun i=>(w i).1),(CC_mem g b _ _).mpr
    ⟨⟨hom_tangent fun i=>((CM_mem g b d _).mp (w i).2).1.1,
      D3_tangent A _ fun i=>((CM_mem g b d _).mp (w i).2).1.2⟩,
      tangent_chiral fun i=>((CM_mem g b d _).mp (w i).2).2⟩⟩
  map_add' w v:=by
    apply Subtype.ext
    simp only [tangency,Pi.add_apply,Submodule.coe_add,map_add,Finset.sum_add_distrib]
  map_smul' r w:=by
    apply Subtype.ext
    simp only [tangency,Pi.smul_apply,Submodule.coe_smul,map_smul,Finset.smul_sum]
    rfl
theorem chiralTangent_surj (g:Grading A) (b:Bool) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0)
    (h1:d+1≠0) (h6:d+6≠0):Function.Surjective (chiralTangent g b d):=by
  intro f
  have H:=(CC_mem g b (d+1) _).mp f.2
  refine ⟨fun i=>⟨lift A d f.1 i,(CM_mem g b _ _).mpr
    ⟨lift_is_mono A d _ H.1.1 H.1.2 hd h8 i,lift_chiral H.2 d i⟩⟩,Subtype.ext ?_⟩
  exact lift_tangent A d f.1 H.1.1 H.1.2 hd h8 h1 h6
theorem chiral_dimension (g:Grading A) (b:Bool) (d:ℂ)
    [FiniteDimensional ℂ (CM g b d)] [FiniteDimensional ℂ (CM g b (d+1))]
    [FiniteDimensional ℂ (CM g (!b) d)] [FiniteDimensional ℂ (CM g b (d-1))]
    (hd:a d≠0) (h8:8+2*d≠0) (h1:d+1≠0) (h6:d+6≠0):
    Module.finrank ℂ (LinearMap.ker (chiralTangent g b d))+
      (Module.finrank ℂ (CM g b (d+1))+Module.finrank ℂ (CM g (!b) d)+
        Module.finrank ℂ (CM g b (d-1)))=8*Module.finrank ℂ (CM g b d):=by
  have E:Module.finrank ℂ (CC g b (d+1))=
      Module.finrank ℂ (CM g b (d+1))+Module.finrank ℂ (CM g (!b) d)+
        Module.finrank ℂ (CM g b (d-1)):=by
    rw [←(fischerEquivChiral g b d hd h8).finrank_eq]
    simp [Module.finrank_prod,add_assoc]
  have R:LinearMap.range (chiralTangent g b d)=⊤:=
    LinearMap.range_eq_top.mpr (chiralTangent_surj g b d hd h8 h1 h6)
  have Z:=LinearMap.finrank_range_add_finrank_ker (chiralTangent g b d)
  rw [R,finrank_top,E,Module.finrank_pi_fintype] at Z
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Z
  omega
end AdS4CFT3.D4FluxRaritaChiralKernelRank
#print axioms AdS4CFT3.D4FluxRaritaChiralKernelRank.chiral_dimension
