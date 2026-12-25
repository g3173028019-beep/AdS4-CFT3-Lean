import AdS4CFT3.D4FluxRaritaCubicFischerSplit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Rank-nullity for the true polynomial tangency constraint

The source consists of eight ordinary homogeneous monogenic
spinor fields. The target is the homogeneous cubic-monogenic
space, and the constructive three-term preimage theorem proves
surjectivity onto it. Its rank is the sum of three monogenic
ranks, by the explicit Fischer linear equivalence. Therefore the
dimension of the tangential monogenic kernel is obtained by
rank-nullity, not an assumption on the Spin(8) representation.
This statement is valid in the concrete polynomial realization
as well as for any graded Weyl-Clifford system with finite-dimensional
homogeneous monogenic spaces. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaPolynomialKernelRank
open D4FluxRaritaWeylCliffordAlgebra D4FluxRaritaPolynomialGrades
open D4FluxRaritaTangencyPreimages D4FluxRaritaCubicFischerSplit
variable {V:Type*} [AddCommGroup V] [Module ℂ V]

def grade (A:Ops V) (d:ℂ):Submodule ℂ V:=
  LinearMap.ker (Euler A-d • LinearMap.id)
theorem grade_mem (A:Ops V) (d:ℂ) (f:V):f∈grade A d ↔hom A d f:=by
  change Euler A f-d • f=0 ↔Euler A f=d • f
  exact sub_eq_zero
def M (A:Ops V) (d:ℂ):Submodule ℂ V:=grade A d ⊓ LinearMap.ker (D A)
theorem M_mem (A:Ops V) (d:ℂ) (f:V):f∈M A d ↔mono A d f:=by
  change (f∈grade A d ∧D A f=0) ↔(_ ∧D A f=0)
  rw [grade_mem]
def cubic (A:Ops V) (d:ℂ):Submodule ℂ V:=
  grade A d ⊓ LinearMap.ker ((D A).comp ((D A).comp (D A)))
theorem cubic_mem (A:Ops V) (d:ℂ) (f:V):f∈cubic A d ↔
    hom A d f ∧D A (D A (D A f))=0:=by
  change (f∈grade A d ∧D A (D A (D A f))=0) ↔_
  rw [grade_mem]
abbrev FParts (A:Ops V) (d:ℂ):=M A (d+1) × M A d × M A (d-1)

theorem fischer_mem (A:Ops V) (d:ℂ) (u:FParts A d):u.1.1+slash A u.2.1.1+
    radius2 A u.2.2.1∈cubic A (d+1):=by
  have hu:mono A (d+1) u.1.1:=(M_mem A (d+1) _).mp u.1.2
  have hv:mono A d u.2.1.1:=(M_mem A d _).mp u.2.1.2
  have hw:mono A (d-1) u.2.2.1:=(M_mem A (d-1) _).mp u.2.2.2
  apply (cubic_mem A (d+1) _).mpr
  have hh:=hom_radius hw.1
  rw [show d-1+2=d+1 by ring] at hh
  refine ⟨hom_add (hom_add hu.1 (hom_slash hv.1)) hh,?_⟩
  simp only [map_add,hu.2,map_zero,zero_add,slash_mono A hv,map_smul,hv.2,smul_zero,
    radius_D2 A d _ hw,hw.2]

def fischer (A:Ops V) (d:ℂ):FParts A d→ₗ[ℂ] cubic A (d+1) where
  toFun u:=⟨u.1.1+slash A u.2.1.1+radius2 A u.2.2.1,fischer_mem A d u⟩
  map_add' u v:=by
    apply Subtype.ext
    change (u.1.1+v.1.1)+slash A (u.2.1.1+v.2.1.1)+radius2 A (u.2.2.1+v.2.2.1)=_
    simp only [map_add,Submodule.coe_add,Submodule.coe_mk];abel
  map_smul' r u:=by
    apply Subtype.ext
    change r • u.1.1+slash A (r • u.2.1.1)+radius2 A (r • u.2.2.1)=_
    simp only [map_smul,smul_add,Submodule.coe_smul,Submodule.coe_mk,RingHom.id_apply]

theorem fischer_surj (A:Ops V) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0):
    Function.Surjective (fischer A d):=by
  intro f
  have H:hom A (d+1) f.1 ∧D A (D A (D A f.1))=0:=(cubic_mem A (d+1) _).mp f.2
  let u:M A (d+1):=⟨Apart A d f.1,(M_mem A (d+1) _).mpr (A_mono A d _ H.1 H.2 hd h8)⟩
  let v:M A d:=⟨Bpart A d f.1,(M_mem A d _).mpr (B_mono A d _ H.1 H.2 hd)⟩
  let w:M A (d-1):=⟨Cpart A d f.1,(M_mem A (d-1) _).mpr (C_mono A d _ H.1 H.2)⟩
  refine ⟨(u,v,w),Subtype.ext ?_⟩
  exact reconstruction A d f.1
theorem fischer_inj (A:Ops V) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0):
    Function.Injective (fischer A d):=by
  intro u v H
  have U:=unique A d u.1.1 u.2.1.1 u.2.2.1
    ((M_mem A _ _).mp u.1.2) ((M_mem A _ _).mp u.2.1.2) ((M_mem A _ _).mp u.2.2.2) hd h8
  have V':=unique A d v.1.1 v.2.1.1 v.2.2.1
    ((M_mem A _ _).mp v.1.2) ((M_mem A _ _).mp v.2.1.2) ((M_mem A _ _).mp v.2.2.2) hd h8
  have E:=congrArg Subtype.val H
  change u.1.1+slash A u.2.1.1+radius2 A u.2.2.1=
    v.1.1+slash A v.2.1.1+radius2 A v.2.2.1 at E
  dsimp only at U V'
  apply Prod.ext
  · exact Subtype.ext (U.2.2.symm.trans ((congrArg (Apart A d) E).trans V'.2.2))
  · apply Prod.ext
    · exact Subtype.ext (U.2.1.symm.trans ((congrArg (Bpart A d) E).trans V'.2.1))
    · exact Subtype.ext (U.1.symm.trans ((congrArg (Cpart A d) E).trans V'.1))
def fischerEquiv (A:Ops V) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0):
    FParts A d≃ₗ[ℂ] cubic A (d+1):=
  LinearEquiv.ofBijective (fischer A d) ⟨fischer_inj A d hd h8,fischer_surj A d hd h8⟩

def tangent (A:Ops V) (d:ℂ):(Axis→M A d)→ₗ[ℂ] cubic A (d+1) where
  toFun w:=⟨tangency A (fun i=>(w i).1),(cubic_mem A _ _).mpr
    ⟨hom_tangent fun i=>((M_mem A d _).mp (w i).2).1,
      D3_tangent A _ fun i=>((M_mem A d _).mp (w i).2).2⟩⟩
  map_add' w v:=by
    apply Subtype.ext
    simp only [tangency,Pi.add_apply,Submodule.coe_add,map_add,Finset.sum_add_distrib]
  map_smul' r w:=by
    apply Subtype.ext
    simp only [tangency,Pi.smul_apply,Submodule.coe_smul,map_smul,Finset.smul_sum]
    rfl
theorem tangent_surj (A:Ops V) (d:ℂ) (hd:a d≠0) (h8:8+2*d≠0)
    (h1:d+1≠0) (h6:d+6≠0):Function.Surjective (tangent A d):=by
  intro f
  have H:hom A (d+1) f.1 ∧D A (D A (D A f.1))=0:=(cubic_mem A (d+1) _).mp f.2
  refine ⟨fun i=>⟨lift A d f.1 i,(M_mem A _ _).mpr (lift_is_mono A d _ H.1 H.2 hd h8 i)⟩,
    Subtype.ext ?_⟩
  exact lift_tangent A d f.1 H.1 H.2 hd h8 h1 h6

theorem dimension (A:Ops V) (d:ℂ)
    [FiniteDimensional ℂ (M A d)] [FiniteDimensional ℂ (M A (d+1))]
    [FiniteDimensional ℂ (M A (d-1))]
    (hd:a d≠0) (h8:8+2*d≠0) (h1:d+1≠0) (h6:d+6≠0):
    Module.finrank ℂ (LinearMap.ker (tangent A d))+
      (Module.finrank ℂ (M A (d+1))+Module.finrank ℂ (M A d)+Module.finrank ℂ (M A (d-1)))=
      8*Module.finrank ℂ (M A d):=by
  have E:Module.finrank ℂ (cubic A (d+1))=
      Module.finrank ℂ (M A (d+1))+Module.finrank ℂ (M A d)+Module.finrank ℂ (M A (d-1)):=by
    rw [←(fischerEquiv A d hd h8).finrank_eq]
    simp [FParts,Module.finrank_prod,add_assoc]
  have R:LinearMap.range (tangent A d)=⊤:=
    LinearMap.range_eq_top.mpr (tangent_surj A d hd h8 h1 h6)
  have Z:=LinearMap.finrank_range_add_finrank_ker (tangent A d)
  rw [R,finrank_top,E,Module.finrank_pi_fintype] at Z
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Z
  omega
end AdS4CFT3.D4FluxRaritaPolynomialKernelRank
#print axioms AdS4CFT3.D4FluxRaritaPolynomialKernelRank.dimension
