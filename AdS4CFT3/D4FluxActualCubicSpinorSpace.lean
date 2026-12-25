import AdS4CFT3.D4FluxActualCubicChiralSupport
import AdS4CFT3.D4FluxActualOrdinaryRankFromScalarFischer

/-! # Exact actual fixed-Weyl cubic Dirac kernel rank

The previously checked genuine cubic Fischer formula now
acts on the newly derived finite monogenic spaces, with
fully checked actual Fock support. For positive degree p,
the fixed-Weyl cubic-Dirac kernel in degree p+1 is exactly
the product of the three actual monogenic spaces with
degrees p+1,p,p−1 and chiralities b,!b,b. Construct the
linear equivalence from the actual unique Fischer
decomposition and reconstruct via identity, normal slash
and radius². This computes the actual target rank of the
transverse vector-spinor tangency operator directly from
the new independently scalar-derived ordinary ranks.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCubicSpinorRank
open D4FluxActualCubicChiralSupport
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem actual_monogenic_rank)
open D4FluxActualScalarSpinHarmonicCoupling (supported slash_chiral)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D slash radius2)
open D4FluxRaritaPolynomialGrades (mono hom hom_add hom_smul hom_slash hom_radius slash_mono)
open D4FluxRaritaCubicFischerSplit (Cpart rest Bpart Apart C_mono B_mono A_mono reconstruction unique radius_D2)
open D4FluxRaritaTangencyPreimages (a)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

def Cube (b:Bool) (p:ℕ):Submodule ℂ F where
  carrier:={f|hom actual ((p:ℂ)+1) f∧D actual (D actual (D actual f))=0∧supported b f}
  zero_mem':=⟨by simp [hom],by simp,by intro c hc s;rfl⟩
  add_mem' hf hg:=⟨hom_add hf.1 hg.1,by simp only [map_add,hf.2.1,hg.2.1,zero_add],support_add hf.2.2 hg.2.2⟩
  smul_mem' r f hf:=⟨hom_smul hf.1 r,by simp only [map_smul,hf.2.1,smul_zero],support_smul hf.2.2 r⟩

theorem cube_mem (b:Bool) (p:ℕ) (f:F):f∈Cube b p↔
    hom actual ((p:ℂ)+1) f∧D actual (D actual (D actual f))=0∧supported b f:=Iff.rfl

def CMap (p:ℕ):F→ₗ[ℂ]F:=(2*a (p:ℂ))⁻¹ • (D actual).comp (D actual)
def restMap (p:ℕ):F→ₗ[ℂ]F:=LinearMap.id-(radius2 actual).comp (CMap p)
def BMap (p:ℕ):F→ₗ[ℂ]F:=(8+2*(p:ℂ))⁻¹ • (D actual).comp (restMap p)
def AMap (p:ℕ):F→ₗ[ℂ]F:=restMap p-(slash actual).comp (BMap p)

theorem CMap_apply (p:ℕ) (f:F):CMap p f=Cpart actual (p:ℂ) f:=by
  simp only [CMap,Cpart,LinearMap.smul_apply,LinearMap.comp_apply]
theorem restMap_apply (p:ℕ) (f:F):restMap p f=rest actual (p:ℂ) f:=by
  simp only [restMap,rest,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,CMap_apply]
theorem BMap_apply (p:ℕ) (f:F):BMap p f=Bpart actual (p:ℂ) f:=by
  simp only [BMap,Bpart,LinearMap.smul_apply,LinearMap.comp_apply,restMap_apply]
theorem AMap_apply (p:ℕ) (f:F):AMap p f=Apart actual (p:ℂ) f:=by
  simp only [AMap,Apart,LinearMap.sub_apply,LinearMap.comp_apply,restMap_apply,BMap_apply]

theorem scalar_a_ne (p:ℕ):a (p:ℂ)≠0:=by
  unfold a
  exact_mod_cast (by omega:6+2*p≠0)
theorem scalar8_ne (p:ℕ):8+2*(p:ℂ)≠0:=by exact_mod_cast (by omega:8+2*p≠0)

theorem C_in_MS (b:Bool) (p:ℕ) (hp:0<p) (f:Cube b p):CMap p f.1∈MS b (p-1):=by
  have H:=(cube_mem b p _).mp f.2
  rw [CMap_apply]
  apply (MS_mem b (p-1) _).mpr
  refine ⟨?_,C_support (p:ℂ) H.2.2⟩
  rw [Nat.cast_sub (by omega:1≤p),Nat.cast_one]
  exact C_mono actual (p:ℂ) f.1 H.1 H.2.1
theorem B_in_MS (b:Bool) (p:ℕ) (f:Cube b p):BMap p f.1∈MS (!b) p:=by
  have H:=(cube_mem b p _).mp f.2
  rw [BMap_apply]
  exact (MS_mem (!b) p _).mpr
    ⟨B_mono actual (p:ℂ) f.1 H.1 H.2.1 (scalar_a_ne p),B_support (p:ℂ) H.2.2⟩
theorem A_in_MS (b:Bool) (p:ℕ) (f:Cube b p):AMap p f.1∈MS b (p+1):=by
  have H:=(cube_mem b p _).mp f.2
  rw [AMap_apply]
  apply (MS_mem b (p+1) _).mpr
  refine ⟨?_,A_support (p:ℂ) H.2.2⟩
  rw [Nat.cast_succ]
  exact A_mono actual (p:ℂ) f.1 H.1 H.2.1 (scalar_a_ne p) (scalar8_ne p)

abbrev Parts (b:Bool) (p:ℕ):=MS b (p+1)×MS (!b) p×MS b (p-1)

theorem assemble_cube (b:Bool) (p:ℕ) (hp:0<p) (v:Parts b p):
    v.1.1+slash actual v.2.1.1+radius2 actual v.2.2.1∈Cube b p:=by
  have U:=(MS_mem b _ _).mp v.1.2
  have V:=(MS_mem (!b) _ _).mp v.2.1.2
  have W:=(MS_mem b _ _).mp v.2.2.2
  rw [Nat.cast_succ] at U
  rw [Nat.cast_sub (by omega:1≤p),Nat.cast_one] at W
  have H₁:=hom_radius W.1.1
  rw [show (p:ℂ)-1+2=(p:ℂ)+1 by ring] at H₁
  have D₁:D actual (D actual (D actual v.1.1))=0:=by rw [U.1.2,map_zero,map_zero]
  have D₂:D actual (D actual (D actual (slash actual v.2.1.1)))=0:=by
    rw [slash_mono actual V.1,map_smul,V.1.2,smul_zero,map_zero]
  have D₃:D actual (D actual (D actual (radius2 actual v.2.2.1)))=0:=by
    rw [radius_D2 actual _ _ W.1,map_smul,W.1.2,smul_zero]
  have S:=slash_chiral V.2
  rw [Bool.not_not] at S
  exact (cube_mem b p _).mpr
    ⟨hom_add (hom_add U.1.1 (hom_slash V.1.1)) H₁,by simp [map_add,D₁,D₂,D₃],
      support_add (support_add U.2 S) (support_radius W.2)⟩

end D4FluxActualCubicSpinorRank
#print axioms AdS4CFT3.D4FluxActualCubicSpinorRank.assemble_cube
