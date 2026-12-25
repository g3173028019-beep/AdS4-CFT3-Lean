import AdS4CFT3.D4FluxRaritaHopfTangencySurjectivity
import AdS4CFT3.D4FluxRaritaHopfPolynomialFischer
import AdS4CFT3.D4FluxRaritaChiralKernelRank

/-! # Exact rank-nullity in each chosen Hopf character

The genuine source is a dependent product of eight monogenic
charge spaces: the i-th vector component is retained exactly if
its scalar-spinor charge plus the vector weight i is allowed.
The target is the actual homogeneous cubic-monogenic field with
the chosen charge, and the explicit polynomial preimage +
coefficient projection theorem proves surjectivity. This gives
the unrefined-to-refined rank transition without assuming that
the dimension of the total space divides evenly among deck
characters. The target itself has the separately verified
three-term charge-preserving Fischer decomposition. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfChargeKernelRank
open D4FluxRaritaActualPolynomialOps (F actual dp)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaHopfNullClifford (vectorWeight)
open D4FluxRaritaHopfPolynomialDirac
open D4FluxRaritaHopfPolynomialCharge
open D4FluxRaritaHopfPolynomialProjection
open D4FluxRaritaHopfVectorTransform
open D4FluxRaritaHopfTangencySurjectivity
open D4FluxRaritaWeylCliffordAlgebra (D Axis tangency)
open D4FluxRaritaPolynomialGrades
open D4FluxRaritaPolynomialChirality
open D4FluxRaritaPolynomialKernelRank (grade grade_mem)
open D4FluxRaritaChiralKernelRank (parity parity_mem)
def Dn:F→ₗ[ℂ] F:=∑i:Axis,(nullGamma i).comp (dp i)
theorem Dn_apply (f:F):Dn f=nullD f:=by simp [Dn,nullD,LinearMap.sum_apply]
variable (P:ℤ→Prop) [DecidablePred P]
def charge:Submodule ℂ F:=LinearMap.ker (projection P-LinearMap.id)
theorem charge_mem (f:F):f∈charge P↔selected P f:=by
  change projection P f-f=0 ↔selected P f
  rw [sub_eq_zero]
  constructor
  · intro h;rw [←h]
    exact mask_selected P f
  · exact mask_fixed P f
def poly (b:Bool) (d:ℂ):Submodule ℂ F:=(grade actual d⊓parity grading b)⊓charge P
theorem poly_mem (b:Bool) (d:ℂ) (f:F):f∈poly P b d↔
    (hom actual d f ∧chiral grading b f)∧selected P f:=by
  change ((f∈grade actual d ∧f∈parity grading b) ∧f∈charge P)↔_
  rw [grade_mem,parity_mem,charge_mem]
def NM (b:Bool) (d:ℂ):Submodule ℂ F:=poly P b d⊓LinearMap.ker Dn
def NC (b:Bool) (d:ℂ):Submodule ℂ F:=poly P b d⊓LinearMap.ker (Dn.comp (Dn.comp Dn))
theorem NM_mem (b:Bool) (d:ℂ) (f:F):f∈NM P b d↔
    (hom actual d f ∧chiral grading b f)∧selected P f∧nullD f=0:=by
  constructor
  · intro h
    have hp:=(poly_mem P b d f).mp h.1
    have hd:Dn f=0:=h.2
    rw [Dn_apply] at hd
    exact ⟨hp.1,hp.2,hd⟩
  · intro h
    have hp:f∈poly P b d:=(poly_mem P b d f).mpr ⟨h.1,h.2.1⟩
    have hd:Dn f=0:=(Dn_apply f).trans h.2.2
    exact ⟨hp,hd⟩
theorem NC_mem (b:Bool) (d:ℂ) (f:F):f∈NC P b d↔
    (hom actual d f ∧chiral grading b f)∧selected P f∧nullD (nullD (nullD f))=0:=by
  constructor
  · intro h
    have hp:=(poly_mem P b d f).mp h.1
    have hd:Dn (Dn (Dn f))=0:=h.2
    simp only [Dn_apply] at hd
    exact ⟨hp.1,hp.2,hd⟩
  · intro h
    have hp:f∈poly P b d:=(poly_mem P b d f).mpr ⟨h.1,h.2.1⟩
    have hd:Dn (Dn (Dn f))=0:=by simp only [Dn_apply];exact h.2.2
    exact ⟨hp,hd⟩
abbrev Source (b:Bool) (d:ℂ):=∀i:Axis, NM (fun q=>P (q+vectorWeight i)) b d

theorem projected_target (b:Bool) (d:ℕ) (w:Source P b (d:ℂ)):
    nullTangent (fun i=>(w i).1)∈NC P b ((d:ℂ)+1):=by
  let f:=fun i=>(w i).1
  have H (i:Axis):=(NM_mem (fun q=>P (q+vectorWeight i)) b (d:ℂ) _).mp (w i).2
  have hw:∀a,mono actual (d:ℂ) (vectorLift f a):=by
    intro a
    constructor
    · exact hom_sum _ fun i=>hom_smul (lift_hom _ _ (H i).1.1) _
    · rw [D_vector]
      have E:(fun i=>nullD (f i))=0:=by funext i;exact (H i).2.2
      rw [E,vector_zero];rfl
  have ch:∀i,chiral grading b (f i):=fun i=>(H i).1.2
  have HT:hom actual ((d:ℂ)+1) (nullTangent f):=hom_tangent fun i=>(H i).1.1
  have HC:chiral grading b (nullTangent f):=tangent_chiral ch
  have Hp:vectorMask P f=f:=by funext i;exact mask_fixed _ _ (H i).2.1
  have HS:selected P (nullTangent f):=by
    have E:=tangent_mask P f
    rw [Hp] at E
    rw [E];exact mask_selected P _
  have HD:nullD (nullD (nullD (nullTangent f)))=0:=by
    apply lift_injective
    rw [←D_intertwiner,←D_intertwiner,←D_intertwiner,←tangent_intertwiner,map_zero]
    exact D3_tangent actual _ fun i=>(hw i).2
  exact (NC_mem P b _ _).mpr ⟨⟨HT,HC⟩,HS,HD⟩

def mapT (b:Bool) (d:ℕ):Source P b (d:ℂ)→ₗ[ℂ] NC P b ((d:ℂ)+1) where
  toFun w:=⟨nullTangent (fun i=>(w i).1),projected_target P b d w⟩
  map_add' w v:=by
    apply Subtype.ext
    funext c s
    simp [nullTangent,Finset.sum_add_distrib,mul_add]
  map_smul' r w:=by
    apply Subtype.ext
    funext c s
    simp only [nullTangent,Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,
      MvPolynomial.smul_eq_C_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;ring
theorem mapT_surjective (b:Bool) (d:ℕ):Function.Surjective (mapT P b d):=by
  intro f
  have H:=(NC_mem P b _ _).mp f.2
  obtain ⟨w,hw,E⟩:=projected_surjective P d b f.1 H.1.1 H.1.2 H.2.2 H.2.1
  refine ⟨fun i=>⟨w i,(NM_mem (fun q=>P (q+vectorWeight i)) b _ _).mpr
    ⟨⟨(hw i).1,(hw i).2.2.1⟩,(hw i).2.2.2,(hw i).2.1⟩⟩,Subtype.ext E⟩

theorem charge_rank (b:Bool) (d:ℕ)
    [∀i:Axis,FiniteDimensional ℂ (NM (fun q=>P (q+vectorWeight i)) b (d:ℂ))]:
    Module.finrank ℂ (LinearMap.ker (mapT P b d))+
      Module.finrank ℂ (NC P b ((d:ℂ)+1))=
      ∑i:Axis,Module.finrank ℂ (NM (fun q=>P (q+vectorWeight i)) b (d:ℂ)):=by
  have R:LinearMap.range (mapT P b d)=⊤:=LinearMap.range_eq_top.mpr (mapT_surjective P b d)
  have H:=(mapT P b d).finrank_range_add_finrank_ker
  rw [R,finrank_top,Module.finrank_pi_fintype] at H
  omega
end AdS4CFT3.D4FluxRaritaHopfChargeKernelRank
#print axioms AdS4CFT3.D4FluxRaritaHopfChargeKernelRank.charge_rank
