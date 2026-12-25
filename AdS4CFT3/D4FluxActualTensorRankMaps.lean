import AdS4CFT3.D4FluxActualTensorHarmonicCoordinates
import AdS4CFT3.D4FluxActualTensorHarmonicLift
import AdS4CFT3.D4FluxActualTensorDivergenceSection
import AdS4CFT3.D4FluxActualTensorSymmetricGradient

/-! # Actual trace, divergence and normal rank-nullity sequence

All maps are restrictions of the actual polynomial operations.
The three successive kernels in the symmetric harmonic tensor
space impose tracefreeness, divergencefreeness and normal
tangency respectively. The last is exactly the true TT space.
The targets of the last map are the actual coclosed harmonic
vectors, themselves the kernel of the genuine vector divergence.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorRankMaps
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualScalarHarmonicTop (scalar_derivative_or_zero)
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualTensorHarmonicLift
open D4FluxActualTensorDivergenceSection
open D4FluxActualTensorSymmetricGradient
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

def traceMap (n:ℕ):SH n→ₗ[ℂ]H n where
  toFun T:=⟨traceField T.1,(H_mem _ _).mpr (trace_h T.2.1)⟩
  map_add' T U:=Subtype.ext (by
    change traceField (T.1+U.1)=traceField T.1+traceField U.1
    simp only [traceField,Pi.add_apply,Finset.sum_add_distrib])
  map_smul' a T:=Subtype.ext (trace_smul a T.1)
abbrev STF (n:ℕ):=LinearMap.ker (traceMap n)
theorem trace_surj (n:ℕ):Function.Surjective (traceMap n):=by
  intro f
  let T:Field:=(1/8:ℂ) • identity f.1
  have G:tensorHarmonic n T:=fun i=>h_smul _ (identity_h ((H_mem _ _).mp f.2) i)
  have S:symmetric T:=fun i j=>by
    change (1/8:ℂ) • identity f.1 (i,j)= (1/8:ℂ) • identity f.1 (j,i)
    rw [identity_sym]
  refine ⟨⟨T,⟨G,S⟩⟩,Subtype.ext ?_⟩
  change traceField T=f.1
  rw [show T=(1/8:ℂ) • identity f.1 from rfl,trace_smul,identity_trace,smul_smul]
  norm_num
abbrev STFField (n:ℕ) (T:STF n):Field:=T.1.1
theorem STF_good (n:ℕ) (T:STF n):ST n (STFField n T):=
  ⟨T.1.2.1,T.1.2.2,congrArg Subtype.val (LinearMap.mem_ker.mp T.2)⟩
def STFof (n:ℕ) (T:Field) (h:ST n T):STF n:=
  ⟨⟨T,⟨h.1,h.2.1⟩⟩,by
    apply LinearMap.mem_ker.mpr
    exact Subtype.ext h.2.2⟩

def tensorDivMap (n:ℕ):STF (n+2)→ₗ[ℂ]V (n+1) where
  toFun T:=⟨fun j=>divergence (STFField _ T) j,(V_mem _ _).mpr (fun j=>
    h_sum _ _ (fun i _=>by simpa using scalar_derivative_or_zero (T.1.2.1 (i,j)) i))⟩
  map_add' T U:=Subtype.ext (by
    funext j
    simp only [STFField,Submodule.coe_add,Pi.add_apply,divergence,map_add,Finset.sum_add_distrib])
  map_smul' a T:=Subtype.ext (by
    funext j
    exact divergence_smul a (STFField _ T) j)
theorem tensorDiv_surj (n:ℕ):Function.Surjective (tensorDivMap n):=by
  intro v
  obtain ⟨T,hT,E⟩:=divergence_surjective ((V_mem _ _).mp v.2)
  exact ⟨STFof _ T hT,Subtype.ext E⟩
abbrev SD (n:ℕ):=LinearMap.ker (tensorDivMap n)
abbrev SDField (n:ℕ) (T:SD n):Field:=STFField _ T.1
theorem SD_good (n:ℕ) (T:SD n):Good (n+2) (SDField n T):=by
  have h:=STF_good _ T.1
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  have E:=congrArg Subtype.val (LinearMap.mem_ker.mp T.2)
  exact fun j=>congrFun E j
def SDof (n:ℕ) (T:Field) (h:Good (n+2) T):SD n:=
  ⟨STFof _ T ⟨h.1,h.2.1,h.2.2.1⟩,by
    apply LinearMap.mem_ker.mpr
    exact Subtype.ext (funext h.2.2.2)⟩

def vecDivMap (n:ℕ):V (n+1)→ₗ[ℂ]H n where
  toFun v:=⟨vD v.1,(H_mem _ _).mpr (by simpa using vD_h ((V_mem _ _).mp v.2))⟩
  map_add' v w:=Subtype.ext (vD_add v.1 w.1)
  map_smul' a v:=Subtype.ext (vD_smul a v.1)
theorem vecDiv_surj (n:ℕ):Function.Surjective (vecDivMap n):=by
  intro f
  obtain ⟨v,hv,E⟩:=vector_div_surj n ((H_mem _ _).mp f.2)
  exact ⟨⟨v,(V_mem _ _).mpr hv⟩,Subtype.ext E⟩
abbrev VD (n:ℕ):=LinearMap.ker (vecDivMap n)

def normalMap (n:ℕ):SD n→ₗ[ℂ]VD (n+2) where
  toFun T:=⟨⟨fun j=>normal (SDField n T) j,(V_mem _ _).mpr (normal_harmonic (SD_good _ T))⟩,by
    apply LinearMap.mem_ker.mpr
    exact Subtype.ext (normal_divergence (SD_good _ T))⟩
  map_add' T U:=Subtype.ext (Subtype.ext (by
    funext j
    simp only [SDField,STFField,Submodule.coe_add,Pi.add_apply,normal,mul_add,Finset.sum_add_distrib]))
  map_smul' a T:=Subtype.ext (Subtype.ext (by
    funext j
    simp only [SDField,STFField,Submodule.coe_smul,Pi.smul_apply,normal,mul_smul_comm,←Finset.smul_sum,RingHom.id_apply]))
theorem normalMap_surj (n:ℕ):Function.Surjective (normalMap n):=by
  intro u
  have hD:vD u.1.1=0:=congrArg Subtype.val (LinearMap.mem_ker.mp u.2)
  obtain ⟨T,hT,E⟩:=normal_surjective (n:=n+2) (by omega) ((V_mem _ _).mp u.1.2) hD
  exact ⟨SDof n T hT,Subtype.ext (Subtype.ext E)⟩
abbrev TTKer (n:ℕ):=LinearMap.ker (normalMap n)
theorem TTKer_physical (n:ℕ) (T:SD n):T∈TTKer n↔tensorTT (n+2) (SDField n T):=by
  rw [TTKer,LinearMap.mem_ker,normal_kernel (SD_good _ T)]
  constructor
  · intro h
    exact congrArg (fun u:VD (n+2)=>u.1.1) h
  · intro h
    exact Subtype.ext (Subtype.ext h)
end D4FluxActualTensorRankMaps
#print axioms AdS4CFT3.D4FluxActualTensorRankMaps.tensorDiv_surj
#print axioms AdS4CFT3.D4FluxActualTensorRankMaps.normalMap_surj
