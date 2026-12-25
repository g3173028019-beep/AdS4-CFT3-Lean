import AdS4CFT3.CP2OneForm
import AdS4CFT3.DibaryonAdSModes
/-! The finite homogeneous filtration of all horizontal polynomial forms.
This counts the actual kernel of contraction with the homogeneous radial
vector, not an a priori SU(3) character table. -/
noncomputable section
namespace AdS4CFT3.CP2FormBand
open CP2OneForm ProjectiveBiform MvPolynomial
abbrev Bi (a b:ℕ):=biSpace 2 a b
abbrev H (a b:ℕ):=harmonicBiforms 2 a b
abbrev Raw (m:ℕ):=Fin 3→Bi m (m+1)
def ambient {m:ℕ} (x:Raw m):V:=fun i=>(x i).val
theorem mulZ {a b:ℕ} {f:P} (h:f∈Bi a b) (i:Fin 3):z i*f∈Bi (a+1) b:=by
 have hF:IsWeightedHomogeneous (biWeight 2) f (a,b):=h
 simpa [Bi,biSpace,mem_weightedHomogeneousSubmodule,biWeight,add_comm] using
   (isWeightedHomogeneous_X ℂ (biWeight 2) (Sum.inl i)).mul hF
theorem mulW {a b:ℕ} {f:P} (h:f∈Bi a b) (i:Fin 3):w i*f∈Bi a (b+1):=by
 have hF:IsWeightedHomogeneous (biWeight 2) f (a,b):=h
 simpa [Bi,biSpace,mem_weightedHomogeneousSubmodule,biWeight,add_comm] using
   (isWeightedHomogeneous_X ℂ (biWeight 2) (Sum.inr i)).mul hF
theorem dz_mem {a b:ℕ} {f:P} (h:f∈Bi (a+1) b) (i:Fin 3):dz i f∈Bi a b:=by
 have HF:IsWeightedHomogeneous (biWeight 2) f (a+1,b):=h
 exact HF.pderiv (by simp [biWeight])
theorem dw_mem {a b:ℕ} {f:P} (h:f∈Bi a (b+1)) (i:Fin 3):dw i f∈Bi a b:=by
 have HF:IsWeightedHomogeneous (biWeight 2) f (a,b+1):=h
 exact HF.pderiv (by simp [biWeight])
def radMap (m:ℕ):Raw m→ₗ[ℂ]Bi (m+1) (m+1) where
 toFun x:=⟨radial (ambient x),(Bi (m+1) (m+1)).sum_mem fun i _=>mulZ (x i).property i⟩
 map_add' x y:=by apply Subtype.ext;simp [radial,ambient,mul_add,Finset.sum_add_distrib]
 map_smul' c x:=by apply Subtype.ext;simp [radial,ambient,mul_smul_comm,Finset.smul_sum]
abbrev Level (m:ℕ):=LinearMap.ker (radMap m)
def val {m:ℕ} (v:Level m):V:=ambient v.val
theorem horizontal {m:ℕ} (v:Level m):radial (val v)=0:=congrArg Subtype.val v.property
theorem rad_onto (m:ℕ):Function.Surjective (radMap m):=by
 rintro ⟨f,h⟩
 let c:ℂ:=((m:ℂ)+1)⁻¹
 let v:Raw m:=fun i=>c • (⟨dz i f,dz_mem h i⟩:Bi m (m+1))
 refine ⟨v,Subtype.ext ?_⟩
 change (∑i,z i*(c • dz i f))=f
 simp_rw [mul_smul_comm];rw [←Finset.smul_sum,euZ h]
 rw [MvPolynomial.smul_eq_C_mul,←mul_assoc]
 have hc:c*((m:ℂ)+1)=1:=inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m)
 have Cc:C c*((m+1:ℕ):P)=1:=by simpa [map_add] using congrArg (C:ℂ→+*P) hc
 rw [Cc,one_mul]
theorem rank (m:ℕ):
 Module.finrank ℂ (Level m)+((m+3).choose 2)^2=3*((m+2).choose 2)*((m+3).choose 2):=by
 have I:=(radMap m).finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr (rad_onto m),finrank_top,biform_dimension] at I
 change _=Module.finrank ℂ ((i:Fin 3)→Bi m (m+1)) at I
 rw [Module.finrank_pi_fintype] at I
 simp only [Bi,biform_dimension,Fin.sum_univ_three] at I
 change (m+3).choose 2*((m+3).choose 2)+Module.finrank ℂ (Level m)=
    (m+2).choose 2*((m+3).choose 2)+(m+2).choose 2*((m+3).choose 2)+(m+2).choose 2*((m+3).choose 2) at I
 rw [add_comm,pow_two,I];ring
theorem empty_rank:Module.finrank ℂ (Level 0)=0:=by
 have h:=rank 0
 change Module.finrank ℂ (Level 0)+9=9 at h;omega
theorem T_mem {m:ℕ} (v:Level m):T (val v)∈Bi m m:=
 (Bi m m).sum_mem fun i _=>dw_mem (v.val i).property i
theorem S_mem {m:ℕ} (v:Level (m+1)):S (val v)∈Bi m (m+3):=by
 apply (Bi m (m+3)).add_mem
 · apply (Bi m (m+3)).add_mem
   · exact mulW ((Bi m (m+2)).sub_mem (dz_mem (v.val 2).property 1) (dz_mem (v.val 1).property 2)) 0
   · exact mulW ((Bi m (m+2)).sub_mem (dz_mem (v.val 0).property 2) (dz_mem (v.val 2).property 0)) 1
 · exact mulW ((Bi m (m+2)).sub_mem (dz_mem (v.val 1).property 0) (dz_mem (v.val 0).property 1)) 2
theorem grad_mem (m:ℕ) (f:Bi (m+1) (m+1)) (i:Fin 3):grad (m+1) f.val i∈Bi (m+1) (m+2):=by
 apply (Bi (m+1) (m+2)).sub_mem (mixed_raise_mem 2 (dz_mem f.property i))
 rw [mul_assoc,←nsmul_eq_mul]
 exact (Bi (m+1) (m+2)).nsmul_mem (mulW f.property i) _
theorem curl_mem (m:ℕ) (f:Bi m (m+3)) (i:Fin 3):curl f.val i∈Bi (m+1) (m+2):=by
 fin_cases i <;> apply (Bi (m+1) (m+2)).sub_mem <;> apply mulZ <;> exact dw_mem f.property _
end AdS4CFT3.CP2FormBand
#print axioms AdS4CFT3.CP2FormBand.rank
