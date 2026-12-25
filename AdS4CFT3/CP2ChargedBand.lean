import AdS4CFT3.CP2FormCount
/-! Horizontal PA-biform filtration at arbitrary two nonnegative degrees.
This includes both nontrivial Dirac line twists and does not posit a
CP² spinor character or a dimension for any one-form eigenspace. -/
noncomputable section
namespace AdS4CFT3.CP2ChargedBand
open CP2OneForm ProjectiveBiform MvPolynomial
open CP2FormBand (Bi H mulZ mulW dz_mem dw_mem)
abbrev Raw (a b:ℕ):=Fin 3→Bi a b
def ambient {a b:ℕ} (v:Raw a b):V:=fun i=>(v i).val
def radMap (a b:ℕ):Raw a b→ₗ[ℂ]Bi (a+1) b where
 toFun v:=⟨radial (ambient v),(Bi (a+1) b).sum_mem fun i _=>mulZ (v i).property i⟩
 map_add' x y:=by apply Subtype.ext;simp [radial,ambient,mul_add,Finset.sum_add_distrib]
 map_smul' c x:=by apply Subtype.ext;simp [radial,ambient,mul_smul_comm,Finset.smul_sum]
abbrev Level (a b:ℕ):=LinearMap.ker (radMap a b)
def val {a b:ℕ} (v:Level a b):V:=ambient v.val
theorem horizontal {a b:ℕ} (v:Level a b):radial (val v)=0:=congrArg Subtype.val v.property
theorem rad_onto (a b:ℕ):Function.Surjective (radMap a b):=by
 rintro ⟨f,h⟩
 let c:ℂ:=((a:ℂ)+1)⁻¹
 let v:Raw a b:=fun i=>c • (⟨dz i f,dz_mem h i⟩:Bi a b)
 refine ⟨v,Subtype.ext ?_⟩
 change (∑i,z i*(c • dz i f))=f
 simp_rw [mul_smul_comm];rw [←Finset.smul_sum,euZ h]
 rw [MvPolynomial.smul_eq_C_mul,←mul_assoc]
 have hc:c*((a:ℂ)+1)=1:=inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero a)
 have Cc:C c*((a+1:ℕ):P)=1:=by simpa [map_add] using congrArg (C:ℂ→+*P) hc
 rw [Cc,one_mul]
theorem rank (a b:ℕ):2*Module.finrank ℂ (Level a b)=a*(a+2)*(b+1)*(b+2):=by
 have J:=(radMap a b).finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr (rad_onto a b),finrank_top,biform_dimension] at J
 change _=Module.finrank ℂ ((i:Fin 3)→Bi a b) at J
 rw [Module.finrank_pi_fintype] at J
 simp only [Bi,biform_dimension,Fin.sum_univ_three] at J
 apply (Nat.cast_inj (R:=ℚ)).mp
 have E:=congrArg (fun t:ℕ=>(t:ℚ)) J
 simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_choose_two] at E ⊢
 linear_combination 2*E
theorem harmonic (p q:ℕ):2*Module.finrank ℂ (H p q)=(p+1)*(q+1)*(p+q+2):=by
 cases p with
 | zero=>
  rw [CP2FormCount.zero_antihol];apply (Nat.cast_inj (R:=ℚ)).mp
  push_cast;rw [Nat.cast_choose_two];push_cast;ring
 | succ p=>
  cases q with
  | zero=>
    have e:H (p+1) 0=⊤:=top_unique (fun v _=>mixed_axis_trace_zero 2 v.property (Or.inr rfl))
    rw [e,finrank_top,biform_dimension];simp only [Nat.reduceAdd,Nat.choose_self,mul_one]
    apply (Nat.cast_inj (R:=ℚ)).mp
    push_cast;rw [Nat.cast_choose_two];push_cast;ring
  | succ q=>
    have le:=Nat.mul_le_mul (Nat.choose_le_choose 2 (show p+2≤p+1+2 by omega))
      (Nat.choose_le_choose 2 (show q+2≤q+1+2 by omega))
    have E:Module.finrank ℂ (H (p+1) (q+1))+(p+2).choose 2*(q+2).choose 2=
       (p+1+2).choose 2*(q+1+2).choose 2:=by rw [dim_succ,Nat.sub_add_cancel le]
    apply (Nat.cast_inj (R:=ℚ)).mp;have Z:=congrArg (fun a:ℕ=>(a:ℚ)) E
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_choose_two,Nat.cast_succ] at Z ⊢
    linear_combination 2*Z
theorem increment (a b:ℕ):
 Module.finrank ℂ (Level a b)+(Module.finrank ℂ (H (a+1) b)+Module.finrank ℂ (H a (b+2)))=
 Module.finrank ℂ (Level (a+1) (b+1)):=by
 apply (Nat.cast_inj (R:=ℚ)).mp
 have P:=congrArg (fun n:ℕ=>(n:ℚ)) (rank a b)
 have Q:=congrArg (fun n:ℕ=>(n:ℚ)) (rank (a+1) (b+1))
 have G:=congrArg (fun n:ℕ=>(n:ℚ)) (harmonic (a+1) b)
 have C:=congrArg (fun n:ℕ=>(n:ℚ)) (harmonic a (b+2))
 simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at P Q G C ⊢
 linear_combination (P-Q+G+C)/2

theorem Tmem {a b:ℕ} (v:Level a (b+1)):T (val v)∈Bi a b:=
 (Bi a b).sum_mem fun i _=>dw_mem (v.val i).property i
theorem Smem {a b:ℕ} (v:Level (a+1) b):S (val v)∈Bi a (b+1):=by
 apply (Bi a (b+1)).add_mem
 · apply (Bi a (b+1)).add_mem
   · exact mulW ((Bi a b).sub_mem (dz_mem (v.val 2).property 1) (dz_mem (v.val 1).property 2)) 0
   · exact mulW ((Bi a b).sub_mem (dz_mem (v.val 0).property 2) (dz_mem (v.val 2).property 0)) 1
 · exact mulW ((Bi a b).sub_mem (dz_mem (v.val 1).property 0) (dz_mem (v.val 0).property 1)) 2
theorem gmem (a b:ℕ) (f:Bi (a+1) b) (i:Fin 3):grad (a+1) f.val i∈Bi (a+1) (b+1):=by
 apply (Bi (a+1) (b+1)).sub_mem (mixed_raise_mem 2 (dz_mem f.property i))
 rw [mul_assoc,←nsmul_eq_mul]
 exact (Bi (a+1) (b+1)).nsmul_mem (mulW f.property i) _
theorem cmem (a b:ℕ) (g:Bi a (b+1)) (i:Fin 3):curl g.val i∈Bi (a+1) b:=by
 fin_cases i <;> apply (Bi (a+1) b).sub_mem <;> apply mulZ <;> exact dw_mem g.property _
theorem gsing (a b:ℕ) (f:H a b) : T (grad a f.val.val)= -((a:P)*(b+2))*f.val.val := by
 rw [Tgrad f.val.property,show mixedTrace 2 f.val.val=0 from f.property];ring
theorem csing (a b:ℕ) (g:H a b) : S (curl g.val.val)= -(((a:P)+2)*b)*g.val.val := by
 rw [Scurl g.val.property,show mixedTrace 2 g.val.val=0 from g.property];ring
end AdS4CFT3.CP2ChargedBand
#print axioms AdS4CFT3.CP2ChargedBand.increment

