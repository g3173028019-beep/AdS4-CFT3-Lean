import AdS4CFT3.CP2FormBand
/-! Exact ranks of all finite horizontal bands and both new Dolbeault
blocks on CP². Top (2,0) modes here carry coefficient Hopf charge −3. -/
noncomputable section
namespace AdS4CFT3.CP2FormCount
open CP2FormBand ProjectiveBiform
theorem one_forms (m:ℕ):2*Module.finrank ℂ (Level m)=m*(m+3)*(m+2)^2:=by
 apply (Nat.cast_inj (R:=ℚ)).mp
 have E:=congrArg (fun n:ℕ=>(n:ℚ)) (rank m)
 simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_choose_two,Nat.cast_ofNat,Nat.cast_one] at E ⊢
 linear_combination 2*E
theorem neutral (m:ℕ):Module.finrank ℂ (H m m)=(m+1)^3:=by
 exact ((congrArg (fun a=>Module.finrank ℂ (H a m)) (Nat.zero_add m)).symm).trans (DibaryonAdSModes.dimension m)
theorem zero_antihol (b:ℕ):Module.finrank ℂ (H 0 b)=(b+2).choose 2:=by
 have e:H 0 b=⊤:=top_unique (fun v _=>mixed_axis_trace_zero 2 v.property (Or.inl rfl))
 rw [e,finrank_top,biform_dimension];simp
theorem primitive (j:ℕ):2*Module.finrank ℂ (H j (j+3))=(j+1)*(j+4)*(2*j+5):=by
 cases j with
 | zero=>rw [zero_antihol];decide
 | succ j=>
  have E:=dim_succ 2 j (j+3)
  have le:(j+2).choose 2*(j+3+2).choose 2≤(j+1+2).choose 2*(j+3+1+2).choose 2:=
     Nat.mul_le_mul (Nat.choose_le_choose _ (by omega)) (Nat.choose_le_choose _ (by omega))
  apply (Nat.cast_inj (R:=ℚ)).mp
  have H:Module.finrank ℂ (CP2FormBand.H (j+1) (j+1+3))+
       (j+2).choose 2*(j+3+2).choose 2=(j+1+2).choose 2*(j+3+1+2).choose 2:=by
    rw [show j+1+3=j+3+1 by omega,E,Nat.sub_add_cancel le]
  have V:=congrArg (fun n:ℕ=>(n:ℚ)) H
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_choose_two,Nat.cast_ofNat,Nat.cast_one] at V ⊢
  linear_combination 2*V
theorem increment (m:ℕ):
 Module.finrank ℂ (Level m)+(Module.finrank ℂ (H (m+1) (m+1))+Module.finrank ℂ (H m (m+3)))=
 Module.finrank ℂ (Level (m+1)):=by
 rw [neutral]
 apply (Nat.cast_inj (R:=ℚ)).mp
 have E:=congrArg (fun n:ℕ=>(n:ℚ)) (one_forms m)
 have F:=congrArg (fun n:ℕ=>(n:ℚ)) (one_forms (m+1))
 have G:=congrArg (fun n:ℕ=>(n:ℚ)) (primitive m)
 simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at E F G ⊢
 linear_combination E/2-F/2+G/2
end AdS4CFT3.CP2FormCount
#print axioms AdS4CFT3.CP2FormCount.increment
