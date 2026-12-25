import AdS4CFT3.LensSpinorBands
/-! The antipodal quotient RP⁷ resolves the two possible lifts into
opposite alternating Dirac towers. For the standard lift the negative
ground multiplet survives; the alternative spin structure reverses all
spectral signs. The multiplicities below concern the realized
homogeneous polynomial monogenic KK modes. -/
noncomputable section
namespace AdS4CFT3.RPSevenDirac
open ABJM HopfClifford LensSpinorSections LensSpinorCoefficientCount MonogenicMultiplicity SpinorWeightCoordinates

def Good (t:ℤ) (d:ℕ) (b:Bool):Prop:=(2:ℤ)∣(d:ℤ)-t-(if b then 0 else 1)
instance (t:ℤ) (d:ℕ) (b:Bool):Decidable (Good t d b):=inferInstanceAs (Decidable ((2:ℤ)∣(d:ℤ)-t-(if b then 0 else 1)))
private theorem spinParity:∀s:State,(2:ℤ)∣weight s-(if bit s then 0 else 1):=by decide

theorem char_parity (t:ℤ) (d:ℕ) (b:Bool) (s:Weyl b) (e:Deg d):
    ((2:ℤ)∣charge e.val-(t+weight s.val)) ↔ Good t d b:=by
  have p:=spinParity s.val;rw [s.property] at p
  have h:=(biweight_total e.val).trans e.property
  unfold charge Good;omega

theorem counts (t:ℤ) (d:ℕ) (b:Bool):Fintype.card (Index 2 t d b)=if Good t d b then 8*(d+7).choose 7 else 0:=by
  by_cases h:Good t d b
  · rw [if_pos h]
    let e:Index 2 t d b≃Weyl b×Deg d:={toFun:=Subtype.val,invFun:=fun x=>⟨x,(char_parity t d b x.1 x.2).mpr h⟩,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    rw [Fintype.card_congr e,Fintype.card_prod,show Fintype.card (Weyl b)=8 by cases b <;> decide]
    congr 1
    let m:Sym MixedIndex d≃Deg d:=Sym.equivNatSum _ _
    rw [←Fintype.card_congr m,Sym.card_sym_eq_choose,show Fintype.card MixedIndex=8 by decide,show 8+d-1=d+7 by omega]
    simpa using (Nat.choose_symm (n:=d+7) (k:=d) (by omega)).symm
  · rw [if_neg h];apply Fintype.card_eq_zero_iff.mpr;exact ⟨fun x=>h ((char_parity t d b _ _).mp x.property)⟩

def mult (t:ℤ) (d:ℕ) (b:Bool):ℕ:=Module.finrank ℂ (SpinorChargedPrimitive.modes 2 t d b)
theorem integer_twist (t:ℤ) (d:ℕ) (b:Bool):mult t d b=if Good t d b then 8*(d+6).choose 6 else 0:=by
  cases d with
  | zero=>rw [mult,ground,counts];split_ifs <;> norm_num
  | succ d=>
    rw [mult,positive,counts,counts]
    have link:Good t (d+1) b ↔ Good t d (!b):=by cases b <;> simp [Good] <;> omega
    by_cases h:Good t (d+1) b
    · rw [if_pos h,if_pos (link.mp h),if_pos h]
      rw [show d+1+7=(d+7)+1 by omega,Nat.choose_succ_succ,Nat.mul_add,Nat.add_sub_cancel,show d+1+6=d+7 by omega]
    · rw [if_neg h,if_neg (mt link.mpr h),if_neg h]

/-- Outward normal convention: true is the negative-eigenvalue
branch; false is the positive one after normal Clifford multiplication. -/
def signed (t:ℤ) (d:ℕ):ℤ:=(mult t d false:ℤ)-(mult t d true:ℤ)
theorem standard (d:ℕ):signed 0 d= -((-1:ℤ)^d)*(8*(d+6).choose 6:ℕ):=by
  rw [signed,integer_twist,integer_twist]
  rcases Nat.even_or_odd d with e|o
  · rw [e.neg_one_pow]
    have h:Good 0 d true:=by rcases e with ⟨r,er⟩;simp [Good];omega
    have z:¬Good 0 d false:=by rcases e with ⟨r,er⟩;simp [Good];omega
    rw [if_pos h,if_neg z];push_cast;ring
  · rw [o.neg_one_pow]
    have h:Good 0 d false:=by rcases o with ⟨r,er⟩;simp [Good];omega
    have z:¬Good 0 d true:=by rcases o with ⟨r,er⟩;simp [Good];omega
    rw [if_pos h,if_neg z];push_cast;ring

theorem alternate (d:ℕ):signed 1 d= -signed 0 d:=by
  simp only [signed,integer_twist]
  have e₁:Good 1 d true ↔ Good 0 d false:=by simp [Good]
  have e₂:Good 1 d false ↔ Good 0 d true:=by simp [Good];omega
  simp only [e₁,e₂];ring

end AdS4CFT3.RPSevenDirac
#print axioms AdS4CFT3.RPSevenDirac.standard
#print axioms AdS4CFT3.RPSevenDirac.alternate

