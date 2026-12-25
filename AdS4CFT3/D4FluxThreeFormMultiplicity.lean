import AdS4CFT3.D4FluxThreeFormHopfBranching
import AdS4CFT3.D4FluxPseudoscalarKKTowers

/-! # Dimensions of the parity-odd supergravity towers before/after descent

Summing the six SU(4) Weyl polynomials over every weight branch gives
the same SO(8) dimension on each spherical curl helicity at every level p.
The equality of totals does NOT pass to the lens. At p=0 we resolve both
35-dimensional spaces completely by U(1) charge, exhibiting the different
neutral dimensions and both distinct enhancement loci k=2 and k=4. -/
namespace AdS4CFT3.D4FluxThreeFormMultiplicity
open D4FluxThreeFormHopfBranching (branch dim weyl heavy light projected charged unprojected)
def sphereDim (p:ℚ):ℚ:=(p+1)*(p+2)*(p+3)*(p+5)*(p+6)*(p+7)/36
/-- Partial sum of the six SU(4) dimensions at indices strictly below r. -/
def partialSum (h:Bool) (p r:ℚ):ℚ:=if h then
  r*(r+1)*(10*p^3*r+35*p^3-15*p^2*r^2+45*p^2*r+348*p^2
    +6*p*r^3-81*p*r^2-61*p*r+1099*p+24*r^3-84*r^2-336*r+1026)/36
  else r*(10*p^3*r^2+45*p^3*r+53*p^3-15*p^2*r^3+30*p^2*r^2+339*p^2*r+474*p^2
    +6*p*r^4-75*p*r^3-106*p*r^2+714*p*r+1297*p+24*r^4-60*r^3-240*r^2+420*r+1116)/36
theorem weight_step (h:Bool) (p i:ℕ):
    (∑j:Fin 6,dim (branch h p i j))=partialSum h p ((i:ℚ)+1)-partialSum h p i := by
  cases h <;>simp [partialSum,Fin.sum_univ_succ,branch,dim,weyl,light,heavy,Matrix.cons_val_succ] <;>push_cast <;>ring
theorem integrate_weights (h:Bool) (p r:ℕ):(∑i∈Finset.range r,∑j:Fin 6,dim (branch h p i j))=partialSum h p r := by
  induction r with
  | zero=>simp [partialSum]
  | succ r ih=>rw [Finset.sum_range_succ,ih,weight_step,Nat.cast_succ];ring
theorem sphere (h:Bool) (p:ℕ):unprojected h p=sphereDim p:=by
  rw [unprojected,integrate_weights,Nat.cast_add,Nat.cast_one];cases h <;>simp [partialSum,sphereDim] <;>ring
theorem equal_total (p:ℕ):unprojected true p=unprojected false p:=by rw [sphere,sphere]
theorem light_charge (q:ℤ):
    charged q false 0=(if q=0 then 15 else if q= -2 ∨ q=2 then 10 else 0) := by
  norm_num [charged,branch,light,dim,weyl,Fin.sum_univ_succ,Matrix.cons_val_succ]
  split_ifs <;>norm_num <;>omega
theorem heavy_charge (q:ℤ):
    charged q true 0=(if q=0 then 21 else if q= -2 ∨ q=2 then 6 else if q= -4 ∨ q=4 then 1 else 0) := by
  norm_num [charged,branch,heavy,dim,weyl,Fin.sum_univ_succ,Matrix.cons_val_succ]
  split_ifs <;>norm_num <;>omega
theorem light_ground (k:ℕ):
    projected k false 0=15+(if k∣2 then 20 else 0) := by
  have h:(k:ℤ)∣2 ↔k∣2:=by exact_mod_cast Iff.rfl
  simp only [projected,Finset.range_one,Finset.sum_singleton,Fin.sum_univ_succ]
  by_cases a:k∣2 <;>simp_all [branch,light,dim,weyl,Matrix.cons_val_succ,dvd_neg] <;>norm_num at *
theorem heavy_ground (k:ℕ):
    projected k true 0=21+(if k∣2 then 12 else 0)+(if k∣4 then 2 else 0) := by
  have h:(k:ℤ)∣2 ↔k∣2:=by exact_mod_cast Iff.rfl
  have j:(k:ℤ)∣4 ↔k∣4:=by exact_mod_cast Iff.rfl
  simp only [projected,Finset.range_one,Finset.sum_singleton,Fin.sum_univ_succ]
  by_cases a:k∣2 <;>by_cases b:k∣4 <;>simp_all [branch,heavy,dim,weyl,Matrix.cons_val_succ,dvd_neg] <;>norm_num at *
theorem level_four:projected 4 false 0=15 ∧projected 4 true 0=23 := by
  rw [light_ground,heavy_ground];norm_num
theorem geometric_gap (p:ℕ):0<sphereDim p := by unfold sphereDim;positivity
end AdS4CFT3.D4FluxThreeFormMultiplicity
#print axioms AdS4CFT3.D4FluxThreeFormMultiplicity.sphere
#print axioms AdS4CFT3.D4FluxThreeFormMultiplicity.heavy_ground
