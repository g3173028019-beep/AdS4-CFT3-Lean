import AdS4CFT3.MonopoleLandau
import AdS4CFT3.CompactFourKK
/-! Weyl summability derived from the explicit monopole spectrum on
two compact factors, with all multiplicities. -/
noncomputable section
namespace AdS4CFT3.MonopoleWeyl
open MonopoleLandau CompactFourKK
abbrev Slot (p:ℤ):=Σn:ℕ,Fin (copies p n)
def mass (p:ℤ) (R:ℝ) (i:Slot p):ℝ:=level p i.1/R
theorem pos (p:ℤ) {R:ℝ} (h:0<R) (i:Slot p):0<mass p R i:=div_pos (level_pos _ _) h
theorem gap (p:ℤ) (n:ℕ):(n:ℝ)+1≤level p n:=by
  rw [level,Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [mul_nonneg (show 0≤(n:ℝ)+1 by positivity) (Nat.cast_nonneg p.natAbs : (0:ℝ)≤_)]
theorem copies_le (p:ℤ) (n:ℕ):(copies p n:ℝ)≤(2+p.natAbs)*((n:ℝ)+1):=by
  unfold copies;push_cast;nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤_) (Nat.cast_nonneg p.natAbs : (0:ℝ)≤_)]
theorem shell_sum (p:ℤ) {x:ℝ} (hx:2<x):Summable fun n:ℕ=>(copies p n:ℝ)*(1/level p n)^x:=by
  have hpow:Summable (fun n:ℕ=>((n:ℝ)+1)^(1-x)):=by
    simpa using (summable_nat_add_iff (f:=fun n:ℕ=>(n:ℝ)^(1-x)) 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  apply (hpow.mul_left (2+(p.natAbs:ℝ))).of_nonneg_of_le
  · intro n;exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (one_div_nonneg.mpr (level_pos p n).le) _)
  · intro n
    have hp:0<(n:ℝ)+1:=by positivity
    have w:(1/level p n)^x≤((n:ℝ)+1)^(-x):=by
      rw [one_div,←Real.rpow_neg_eq_inv_rpow];exact Real.rpow_le_rpow_of_nonpos hp (gap p n) (by linarith)
    calc
      _≤((2+(p.natAbs:ℝ))*((n:ℝ)+1))*(((n:ℝ)+1)^(-x)):=mul_le_mul (copies_le p n) w (Real.rpow_nonneg (one_div_nonneg.mpr (level_pos p n).le) _) (by positivity)
      _=_:=by rw [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one];ring
theorem sphere (p:ℤ) {R x:ℝ} (h:0<R) (hx:2<x):Summable (fun i:Slot p=>(1/mass p R i)^x):=by
  rw [summable_sigma_of_nonneg (fun i=>Real.rpow_nonneg (one_div_nonneg.mpr (pos p h i).le) x)]
  refine ⟨fun n=>(hasSum_fintype _).summable,?_⟩
  convert (shell_sum p hx).mul_left (R^x) using 1
  funext n
  simp only [mass,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show 1/(level p n/R)=R*(1/level p n) by simp [one_div,inv_div,div_eq_mul_inv,mul_comm],Real.mul_rpow h.le (one_div_nonneg.mpr (level_pos p n).le)];ring
theorem paired (p q:ℤ) {R T x:ℝ} (hr:0<R) (ht:0<T) (hx:4<x):
    Summable (fun i:Slot p×Slot q=>(1/energy (mass p R i.1) (mass q T i.2))^x):=by
  have hh:2<x/2:=by linarith
  have hf (i:Slot p):0≤(1/mass p R i)^(x/2):=Real.rpow_nonneg (one_div_nonneg.mpr (pos p hr i).le) _
  have hg (i:Slot q):0≤(1/mass q T i)^(x/2):=Real.rpow_nonneg (one_div_nonneg.mpr (pos q ht i).le) _
  apply ((sphere p hr hh).mul_of_nonneg (sphere q ht hh) hf hg).of_nonneg_of_le
  · intro i;exact Real.rpow_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) _
  · rintro ⟨i,j⟩;convert split_bound (p:=x/2) (q:=x/2) (pos p hr i) (pos q ht j) (by linarith) (by linarith) using 1 <;>ring_nf
end AdS4CFT3.MonopoleWeyl
#print axioms AdS4CFT3.MonopoleWeyl.sphere
#print axioms AdS4CFT3.MonopoleWeyl.paired
