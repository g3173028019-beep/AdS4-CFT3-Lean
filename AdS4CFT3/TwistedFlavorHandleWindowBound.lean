import AdS4CFT3.TwistedFlavorHandlePressure
import AdS4CFT3.TwistedVacuumGram
/-!
# A finite occupied-window lower bound for the real handle

The triangular window overlap is a positive Gram kernel. It is bounded
above by exp(−distance), so m colors in an interval of width W force a
pair weight of at least c m²/(W+1), apart from the N missing diagonals.
No individual-spacing or continuum approximation is used. This is useful
for the genuine saddles because their rescaled radial law is tight.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Chamber Chamber.Homotopy Independent Baryonic RadialBethe

def pairCloud {N:ℕ} (r:Fin N→ℝ) : ℝ :=
  ∑ i,∑ j,Real.exp (-|r j-r i|)

theorem overlap_below_cloud (s:ℝ) : overlap 1 s≤Real.exp (-s) := by
  unfold overlap;apply max_le _ (Real.exp_pos _).le
  linarith only [Real.add_one_le_exp (-s)]

theorem occupied_cloud {N:ℕ} (J:Finset (Fin N)) (r:Fin N→ℝ) {u W:ℝ} (wp:0≤W)
    (cell:∀ i∈J,r i∈Icc u (u+W)) : (J.card:ℝ)^2/(W+1)≤pairCloud r := by
  let f:=fun (i j:Fin N)=>Real.exp (-|r j-r i|)
  have E:=window_cell_bound J r wp (by norm_num : (0:ℝ)<1) cell
  simp only [mul_one] at E
  have p (i j:Fin N) : overlap 1 |r i-r j|≤f i j := by rw [abs_sub_comm];exact overlap_below_cloud _
  have e: (∑ i∈J,∑ j∈J,overlap 1 |r i-r j|)≤∑ i,∑ j,f i j := by
    apply (sum_le_sum (s:=J) (fun i _=>sum_le_sum (s:=J) (fun j _=>p i j))).trans
    apply (sum_le_sum (s:=J) (fun i _=>sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun j _ _=>(Real.exp_pos _).le))).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _=>sum_nonneg (fun j _=>(Real.exp_pos _).le))
  apply (div_le_iff₀ (by linarith : 0<W+1)).mpr
  change _≤(∑ i,∑ j,f i j)*(W+1)
  rw [mul_comm _ (W+1)];exact E.trans (mul_le_mul_of_nonneg_left e (by linarith))

theorem pressure_from_cloud {N k:ℕ} {p:Region} {η:ℝ} {w:Point N}
    (hk:0<k) (S:State p (levelTime k hk) η w) :
    chemicalPressure p*(pairCloud (rpart w)-(N:ℝ))≤diskPairSum p w := by
  let f:=fun (i j:Fin N)=>Real.exp (-|rpart w j-rpart w i|)
  have off (i:Fin N) : (∑ j∈univ.erase i,f i j)+1=∑ j,f i j := by
    have H:=sum_erase_add univ (f i) (mem_univ i)
    simpa [f] using H
  have e:=congrArg (fun g:Fin N→ℝ=>∑ i,g i) (funext off)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  have H:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ.erase i)
    (fun j hj=>genuine_pair_pressure hk S (ne_of_mem_erase hj).symm))
  change (∑ i,∑ j∈univ.erase i,chemicalPressure p*f i j)≤diskPairSum p w at H
  simp only [←mul_sum] at H
  change chemicalPressure p*((∑ i,∑ j,f i j)-N)≤_
  rwa [←e,add_sub_cancel_right]

theorem finite_pressure_window {N k:ℕ} {p:Region} {η:ℝ} {w:Point N}
    (hk:0<k) (hp:0<p.α+p.β) (S:State p (levelTime k hk) η w)
    (J:Finset (Fin N)) {u W:ℝ} (wp:0≤W) (cell:∀ i∈J,rpart w i∈Icc u (u+W)) :
    chemicalPressure p*((J.card:ℝ)^2/(W+1)-N)≤diskPairSum p w :=
  (mul_le_mul_of_nonneg_left (sub_le_sub_right (occupied_cloud J _ wp cell) _) (chemical_pressure_pos hp).le).trans
    (pressure_from_cloud hk S)

#print axioms finite_pressure_window
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
