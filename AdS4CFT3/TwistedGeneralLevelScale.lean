import AdS4CFT3.TwistedGeneralLevelOrder
import AdS4CFT3.TwistedVacuumComparator
/-! # True arbitrary positive fixed level has at most N^{3/2} energy. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
private theorem level_gap_comparison {N:ℕ}(h:ℝ)(i j:Fin N):
    orderedGap (comparisonR h) i j=|(j:ℝ)-(i:ℝ)| * h:=by
  unfold orderedGap comparisonR;split_ifs with ij
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ij.le:(i:ℝ)≤(j:ℝ)))];ring
  · have ji : j ≤ i :=le_of_not_gt ij
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ji:(j:ℝ)≤(i:ℝ)))];ring
theorem level_finite_saddle_upper {N k:ℕ}(hk:0<k)(hN:0<N){w:Point N}(S:State (levelTime k hk) w):
    levelYang k (rpart w) (apart w)≤((k:ℝ)*Real.pi/4+3*maj/2)*(N:ℝ)*Real.sqrt N:=by
  let b:=Real.sqrt (N:ℝ)
  have bp:0<b:=Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have b2:b^2=(N:ℝ):=Real.sq_sqrt (by positivity)
  have b1:1≤b:=by apply Real.one_le_sqrt.mpr;exact_mod_cast hN
  let h:=b⁻¹;have hp:0<h:=inv_pos.mpr bp
  let x:Fin N→ℝ:=comparisonR h
  have xb(i:Fin N):|x i|≤b:=by
    have inN:(i:ℝ)≤(N:ℝ):=by exact_mod_cast (Nat.le_of_lt i.isLt)
    dsimp [x,comparisonR];rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos hp]
    dsimp [h];rw [←div_eq_mul_inv];apply (div_le_iff₀ bp).mpr;nlinarith
  have lin(i:Fin N):x i*apart w i≤b*(Real.pi/4):=by
    have a:|apart w i|≤Real.pi/4:=abs_le.mpr ⟨(angles S i).1.le,(angles S i).2.le⟩
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul (xb i) a (abs_nonneg _) bp.le))
  have li:=sum_le_sum (s:=univ) (fun i _=>lin i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at li
  have pair(i j:Fin N):vpair x (apart w) i j≤maj*Real.exp (- (|(j:ℝ)-(i:ℝ)| * h)):=by
    have e:=(potential_bounds (orderedGap x i j) (halfangles S i j)).2
    simpa only [x,level_gap_comparison,vpair] using e
  have pa:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>pair i j))
  simp only [←Finset.mul_sum] at pa
  have la:=exp_grid_bound N hp;have ub:(∑i:Fin N,∑j:Fin N,Real.exp (- (|(j:ℝ)-(i:ℝ)| * h)))≤3*N*b:=by
    dsimp [h] at la;rw [div_inv_eq_mul] at la;nlinarith [mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α:=ℝ) N)]
  have P:=pa.trans (mul_le_mul_of_nonneg_left ub maj_pos.le)
  have Z:=level_saddle_min hk S x
  change levelYang _ _ _≤(k:ℝ)*(∑i,x i*apart w i)+(∑i,∑j,vpair x (apart w) i j)/2 at Z
  change levelYang _ _ _≤((k:ℝ)*Real.pi/4+3*maj/2)*N*b
  have l:=mul_le_mul_of_nonneg_left li (Nat.cast_nonneg (α:=ℝ) k)
  nlinarith

#print axioms level_finite_saddle_upper
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
