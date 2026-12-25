import AdS4CFT3.TwistedVacuumMinimax
import AdS4CFT3.TwistedLattice
import AdS4CFT3.TwistedWeightTriangle
/-! # Unconditional natural N^{3/2} scale for the true finite-rank saddle
Test the exact mixed variational principle on uniformly spaced radii,
spacing 1/√N; every admissible angular profile is allowed. The positive
pair potential has an exponential tail with universal constant. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
def comparisonR {N:ℕ}(h:ℝ)(i:Fin N):ℝ:= -(i:ℝ)*h
private def arr (h:ℝ)(i j:ℕ):ℝ:=Real.exp (- (|(j:ℝ)-(i:ℝ)| * h))
private theorem gap_comparison {N:ℕ}(h:ℝ)(i j:Fin N):
    orderedGap (comparisonR h) i j=|(j:ℝ)-(i:ℝ)| * h:=by
  unfold orderedGap comparisonR;split_ifs with ij
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ij.le:(i:ℝ)≤(j:ℝ)))];ring
  · have ji : j ≤ i :=le_of_not_gt ij
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ji:(j:ℝ)≤(i:ℝ)))];ring
private theorem lattice (N:ℕ){h:ℝ}(hp:0<h):
    (∑i:Fin N,∑j:Fin N,arr h i j)≤N+2*(N:ℝ)/h:=by
  have cv (i:ℕ): (∑j:Fin N,arr h i j)=∑j∈range N,arr h i j:=Fin.sum_univ_eq_sum_range _ _
  simp_rw [cv];rw [Fin.sum_univ_eq_sum_range (fun i=>∑j∈range N,arr h i j) N,RadialBethe.square_split]
  have dia(i:ℕ):arr h i i=1:=by simp [arr]
  simp_rw [dia];simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  have arm(i l:ℕ):arr h i (i+l+1)+arr h (i+l+1) i=2*Real.exp (-1*h*((l:ℝ)+1)):=by
    have q:0≤(l:ℝ)+1:=by positivity
    unfold arr;push_cast
    rw [show (i:ℝ)+l+1-i=(l:ℝ)+1 by ring,show (i:ℝ)-(i+l+1)= -((l:ℝ)+1) by ring,abs_neg,abs_of_nonneg q]
    ring_nf
  have row(i:ℕ): (∑l∈range (neighbours N i), (arr h i (i+l+1)+arr h (i+l+1) i))≤2/h:=by
    simp_rw [arm];rw [←mul_sum]
    have d:=(mesh_bounds (b:=1) (h:=h) (by norm_num) hp (neighbours N i)).2
    rw [mesh_as_exponentials] at d
    apply (le_div_iff₀ hp).mpr;norm_num only [one_div,inv_one] at d
    nlinarith
  have sum:=sum_le_sum (s:=range N) (fun i _=>row i)
  simp only [sum_const,card_range,nsmul_eq_mul] at sum
  unfold RadialBethe.triangle;linarith [show (N:ℝ)*(2/h)=2*(N:ℝ)/h by ring]
def saddleScale:ℝ:=Real.pi/4+3*maj/2
theorem saddleScale_pos:0<saddleScale:=by unfold saddleScale;positivity [maj_pos]
theorem finite_saddle_upper {N:ℕ}(hN:0<N){w:Point N}(S:State 1 w):
    yangYang (rpart w) (apart w)≤saddleScale*(N:ℝ)*Real.sqrt N:=by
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
  have pair(i j:Fin N):vpair x (apart w) i j≤maj*arr h i j:=by
    have e:=(potential_bounds (orderedGap x i j) (halfangles S i j)).2
    simpa only [x,gap_comparison,vpair,arr] using e
  have pa:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>pair i j))
  simp only [←Finset.mul_sum] at pa
  have la:=lattice N hp;have ub:(∑i:Fin N,∑j:Fin N,arr h i j)≤3*N*b:=by
    dsimp [h] at la;rw [div_inv_eq_mul] at la;nlinarith [mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α:=ℝ) N)]
  have P:=pa.trans (mul_le_mul_of_nonneg_left ub maj_pos.le)
  have Z:=saddle_min S x
  change yangYang _ _≤(∑i,x i*apart w i)+(∑i,∑j,vpair x (apart w) i j)/2 at Z
  change yangYang _ _≤saddleScale*N*b
  unfold saddleScale;linarith
/-- Universal finite lattice kernel mass; no Bethe equation is required. -/
theorem exp_grid_bound (N:ℕ){h:ℝ}(hp:0<h):
    (∑i:Fin N,∑j:Fin N,Real.exp (- (|(j:ℝ)-(i:ℝ)| * h)))≤N+2*(N:ℝ)/h:=lattice N hp
#print axioms finite_saddle_upper
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

