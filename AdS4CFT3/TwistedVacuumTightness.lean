import AdS4CFT3.TwistedVacuumComparator
/-! # Genuine √N-scale tightness and prevention of microscopic collapse
These are a priori estimates on the *actual* finite-rank Bethe vacua.
Their rescaled absolute first moments are uniformly bounded; only
O(N^{3/2}) pairs can fall in the same interval of unit unscaled length.
No matching to trial holonomies is assumed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset MeasureTheory Real
theorem vacuum_first_moment {N:ℕ}{w:Point N}(hN:0<N)(S:State 1 w):
    (Real.pi/8)*(∑i,|rpart w i|)≤saddleScale*N*Real.sqrt N:=by
  let r:=rpart w
  let a:=fun i=>if 0≤r i then Real.pi/8 else -(Real.pi/8)
  have ok:allowed a:=by intro i;unfold a;split_ifs <;>constructor <;>linarith [Real.pi_pos]
  have each(i:Fin N):r i*a i=(Real.pi/8)*|r i|:=by
    unfold a;split_ifs with h
    · rw [abs_of_nonneg h];ring
    · rw [abs_of_neg (lt_of_not_ge h)];ring
  have nonneg(i j:Fin N):0≤vpair r a i j:=(potential_bounds _ (allowed_pair ok i j)).1
  have lo:(Real.pi/8)*(∑i,|r i|)≤yangYang r a:=by
    unfold yangYang;simp_rw [each];rw [←mul_sum];have v:0≤∑i,∑j,vpair r a i j:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>nonneg i j));linarith
  exact lo.trans ((saddle_max S ok).trans (finite_saddle_upper hN S))
theorem tail_mass {N:ℕ}{w:Point N}(hN:0<N)(S:State 1 w){R:ℝ}(hp:0<R):
    ((univ.filter (fun i=>R*Real.sqrt N≤|rpart w i|)).card:ℝ)*R≤(8*saddleScale/Real.pi)*N:=by
  let J:=univ.filter fun i=>R*Real.sqrt N≤|rpart w i|
  have e:=sum_le_sum (s:=J) (f:=fun _=>R*Real.sqrt N) (g:=fun i=>|rpart w i|) (fun i hi=>(mem_filter.mp hi).2)
  simp only [sum_const,nsmul_eq_mul] at e
  have en:=sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _=>abs_nonneg (rpart w i))
  have lo:=mul_le_mul_of_nonneg_left (e.trans en) (by positivity:0≤Real.pi/8)
  have a:=lo.trans (vacuum_first_moment hN S)
  have b:0<Real.sqrt N:=Real.sqrt_pos.mpr (by exact_mod_cast hN)
  change (J.card:ℝ)*R≤(8*saddleScale/Real.pi)*N
  apply (mul_le_mul_iff_left₀ b).mp
  apply (mul_le_mul_iff_right₀ (show 0<Real.pi/8 by positivity)).mp
  convert a using 1 <;>field_simp [Real.pi_ne_zero] <;>ring
theorem potential_one_pos:0<potential 1 0:=by
  have ha:angle 0:=by constructor <;>linarith [Real.pi_pos]
  have p:0<∫x in (1:ℝ)..2,ell x 0:=intervalIntegral.integral_pos (by norm_num) (ell_cont _).continuousOn
    (fun x _=>(ell_pos x ha).le) ⟨1,by norm_num,ell_pos _ ha⟩
  have eq:=intervalIntegral.integral_Ioi_sub_Ioi' (ell_int 1 ha) (ell_int 2 ha)
  change potential 1 0-potential 2 0=_ at eq;linarith [(potential_bounds 2 ha).1]
def closePairs {N:ℕ}(r:Fin N→ℝ):ℝ:=∑i,∑j,if |r i-r j|≤1 then (1:ℝ) else 0
theorem vacuum_close_pairs {N:ℕ}{w:Point N}(hN:0<N)(S:State 1 w):
    potential 1 0*closePairs (rpart w)≤2*saddleScale*N*Real.sqrt N:=by
  let r:=rpart w
  have ha:angle 0:=by constructor <;>linarith [Real.pi_pos]
  have ok:allowed (fun _:Fin N=>(0:ℝ)):=by intro i;constructor <;>linarith [Real.pi_pos]
  have cmp(i j:Fin N):potential 1 0*(if |r i-r j|≤1 then (1:ℝ) else 0)≤vpair r (fun _=>0) i j:=by
    change _≤potential (orderedGap r i j) (0+0);rw [zero_add];split_ifs with h
    · rw [mul_one];have gap:orderedGap r i j≤1:=by unfold orderedGap;split_ifs <;>linarith [(abs_le.mp h).1,(abs_le.mp h).2]
      linarith [support_r 1 (orderedGap r i j) ha,mul_nonpos_of_nonneg_of_nonpos (ell_pos 1 ha).le (sub_nonpos.mpr gap)]
    · rw [mul_zero];exact (potential_bounds _ ha).1
  have p:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>cmp i j))
  simp only [←mul_sum] at p
  have U:=(saddle_max S ok).trans (finite_saddle_upper hN S)
  change (∑i,r i*0)+(∑i,∑j,vpair r (fun _=>0) i j)/2≤_ at U
  simp only [mul_zero,sum_const_zero,zero_add] at U
  unfold closePairs;change potential 1 0*(∑i,∑j,if |r i-r j|≤1 then (1:ℝ) else 0)≤_
  linarith
#print axioms vacuum_first_moment
#print axioms vacuum_close_pairs
#print axioms tail_mass
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

