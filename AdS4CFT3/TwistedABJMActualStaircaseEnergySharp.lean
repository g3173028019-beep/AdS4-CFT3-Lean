import AdS4CFT3.TwistedABJMActualStaircaseInverse
import Mathlib.Algebra.Order.Chebyshev
/-! # Distinct physical staircase links: quadratic-rank inverse bound

Accounting for each active link only once in the signed energy
improves the earlier simple maximum-link path estimate. The path
has at most 2N links; Cauchy-Schwarz bounds its squared total
length by 2N times the sum of their squared displacements. These
are disjoint entries of the actual bipartite dissipation matrix.
The true centered log inverse is therefore bounded by 16N²/d
instead of 32N³/d, without any far-edge lower bound.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {m:ℕ}

def actualStairSelfStep(w:CoeffPoint (m+1))(i:Fin (m+1)):ℝ:=
  ‖w (.inr i)-w (.inl i)‖

def actualStairNextStep(w:CoeffPoint (m+1))(i:Fin (m+1)):ℝ:=
  if h:i.val+1<m+1 then ‖w (.inr i)-w (.inl ⟨i.val+1,h⟩)‖ else 0

def actualStairPathLength(w:CoeffPoint (m+1)):ℝ:=
  ∑i:Fin (m+1),(actualStairSelfStep w i+actualStairNextStep w i)

theorem actual_stair_self_step_nonneg(w:CoeffPoint (m+1))(i:Fin (m+1)):0≤actualStairSelfStep w i:=norm_nonneg _

theorem actual_stair_next_step_nonneg(w:CoeffPoint (m+1))(i:Fin (m+1)):0≤actualStairNextStep w i:=by
  unfold actualStairNextStep
  split <;> positivity

theorem actual_stair_next_step_succ(w:CoeffPoint (m+1))(i:Fin m):
    actualStairNextStep w i.castSucc=‖w (.inr i.castSucc)-w (.inl i.succ)‖:=by
  unfold actualStairNextStep
  have H:i.castSucc.val+1<m+1:=by simp
  rw [dite_eq_left H]
  rfl

theorem actual_stair_Iio_succ(i:Fin m):
    Finset.Iio i.succ=insert i.castSucc (Finset.Iio i.castSucc):=by
  ext j
  simp only [Finset.mem_Iio,Finset.mem_insert,Fin.ext_iff]
  change j.val < i.val + 1 ↔ j.val = i.val ∨ j.val < i.val
  omega

theorem actual_stair_partial_path_lower(w:CoeffPoint (m+1))(i:Fin (m+1)):
    ‖w (.inl i)-w (.inl 0)‖≤
      ∑j∈Finset.Iio i,(actualStairSelfStep w j+actualStairNextStep w j):=by
  induction i using Fin.induction with
  | zero=>
    rw [sub_self,norm_zero]
    exact sum_nonneg fun j _=>add_nonneg (actual_stair_self_step_nonneg w j) (actual_stair_next_step_nonneg w j)
  | succ i IH=>
    have D:‖w (.inl i.succ)-w (.inl i.castSucc)‖≤
        actualStairSelfStep w i.castSucc+actualStairNextStep w i.castSucc:=by
      rw [actual_stair_next_step_succ,actualStairSelfStep]
      calc
        _=‖(w (.inr i.castSucc)-w (.inl i.castSucc))-(w (.inr i.castSucc)-w (.inl i.succ))‖:=by congr 1;ring
        _≤_:=norm_sub_le _ _
    rw [actual_stair_Iio_succ,sum_insert (by simp)]
    calc
      _=‖(w (.inl i.succ)-w (.inl i.castSucc))+(w (.inl i.castSucc)-w (.inl 0))‖:=by congr 1;ring
      _≤_:= (norm_add_le _ _).trans (add_le_add D IH)

theorem actual_stair_path_distance(w:CoeffPoint (m+1))(u:CoeffIndex (m+1)):
    ‖w u-w (.inl 0)‖≤actualStairPathLength w:=by
  have P(i:Fin (m+1)):0≤actualStairSelfStep w i+actualStairNextStep w i:=
    add_nonneg (actual_stair_self_step_nonneg w i) (actual_stair_next_step_nonneg w i)
  cases u with
  | inl i=>
    apply (actual_stair_partial_path_lower w i).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>P j)
  | inr i=>
    calc
      _=‖(w (.inr i)-w (.inl i))+(w (.inl i)-w (.inl 0))‖:=by congr 1;ring
      _≤actualStairSelfStep w i+‖w (.inl i)-w (.inl 0)‖:=norm_add_le _ _
      _≤actualStairSelfStep w i+∑j∈Finset.Iio i,(actualStairSelfStep w j+actualStairNextStep w j):=
        add_le_add le_rfl (actual_stair_partial_path_lower w i)
      _≤(actualStairSelfStep w i+actualStairNextStep w i)+
          ∑j∈Finset.Iio i,(actualStairSelfStep w j+actualStairNextStep w j):=by
        linarith [actual_stair_next_step_nonneg w i]
      _=∑j∈insert i (Finset.Iio i),(actualStairSelfStep w j+actualStairNextStep w j):=by
        rw [sum_insert (by simp)]
      _≤actualStairPathLength w:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>P j)

theorem actual_stair_path_origin_bound(w:CoeffPoint (m+1))(M:actualZeroNodeMeans w):
    ‖w (.inl 0)‖≤actualStairPathLength w:=by
  have N0:0<((m+1:ℕ):ℝ):=by positivity
  have S:(∑i:Fin (m+1),(w (.inl 0)-w (.inl i)))=((m+1:ℕ):ℂ)*w (.inl 0):=by
    rw [sum_sub_distrib,(actual_zero_node_mean_sums w M).1,sub_zero]
    simp [nsmul_eq_mul]
  have B:((m+1:ℕ):ℝ)*‖w (.inl 0)‖≤((m+1:ℕ):ℝ)*actualStairPathLength w:=by
    calc
      _=‖((m+1:ℕ):ℂ)*w (.inl 0)‖:=by rw [norm_mul,Complex.norm_natCast]
      _=‖∑i:Fin (m+1),(w (.inl 0)-w (.inl i))‖:=by rw [S]
      _≤∑i:Fin (m+1),‖w (.inl 0)-w (.inl i)‖:=norm_sum_le _ _
      _≤∑_:Fin (m+1),actualStairPathLength w:=sum_le_sum fun i _=>
        (norm_sub_rev _ _).trans_le (actual_stair_path_distance w (.inl i))
      _=_:=by simp
  exact le_of_mul_le_mul_left B N0

theorem actual_stair_path_norm_bound(w:CoeffPoint (m+1))(M:actualZeroNodeMeans w):
    ‖w‖≤2*actualStairPathLength w:=by
  have T0:0≤actualStairPathLength w:=sum_nonneg fun i _=>
    add_nonneg (actual_stair_self_step_nonneg w i) (actual_stair_next_step_nonneg w i)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro u
  calc
    _=‖(w u-w (.inl 0))+w (.inl 0)‖:=by congr 1;ring
    _≤‖w u-w (.inl 0)‖+‖w (.inl 0)‖:=norm_add_le _ _
    _≤actualStairPathLength w+actualStairPathLength w:=add_le_add
      (actual_stair_path_distance w u) (actual_stair_path_origin_bound w M)
    _=_:=by ring

theorem actual_stair_two_steps_column_energy(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(H:actualStaircaseMargin Y z d)(i:Fin (m+1)):
    d*(actualStairSelfStep w i^2+actualStairNextStep w i^2)≤
      ∑q:Fin (m+1),actualDissipativeCoefficient Y z q i*‖w (.inr i)-w (.inl q)‖^2:=by
  let E(q:Fin (m+1)):=actualDissipativeCoefficient Y z q i*‖w (.inr i)-w (.inl q)‖^2
  have pos(q:Fin (m+1)):0≤E q:=mul_nonneg (H.1 q i) (sq_nonneg _)
  change _≤∑q:Fin (m+1),E q
  have A:d*actualStairSelfStep w i^2≤E i:=mul_le_mul_of_nonneg_right (H.2.1 i) (sq_nonneg _)
  by_cases J:i.val+1<m+1
  · let s:Fin (m+1):=⟨i.val+1,J⟩
    let q:Fin m:=⟨i.val,by omega⟩
    have q0:q.castSucc=i:=Fin.ext rfl
    have q1:q.succ=s:=Fin.ext rfl
    have G:d≤actualDissipativeCoefficient Y z s i:=by
      rw [←q0,←q1];exact H.2.2 q
    have B:d*actualStairNextStep w i^2≤E s:=by
      rw [actualStairNextStep,dite_eq_left J]
      exact mul_le_mul_of_nonneg_right G (sq_nonneg _)
    have ne:i≠s:=by intro eq;have :=congrArg Fin.val eq;dsimp [s] at this;omega
    calc
      _=d*actualStairSelfStep w i^2+d*actualStairNextStep w i^2:=by ring
      _≤E i+E s:=add_le_add A B
      _=∑j∈({i,s}:Finset (Fin (m+1))),E j:=by simp [ne]
      _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>pos j)
  · rw [actualStairNextStep,dite_eq_right J]
    simp only [zero_pow (by norm_num:2≠0),add_zero]
    exact A.trans (single_le_sum (fun j _=>pos j) (mem_univ i))

theorem actual_stair_distinct_energy(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(H:actualStaircaseMargin Y z d):
    d*(∑i:Fin (m+1),(actualStairSelfStep w i^2+actualStairNextStep w i^2))≤
      actualTransverseDissipation Y z w:=by
  rw [Finset.mul_sum,actualTransverseDissipation,Finset.sum_comm]
  exact sum_le_sum fun i _=>actual_stair_two_steps_column_energy Y z w H i

theorem actual_stair_path_energy_bound(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d):
    d*actualStairPathLength w^2≤2*((m+1:ℕ):ℝ)*actualTransverseDissipation Y z w:=by
  let a:=actualStairSelfStep w
  let b:=actualStairNextStep w
  have CS:(∑i:Fin (m+1),(a i+b i))^2≤((m+1:ℕ):ℝ)*∑i:Fin (m+1),(a i+b i)^2:=by
    simpa using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i:Fin (m+1)=>a i+b i))
  have P(i:Fin (m+1)):(a i+b i)^2≤2*(a i^2+b i^2):=by nlinarith [sq_nonneg (a i-b i)]
  have B:(∑i:Fin (m+1),(a i+b i)^2)≤2*∑i:Fin (m+1),(a i^2+b i^2):=by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _=>P i
  have E:d*(∑i:Fin (m+1),(a i^2+b i^2))≤actualTransverseDissipation Y z w:=
    actual_stair_distinct_energy Y z w H
  calc
    _≤d*(((m+1:ℕ):ℝ)*∑i:Fin (m+1),(a i+b i)^2):=
      mul_le_mul_of_nonneg_left CS d0.le
    _≤d*(((m+1:ℕ):ℝ)*(2*∑i:Fin (m+1),(a i^2+b i^2))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B (by positivity)) d0.le
    _=2*((m+1:ℕ):ℝ)*(d*∑i:Fin (m+1),(a i^2+b i^2)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left E (by positivity)

theorem actual_staircase_quadratic_energy_lower(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d)(M:actualZeroNodeMeans w):
    d*‖w‖^2≤8*((m+1:ℕ):ℝ)*actualTransverseDissipation Y z w:=by
  calc
    _≤d*(2*actualStairPathLength w)^2:=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (actual_stair_path_norm_bound w M) 2) d0.le
    _=4*(d*actualStairPathLength w^2):=by ring
    _≤4*(2*((m+1:ℕ):ℝ)*actualTransverseDissipation Y z w):=
      mul_le_mul_of_nonneg_left (actual_stair_path_energy_bound Y z w d0 H) (by norm_num)
    _=_:=by ring

theorem actual_staircase_quadratic_transverse_inverse(k:ℕ)(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d)(M:actualZeroNodeMeans w):
    ‖w‖≤(16*((m+1:ℕ):ℝ)^2/d)*‖actualCenteredLogVector (actualLogJacobianAction k Y z w)‖:=by
  let N:ℝ:=((m+1:ℕ):ℝ)
  let b:=actualCenteredLogVector (actualLogJacobianAction k Y z w)
  change ‖w‖≤(16*N^2/d)*‖b‖
  by_cases h:w=0
  · simp [h];positivity
  have W:0<‖w‖:=norm_pos_iff.mpr h
  have L:d*‖w‖^2≤8*N*actualTransverseDissipation Y z w:=
    actual_staircase_quadratic_energy_lower Y z w d0 H M
  have U:actualTransverseDissipation Y z w≤2*N*‖w‖*‖b‖:=
    actual_transverse_energy_cap k Y z w M
  have B:d*‖w‖*‖w‖≤(16*N^2*‖b‖)*‖w‖:=by
    calc
      _=d*‖w‖^2:=by ring
      _≤8*N*actualTransverseDissipation Y z w:=L
      _≤8*N*(2*N*‖w‖*‖b‖):=mul_le_mul_of_nonneg_left U (by positivity)
      _=_:=by ring
  have C:d*‖w‖≤16*N^2*‖b‖:=le_of_mul_le_mul_right B W
  rw [div_mul_eq_mul_div,le_div_iff₀ d0,mul_comm ‖w‖ d]
  exact C

#print axioms actual_stair_distinct_energy
#print axioms actual_staircase_quadratic_transverse_inverse
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
