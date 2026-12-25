import AdS4CFT3.TwistedABJMActualTransverseDissipation
/-! # Polynomial transverse inverse from a physical local link chain

Assume dissipativity of every true oriented microscopic slope
and a positive lower bound d on self and consecutively matched
lower/upper links. No positive lower bound is required on all
long-distance edges. A staircase through actual holonomies
gives a graph Poincare estimate on the two-mean-zero subspace.
The resulting sup-norm inverse coefficient grows at most
32 N^3/d, even if distant interactions vanish exponentially.
The ordering of holonomies and the margin are explicit physical
hypotheses, not assumed for every Bethe vacuum.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {m k:ℕ}

def actualStaircaseMargin (Y:Flavors)(z:CoeffPoint (m+1))(d:ℝ):Prop:=
  (∀i j,0≤actualDissipativeCoefficient Y z i j)∧
  (∀i,d≤actualDissipativeCoefficient Y z i i)∧
  (∀i:Fin m,d≤actualDissipativeCoefficient Y z i.succ i.castSucc)

theorem actual_staircase_lower_distance(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d)(i:Fin (m+1)):
    ‖w (.inl i)-w (.inl 0)‖≤2*(i.val:ℝ)*Real.sqrt (actualTransverseDissipation Y z w/d):=by
  let t:=Real.sqrt (actualTransverseDissipation Y z w/d)
  change _≤2*(i.val:ℝ)*t
  induction i using Fin.induction with
  | zero=>simp
  | succ i IH=>
    have A:‖w (.inr i.castSucc)-w (.inl i.castSucc)‖≤t:=
      actual_transverse_link_cap Y z w H.1 d0 _ _ (H.2.1 _)
    have B:‖w (.inr i.castSucc)-w (.inl i.succ)‖≤t:=
      actual_transverse_link_cap Y z w H.1 d0 _ _ (H.2.2 _)
    have C:‖w (.inl i.succ)-w (.inl i.castSucc)‖≤2*t:=by
      calc
        _=‖(w (.inl i.succ)-w (.inr i.castSucc))+
            (w (.inr i.castSucc)-w (.inl i.castSucc))‖:=by congr 1;ring
        _≤‖w (.inl i.succ)-w (.inr i.castSucc)‖+‖w (.inr i.castSucc)-w (.inl i.castSucc)‖:=norm_add_le _ _
        _≤t+t:=add_le_add ((norm_sub_rev _ _).trans_le B) A
        _=_:=by ring
    calc
      _=‖(w (.inl i.succ)-w (.inl i.castSucc))+(w (.inl i.castSucc)-w (.inl 0))‖:=by congr 1;ring
      _≤‖w (.inl i.succ)-w (.inl i.castSucc)‖+‖w (.inl i.castSucc)-w (.inl 0)‖:=norm_add_le _ _
      _≤2*t+2*(i.castSucc.val:ℝ)*t:=add_le_add C IH
      _=_:=by simp [Fin.val_succ];ring

theorem actual_staircase_upper_distance(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d)(i:Fin (m+1)):
    ‖w (.inr i)-w (.inl 0)‖≤(2*(i.val:ℝ)+1)*Real.sqrt (actualTransverseDissipation Y z w/d):=by
  let t:=Real.sqrt (actualTransverseDissipation Y z w/d)
  calc
    _=‖(w (.inr i)-w (.inl i))+(w (.inl i)-w (.inl 0))‖:=by congr 1;ring
    _≤‖w (.inr i)-w (.inl i)‖+‖w (.inl i)-w (.inl 0)‖:=norm_add_le _ _
    _≤t+2*(i.val:ℝ)*t:=add_le_add (actual_transverse_link_cap Y z w H.1 d0 _ _ (H.2.1 _))
      (actual_staircase_lower_distance Y z w d0 H i)
    _=_:=by dsimp [t];ring

theorem actual_staircase_all_distance(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d)(u:CoeffIndex (m+1)):
    ‖w u-w (.inl 0)‖≤2*((m+1:ℕ):ℝ)*Real.sqrt (actualTransverseDissipation Y z w/d):=by
  have t0:=Real.sqrt_nonneg (actualTransverseDissipation Y z w/d)
  cases u with
  | inl i=>
    apply (actual_staircase_lower_distance Y z w d0 H i).trans
    apply mul_le_mul_of_nonneg_right _ t0
    have hi: (i.val:ℝ)<(m+1:ℕ):=by exact_mod_cast i.isLt
    linarith
  | inr j=>
    apply (actual_staircase_upper_distance Y z w d0 H j).trans
    apply mul_le_mul_of_nonneg_right _ t0
    have hj:(j.val:ℝ)≤m:=by exact_mod_cast (show j.val≤m by omega)
    push_cast
    linarith

theorem actual_staircase_center_origin_bound(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d)(M:actualZeroNodeMeans w):
    ‖w (.inl 0)‖≤2*((m+1:ℕ):ℝ)*Real.sqrt (actualTransverseDissipation Y z w/d):=by
  let N:ℝ:=((m+1:ℕ):ℝ)
  let t:=Real.sqrt (actualTransverseDissipation Y z w/d)
  have N0:0<N:=by dsimp [N];positivity
  have S:(∑i:Fin (m+1),(w (.inl 0)-w (.inl i)))=((m+1:ℕ):ℂ)*w (.inl 0):=by
    rw [sum_sub_distrib,(actual_zero_node_mean_sums w M).1,sub_zero]
    simp [nsmul_eq_mul]
  have B:N*‖w (.inl 0)‖≤N*(2*N*t):=by
    calc
      _=‖((m+1:ℕ):ℂ)*w (.inl 0)‖:=by rw [norm_mul,Complex.norm_natCast]
      _=‖∑i:Fin (m+1),(w (.inl 0)-w (.inl i))‖:=by rw [S]
      _≤∑i:Fin (m+1),‖w (.inl 0)-w (.inl i)‖:=norm_sum_le _ _
      _≤∑_:Fin (m+1),2*N*t:=sum_le_sum fun i _=>
        (norm_sub_rev _ _).trans_le (actual_staircase_all_distance Y z w d0 H (.inl i))
      _=_:=by simp [N] <;> ring
  exact le_of_mul_le_mul_left B N0

theorem actual_staircase_transverse_norm(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d)(M:actualZeroNodeMeans w):
    ‖w‖≤4*((m+1:ℕ):ℝ)*Real.sqrt (actualTransverseDissipation Y z w/d):=by
  let N:ℝ:=((m+1:ℕ):ℝ)
  let t:=Real.sqrt (actualTransverseDissipation Y z w/d)
  change ‖w‖≤4*N*t
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro u
  calc
    _=‖(w u-w (.inl 0))+w (.inl 0)‖:=by congr 1;ring
    _≤‖w u-w (.inl 0)‖+‖w (.inl 0)‖:=norm_add_le _ _
    _≤2*N*t+2*N*t:=add_le_add (actual_staircase_all_distance Y z w d0 H u)
      (actual_staircase_center_origin_bound Y z w d0 H M)
    _=_:=by ring

theorem actual_staircase_transverse_energy_lower(Y:Flavors)(z w:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d)(M:actualZeroNodeMeans w):
    d*‖w‖^2≤16*((m+1:ℕ):ℝ)^2*actualTransverseDissipation Y z w:=by
  let N:ℝ:=((m+1:ℕ):ℝ)
  let t:=Real.sqrt (actualTransverseDissipation Y z w/d)
  have T:‖w‖≤4*N*t:=actual_staircase_transverse_norm Y z w d0 H M
  have B:‖w‖^2≤(4*N*t)^2:=by
    exact pow_le_pow_left₀ (norm_nonneg _) T 2
  have S:t^2=actualTransverseDissipation Y z w/d:=Real.sq_sqrt
    (div_nonneg (actual_transverse_energy_nonnegative Y z w H.1) d0.le)
  rw [show (4*N*t)^2=16*N^2*t^2 by ring,S] at B
  have b:=mul_le_mul_of_nonneg_left B d0.le
  change _≤16*N^2*actualTransverseDissipation Y z w
  calc
    _≤d*(16*N^2*(actualTransverseDissipation Y z w/d)):=b
    _=_:=by field_simp <;>ring

theorem actual_staircase_transverse_inverse(k:ℕ)(Y:Flavors)(z:CoeffPoint (m+1))
    {d:ℝ}(d0:0<d)(H:actualStaircaseMargin Y z d)
    (w:CoeffPoint (m+1))(M:actualZeroNodeMeans w):
    ‖w‖≤(32*((m+1:ℕ):ℝ)^3/d)*‖actualCenteredLogVector (actualLogJacobianAction k Y z w)‖:=by
  let N:ℝ:=((m+1:ℕ):ℝ)
  let b:=actualCenteredLogVector (actualLogJacobianAction k Y z w)
  change ‖w‖≤(32*N^3/d)*‖b‖
  by_cases h:w=0
  · simp [h];positivity
  have W:0<‖w‖:=norm_pos_iff.mpr h
  have L:d*‖w‖^2≤16*N^2*actualTransverseDissipation Y z w:=
    actual_staircase_transverse_energy_lower Y z w d0 H M
  have U:actualTransverseDissipation Y z w≤2*N*‖w‖*‖b‖:=
    actual_transverse_energy_cap k Y z w M
  have B:d*‖w‖*‖w‖≤(32*N^3*‖b‖)*‖w‖:=by
    calc
      _=d*‖w‖^2:=by ring
      _≤16*N^2*actualTransverseDissipation Y z w:=L
      _≤16*N^2*(2*N*‖w‖*‖b‖):=mul_le_mul_of_nonneg_left U (by positivity)
      _=_:=by ring
  have C: d*‖w‖≤32*N^3*‖b‖:=le_of_mul_le_mul_right B W
  rw [div_mul_eq_mul_div,le_div_iff₀ d0,mul_comm ‖w‖ d]
  exact C

#print axioms actual_staircase_transverse_energy_lower
#print axioms actual_staircase_transverse_inverse
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
