import AdS4CFT3.TwistedABJMActualDissipativeAdmittanceInverse
/-! # Sum the genuine node-energy estimates before taking sup norms

For the actual full Bethe log derivative, use the Euclidean
squared node norm X=Σ|w_u|², Y=Σ|(Jw)_u|². Signed energy satisfies
E²≤XY. A node current squared is bounded by M times only its own
incident energy; summing all node incident energies counts each
bipartite edge exactly twice. Thus k²X≤2Y+4ME, and
X≤(2/k+4M/k²)²Y. Converting at the end gives sup inverse
sqrt(2N)(2/k+4M/k²), rather than the earlier linear-N factor.
The hypotheses are the identical genuine dissipative admittance
inequalities, with no ordering/connectivity or mean-mode premise.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def actualLogEuclideanSq(w:CoeffPoint N):ℝ:=∑u:CoeffIndex N,‖w u‖^2

theorem actual_log_euclidean_nonneg(w:CoeffPoint N):0≤actualLogEuclideanSq w:=
  sum_nonneg fun _ _=>sq_nonneg _

theorem actual_log_euclidean_sup_upper(w:CoeffPoint N):
    actualLogEuclideanSq w≤2*(N:ℝ)*‖w‖^2:=by
  unfold actualLogEuclideanSq
  calc
    _≤∑_:CoeffIndex N,‖w‖^2:=sum_le_sum fun u _=>pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ u) 2
    _=_:=by simp [CoeffIndex] <;> ring <;> simp

theorem actual_log_euclidean_sup_lower(w:CoeffPoint N):
    ‖w‖^2≤actualLogEuclideanSq w:=by
  have P:‖w‖≤Real.sqrt (actualLogEuclideanSq w):=by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro u
    exact (Real.le_sqrt (norm_nonneg _) (actual_log_euclidean_nonneg w)).mpr
      (single_le_sum (fun t _=>sq_nonneg ‖w t‖) (mem_univ u))
  exact (pow_le_pow_left₀ (norm_nonneg _) P 2).trans_eq (Real.sq_sqrt (actual_log_euclidean_nonneg w))

theorem actual_full_energy_euclidean_square(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)
    (D:∀i j,0≤actualDissipativeCoefficient Y z i j):
    actualTransverseDissipation Y z w^2≤actualLogEuclideanSq w*
      actualLogEuclideanSq (actualLogJacobianAction k Y z w):=by
  let b:=actualLogJacobianAction k Y z w
  have P(u:CoeffIndex N):|(conj (w u)*b u).im|≤‖w u‖*‖b u‖:=by
    apply (Complex.abs_im_le_norm _).trans_eq
    rw [norm_mul,Complex.norm_conj]
  have L:actualTransverseDissipation Y z w≤∑u:CoeffIndex N,‖w u‖*‖b u‖:=by
    rw [actual_original_signed_node_work k Y z w,Fintype.sum_sum_type]
    change (∑i:Fin N,(conj (w (.inl i))*b (.inl i)).im)-
      (∑j:Fin N,(conj (w (.inr j))*b (.inr j)).im)≤_
    have L: (∑i:Fin N,(conj (w (.inl i))*b (.inl i)).im)≤
        ∑i:Fin N,‖w (.inl i)‖*‖b (.inl i)‖:=
      sum_le_sum fun i _=>(le_abs_self _).trans (P (.inl i))
    have U: -(∑j:Fin N,(conj (w (.inr j))*b (.inr j)).im)≤
        ∑j:Fin N,‖w (.inr j)‖*‖b (.inr j)‖:=by
      rw [←sum_neg_distrib]
      exact sum_le_sum fun j _=>(neg_le_abs _).trans (P (.inr j))
    linarith
  have E0:=actual_transverse_energy_nonnegative Y z w D
  have CS:=sum_mul_sq_le_sq_mul_sq (univ:Finset (CoeffIndex N)) (fun u=>‖w u‖) (fun u=>‖b u‖)
  exact (pow_le_pow_left₀ E0 L 2).trans CS

def actualIncidentDissipation(Y:Flavors)(z w:CoeffPoint N)(u:CoeffIndex N):ℝ:=
  actualEdgeBudgetRowSum (fun i j=>actualDissipativeCoefficient Y z i j*‖w (.inr j)-w (.inl i)‖^2) u

theorem actual_incident_dissipation_total(Y:Flavors)(z w:CoeffPoint N):
    (∑u:CoeffIndex N,actualIncidentDissipation Y z w u)=2*actualTransverseDissipation Y z w:=by
  rw [Fintype.sum_sum_type]
  unfold actualIncidentDissipation actualEdgeBudgetRowSum actualTransverseDissipation
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [Finset.sum_comm (f:=fun j i=>actualDissipativeCoefficient Y z i j*‖w (.inr j)-w (.inl i)‖^2)]
  ring

theorem actual_node_admittance_incident_current_square(Y:Flavors)(z w:CoeffPoint N)(B:Fin N→Fin N→ℝ)
    (H:actualEdgeAdmittanceBound Y z B){M:ℝ}(M0:0≤M)
    (Rows:∀u,actualEdgeBudgetRowSum B u≤M)(u:CoeffIndex N):
    actualNodeCurrentCost Y z w u^2≤M*actualIncidentDissipation Y z w u:=by
  let C (i j:Fin N):ℝ:=‖tangentEdge Y (z (.inr j)/z (.inl i))‖*‖w (.inr j)-w (.inl i)‖
  let E (i j:Fin N):ℝ:=actualDissipativeCoefficient Y z i j*‖w (.inr j)-w (.inl i)‖^2
  have EP(i j:Fin N):0≤E i j:=mul_nonneg (H.1 i j) (sq_nonneg _)
  have CE(i j:Fin N):C i j^2≤B i j*E i j:=by
    dsimp [C,E]
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (H.2.2 i j) (sq_nonneg _)
  cases u with
  | inl i=>
    change (∑j:Fin N,C i j)^2≤M*∑j:Fin N,E i j
    have CS:(∑j:Fin N,C i j)^2≤(∑j:Fin N,B i j)*∑j:Fin N,E i j:=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _=>H.2.1 i j) (fun j _=>EP i j) (fun j _=>CE i j)
    exact CS.trans (mul_le_mul_of_nonneg_right (Rows (.inl i)) (sum_nonneg fun j _=>EP i j))
  | inr j=>
    change (∑i:Fin N,C i j)^2≤M*∑i:Fin N,E i j
    have CS:(∑i:Fin N,C i j)^2≤(∑i:Fin N,B i j)*∑i:Fin N,E i j:=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _=>H.2.1 i j) (fun i _=>EP i j) (fun i _=>CE i j)
    exact CS.trans (mul_le_mul_of_nonneg_right (Rows (.inr j)) (sum_nonneg fun i _=>EP i j))

theorem actual_total_current_square(Y:Flavors)(z w:CoeffPoint N)(B:Fin N→Fin N→ℝ)
    (H:actualEdgeAdmittanceBound Y z B){M:ℝ}(M0:0≤M)(Rows:∀u,actualEdgeBudgetRowSum B u≤M):
    (∑u:CoeffIndex N,actualNodeCurrentCost Y z w u^2)≤2*M*actualTransverseDissipation Y z w:=by
  calc
    _≤∑u:CoeffIndex N,M*actualIncidentDissipation Y z w u:=
      sum_le_sum fun u _=>actual_node_admittance_incident_current_square Y z w B H M0 Rows u
    _=_:=by rw [←mul_sum,actual_incident_dissipation_total];ring

theorem actual_level_node_current_local_bound(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)(u:CoeffIndex N):
    (k:ℝ)*‖w u‖≤‖actualLogJacobianAction k Y z w u‖+actualNodeCurrentCost Y z w u:=by
  let b:=actualLogJacobianAction k Y z w
  cases u with
  | inl i=>
    have E:(k:ℂ)*w (.inl i)=b (.inl i)-
        ∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)):=by
      dsimp [b,actualLogJacobianAction];rw [original_lower_log_action];ring
    calc
      _=‖(k:ℂ)*w (.inl i)‖:=by rw [norm_mul,Complex.norm_natCast]
      _≤‖b (.inl i)‖+‖∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))‖:=by
        rw [E];exact norm_sub_le _ _
      _≤‖b (.inl i)‖+∑j:Fin N,‖tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))‖:=
        add_le_add le_rfl (norm_sum_le _ _)
      _=_:=by simp [actualNodeCurrentCost,actualEdgeBudgetRowSum,b]
  | inr j=>
    have E:(k:ℂ)*w (.inr j)=b (.inr j)-
        ∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)):=by
      dsimp [b,actualLogJacobianAction];rw [original_upper_log_action];ring
    calc
      _=‖(k:ℂ)*w (.inr j)‖:=by rw [norm_mul,Complex.norm_natCast]
      _≤‖b (.inr j)‖+‖∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))‖:=by
        rw [E];exact norm_sub_le _ _
      _≤‖b (.inr j)‖+∑i:Fin N,‖tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))‖:=
        add_le_add le_rfl (norm_sum_le _ _)
      _=_:=by simp [actualNodeCurrentCost,actualEdgeBudgetRowSum,b]

theorem actual_admittance_euclidean_energy_bound(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)
    (B:Fin N→Fin N→ℝ)(H:actualEdgeAdmittanceBound Y z B){M:ℝ}(M0:0≤M)
    (Rows:∀u,actualEdgeBudgetRowSum B u≤M):
    (k:ℝ)^2*actualLogEuclideanSq w≤2*actualLogEuclideanSq (actualLogJacobianAction k Y z w)+
      4*M*actualTransverseDissipation Y z w:=by
  let b:=actualLogJacobianAction k Y z w
  have P(u:CoeffIndex N):(k:ℝ)^2*‖w u‖^2≤2*(‖b u‖^2+actualNodeCurrentCost Y z w u^2):=by
    rw [←mul_pow]
    have T:=pow_le_pow_left₀ (show 0≤(k:ℝ)*‖w u‖ by positivity) (actual_level_node_current_local_bound k Y z w u) 2
    exact T.trans (by nlinarith [sq_nonneg (‖b u‖-actualNodeCurrentCost Y z w u)])
  unfold actualLogEuclideanSq
  rw [mul_sum]
  calc
    _≤∑u:CoeffIndex N,2*(‖b u‖^2+actualNodeCurrentCost Y z w u^2):=sum_le_sum fun u _=>P u
    _=2*(∑u:CoeffIndex N,‖b u‖^2)+2*(∑u:CoeffIndex N,actualNodeCurrentCost Y z w u^2):=by
      rw [←mul_sum,sum_add_distrib];ring
    _≤_:=by
      have T:=mul_le_mul_of_nonneg_left (actual_total_current_square Y z w B H M0 Rows) (by norm_num:0≤(2:ℝ))
      change _≤2*(∑u:CoeffIndex N,‖b u‖^2)+4*M*actualTransverseDissipation Y z w
      linarith

theorem actual_admittance_euclidean_log_inverse {k:ℕ}(hk:0<k)(Y:Flavors)(z w:CoeffPoint N)
    (B:Fin N→Fin N→ℝ)(H:actualEdgeAdmittanceBound Y z B){M:ℝ}(M0:0≤M)
    (Rows:∀u,actualEdgeBudgetRowSum B u≤M):
    actualLogEuclideanSq w≤(2/(k:ℝ)+4*M/(k:ℝ)^2)^2*
      actualLogEuclideanSq (actualLogJacobianAction k Y z w):=by
  let X:=actualLogEuclideanSq w
  let Y':=actualLogEuclideanSq (actualLogJacobianAction k Y z w)
  let E:=actualTransverseDissipation Y z w
  let K:ℝ:=k
  have K0:0<K:=by dsimp [K];exact_mod_cast hk
  have X0:0≤X:=actual_log_euclidean_nonneg _
  have Y0:0≤Y':=actual_log_euclidean_nonneg _
  have P:K^2*X≤2*Y'+4*M*E:=actual_admittance_euclidean_energy_bound k Y z w B H M0 Rows
  have W:E^2≤X*Y':=actual_full_energy_euclidean_square k Y z w H.1
  have Z:(4*M*E)^2≤(K^2*X)*((16*M^2/K^2)*Y'):=by
    calc
      _=(16*M^2)*E^2:=by ring
      _≤(16*M^2)*(X*Y'):=mul_le_mul_of_nonneg_left W (by positivity)
      _=_:=by field_simp <;>ring
  have T:=two_mul_le_add_of_sq_le_mul (mul_nonneg (sq_nonneg K) X0)
    (mul_nonneg (div_nonneg (by positivity:0≤16*M^2) (sq_nonneg K)) Y0) Z
  have L:K^2*X≤(4+16*M^2/K^2)*Y':=by linarith
  have L':X≤(4/K^2+16*M^2/K^4)*Y':=by
    apply le_of_mul_le_mul_left _ (pow_pos K0 2)
    calc
      _≤(4+16*M^2/K^2)*Y':=L
      _=_:=by field_simp <;>ring
  have Bc:4/K^2+16*M^2/K^4≤(2/K+4*M/K^2)^2:=by
    calc
      _=(2/K)^2+(4*M/K^2)^2:=by ring
      _≤_:=by nlinarith [mul_nonneg (by positivity:0≤2/K) (by positivity:0≤4*M/K^2)]
  exact L'.trans (mul_le_mul_of_nonneg_right Bc Y0)

theorem actual_admittance_euclidean_sup_inverse {k:ℕ}(hk:0<k)(Y:Flavors)(z w:CoeffPoint N)
    (B:Fin N→Fin N→ℝ)(H:actualEdgeAdmittanceBound Y z B){M:ℝ}(M0:0≤M)
    (Rows:∀u,actualEdgeBudgetRowSum B u≤M):
    ‖w‖≤Real.sqrt (2*(N:ℝ))*(2/(k:ℝ)+4*M/(k:ℝ)^2)*‖actualLogJacobianAction k Y z w‖:=by
  let A:=2/(k:ℝ)+4*M/(k:ℝ)^2
  have A0:0≤A:=by dsimp [A];positivity
  have P:‖w‖^2≤(Real.sqrt (2*(N:ℝ))*A*‖actualLogJacobianAction k Y z w‖)^2:=by
    calc
      _≤actualLogEuclideanSq w:=actual_log_euclidean_sup_lower w
      _≤A^2*actualLogEuclideanSq (actualLogJacobianAction k Y z w):=actual_admittance_euclidean_log_inverse hk Y z w B H M0 Rows
      _≤A^2*(2*(N:ℝ)*‖actualLogJacobianAction k Y z w‖^2):=
        mul_le_mul_of_nonneg_left (actual_log_euclidean_sup_upper _) (sq_nonneg A)
      _=_:=by rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)];ring
  have Z:0≤Real.sqrt (2*(N:ℝ))*A*‖actualLogJacobianAction k Y z w‖:=by positivity
  exact (sq_le_sq₀ (norm_nonneg _) Z).mp P

#print axioms actual_full_energy_euclidean_square
#print axioms actual_admittance_euclidean_sup_inverse
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
