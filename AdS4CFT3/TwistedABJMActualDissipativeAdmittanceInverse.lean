import AdS4CFT3.TwistedABJMActualTransverseDissipation
import AdS4CFT3.TwistedABJMActualNonuniformDerivativeBudget
/-! # Full original log inverse from dissipative edge admittance

No connected graph or mean-mode inverse is required. The signed
imaginary work E is nonnegative and bounded by 2N||w||||Jw||.
Suppose each true edge obeys |G_ij|²≤B_ij D_ij, D_ij=−Im G_ij≥0,
with every row and column sum of B bounded by M. Weighted
Cauchy-Schwarz bounds a physical node's current by sqrt(M E).
The real CS level then controls *all* node log variations:
 ||w|| ≤ (2/k + 2 N M/k²) ||Jw||.
This estimate applies even when the dissipative graph disconnects;
an edge of zero dissipation must simply have zero score. The
admittance inequality and row budget are actual microscopic inputs.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def actualEdgeAdmittanceBound(Y:Flavors)(z:CoeffPoint N)(B:Fin N→Fin N→ℝ):Prop:=
  (∀i j,0≤actualDissipativeCoefficient Y z i j)∧
  (∀i j,0≤B i j)∧
  (∀i j,‖tangentEdge Y (z (.inr j)/z (.inl i))‖^2≤B i j*actualDissipativeCoefficient Y z i j)

def actualNodeCurrentCost(Y:Flavors)(z w:CoeffPoint N)(u:CoeffIndex N):ℝ:=
  actualEdgeBudgetRowSum (fun i j=>‖tangentEdge Y (z (.inr j)/z (.inl i))‖*
    ‖w (.inr j)-w (.inl i)‖) u

theorem actual_full_signed_energy_cap(k:ℕ)(Y:Flavors)(z w:CoeffPoint N):
    actualTransverseDissipation Y z w≤2*(N:ℝ)*‖w‖*‖actualLogJacobianAction k Y z w‖:=by
  let b:=actualLogJacobianAction k Y z w
  have e(u:CoeffIndex N):|(conj (w u)*b u).im|≤‖w‖*‖b‖:=by
    apply (Complex.abs_im_le_norm _).trans
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (norm_le_pi_norm _ u) (norm_le_pi_norm _ u) (norm_nonneg _) (norm_nonneg _)
  rw [actual_original_signed_node_work k Y z w,←sum_sub_distrib]
  change (∑i:Fin N,((conj (w (.inl i))*b (.inl i)).im-(conj (w (.inr i))*b (.inr i)).im))≤_
  calc
    _≤∑_:Fin N,2*(‖w‖*‖b‖):=by
      apply sum_le_sum
      intro i _
      have L:=(abs_le.mp (e (.inl i))).2
      have U:=(abs_le.mp (e (.inr i))).1
      linarith
    _=_:=by simp [b];ring

theorem actual_level_node_current_bound(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)(u:CoeffIndex N):
    (k:ℝ)*‖w u‖≤‖actualLogJacobianAction k Y z w‖+actualNodeCurrentCost Y z w u:=by
  let b:=actualLogJacobianAction k Y z w
  cases u with
  | inl i=>
    have E:(k:ℂ)*w (.inl i)=b (.inl i)-
        ∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)):=by
      dsimp [b,actualLogJacobianAction];rw [original_lower_log_action]
      ring
    calc
      _=‖(k:ℂ)*w (.inl i)‖:=by rw [norm_mul,Complex.norm_natCast]
      _≤‖b (.inl i)‖+‖∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))‖:=by
        rw [E];exact norm_sub_le _ _
      _≤‖b‖+∑j:Fin N,‖tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))‖:=
        add_le_add (norm_le_pi_norm _ _) (norm_sum_le _ _)
      _=_:=by simp [actualNodeCurrentCost,actualEdgeBudgetRowSum,norm_mul,b]
  | inr j=>
    have E:(k:ℂ)*w (.inr j)=b (.inr j)-
        ∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)):=by
      dsimp [b,actualLogJacobianAction];rw [original_upper_log_action]
      ring
    calc
      _=‖(k:ℂ)*w (.inr j)‖:=by rw [norm_mul,Complex.norm_natCast]
      _≤‖b (.inr j)‖+‖∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))‖:=by
        rw [E];exact norm_sub_le _ _
      _≤‖b‖+∑i:Fin N,‖tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))‖:=
        add_le_add (norm_le_pi_norm _ _) (norm_sum_le _ _)
      _=_:=by simp [actualNodeCurrentCost,actualEdgeBudgetRowSum,norm_mul,b]

theorem actual_node_admittance_current_square(Y:Flavors)(z w:CoeffPoint N)(B:Fin N→Fin N→ℝ)
    (H:actualEdgeAdmittanceBound Y z B){M:ℝ}(M0:0≤M)
    (Rows:∀u,actualEdgeBudgetRowSum B u≤M)(u:CoeffIndex N):
    actualNodeCurrentCost Y z w u^2≤M*actualTransverseDissipation Y z w:=by
  let C (i j:Fin N):ℝ:=‖tangentEdge Y (z (.inr j)/z (.inl i))‖*‖w (.inr j)-w (.inl i)‖
  let E (i j:Fin N):ℝ:=actualDissipativeCoefficient Y z i j*‖w (.inr j)-w (.inl i)‖^2
  have EP(i j:Fin N):0≤E i j:=mul_nonneg (H.1 i j) (sq_nonneg _)
  have CE(i j:Fin N):C i j^2≤B i j*E i j:=by
    dsimp [C,E]
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (H.2.2 i j) (sq_nonneg _)
  have ET:0≤actualTransverseDissipation Y z w:=actual_transverse_energy_nonnegative Y z w H.1
  cases u with
  | inl i=>
    change (∑j:Fin N,C i j)^2≤_
    have CS:(∑j:Fin N,C i j)^2≤(∑j:Fin N,B i j)*∑j:Fin N,E i j:=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _=>H.2.1 i j) (fun j _=>EP i j) (fun j _=>CE i j)
    have A:(∑j:Fin N,E i j)≤actualTransverseDissipation Y z w:=
      single_le_sum (fun q _=>sum_nonneg fun j _=>EP q j) (mem_univ i)
    exact CS.trans (mul_le_mul (Rows (.inl i)) A (sum_nonneg fun j _=>EP i j) M0)
  | inr j=>
    change (∑i:Fin N,C i j)^2≤_
    have CS:(∑i:Fin N,C i j)^2≤(∑i:Fin N,B i j)*∑i:Fin N,E i j:=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _=>H.2.1 i j) (fun i _=>EP i j) (fun i _=>CE i j)
    have A:(∑i:Fin N,E i j)≤actualTransverseDissipation Y z w:=by
      change _≤∑i:Fin N,∑q:Fin N,E i q
      rw [sum_comm]
      exact single_le_sum (fun q _=>sum_nonneg fun i _=>EP i q) (mem_univ j)
    exact CS.trans (mul_le_mul (Rows (.inr j)) A (sum_nonneg fun i _=>EP i j) M0)

theorem actual_admittance_full_log_inverse {k:ℕ}(hk:0<k)(Y:Flavors)(z w:CoeffPoint N)
    (B:Fin N→Fin N→ℝ)(H:actualEdgeAdmittanceBound Y z B){M:ℝ}(M0:0≤M)
    (Rows:∀u,actualEdgeBudgetRowSum B u≤M):
    ‖w‖≤(2/(k:ℝ)+2*(N:ℝ)*M/(k:ℝ)^2)*‖actualLogJacobianAction k Y z w‖:=by
  let b:=actualLogJacobianAction k Y z w
  let K:ℝ:=k
  have K0:0<K:=by dsimp [K];exact_mod_cast hk
  let C:ℝ:=2*(N:ℝ)*M/K
  have C0:0≤C:=by dsimp [C];positivity
  have J(u:CoeffIndex N):2*actualNodeCurrentCost Y z w u≤K*‖w‖+C*‖b‖:=by
    apply two_mul_le_add_of_sq_le_mul (mul_nonneg K0.le (norm_nonneg _)) (mul_nonneg C0 (norm_nonneg _))
    calc
      _≤M*actualTransverseDissipation Y z w:=actual_node_admittance_current_square Y z w B H M0 Rows u
      _≤M*(2*(N:ℝ)*‖w‖*‖b‖):=mul_le_mul_of_nonneg_left (actual_full_signed_energy_cap k Y z w) M0
      _=(K*‖w‖)*(C*‖b‖):=by dsimp [C];field_simp <;>ring
  have P:‖w‖≤((1+C/2)*‖b‖+K*‖w‖/2)/K:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro u
    rw [le_div_iff₀ K0,mul_comm ‖w u‖ K]
    have T:K*‖w u‖≤‖b‖+actualNodeCurrentCost Y z w u:=actual_level_node_current_bound k Y z w u
    linarith [J u]
  rw [le_div_iff₀ K0] at P
  have T:K*‖w‖≤(2+C)*‖b‖:=by linarith
  have F:‖w‖≤(2+C)/K*‖b‖:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ K0,mul_comm ‖w‖ K]
    exact T
  exact F.trans_eq (by dsimp [C,K,b];ring)

#print axioms actual_node_admittance_current_square
#print axioms actual_admittance_full_log_inverse
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
