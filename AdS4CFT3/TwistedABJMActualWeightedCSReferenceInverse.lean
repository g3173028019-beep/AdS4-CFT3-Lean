import AdS4CFT3.TwistedABJMActualPrincipalBranchInjectivity
import AdS4CFT3.TwistedABJMActualDissipativeAdmittanceInverse
/-!
# Original signed CS inverse in locally weighted coordinates

Assume the actual dissipative edges dominate c p_i p_j, with
0<p_i≤1.  A single reference row suffices: its incident admittance
sum M controls its field value via the actual real CS term, and
the positive edges to both reference nodes then control every
other field in the local weighted norm. No global worst-wall
margin is used.
-/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Complex Finset
variable {N k:ℕ}

def pairedNodeWeight(p:Fin N→ℝ):CoeffIndex N→ℝ:=Sum.elim p p

def pairedWeightedVector(p:Fin N→ℝ)(w:CoeffPoint N):CoeffPoint N:=
  fun u=>(pairedNodeWeight p u:ℂ)*w u

theorem paired_weighted_node_norm (p:Fin N→ℝ)(p0:∀i,0≤p i)(w:CoeffPoint N)(u:CoeffIndex N):
    ‖pairedWeightedVector p w u‖=pairedNodeWeight p u*‖w u‖:=by
  unfold pairedWeightedVector
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  cases u <;> exact p0 _

theorem actual_weighted_signed_energy_cap(k:ℕ)(g:Fin N→Fin N→ℂ)
    (p:Fin N→ℝ)(p0:∀i,0<p i)(w:CoeffPoint N):
    actualAbstractEdgeEnergy g w≤2*(N:ℝ)*‖pairedWeightedVector p w‖ *
      ‖pairedWeightedVector (fun i=>(p i)⁻¹) ((edgeJacobian (k:ℂ) g).mulVec w)‖:=by
  let b:=(edgeJacobian (k:ℂ) g).mulVec w
  let W:=‖pairedWeightedVector p w‖
  let B:=‖pairedWeightedVector (fun i=>(p i)⁻¹) b‖
  have Z(u:CoeffIndex N):|(conj (w u)*b u).im|≤W*B:=by
    have H:=Complex.abs_im_le_norm (conj (w u)*b u)
    rw [norm_mul,Complex.norm_conj] at H
    have E:‖w u‖ *‖b u‖=‖pairedWeightedVector p w u‖ *
        ‖pairedWeightedVector (fun i=>(p i)⁻¹) b u‖:=by
      rw [paired_weighted_node_norm p (fun i=>(p0 i).le),
        paired_weighted_node_norm _ (fun i=>inv_nonneg.mpr (p0 i).le)]
      cases u <;>simp only [pairedNodeWeight,Sum.elim_inl,Sum.elim_inr] <;>
        field_simp [(p0 _).ne']
    rw [E] at H
    exact H.trans (mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
      (norm_nonneg _) (norm_nonneg _))
  rw [actual_generic_signed_edge_energy]
  change _≤2*(N:ℝ)*W*B
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑_:Fin N,2*(W*B):=by
      apply sum_le_sum
      intro i _
      have L:=(abs_le.mp (Z (.inl i))).2
      have U:=(abs_le.mp (Z (.inr i))).1
      linarith
    _=_:=by simp [nsmul_eq_mul];ring

lemma actual_abstract_energy_edge_le(g:Fin N→Fin N→ℂ)(D:∀i j,0≤ -(g i j).im)
    (w:CoeffPoint N)(i j:Fin N):
    (-(g i j).im)*‖w (.inr j)-w (.inl i)‖^2≤actualAbstractEdgeEnergy g w:=by
  unfold actualAbstractEdgeEnergy
  have E(a b:Fin N):0≤(-(g a b).im)*‖w (.inr b)-w (.inl a)‖^2:=
    mul_nonneg (D a b) (sq_nonneg _)
  exact (single_le_sum (fun b _=>E i b) (mem_univ j)).trans
    (single_le_sum (fun a _=>sum_nonneg (fun b _=>E a b)) (mem_univ i))

set_option maxHeartbeats 500000 in
theorem actual_reference_current_square(g:Fin N→Fin N→ℂ)(i:Fin N)(w:CoeffPoint N)
    (D:∀i j,0< -(g i j).im)(M:ℝ)(M0:0≤M)
    (H:∑j:Fin N,‖g i j‖^2/(-(g i j).im)≤M):
    ‖∑j:Fin N,g i j*(w (.inr j)-w (.inl i))‖^2≤M*actualAbstractEdgeEnergy g w:=by
  let B(j:Fin N):ℝ:=‖g i j‖^2/(-(g i j).im)
  let E(j:Fin N):ℝ:=(-(g i j).im)*‖w (.inr j)-w (.inl i)‖^2
  let Cost (j:Fin N):ℝ:=‖g i j‖ *‖w (.inr j)-w (.inl i)‖
  have B0(j):0≤B j:=div_nonneg (sq_nonneg _) (D _ _).le
  have E0(j):0≤E j:=mul_nonneg (D _ _).le (sq_nonneg _)
  have CE(j):Cost j^2=B j*E j:=by
    dsimp [Cost,B,E]
    field_simp [neg_ne_zero.mp (D i j).ne'] <;>ring
  have J:‖∑j:Fin N,g i j*(w (.inr j)-w (.inl i))‖≤∑j:Fin N,Cost j:=by
    simpa only [Cost,norm_mul] using norm_sum_le univ (fun j:Fin N=>g i j*(w (.inr j)-w (.inl i)))
  have CS:(∑j:Fin N,Cost j)^2≤(∑j:Fin N,B j)*∑j:Fin N,E j:=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _=>B0 j) (fun j _=>E0 j)
      (fun j _=>(CE j).le)
  have ET:∑j:Fin N,E j≤actualAbstractEdgeEnergy g w:=
    single_le_sum (fun a _=>sum_nonneg (fun j _=>mul_nonneg (D a j).le (sq_nonneg _))) (mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) J 2).trans
    (CS.trans (mul_le_mul H ET (sum_nonneg (fun j _=>E0 j)) M0))

set_option maxHeartbeats 700000 in
/-- Main local-coordinate estimate for the genuine edgeJacobian.
The reference color i0 can be selected using the rank-averaged true
radial and self-wall budgets. -/
theorem actual_reference_weighted_inverse_bound(hk:0<k)(i0:Fin N)
    (g:Fin N→Fin N→ℂ)(p:Fin N→ℝ)(p0:∀i,0<p i)(p1:∀i,p i≤1)
    (c:ℝ)(c0:0<c)(D:∀i j,c*p i*p j≤ -(g i j).im)
    (M:ℝ)(M0:0≤M)(Adm:∑j:Fin N,‖g i0 j‖^2/(-(g i0 j).im)≤M)
    (w:CoeffPoint N):
    ‖pairedWeightedVector p w‖≤
      (1+8/(k:ℝ)^2+2*(N:ℝ)*(8*M/(k:ℝ)^2+6/(c*(p i0)^2)))*
        ‖pairedWeightedVector (fun i=>(p i)⁻¹) ((edgeJacobian (k:ℂ) g).mulVec w)‖:=by
  let b:=(edgeJacobian (k:ℂ) g).mulVec w
  let W:=‖pairedWeightedVector p w‖
  let B:=‖pairedWeightedVector (fun i=>(p i)⁻¹) b‖
  let E:=actualAbstractEdgeEnergy g w
  let K:ℝ:=(k:ℝ)
  let q:=p i0
  let a:=8/K^2
  let h:=8*M/K^2+6/(c*q^2)
  have K0:0<K:=by dsimp [K];exact_mod_cast hk
  have q0:0<q:=p0 _
  have q1:q≤1:=p1 _
  have D0(i j):0< -(g i j).im:=(mul_pos (mul_pos c0 (p0 i)) (p0 j)).trans_le (D i j)
  have E0:0≤E:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>mul_nonneg (D0 i j).le (sq_nonneg _)))
  have W0:0≤W:=norm_nonneg _
  have B0:0≤B:=norm_nonneg _
  have a0:0≤a:=by positivity
  have h0:0≤h:=by positivity
  have Eb:E≤2*(N:ℝ)*W*B:=actual_weighted_signed_energy_cap k g p p0 w
  have bRef:‖b (.inl i0)‖≤B:=by
    have H:=norm_le_pi_norm (pairedWeightedVector (fun i=>(p i)⁻¹) b) (.inl i0)
    rw [paired_weighted_node_norm _ (fun i=>inv_nonneg.mpr (p0 i).le)] at H
    change q⁻¹*‖b (.inl i0)‖≤B at H
    have T:‖b (.inl i0)‖≤q*B:=by
      rw [inv_mul_le_iff₀ q0] at H
      simpa [mul_comm] using H
    exact T.trans (by simpa using mul_le_mul_of_nonneg_right q1 B0)
  let U:=‖w (.inl i0)‖
  let V:=‖∑j:Fin N,g i0 j*(w (.inr j)-w (.inl i0))‖
  have current:V^2≤M*E:=actual_reference_current_square g i0 w D0 M M0 Adm
  have ref:K*U≤B+V:=by
    have H:(k:ℂ)*w (.inl i0)=b (.inl i0)-
      ∑j:Fin N,g i0 j*(w (.inr j)-w (.inl i0)):=by
      unfold b
      rw [actual_generic_edge_lower_action]
      ring
    calc
      _=‖(k:ℂ)*w (.inl i0)‖:=by simp [K,U,norm_mul]
      _≤‖b (.inl i0)‖+V:=by rw [H];exact norm_sub_le _ _
      _≤_:=by linarith [bRef]
  have UU:U^2≤2*B^2/K^2+2*M*E/K^2:=by
    rw [←add_div]
    apply (le_div_iff₀ (sq_pos_of_pos K0)).mpr
    have H:U^2*K^2≤(B+V)^2:=by
      rw [mul_comm,←mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg K0.le (norm_nonneg _)) ref 2
    nlinarith [sq_nonneg (B-V)]
  have edgeUpper(j:Fin N):(p j*‖w (.inr j)-w (.inl i0)‖)^2≤E/(c*q^2):=by
    apply (le_div_iff₀ (by positivity:0<c*q^2)).mpr
    have P:p j*q≤1:=by nlinarith [mul_le_mul_of_nonneg_right (p1 j) q0.le]
    have T:c*q^2*(p j)^2≤ -(g i0 j).im:=by
      calc
        _≤c*q*p j:=by
          have H:=mul_le_mul_of_nonneg_left P (mul_nonneg (mul_nonneg c0.le q0.le) (p0 j).le)
          nlinarith
        _≤_:=D _ _
    rw [mul_pow, mul_comm,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right T (sq_nonneg _)).trans
      (actual_abstract_energy_edge_le g (fun i j=>(D0 i j).le) w i0 j)
  have edgeLower(i:Fin N):(p i*‖w (.inr i0)-w (.inl i)‖)^2≤E/(c*q^2):=by
    apply (le_div_iff₀ (by positivity:0<c*q^2)).mpr
    have P:p i*q≤1:=by nlinarith [mul_le_mul_of_nonneg_right (p1 i) q0.le]
    have T:c*q^2*(p i)^2≤ -(g i i0).im:=by
      calc
        _≤c*p i*q:=by
          have H:=mul_le_mul_of_nonneg_left P (mul_nonneg (mul_nonneg c0.le (p0 i).le) q0.le)
          nlinarith
        _≤_:=D _ _
    rw [mul_pow,mul_comm,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right T (sq_nonneg _)).trans
      (actual_abstract_energy_edge_le g (fun i j=>(D0 i j).le) w i i0)
  have gapRef:‖w (.inr i0)-w (.inl i0)‖^2≤E/(c*q^2):=by
    apply (le_div_iff₀ (by positivity:0<c*q^2)).mpr
    have T:c*q^2≤ -(g i0 i0).im:=by simpa only [pow_two,mul_assoc] using D i0 i0
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right T (sq_nonneg _)).trans
      (actual_abstract_energy_edge_le g (fun i j=>(D0 i j).le) w i0 i0)
  have tri(u v:ℂ):‖u‖≤‖v‖+‖u-v‖:=by
    calc _=‖v+(u-v)‖:=by rw [show v+(u-v)=u by ring]
         _≤_:=norm_add_le _ _
  have upperBound(j:Fin N):(p j*‖w (.inr j)‖)^2≤2*U^2+2*E/(c*q^2):=by
    have H:=mul_le_mul_of_nonneg_left (tri (w (.inr j)) (w (.inl i0))) (p0 j).le
    have P:p j*‖w (.inl i0)‖≤U:=by
      dsimp [U];simpa using mul_le_mul_of_nonneg_right (p1 j) (norm_nonneg (w (.inl i0)))
    have S:p j*‖w (.inr j)‖≤U+p j*‖w (.inr j)-w (.inl i0)‖:=by nlinarith
    have Z:=pow_le_pow_left₀ (mul_nonneg (p0 j).le (norm_nonneg _)) S 2
    calc
      _≤_:=Z
      _≤2*U^2+2*(p j*‖w (.inr j)-w (.inl i0)‖)^2:=by
        nlinarith only [sq_nonneg (U-p j*‖w (.inr j)-w (.inl i0)‖)]
      _≤_:=by simpa only [mul_div_assoc] using add_le_add (le_refl (2*U^2)) (mul_le_mul_of_nonneg_left (edgeUpper j) (by norm_num:0≤(2:ℝ)))
  have refUpper:‖w (.inr i0)‖^2≤2*U^2+2*E/(c*q^2):=by
    have Z:=pow_le_pow_left₀ (norm_nonneg _) (tri (w (.inr i0)) (w (.inl i0))) 2
    change ‖w (.inr i0)‖^2≤2*‖w (.inl i0)‖^2+2*E/(c*q^2)
    calc
      _≤_:=Z
      _≤2*‖w (.inl i0)‖^2+2*‖w (.inr i0)-w (.inl i0)‖^2:=by
        nlinarith only [sq_nonneg (‖w (.inl i0)‖-‖w (.inr i0)-w (.inl i0)‖)]
      _≤_:=by simpa only [mul_div_assoc] using add_le_add (le_refl (2*‖w (.inl i0)‖^2)) (mul_le_mul_of_nonneg_left gapRef (by norm_num:0≤(2:ℝ)))
  have lowerBound(i:Fin N):(p i*‖w (.inl i)‖)^2≤4*U^2+6*E/(c*q^2):=by
    have H:=mul_le_mul_of_nonneg_left (tri (w (.inl i)) (w (.inr i0))) (p0 i).le
    have P:p i*‖w (.inr i0)‖≤‖w (.inr i0)‖:=by
      simpa using mul_le_mul_of_nonneg_right (p1 i) (norm_nonneg (w (.inr i0)))
    rw [norm_sub_rev] at H
    have S:p i*‖w (.inl i)‖≤‖w (.inr i0)‖+p i*‖w (.inr i0)-w (.inl i)‖:=by nlinarith
    have Z:=pow_le_pow_left₀ (mul_nonneg (p0 i).le (norm_nonneg _)) S 2
    calc
      _≤_:=Z
      _≤2*‖w (.inr i0)‖^2+2*(p i*‖w (.inr i0)-w (.inl i)‖)^2:=by
        nlinarith only [sq_nonneg (‖w (.inr i0)‖-p i*‖w (.inr i0)-w (.inl i)‖)]
      _≤2*(2*U^2+2*E/(c*q^2))+2*(E/(c*q^2)):=
        add_le_add (mul_le_mul_of_nonneg_left refUpper (by norm_num)) (mul_le_mul_of_nonneg_left (edgeLower i) (by norm_num))
      _=_:=by ring
  have point(u:CoeffIndex N):‖pairedWeightedVector p w u‖^2≤a*B^2+h*E:=by
    rw [paired_weighted_node_norm p (fun i=>(p0 i).le)]
    have Z:0≤E/(c*q^2):=by positivity
    cases u with
    | inl i=>
      change (p i*‖w (.inl i)‖)^2≤_
      have H:=lowerBound i
      calc
        _≤_:=H
        _≤4*(2*B^2/K^2+2*M*E/K^2)+6*E/(c*q^2):=by linarith [UU]
        _=a*B^2+h*E:=by dsimp [a,h];ring
    | inr j=>
      change (p j*‖w (.inr j)‖)^2≤_
      have H:=upperBound j
      calc
        _≤_:=H
        _≤4*U^2+6*E/(c*q^2):=by
          rw [mul_div_assoc, mul_div_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg U))
            (mul_le_mul_of_nonneg_right (by norm_num) Z)
        _≤4*(2*B^2/K^2+2*M*E/K^2)+6*E/(c*q^2):=by linarith [UU]
        _=a*B^2+h*E:=by dsimp [a,h];ring
  have T:W^2≤a*B^2+h*E:=by
    have H:W≤Real.sqrt (a*B^2+h*E):=by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro u
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (point u)
    exact (pow_le_pow_left₀ W0 H 2).trans_eq (Real.sq_sqrt (by positivity))
  have F:W≤(1+a+2*(N:ℝ)*h)*B:=by
    by_cases H:W≤B
    · have C:1≤1+a+2*(N:ℝ)*h:=by nlinarith [mul_nonneg (show 0≤(N:ℝ) by positivity) h0]
      exact H.trans (by simpa using mul_le_mul_of_nonneg_right C B0)
    · have J:B<W:=lt_of_not_ge H
      have P:B^2≤W*B:=by nlinarith [mul_le_mul_of_nonneg_right J.le B0]
      have Q:=mul_le_mul_of_nonneg_left Eb h0
      have S:=mul_le_mul_of_nonneg_left P a0
      have R:W*W≤(a+2*(N:ℝ)*h)*B*W:=by nlinarith
      have Z:=le_of_mul_le_mul_right R (B0.trans_lt J)
      nlinarith
  exact F

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
