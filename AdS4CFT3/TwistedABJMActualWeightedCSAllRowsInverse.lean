import AdS4CFT3.TwistedABJMActualWeightedCSReferenceInverse
/-!
# Wall-only local weighting via actual signed CS admittance

For each node the true incident current squared is at most its
own admittance budget times the signed energy. If p_i² times
that local budget is bounded by M (for both nodes), the weighted
original inverse is polynomial, without a reference color,
radial spacing, or graph coercivity. This formulation separates
the sum of individual physical wall logarithms from all radial
costs in the determinant estimate.
-/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}

lemma actual_upper_current_square(g:Fin N→Fin N→ℂ)(i:Fin N)(w:CoeffPoint N)
    (D:∀i j,0< -(g i j).im)(M:ℝ)(M0:0≤M)
    (H:∑j:Fin N,‖g j i‖^2/(-(g j i).im)≤M):
    ‖∑j:Fin N,g j i*(w (.inr i)-w (.inl j))‖^2≤M*actualAbstractEdgeEnergy g w:=by
  let g':Fin N→Fin N→ℂ:=fun i j=>g j i
  let w':CoeffPoint N:=Sum.elim (fun i=>w (.inr i)) (fun j=>w (.inl j))
  have E:actualAbstractEdgeEnergy g' w'=actualAbstractEdgeEnergy g w:=by
    unfold actualAbstractEdgeEnergy
    simp only [g',w',Sum.elim_inl,Sum.elim_inr,norm_sub_rev]
    exact Finset.sum_comm
  have J:=actual_reference_current_square g' i w' (fun a b=>D b a) M M0 H
  rw [E] at J
  have Z:(∑j:Fin N,g' i j*(w' (.inr j)-w' (.inl i)))=
      -(∑j:Fin N,g j i*(w (.inr i)-w (.inl j))):=by
    rw [←Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    simp only [g',w',Sum.elim_inl,Sum.elim_inr]
    ring
  rw [Z,norm_neg] at J
  exact J

set_option maxHeartbeats 500000 in
theorem actual_all_rows_weighted_inverse_bound(hk:0<k)
    (g:Fin N→Fin N→ℂ)(p:Fin N→ℝ)(p0:∀i,0<p i)(p1:∀i,p i≤1)
    (D:∀i j,0< -(g i j).im)(M:ℝ)(M0:0≤M)
    (AdmL:∀i,(∑j:Fin N,‖g i j‖^2/(-(g i j).im))≤M/(p i)^2)
    (AdmU:∀i,(∑j:Fin N,‖g j i‖^2/(-(g j i).im))≤M/(p i)^2)
    (w:CoeffPoint N):
    ‖pairedWeightedVector p w‖≤
      (1+2/(k:ℝ)^2+4*(N:ℝ)*M/(k:ℝ)^2)*
        ‖pairedWeightedVector (fun i=>(p i)⁻¹) ((edgeJacobian (k:ℂ) g).mulVec w)‖:=by
  let b:=(edgeJacobian (k:ℂ) g).mulVec w
  let W:=‖pairedWeightedVector p w‖
  let B:=‖pairedWeightedVector (fun i=>(p i)⁻¹) b‖
  let E:=actualAbstractEdgeEnergy g w
  let K:ℝ:=(k:ℝ)
  let a:=2/K^2
  let h:=2*M/K^2
  have K0:0<K:=by dsimp [K];exact_mod_cast hk
  have E0:0≤E:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>mul_nonneg (D i j).le (sq_nonneg _)))
  have W0:0≤W:=norm_nonneg _
  have B0:0≤B:=norm_nonneg _
  have a0:0≤a:=by positivity
  have h0:0≤h:=by positivity
  have Eb:E≤2*(N:ℝ)*W*B:=actual_weighted_signed_energy_cap k g p p0 w
  have bNode(u:CoeffIndex N):pairedNodeWeight p u*‖b u‖≤B:=by
    have H:=norm_le_pi_norm (pairedWeightedVector (fun i=>(p i)⁻¹) b) u
    rw [paired_weighted_node_norm _ (fun i=>inv_nonneg.mpr (p0 i).le)] at H
    have q0:0<pairedNodeWeight p u:=by cases u <;>exact p0 _
    have q1:pairedNodeWeight p u≤1:=by cases u <;>exact p1 _
    have Y:pairedNodeWeight (fun i=>(p i)⁻¹) u=(pairedNodeWeight p u)⁻¹:=by cases u <;>rfl
    rw [Y] at H
    have J:‖b u‖≤pairedNodeWeight p u*B:=by
      rw [inv_mul_le_iff₀ q0] at H
      simpa [mul_comm] using H
    have L:‖b u‖≤B:=J.trans (by simpa using mul_le_mul_of_nonneg_right q1 B0)
    exact (by simpa using mul_le_mul_of_nonneg_right q1 (norm_nonneg (b u)):pairedNodeWeight p u*‖b u‖≤‖b u‖).trans L
  have absRow(u:CoeffIndex N):‖(k:ℂ)*w u‖≤‖b u‖+
      ‖Sum.elim (fun i=>∑j:Fin N,g i j*(w (.inr j)-w (.inl i)))
        (fun j=>∑i:Fin N,g i j*(w (.inr j)-w (.inl i))) u‖:=by
    cases u with
    | inl i=>
      have H:(k:ℂ)*w (.inl i)=b (.inl i)-∑j:Fin N,g i j*(w (.inr j)-w (.inl i)):=by
        unfold b;rw [actual_generic_edge_lower_action];ring
      rw [H]
      exact norm_sub_le _ _
    | inr j=>
      have H:(k:ℂ)*w (.inr j)=b (.inr j)-∑i:Fin N,g i j*(w (.inr j)-w (.inl i)):=by
        unfold b;rw [actual_generic_edge_upper_action];ring
      rw [H]
      exact norm_sub_le _ _
  let V(u:CoeffIndex N):ℝ:=
    ‖Sum.elim (fun i=>∑j:Fin N,g i j*(w (.inr j)-w (.inl i)))
      (fun j=>∑i:Fin N,g i j*(w (.inr j)-w (.inl i))) u‖
  have curr(u:CoeffIndex N):(pairedNodeWeight p u*V u)^2≤M*E:=by
    rw [mul_pow]
    cases u with
    | inl i=>
      have H:=actual_reference_current_square g i w D (M/(p i)^2) (by positivity) (AdmL i)
      change (p i)^2*V (.inl i)^2≤M*E
      have J:=mul_le_mul_of_nonneg_left H (sq_nonneg (p i))
      change (p i)^2*V (.inl i)^2≤_ at J
      exact J.trans_eq (by field_simp [(p0 i).ne'];rfl)
    | inr i=>
      have H:=actual_upper_current_square g i w D (M/(p i)^2) (by positivity) (AdmU i)
      change (p i)^2*V (.inr i)^2≤M*E
      have J:=mul_le_mul_of_nonneg_left H (sq_nonneg (p i))
      change (p i)^2*V (.inr i)^2≤_ at J
      exact J.trans_eq (by field_simp [(p0 i).ne'];rfl)
  have point(u:CoeffIndex N):‖pairedWeightedVector p w u‖^2≤a*B^2+h*E:=by
    let Z:=pairedNodeWeight p u*V u
    let A:=‖pairedWeightedVector p w u‖
    have q0:0<pairedNodeWeight p u:=by cases u <;>exact p0 _
    have S:=mul_le_mul_of_nonneg_left (absRow u) q0.le
    rw [norm_mul,Complex.norm_natCast,mul_add] at S
    have H:K*A≤B+Z:=by
      dsimp [A]
      rw [paired_weighted_node_norm p (fun i=>(p0 i).le)]
      change pairedNodeWeight p u*((k:ℝ)*‖w u‖)≤pairedNodeWeight p u*‖b u‖+Z at S
      change (k:ℝ)*(pairedNodeWeight p u*‖w u‖)≤B+Z
      rw [←mul_left_comm]
      exact S.trans (add_le_add (bNode u) le_rfl)
    have J:K^2*A^2≤(B+Z)^2:=by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg K0.le (norm_nonneg _)) H 2
    change A^2≤a*B^2+h*E
    have Q:K^2*A^2≤2*B^2+2*M*E:=by
      have X:=curr u
      change Z^2≤M*E at X
      nlinarith only [J,X,sq_nonneg (B-Z)]
    have Eq:(2*B^2+2*M*E)/K^2=a*B^2+h*E:=by dsimp [a,h];ring
    rw [←Eq,le_div_iff₀ (sq_pos_of_pos K0)]
    simpa [mul_comm] using Q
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
  change W≤_
  convert F using 1
  dsimp [a,h,K]
  ring

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
