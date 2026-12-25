import AdS4CFT3.TwistedABJMActualHandleNormalizedLogFactors
import AdS4CFT3.TwistedABJMActualCartanWindingResidualBound
/-! # Quantitative exact-handle factor log-modulus stability

Relative errors q≤1/2 in each *actual* normalized divisor give a
log-modulus change ≤(3/2)q. Summing true 4N² normalized chiral
terms and the 2N² ordered vector entries (diagonal entries=1), and
bounding the original Cartan monomial from the true log correction h,
gives
 |log|H(w)|−log|H(l)|| ≤
    2 |log|J(w)|−log|J(l)|| + 4N² h + 6N² q_chiral + 6N² q_Weyl.
The original handle and Jacobian are the repository's actual rational
objects; no fictitious weights. Common-preconditioner determinant
stability supplies the first term, and explicit ratio margins can
supply the two relative error bounds.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

theorem complex_log_norm_relative_error_bound {x y:ℂ}(nx:x≠0)(ny:y≠0){q:ℝ}
    (qhalf:q≤1/2)(Q:‖x/y-1‖≤q):
    |Real.log ‖x‖-Real.log ‖y‖|≤(3/2:ℝ)*q:=by
  rw [←Real.log_div (norm_ne_zero_iff.mpr nx) (norm_ne_zero_iff.mpr ny),←norm_div,←Complex.log_re]
  exact (Complex.abs_re_le_norm _).trans
    ((actual_row_log_defect_norm_le (Q.trans qhalf)).trans (mul_le_mul_of_nonneg_left Q (by norm_num)))

theorem complex_log_norm_factor_relative_change_bound {x y:ℂ}(ny:y≠0){q:ℝ}
    (qhalf:q≤1/2)(Q:‖(x-y)/y‖≤q):
    |Real.log ‖x‖-Real.log ‖y‖|≤(3/2:ℝ)*q:=by
  have D:x/y-1=(x-y)/y:=by field_simp [ny]
  have nx:x≠0:=by
    intro E
    rw [E,zero_sub,neg_div,div_self ny,norm_neg,norm_one] at Q
    linarith
  exact complex_log_norm_relative_error_bound nx ny qhalf (by rw [D];exact Q)

def actualNormalizedChiralRelativeErrors(Y:Flavors)(l w:CoeffPoint N)(q:ℝ):Prop:=
  ∀i j:Fin N,∀a:Fin 4,
    ‖normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a/
      normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a-1‖≤q

def actualVectorRelativeErrors(x y:Fin N→ℂ)(q:ℝ):Prop:=
  ∀i j:Fin N,‖vectorEntry y i j/vectorEntry x i j-1‖≤q

theorem actual_chiral_normalized_log_difference_bound(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w){q:ℝ}
    (qhalf:q≤1/2)(Q:actualNormalizedChiralRelativeErrors Y l w q):
    |actualNormalizedChiralLogSum Y w-actualNormalizedChiralLogSum Y l|≤6*(N:ℝ)^2*q:=by
  have H(i j:Fin N)(a:Fin 4):
      |Real.log ‖normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a‖-
        Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖|≤(3/2:ℝ)*q:=by
    have TR:regular Y (actualLogChartRatio l (.inl i) (.inr j)):=by rw [actual_log_chart_ratio_eq];exact R.2.2 i j
    have SR:regular Y (actualLogChartRatio w (.inl i) (.inr j)):=by rw [actual_log_chart_ratio_eq];exact W.2.2 i j
    exact complex_log_norm_relative_error_bound (actual_normalized_matter_factor_nonzero Y _ ny SR a)
      (actual_normalized_matter_factor_nonzero Y _ ny TR a) qhalf (Q i j a)
  unfold actualNormalizedChiralLogSum
  simp_rw [←Finset.sum_sub_distrib]
  have B(i j:Fin N):
      |∑a:Fin 4,(Real.log ‖normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a‖-
        Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖)|≤6*q:=by
    calc
      _≤∑a:Fin 4,|Real.log ‖normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a‖-
        Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖|:=abs_sum_le_sum_abs _ _
      _≤∑_:Fin 4,(3/2:ℝ)*q:=sum_le_sum fun a _=>H i j a
      _=_:=by simp;ring
  have rowBound : ∀ i:Fin N,
      |∑j:Fin N,∑a:Fin 4,(Real.log ‖normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a‖-
        Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖)|≤(N:ℝ)*(6*q) := by
    intro i
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _=>B i j).trans_eq (by simp))
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _=>rowBound i).trans_eq (by simp;ring))

theorem actual_vector_log_difference_bound(x y:Fin N→ℂ)
    (X:Function.Injective x)(Y':Function.Injective y)(nx:∀i,x i≠0)(ny:∀i,y i≠0)
    {q:ℝ}(qhalf:q≤1/2)(Q:actualVectorRelativeErrors x y q):
    |actualVectorLogSum y-actualVectorLogSum x|≤(3/2:ℝ)*(N:ℝ)^2*q:=by
  have H(i j:Fin N):
      |Real.log ‖vectorEntry y i j‖-Real.log ‖vectorEntry x i j‖|≤(3/2:ℝ)*q:=
    complex_log_norm_relative_error_bound (actual_vector_entry_nonzero y Y' ny i j)
      (actual_vector_entry_nonzero x X nx i j) qhalf (Q i j)
  unfold actualVectorLogSum
  simp_rw [←Finset.sum_sub_distrib]
  have B(i:Fin N):|∑j:Fin N,(Real.log ‖vectorEntry y i j‖-Real.log ‖vectorEntry x i j‖)|≤(N:ℝ)*((3/2:ℝ)*q):=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _=>H i j).trans_eq (by simp))
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _=>B i).trans_eq (by simp;ring))

theorem actual_cartan_radial_log_difference_bound(l w:CoeffPoint N){h:ℝ}
    (H:‖w-l‖≤h):
    |((∑i:Fin N,(w (.inl i)).re)-(∑j:Fin N,(w (.inr j)).re))-
      ((∑i:Fin N,(l (.inl i)).re)-(∑j:Fin N,(l (.inr j)).re))|≤2*(N:ℝ)*h:=by
  have P(u:CoeffIndex N):|(w u).re-(l u).re|≤h:=by
    rw [←Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm (w-l) u).trans H)
  have L:|(∑i:Fin N,(w (.inl i)).re)-(∑i:Fin N,(l (.inl i)).re)|≤(N:ℝ)*h:=by
    rw [←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _=>P (.inl i)).trans_eq (by simp))
  have U:|(∑j:Fin N,(w (.inr j)).re)-(∑j:Fin N,(l (.inr j)).re)|≤(N:ℝ)*h:=by
    rw [←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _=>P (.inr j)).trans_eq (by simp))
  rw [show (∑i:Fin N,(w (.inl i)).re)-(∑j:Fin N,(w (.inr j)).re)-
      ((∑i:Fin N,(l (.inl i)).re)-(∑j:Fin N,(l (.inr j)).re))=
      ((∑i:Fin N,(w (.inl i)).re)-(∑i:Fin N,(l (.inl i)).re))-
        ((∑j:Fin N,(w (.inr j)).re)-(∑j:Fin N,(l (.inr j)).re)) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem actual_handle_log_modulus_correction_bound(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    (X:actualLogChartDistinct l)(X':actualLogChartDistinct w)
    (Jl:(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det≠0)
    (Jw:(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))).det≠0)
    {h qC qW:ℝ}(H:‖w-l‖≤h)(qCh:qC≤1/2)(qWh:qW≤1/2)
    (QC:actualNormalizedChiralRelativeErrors Y l w qC)
    (QL:actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint l)) (lowerTuple (actualExpCartanLogPoint w)) qW)
    (QU:actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint w)) qW):
    |Real.log ‖handleElement k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))‖-
      Real.log ‖handleElement k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))‖|≤
      2*|Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))).det‖-
        Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det‖|+
      4*(N:ℝ)^2*h+6*(N:ℝ)^2*qC+6*(N:ℝ)^2*qW:=by
  rw [actual_handle_normalized_log_expansion U ny w W X' Jw,actual_handle_normalized_log_expansion U ny l R X Jl]
  let J₁:=Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))).det‖
  let J₀:=Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det‖
  let R₁:ℝ:=(∑i:Fin N,(w (.inl i)).re)-(∑j:Fin N,(w (.inr j)).re)
  let R₀:ℝ:=(∑i:Fin N,(l (.inl i)).re)-(∑j:Fin N,(l (.inr j)).re)
  let C₁:=actualNormalizedChiralLogSum Y w
  let C₀:=actualNormalizedChiralLogSum Y l
  let L₁:=actualVectorLogSum (lowerTuple (actualExpCartanLogPoint w))
  let L₀:=actualVectorLogSum (lowerTuple (actualExpCartanLogPoint l))
  let U₁:=actualVectorLogSum (upperTuple (actualExpCartanLogPoint w))
  let U₀:=actualVectorLogSum (upperTuple (actualExpCartanLogPoint l))
  change |(2*J₁+2*(N:ℝ)*R₁+C₁-2*(L₁+U₁))-
    (2*J₀+2*(N:ℝ)*R₀+C₀-2*(L₀+U₀))|≤2*|J₁-J₀|+4*(N:ℝ)^2*h+6*(N:ℝ)^2*qC+6*(N:ℝ)^2*qW
  rw [show (2*J₁+2*(N:ℝ)*R₁+C₁-2*(L₁+U₁))-(2*J₀+2*(N:ℝ)*R₀+C₀-2*(L₀+U₀))=
    2*(J₁-J₀)+2*(N:ℝ)*(R₁-R₀)+(C₁-C₀)-2*((L₁-L₀)+(U₁-U₀)) by ring]
  have CR:|R₁-R₀|≤2*(N:ℝ)*h:=actual_cartan_radial_log_difference_bound l w H
  have CC:|C₁-C₀|≤6*(N:ℝ)^2*qC:=actual_chiral_normalized_log_difference_bound ny l w R W qCh QC
  have CL:|L₁-L₀|≤(3/2:ℝ)*(N:ℝ)^2*qW:=actual_vector_log_difference_bound _ _ X.1 X'.1 R.1 W.1 qWh QL
  have CU:|U₁-U₀|≤(3/2:ℝ)*(N:ℝ)^2*qW:=actual_vector_log_difference_bound _ _ X.2 X'.2 R.2.1 W.2.1 qWh QU
  have E1:=abs_sub (2*(J₁-J₀)+2*(N:ℝ)*(R₁-R₀)+(C₁-C₀)) (2*((L₁-L₀)+(U₁-U₀)))
  have E2:=abs_add_le (2*(J₁-J₀)+2*(N:ℝ)*(R₁-R₀)) (C₁-C₀)
  have E3:=abs_add_le (2*(J₁-J₀)) (2*(N:ℝ)*(R₁-R₀))
  have E4:=abs_add_le (L₁-L₀) (U₁-U₀)
  rw [abs_mul,abs_of_nonneg (show 0≤(2:ℝ) by norm_num)] at E1
  rw [abs_mul,abs_of_nonneg (show 0≤(2:ℝ) by norm_num),abs_mul,
    abs_of_nonneg (show 0≤2*(N:ℝ) by positivity)] at E3
  have F:=mul_le_mul_of_nonneg_left CR (show 0≤2*(N:ℝ) by positivity)
  nlinarith

#print axioms actual_handle_log_modulus_correction_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
