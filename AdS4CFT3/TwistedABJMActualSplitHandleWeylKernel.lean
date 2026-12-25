import AdS4CFT3.TwistedABJMActualSplitDiagonalHandleResidue
import AdS4CFT3.TwistedABJMActualSplitNaturalUniversalChiral
/-!
# Original paired Weyl kernel with all radial powers removed

For t=x_j-x_i and h=(delta_j-delta_i)/2, the paired lower
and upper vector factors have identical norm. Their product
norm is exactly 2 exp(t) (cosh(t)-cos(h)). The true Cartan-
normalized chiral pair already equals Q(s)=4(sinh s-i sin a)
(sinh s+i sin b). Removing the Weyl factors therefore leaves
the explicitly even short-distance logarithmic kernel
log |Q| - 2 log(2(cosh t-cos h)) and a sole -2t. All ordered
off-diagonal -2t terms cancel identically, not asymptotically.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Finset
variable {N k:ℕ}

def actualSplitWeylCore(t h:ℝ):ℝ:=2*(Real.cosh t-Real.cos h)

def actualSplitShortHandleKernel(a b t v h:ℝ):ℝ:=
  Real.log ‖actualSplitUniversalChiral a b (actualFixedAngleLogPoint v t)‖-
    2*Real.log (actualSplitWeylCore t h)

lemma actual_split_exp_vector_normSq(t h:ℝ):
    ‖1-Complex.exp (actualFixedAngleLogPoint h t)‖^2=
      Real.exp t*actualSplitWeylCore t h:=by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.exp_re,Complex.exp_im]
  have SI:(actualFixedAngleLogPoint h t).im=h:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  have SR:(actualFixedAngleLogPoint h t).re=t:=by simp [actualFixedAngleLogPoint,Complex.mul_re]
  rw [SI,SR]
  unfold actualSplitWeylCore
  rw [Real.cosh_eq,Real.exp_neg]
  calc
    (1-Real.exp t*Real.cos h)*(1-Real.exp t*Real.cos h)+
        (0-Real.exp t*Real.sin h)*(0-Real.exp t*Real.sin h)=
      1+(Real.exp t)^2*(Real.sin h^2+Real.cos h^2)-2*Real.exp t*Real.cos h:=by ring
    _=_:=by rw [Real.sin_sq_add_cos_sq];field_simp [Real.exp_ne_zero t] <;> ring

theorem actual_split_same_node_log_pair(k:ℕ)(d:ℝ)(x δ:ActualPairedRealPoint N)
    (i j:Fin N)(ij:i≠j):
    let w:=actualSplitPairedCartan k d x δ
    let z:=actualExpCartanLogPoint w
    (vectorEntry (lowerTuple z) i j=1-Complex.exp
      (actualFixedAngleLogPoint (-(δ j-δ i)/2) (x j-x i)))∧
    (vectorEntry (upperTuple z) i j=1-Complex.exp
      (actualFixedAngleLogPoint ((δ j-δ i)/2) (x j-x i))):=by
  dsimp only
  let w:=actualSplitPairedCartan k d x δ
  let z:=actualExpCartanLogPoint w
  have L:∀p:Fin N,(w (.inl p)).re=x p ∧ (w (.inl p)).im= -Real.pi/(k:ℝ)-(d+δ p)/2:=
    actual_split_paired_cartan_left k d x δ
  have U:∀p:Fin N,(w (.inr p)).re=x p ∧ (w (.inr p)).im= -Real.pi/(k:ℝ)+(d+δ p)/2:=
    actual_split_paired_cartan_right k d x δ
  constructor
  · change vectorEntry (lowerTuple z) i j=_
    rw [vectorEntry,if_neg ij.symm]
    change 1-Complex.exp (w (.inl j))/Complex.exp (w (.inl i))=_
    rw [←Complex.exp_sub]
    congr 2
    apply Complex.ext
    · simp [Complex.sub_re,(L i).1,(L j).1,actualFixedAngleLogPoint,Complex.mul_re]
    · simp [Complex.sub_im,(L i).2,(L j).2,actualFixedAngleLogPoint,Complex.mul_im]
      ring
  · change vectorEntry (upperTuple z) i j=_
    rw [vectorEntry,if_neg ij.symm]
    change 1-Complex.exp (w (.inr j))/Complex.exp (w (.inr i))=_
    rw [←Complex.exp_sub]
    congr 2
    apply Complex.ext
    · simp [Complex.sub_re,(U i).1,(U j).1,actualFixedAngleLogPoint,Complex.mul_re]
    · simp [Complex.sub_im,(U i).2,(U j).2,actualFixedAngleLogPoint,Complex.mul_im]
      ring

theorem actual_split_weyl_pair_product(k:ℕ)(d:ℝ)(x δ:ActualPairedRealPoint N)
    (i j:Fin N)(ij:i≠j):
    let w:=actualSplitPairedCartan k d x δ
    let z:=actualExpCartanLogPoint w
    ‖vectorEntry (lowerTuple z) i j‖*‖vectorEntry (upperTuple z) i j‖=
      Real.exp (x j-x i)*actualSplitWeylCore (x j-x i) ((δ j-δ i)/2):=by
  dsimp only
  rw [(actual_split_same_node_log_pair k d x δ i j ij).1,
    (actual_split_same_node_log_pair k d x δ i j ij).2]
  have E:-(δ j-δ i)/2= -((δ j-δ i)/2):=by ring
  rw [E]
  have L:=actual_split_exp_vector_normSq (x j-x i) (-((δ j-δ i)/2))
  have U:=actual_split_exp_vector_normSq (x j-x i) ((δ j-δ i)/2)
  rw [show actualSplitWeylCore (x j-x i) (-((δ j-δ i)/2))=
      actualSplitWeylCore (x j-x i) ((δ j-δ i)/2) by simp [actualSplitWeylCore,Real.cos_neg]] at L
  have EQ:‖1-Complex.exp (actualFixedAngleLogPoint (-((δ j-δ i)/2)) (x j-x i))‖=
      ‖1-Complex.exp (actualFixedAngleLogPoint ((δ j-δ i)/2) (x j-x i))‖:=by
    nlinarith [norm_nonneg (1-Complex.exp (actualFixedAngleLogPoint (-((δ j-δ i)/2)) (x j-x i))),
      norm_nonneg (1-Complex.exp (actualFixedAngleLogPoint ((δ j-δ i)/2) (x j-x i)))]
  rw [EQ,←pow_two,U]

theorem actual_split_weyl_pair_log(k:ℕ)(d:ℝ)(x δ:ActualPairedRealPoint N)
    (i j:Fin N)(ij:i≠j)
    (X:actualLogChartDistinct (actualSplitPairedCartan k d x δ)):
    let w:=actualSplitPairedCartan k d x δ
    let z:=actualExpCartanLogPoint w
    Real.log ‖vectorEntry (lowerTuple z) i j‖+Real.log ‖vectorEntry (upperTuple z) i j‖=
      x j-x i+Real.log (actualSplitWeylCore (x j-x i) ((δ j-δ i)/2)):=by
  dsimp only
  let w:=actualSplitPairedCartan k d x δ
  let z:=actualExpCartanLogPoint w
  have L:0<‖vectorEntry (lowerTuple z) i j‖:=
    norm_pos_iff.mpr (actual_vector_entry_nonzero _ X.1 (fun _=>Complex.exp_ne_zero _) i j)
  have U:0<‖vectorEntry (upperTuple z) i j‖:=
    norm_pos_iff.mpr (actual_vector_entry_nonzero _ X.2 (fun _=>Complex.exp_ne_zero _) i j)
  change Real.log ‖vectorEntry (lowerTuple z) i j‖+Real.log ‖vectorEntry (upperTuple z) i j‖=_
  rw [←Real.log_mul L.ne' U.ne',actual_split_weyl_pair_product k d x δ i j ij]
  have C:0<actualSplitWeylCore (x j-x i) ((δ j-δ i)/2):=by
    have Q:=mul_pos L U
    rw [actual_split_weyl_pair_product k d x δ i j ij] at Q
    exact pos_of_mul_pos_right Q (Real.exp_pos _).le
  rw [Real.log_mul (Real.exp_ne_zero _) C.ne',Real.log_exp]

lemma actual_split_offdiag_radial_sum(x:ActualPairedRealPoint N):
    ∑i:Fin N,∑j∈univ.erase i,(x j-x i)=0:=by
  have E(i:Fin N):(∑j∈univ.erase i,(x j-x i))=∑j:Fin N,(x j-x i):=by
    have H:=sum_erase_add (f:=fun j:Fin N=>x j-x i) univ (mem_univ i)
    simpa using H
  simp_rw [E,Finset.sum_sub_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  ring

#print axioms actual_split_weyl_pair_log
#print axioms actual_split_offdiag_radial_sum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
