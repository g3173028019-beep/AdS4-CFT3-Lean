import AdS4CFT3.TwistedABJMActualMeanCouplingFluctuations
/-! # Actual signed node power on the centered transverse subspace

The original upper and lower log rows have the same pair-current
sign. Testing their difference against conjugate node fluctuations
gives a real positive edge energy when the true four-flavor slopes
have negative imaginary part. The real CS level contributes no
imaginary work. Node-constant mean corrections contribute no work
for a centered variation. This uses neither radial pairing nor
an anti-conjugation assumption.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}

def actualDissipativeCoefficient (Y:Flavors)(z:CoeffPoint N)(i j:Fin N):ℝ:=
  -(tangentEdge Y (z (.inr j)/z (.inl i))).im

def actualTransverseDissipation (Y:Flavors)(z w:CoeffPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,actualDissipativeCoefficient Y z i j*‖w (.inr j)-w (.inl i)‖^2

private theorem pair_signed_work(x y g:ℂ):
    (conj x*(g*(y-x))).im-(conj y*(g*(y-x))).im= -g.im*‖y-x‖^2:=by
  have E:conj x*(g*(y-x))-conj y*(g*(y-x))= -g*(Complex.normSq (y-x):ℂ):=by
    rw [Complex.normSq_eq_conj_mul_self,map_sub];ring
  rw [←Complex.sub_im,E,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    Complex.neg_im,Complex.normSq_eq_norm_sq]

private theorem level_signed_work(k:ℕ)(x:ℂ):(conj x*((k:ℂ)*x)).im=0:=by
  rw [show conj x*((k:ℂ)*x)=((k:ℝ):ℂ)*(conj x*x) by push_cast;ring,
    ←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_mul,Complex.ofReal_im]

theorem actual_original_signed_node_work(k:ℕ)(Y:Flavors)(z w:CoeffPoint N):
    actualTransverseDissipation Y z w=
      (∑i:Fin N,(conj (w (.inl i))*actualLogJacobianAction k Y z w (.inl i)).im)-
      ∑j:Fin N,(conj (w (.inr j))*actualLogJacobianAction k Y z w (.inr j)).im:=by
  simp_rw [actualTransverseDissipation,actualDissipativeCoefficient,←pair_signed_work,sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i j=>
    (conj (w (.inr j))*(tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)))).im)]
  simp only [actualLogJacobianAction,original_lower_log_action,original_upper_log_action,mul_add,Complex.add_im,
    Finset.mul_sum,Complex.im_sum,level_signed_work,zero_add]

theorem actual_zero_node_mean_sums(w:CoeffPoint N)(H:actualZeroNodeMeans w):
    (∑i:Fin N,w (.inl i))=0∧(∑j:Fin N,w (.inr j))=0:=by
  constructor
  · by_cases h:N=0
    · subst N;simp
    · exact (div_eq_zero_iff.mp H.1).resolve_right (by exact_mod_cast h)
  · by_cases h:N=0
    · subst N;simp
    · exact (div_eq_zero_iff.mp H.2).resolve_right (by exact_mod_cast h)

theorem actual_centered_lower_node_work(w b:CoeffPoint N)(H:actualZeroNodeMeans w):
    (∑i:Fin N,(conj (w (.inl i))*b (.inl i)).im)=
      ∑i:Fin N,(conj (w (.inl i))*actualCenteredLogVector b (.inl i)).im:=by
  have S:= (actual_zero_node_mean_sums w H).1
  have C:(∑i:Fin N,conj (w (.inl i)))=0:=by rw [←map_sum,S,map_zero]
  change (∑i:Fin N,(conj (w (.inl i))*b (.inl i)).im)=
    ∑i:Fin N,(conj (w (.inl i))*(b (.inl i)-actualLowerLogMean b)).im
  simp only [mul_sub,Complex.sub_im,sum_sub_distrib]
  rw [←Complex.im_sum (f:=fun i:Fin N=>conj (w (.inl i))*actualLowerLogMean b),
    ←Finset.sum_mul,C,zero_mul,Complex.zero_im,sub_zero]

theorem actual_centered_upper_node_work(w b:CoeffPoint N)(H:actualZeroNodeMeans w):
    (∑j:Fin N,(conj (w (.inr j))*b (.inr j)).im)=
      ∑j:Fin N,(conj (w (.inr j))*actualCenteredLogVector b (.inr j)).im:=by
  have S:= (actual_zero_node_mean_sums w H).2
  have C:(∑j:Fin N,conj (w (.inr j)))=0:=by rw [←map_sum,S,map_zero]
  change (∑i:Fin N,(conj (w (.inr i))*b (.inr i)).im)=
    ∑i:Fin N,(conj (w (.inr i))*(b (.inr i)-actualUpperLogMean b)).im
  simp only [mul_sub,Complex.sub_im,sum_sub_distrib]
  rw [←Complex.im_sum (f:=fun i:Fin N=>conj (w (.inr i))*actualUpperLogMean b),
    ←Finset.sum_mul,C,zero_mul,Complex.zero_im,sub_zero]

theorem actual_transverse_signed_node_work(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)(H:actualZeroNodeMeans w):
    actualTransverseDissipation Y z w=
      (∑i:Fin N,(conj (w (.inl i))*actualCenteredLogVector (actualLogJacobianAction k Y z w) (.inl i)).im)-
      ∑j:Fin N,(conj (w (.inr j))*actualCenteredLogVector (actualLogJacobianAction k Y z w) (.inr j)).im:=by
  rw [actual_original_signed_node_work,
    actual_centered_lower_node_work w _ H,actual_centered_upper_node_work w _ H]

theorem actual_transverse_energy_cap(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)(H:actualZeroNodeMeans w):
    actualTransverseDissipation Y z w≤
      2*(N:ℝ)*‖w‖*‖actualCenteredLogVector (actualLogJacobianAction k Y z w)‖:=by
  let b:=actualCenteredLogVector (actualLogJacobianAction k Y z w)
  have e(u:CoeffIndex N):|(conj (w u)*b u).im|≤‖w‖*‖b‖:=by
    apply (Complex.abs_im_le_norm _).trans
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (norm_le_pi_norm _ u) (norm_le_pi_norm _ u) (norm_nonneg _) (norm_nonneg _)
  rw [actual_transverse_signed_node_work k Y z w H,←sum_sub_distrib]
  change (∑ i:Fin N,((conj (w (.inl i))*b (.inl i)).im-(conj (w (.inr i))*b (.inr i)).im))≤_
  calc
    _≤∑_:Fin N,2*(‖w‖*‖b‖):=by
      apply sum_le_sum
      intro i _
      have l:=(abs_le.mp (e (.inl i))).2
      have u:=(abs_le.mp (e (.inr i))).1
      linarith
    _=_:=by simp [b];ring

theorem actual_transverse_energy_nonnegative(Y:Flavors)(z w:CoeffPoint N)
    (D:∀i j,0≤actualDissipativeCoefficient Y z i j):0≤actualTransverseDissipation Y z w:=by
  exact sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (D i j) (sq_nonneg _)

theorem actual_transverse_energy_edge(Y:Flavors)(z w:CoeffPoint N)
    (D:∀i j,0≤actualDissipativeCoefficient Y z i j)(i j:Fin N):
    actualDissipativeCoefficient Y z i j*‖w (.inr j)-w (.inl i)‖^2≤actualTransverseDissipation Y z w:=by
  let E(a b:Fin N):ℝ:=actualDissipativeCoefficient Y z a b*‖w (.inr b)-w (.inl a)‖^2
  change E i j≤∑a:Fin N,∑b:Fin N,E a b
  have pos(a b:Fin N):0≤E a b:=mul_nonneg (D a b) (sq_nonneg _)
  have A:E i j≤∑l:Fin N,E i l:=single_le_sum (fun l _=>pos i l) (mem_univ j)
  have B:(∑l:Fin N,E i l)≤∑a:Fin N,∑b:Fin N,E a b:=
    single_le_sum (fun a _=>sum_nonneg fun b _=>pos a b) (mem_univ i)
  exact A.trans B

theorem actual_transverse_link_cap(Y:Flavors)(z w:CoeffPoint N)
    (D:∀i j,0≤actualDissipativeCoefficient Y z i j){d:ℝ}(d0:0<d)(i j:Fin N)
    (M:d≤actualDissipativeCoefficient Y z i j):
    ‖w (.inr j)-w (.inl i)‖≤Real.sqrt (actualTransverseDissipation Y z w/d):=by
  have H:‖w (.inr j)-w (.inl i)‖^2≤actualTransverseDissipation Y z w/d:=by
    rw [le_div_iff₀ d0,mul_comm]
    exact (mul_le_mul_of_nonneg_right M (sq_nonneg _)).trans (actual_transverse_energy_edge Y z w D i j)
  exact (Real.le_sqrt (norm_nonneg _) (div_nonneg (actual_transverse_energy_nonnegative Y z w D) d0.le)).mpr H

#print axioms actual_transverse_signed_node_work
#print axioms actual_transverse_energy_cap
#print axioms actual_transverse_link_cap
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
