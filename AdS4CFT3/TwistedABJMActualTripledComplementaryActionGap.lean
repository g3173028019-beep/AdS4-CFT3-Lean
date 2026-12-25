import AdS4CFT3.TwistedABJMActualTripledComplementaryEnergyGap

/-! # Quantitative original twisted inverse action, via actual signed node work
The sup norm is controlled by the true finite self energy without any
upper bound on slopes: c times phase separation squared times ||w||∞
is at most 8N times the original twisted action norm. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy
open Complex Finset
variable {N:ℕ}

theorem pairStateNormSq_sum(w:Vec N):pairStateNormSq w=∑u:Fin N⊕Fin N,‖w u‖^2:=by
  rw [pairStateNormSq,Fintype.sum_sum_type,sum_add_distrib]

theorem pairStateNormSq_sup(w:Vec N):‖w‖^2≤pairStateNormSq w:=by
  rw [pairStateNormSq_sum]
  have P:0≤∑u:Fin N⊕Fin N,‖w u‖^2:=sum_nonneg fun u _=>sq_nonneg _
  have B:‖w‖≤Real.sqrt (∑u:Fin N⊕Fin N,‖w u‖^2):=by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact (Real.le_sqrt (norm_nonneg _) P).mpr (single_le_sum (fun t _=>sq_nonneg ‖w t‖) (mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) B 2).trans_eq (Real.sq_sqrt P)

theorem twisted_signed_energy_sup_upper(k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)(w:Vec N):
    energy g p w≤2*(N:ℝ)*‖w‖*‖action k g p w‖:=by
  let b:=action k g p w
  have P(u:Fin N⊕Fin N):|(conj (w u)*b u).im|≤‖w‖*‖b‖:=by
    apply (Complex.abs_im_le_norm _).trans
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (norm_le_pi_norm w u) (norm_le_pi_norm b u) (norm_nonneg _) (norm_nonneg _)
  have L:(∑i:Fin N,(conj (w (.inl i))*b (.inl i)).im)≤(N:ℝ)*(‖w‖*‖b‖):=by
    calc
      _≤∑i:Fin N,‖w‖*‖b‖:=sum_le_sum fun i _ =>(le_abs_self _).trans (P (.inl i))
      _=_:=by simp
  have R: -(∑j:Fin N,(conj (w (.inr j))*b (.inr j)).im)≤(N:ℝ)*(‖w‖*‖b‖):=by
    rw [←sum_neg_distrib]
    calc
      _≤∑j:Fin N,‖w‖*‖b‖:=sum_le_sum fun j _ =>(neg_le_abs _).trans (P (.inr j))
      _=_:=by simp
  rw [actual_twisted_signed_work k g p w U]
  change (∑i:Fin N,(conj (w (.inl i))*b (.inl i)).im)-
    ∑j:Fin N,(conj (w (.inr j))*b (.inr j)).im≤_
  linarith

theorem actual_twisted_action_gap(k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)(w:Vec N)
    {c:ℝ}(C:0≤c)(D:∀i j a,0≤ -(g a i j).im)(S:∀i a,c≤ -(g a i i).im):
    c*‖p 0-p 1‖^2*‖w‖≤8*(N:ℝ)*‖action k g p w‖:=by
  by_cases W:w=0
  · subst w
    simp <;> positivity
  have Wp:0<‖w‖:=norm_pos_iff.mpr W
  have A:=mul_le_mul_of_nonneg_left (pairStateNormSq_sup w) (show 0≤c*‖p 0-p 1‖^2 by positivity)
  have B:=self_phase_energy_gap g p U w C D S
  have E:=twisted_signed_energy_sup_upper k g p U w
  have G:(c*‖p 0-p 1‖^2*‖w‖)*‖w‖≤(8*(N:ℝ)*‖action k g p w‖)*‖w‖:=by
    nlinarith
  exact le_of_mul_le_mul_right G Wp

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy.actual_twisted_action_gap
