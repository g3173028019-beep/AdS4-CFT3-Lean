import AdS4CFT3.TwistedGeneralLevelModes
import AdS4CFT3.TwistedVectorRepulsion
/-! Exact vector secant repulsion at positive level, with its explicit
level-dependent constant and local angular clearance. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Real Finset Set
theorem level_repulsionE_pos {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i j:Fin N):0<repulsionE w i j := by
  unfold repulsionE
  have a:=abs_lt.mpr (angles S i);have b:=abs_lt.mpr (angles S j)
  apply lt_min (by norm_num)
  linarith [abs_nonneg (rpart w i-rpart w j),abs_add_le (apart w i) (apart w j)]

theorem level_actual_avg_small {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i j l:Fin N)
    (hs:|rpart w i-rpart w j|≤1)
    (small:4*‖w (low i)-w (low j)‖≤repulsionE w i j):
    ‖avg (dif w j l) (dif w i l)‖≤repulsionC/repulsionE w i j*Real.exp (-|rpart w i-rpart w l|):=by
  let e:=repulsionE w i j/4
  have ep:0<e:=div_pos (level_repulsionE_pos S i j) (by norm_num)
  have eB:e≤Real.pi/2:=by
    have h:repulsionE w i j≤1:=min_le_left ..
    unfold e;linarith [Real.pi_gt_three]
  obtain ⟨hi,hj⟩:=endpoint_margin i j small
  have hangle (p:Fin N)(hp:e≤wallMargin w p):|(dif w p l).im|≤Real.pi/2-e:=by
    rw [paired_dif S p l]
    change |(sa (rpart w l-rpart w p) (apart w p+apart w l)).im|≤_
    simp [sa,Complex.mul_im]
    have hl:=abs_lt.mpr (angles S l)
    have h:=abs_add_le (apart w p) (apart w l)
    rw [← neg_add,abs_neg,add_comm]
    unfold wallMargin at hp
    linarith
  have hd:|(dif w j l).re-(dif w i l).re|≤1:=by
    rw [paired_dif S j l,paired_dif S i l]
    simp [sa,Complex.mul_re]
    convert hs using 2 <;>ring
  have H:=average_clearance ep eB (hangle j hj) (hangle i hi) hd
  have hre:(dif w i l).re = rpart w l-rpart w i := by
    rw [paired_dif S i l];simp [sa,Complex.mul_re]
  rw [hre,abs_sub_comm (rpart w l) (rpart w i)] at H
  apply H.trans_eq
  unfold repulsionC e
  ring

theorem level_vector_repulsion {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w){i j:Fin N}(hne:i≠j)
    (hs:|rpart w i-rpart w j|≤1):
    repulsionE w i j ≤ ((K:ℝ)*repulsionC)*‖w (low i)-w (low j)‖ *
      (1+localCrowd w i/|(i:ℝ)-(j:ℝ)|) := by
  let E := repulsionE w i j
  let d := ‖w (low i)-w (low j)‖
  let gap:=|(i:ℝ)-(j:ℝ)|
  let C := (K:ℝ)*repulsionC
  let D := localCrowd w i
  have ep:0<E:=level_repulsionE_pos S i j
  have e1:E≤1:=min_le_left ..
  have dn:0≤d:=norm_nonneg _
  have k1:1≤(K:ℝ):=by exact_mod_cast kp
  have Cp0:4≤repulsionC:=by
    unfold repulsionC
    have h:1≤Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
    nlinarith [Real.pi_gt_three,mul_nonneg (sub_nonneg.mpr h) Real.pi_pos.le]
  have Cp:4≤C:=Cp0.trans (le_mul_of_one_le_left (by linarith) k1)
  have gp:0<gap:=by
    apply abs_pos.mpr
    intro h
    apply hne
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp h
  have dp:0<D:=by unfold D localCrowd;positivity
  by_cases hsmall:4*d≤E
  · have hsavg:=sum_le_sum (s:=univ) (fun l _=>level_actual_avg_small S i j l hs hsmall)
    rw [←mul_sum] at hsavg
    have hex:(repulsionC/E)*(D-1)≤(C/E)*(D-1):=by
      apply mul_le_mul_of_nonneg_right _ (by unfold D localCrowd;rw [add_sub_cancel_left];positivity)
      apply div_le_div_of_nonneg_right (le_mul_of_one_le_left (by linarith [Cp0]) k1) ep.le
    have hsavg':(∑l,‖avg (dif w j l) (dif w i l)‖)≤(C/E)*(D-1):=by
      apply (show _≤(repulsionC/E)*(D-1) by unfold D localCrowd E;rw [add_sub_cancel_left];exact hsavg).trans hex
    have hden:‖level_secDen K w i j‖≤(K:ℝ)+(C/E)*(D-1):=by
      unfold level_secDen
      calc
        _≤‖(K:ℂ)‖+‖∑l,avg (dif w j l) (dif w i l)‖:=norm_sub_le _ _
        _≤(K:ℝ)+∑l,‖avg (dif w j l) (dif w i l)‖:=by rw [Complex.norm_natCast];exact add_le_add le_rfl (norm_sum_le _ _)
        _≤_:=add_le_add le_rfl hsavg'
    have heq:d*‖level_secDen K w i j‖=2*Real.pi*gap := by
      have h:=congrArg norm (level_low_secant kp S i j)
      rw [norm_mul,norm_mul,Complex.norm_real,period,norm_mul,norm_mul,Complex.norm_I,mul_one,
        show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le] at h
      unfold d gap
      rw [Real.norm_eq_abs,abs_sub_comm] at h
      nlinarith
    have hb:2*Real.pi*gap≤d*((K:ℝ)+(C/E)*(D-1)):=heq.symm.le.trans (mul_le_mul_of_nonneg_left hden dn)
    have H:=mul_le_mul_of_nonneg_right hb ep.le
    have h1: d*((K:ℝ)+C/E*(D-1))*E=d*((K:ℝ)*E+C*(D-1)):=by field_simp [ep.ne']
    rw [h1] at H
    have H2:d*((K:ℝ)*E+C*(D-1))≤d*C*D:=by
      rw [mul_assoc d C D]
      apply mul_le_mul_of_nonneg_left _ dn
      have e2:(K:ℝ)*E≤C:=by dsimp [C];exact mul_le_mul_of_nonneg_left (e1.trans (by linarith [Cp0])) (Nat.cast_nonneg _)
      linarith
    have H3:E*gap≤C*d*D:=by
      have th:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*Real.pi by linarith [Real.pi_gt_three]) (mul_nonneg gp.le ep.le)
      nlinarith only [H.trans H2,th]
    have hdiv:E≤C*d*(D/gap):=by
      rw [←mul_div_assoc,le_div_iff₀ gp]
      exact H3
    exact hdiv.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mul_nonneg (by linarith) dn))
  · have h1: E≤C*d:= (le_of_not_ge hsmall).trans (mul_le_mul_of_nonneg_right Cp dn)
    have h2:1≤1+D/gap:=le_add_of_nonneg_right (div_nonneg dp.le gp.le)
    exact h1.trans (le_mul_of_one_le_right (mul_nonneg (by linarith) dn) h2)


#print axioms level_vector_repulsion
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
