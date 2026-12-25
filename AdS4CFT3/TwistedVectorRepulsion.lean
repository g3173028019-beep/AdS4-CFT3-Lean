import AdS4CFT3.TwistedActualWeightKernels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Microscopic vector repulsion from the exact Bethe secants. The bound
depends on the local exponentially weighted crowd rather than an assumed
uniform microscopic spacing. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Real Finset Set RadialBethe MeasureTheory

theorem scatter_exp_clearance {a:ℂ}{e:ℝ}(he:0<e)(heB:e≤Real.pi/2)
    (ha:|a.im|≤Real.pi/2-e):
    ‖scatter (Complex.exp a)‖≤2*Real.pi/e*Real.exp (-|a.re|) := by
  let θ:=Real.pi/2+a.im
  let t:=a.re
  have hG:I*Complex.exp a=(Real.exp t:ℂ)*phase θ:=by
    rw [unit_cis,Complex.ofReal_exp]
    rw [show (↑θ:ℂ)*I=((Real.pi/2:ℝ):ℂ)*I+(a.im:ℂ)*I by unfold θ;push_cast;ring,
      Complex.exp_add]
    have hp:Complex.exp (((Real.pi/2:ℝ):ℂ)*I)=I:=by rw [Complex.exp_mul_I];simp
    rw [hp,←mul_assoc,mul_comm (Complex.exp (t:ℂ)) I,mul_assoc,←Complex.exp_add]
    congr 2
    apply Complex.ext <;>simp [t,Complex.mul_re,Complex.mul_im]
  have hcos:Real.sin θ=Real.sin (Real.pi/2-|a.im|):=by
    unfold θ
    rw [add_comm (Real.pi/2) a.im,Real.sin_add_pi_div_two,Real.sin_pi_div_two_sub,Real.cos_abs]
  have hn:0≤Real.pi/2-|a.im|:=by linarith
  have hb:Real.pi/2-|a.im|≤Real.pi/2:=by linarith [abs_nonneg a.im]
  have hs:2/Real.pi*e≤Real.sin θ:=by
    rw [hcos]
    exact (mul_le_mul_of_nonneg_left (by linarith: e≤Real.pi/2-|a.im|) (by positivity)).trans (Real.mul_le_sin hn hb)
  have hp:0<Real.sin θ:=(mul_pos (by positivity) he).trans_le hs
  have hg:(Real.exp (-t)+Real.exp t)*Real.sin θ≤‖rGap θ t‖:=by
    have im:(rGap θ t).im= -(Real.exp (-t)+Real.exp t)*Real.sin θ:=by
      unfold rGap; simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        phase_im,Real.sin_neg,zero_mul,add_zero];ring
    calc
      _=|(rGap θ t).im|:=by rw [im,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
      _≤_:=Complex.abs_im_le_norm _
  have ht:Real.exp |t|≤Real.exp (-t)+Real.exp t:=by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h];linarith [Real.exp_pos (-t)]
    · rw [abs_of_nonpos h];linarith [Real.exp_pos t]
  have hg':Real.exp |t| *(2/Real.pi*e)≤‖rGap θ t‖:=
    (mul_le_mul ht hs (mul_nonneg (by positivity) he.le) (by positivity)).trans hg
  have pos:0<‖rGap θ t‖:=(mul_pos (by positivity) (mul_pos (by positivity) he)).trans_le hg'
  rw [polar_scatter hG,norm_div,norm_neg,show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
  calc
    _≤4/(Real.exp |t| *(2/Real.pi*e)):=div_le_div_of_nonneg_left (by norm_num) (by positivity) hg'
    _=_:=by rw [Real.exp_neg];field_simp [he.ne',Real.pi_ne_zero,Real.exp_ne_zero _];ring

theorem line_clearance {a b:ℂ}{e:ℝ}(ha:|a.im|≤Real.pi/2-e)(hb:|b.im|≤Real.pi/2-e)
    {t:ℝ}(ht:t∈Set.Icc 0 1):|(line a b t).im|≤Real.pi/2-e := by
  have eq:(line a b t).im=(1-t)*a.im+t*b.im:=by simp [line,Complex.mul_im];ring
  rw [eq];calc
    _≤|(1-t)*a.im|+|t*b.im|:=abs_add_le _ _
    _=(1-t)*|a.im|+t*|b.im|:=by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
    _≤(1-t)*(Real.pi/2-e)+t*(Real.pi/2-e):=add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hb ht.1)
    _=_:=by ring

theorem line_real_close {a b:ℂ}(hab:|a.re-b.re|≤1){t:ℝ}(ht:t∈Set.Icc 0 1):
    |(line a b t).re-b.re|≤1 := by
  have eq:(line a b t).re-b.re=(1-t)*(a.re-b.re):=by simp [line,Complex.mul_re];ring
  rw [eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr ht.2)).trans (by linarith [ht.1])

theorem average_clearance {a b:ℂ}{e:ℝ}(he:0<e)(heB:e≤Real.pi/2)
    (ha:|a.im|≤Real.pi/2-e)(hb:|b.im|≤Real.pi/2-e)(hab:|a.re-b.re|≤1):
    ‖avg a b‖≤(2*Real.pi*Real.exp 1/e)*Real.exp (-|b.re|) := by
  unfold avg
  have H:‖∫t in (0:ℝ)..1,scatter (Complex.exp (line a b t))‖ ≤
      (2*Real.pi*Real.exp 1/e*Real.exp (-|b.re|))*|(1:ℝ)-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have ht':t∈Set.Icc (0:ℝ) 1:=⟨ht.1.le,ht.2⟩
    have h:=scatter_exp_clearance he heB (line_clearance ha hb ht')
    have hc:=line_real_close hab ht'
    have hbnd:|b.re|≤|(line a b t).re|+1:=by
      have h:=abs_sub_abs_le_abs_sub b.re (line a b t).re
      rw [abs_sub_comm] at h
      linarith
    have hE:Real.exp (-|(line a b t).re|)≤Real.exp (1-|b.re|):=
      Real.exp_le_exp.mpr (by linarith)
    calc
      _≤_:=h.trans (mul_le_mul_of_nonneg_left hE (by positivity))
      _= _:=by rw [Real.exp_sub,Real.exp_neg];ring

  simpa using H


def repulsionE {N:ℕ}(w:Point N)(i j:Fin N):ℝ :=
  min 1 (|rpart w i-rpart w j|+Real.pi/2-|apart w i+apart w j|)
def localCrowd {N:ℕ}(w:Point N)(i:Fin N):ℝ :=
  1+∑l,Real.exp (-|rpart w i-rpart w l|)
def repulsionC:ℝ:=8*Real.pi*Real.exp 1

theorem repulsionE_pos {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):0<repulsionE w i j := by
  unfold repulsionE
  have a:=abs_lt.mpr (angles S i);have b:=abs_lt.mpr (angles S j)
  apply lt_min (by norm_num)
  linarith [abs_nonneg (rpart w i-rpart w j),abs_add_le (apart w i) (apart w j)]

theorem endpoint_margin {N:ℕ}{w:Point N}(i j:Fin N)
    (small:4*‖w (low i)-w (low j)‖≤repulsionE w i j):
    repulsionE w i j/4≤wallMargin w i ∧ repulsionE w i j/4≤wallMargin w j := by
  have hR:|rpart w i-rpart w j|≤‖w (low i)-w (low j)‖:=Complex.abs_re_le_norm _
  have hA:|apart w i-apart w j|≤‖w (low i)-w (low j)‖:=by
    convert Complex.abs_im_le_norm (w (low i)-w (low j)) using 1
    unfold apart;simp [Complex.sub_im]
  have hE:repulsionE w i j≤|rpart w i-rpart w j|+Real.pi/2-|apart w i+apart w j|:=min_le_right .. 
  have hi:2*|apart w i|≤|apart w i+apart w j|+|apart w i-apart w j|:=by
    have h:=abs_add_le (apart w i+apart w j) (apart w i-apart w j)
    rw [show apart w i+apart w j+(apart w i-apart w j)=2*apart w i by ring,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at h
    exact h
  have hj:2*|apart w j|≤|apart w i+apart w j|+|apart w i-apart w j|:=by
    have h:=abs_sub (apart w i+apart w j) (apart w i-apart w j)
    rw [show apart w i+apart w j-(apart w i-apart w j)=2*apart w j by ring,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at h
    exact h
  unfold wallMargin;constructor <;>linarith

theorem actual_avg_small {N:ℕ}{w:Point N}(S:State 1 w)(i j l:Fin N)
    (hs:|rpart w i-rpart w j|≤1)
    (small:4*‖w (low i)-w (low j)‖≤repulsionE w i j):
    ‖avg (dif w j l) (dif w i l)‖≤repulsionC/repulsionE w i j*Real.exp (-|rpart w i-rpart w l|):=by
  let e:=repulsionE w i j/4
  have ep:0<e:=div_pos (repulsionE_pos S i j) (by norm_num)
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

theorem vector_repulsion {N:ℕ}{w:Point N}(S:State 1 w){i j:Fin N}(hne:i≠j)
    (hs:|rpart w i-rpart w j|≤1):
    repulsionE w i j ≤ repulsionC*‖w (low i)-w (low j)‖ *
      (1+localCrowd w i/|(i:ℝ)-(j:ℝ)|) := by
  let E := repulsionE w i j
  let d := ‖w (low i)-w (low j)‖
  let gap:=|(i:ℝ)-(j:ℝ)|
  let C := repulsionC
  let D := localCrowd w i
  have ep:0<E:=repulsionE_pos S i j
  have e1:E≤1:=min_le_left ..
  have dn:0≤d:=norm_nonneg _
  have Cp:4≤C:=by
    unfold C repulsionC
    have h:1≤Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
    nlinarith [Real.pi_gt_three,mul_nonneg (sub_nonneg.mpr h) Real.pi_pos.le]
  have gp:0<gap:=by
    apply abs_pos.mpr
    intro h
    apply hne
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp h
  have dp:0<D:=by unfold D localCrowd;positivity
  by_cases hsmall:4*d≤E
  · have hsavg:=sum_le_sum (s:=univ) (fun l _=>actual_avg_small S i j l hs hsmall)
    rw [←mul_sum] at hsavg
    have hden:‖secDen w i j‖≤1+(C/E)*(D-1):=by
      unfold secDen
      calc
        _≤‖(1:ℂ)‖+‖∑l,avg (dif w j l) (dif w i l)‖:=norm_sub_le _ _
        _≤1+∑l,‖avg (dif w j l) (dif w i l)‖:=by rw [norm_one];exact add_le_add le_rfl (norm_sum_le _ _)
        _≤_:=by unfold C E D localCrowd at *;rw [add_sub_cancel_left];exact add_le_add le_rfl hsavg
    have heq:d*‖secDen w i j‖=2*Real.pi*gap := by
      have h:=congrArg norm (low_secant S i j)
      rw [norm_mul,norm_mul,Complex.norm_real,period,norm_mul,norm_mul,Complex.norm_I,mul_one,
        show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le] at h
      unfold d gap
      rw [Real.norm_eq_abs,abs_sub_comm] at h
      nlinarith
    have hb:2*Real.pi*gap≤d*(1+(C/E)*(D-1)):=heq.symm.le.trans (mul_le_mul_of_nonneg_left hden dn)
    have H:=mul_le_mul_of_nonneg_right hb ep.le
    have h1: d*(1+C/E*(D-1))*E=d*(E+C*(D-1)):=by field_simp [ep.ne']
    rw [h1] at H
    have H2:d*(E+C*(D-1))≤d*C*D:=by
      rw [mul_assoc d C D]
      apply mul_le_mul_of_nonneg_left _ dn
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

#print axioms average_clearance
#print axioms vector_repulsion
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
