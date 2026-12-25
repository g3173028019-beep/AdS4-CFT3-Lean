import AdS4CFT3.TwistedFlavorHandleWeylRemainder
import AdS4CFT3.TwistedFlavorPhysicalHandleUpper
/-! # Two complementary controls on the genuine Weyl logarithm

For the same physical roots one can use a cap of order (1+log N)²
arbitrarily close to radial coincidence, and use a much sharper integrable
radial logarithm away from that tiny core. Neither estimate involves a
uniform lower bound on the spacing of neighboring radii.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Finset Real Set Filter Independent Baryonic RadialBethe Chamber Chamber.Homotopy
open AdS4CFT3.Twisted.RadialPinning

theorem positive_weyl_cost {n k:ℕ} {p:Region} {η:ℝ} (hk:0<k) {w:Point n}
    (S:State p (levelTime k hk) η w) {i j:Fin n} (ij:i≠j) :
    0≤weylChordCost w i j := by
  let d:=apart w j-apart w i
  let s:=|rpart w j-rpart w i|
  have sp : 0<s := abs_pos.mpr (sub_ne_zero.mpr ((strict_order hk S).injective.ne ij.symm))
  exact sub_nonneg.mpr (Real.log_le_log
    (norm_pos_iff.mpr (node_nonzero_radial d (neg_ne_zero.mpr sp.ne'))) (node_max_two d sp.le))

theorem weyl_radial_majorant {n:ℕ} (w:Point n) {i j:Fin n}
    (sp : 0 < |rpart w j-rpart w i|) (s1 : |rpart w j-rpart w i|≤1) :
    weylChordCost w i j ≤ log 2+1-log |rpart w j-rpart w i| := by
  let s:=|rpart w j-rpart w i|
  let d:=apart w j-apart w i
  have ep:=exp_pos (-s)
  have unit:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) ep.le
  have id : exp (-s)*exp s=1 := by rw [←exp_add];simp
  rw [id] at unit
  have chord:1-exp (-s)≤‖node d (-s)‖:=(norm_disk_window d s).1
  have slo:=mul_le_mul_of_nonneg_right (exp_le_exp.mpr (show (-1:ℝ)≤ -s by linarith only [s1])) sp.le
  have low:exp (-1)*s≤‖node d (-s)‖ := by linarith only [slo,unit,chord]
  have lg:=Real.log_le_log (mul_pos (exp_pos _) sp) low
  rw [Real.log_mul (exp_pos _).ne' sp.ne',Real.log_exp] at lg
  change log 2-log ‖node d (-s)‖≤log 2+1-log s
  linarith

theorem genuine_weyl_log_cap {p : Region} {k:ℕ}
    (ha:0<p.α) (hb:0<p.β) (hk:0<k) :
    ∃ A:ℝ,0<A ∧ ∀ {n:ℕ} {w:Point n} {η:ℝ},0<n →
    State p (levelTime k hk) η w → ∀ i j,i≠j → |rpart w j-rpart w i|≤1 →
    weylChordCost w i j ≤ A*logProfile n := by
  obtain ⟨L,A,lp,_,a1,sep⟩:=genuine_weyl_clearance ha hb hk
  have cp:=weylScale_pos ha hb hk
  obtain ⟨C,cp0,reg⟩:=log_regulator cp lp a1
  refine ⟨C,cp0,?_⟩
  intro n w η hn S i j ij small
  let μ:=chargeScale (weylScale k p) L A n
  let s:=|rpart w j-rpart w i|; let d:=apart w j-apart w i
  have mp : 0<μ := charge_scale_pos cp lp (zero_lt_one.trans_le a1) hn
  have dist : μ≤s+|d| := by
    simpa only [μ,chargeScale,s,d,colorDistance,abs_sub_comm (rpart w i) _,abs_sub_comm (apart w i) _]
      using sep hn S i j ij
  have x:=Baryonic.angles S i;have y:=Baryonic.angles S j
  have g:=marks_window (p:=p) ⟨x.1.le,x.2.le⟩ ⟨y.1.le,y.2.le⟩
  have low:chordConstant*μ≤‖node d (-s)‖ :=
    (mul_le_mul_of_nonneg_left dist chordConstant_pos.le).trans
      (small_weyl_chord (abs_nonneg _) small g.2.1)
  have logg := Real.log_le_log (mul_pos chordConstant_pos mp) low
  let u:=max 0 (log 2-log (chordConstant*μ))
  have u0:0≤u:=le_max_left ..; have up:log 2-log (chordConstant*μ)≤u:=le_max_right ..
  have big : 1≤4*exp 1 := by linarith only [Real.add_one_le_exp 1]
  have fac := le_mul_of_one_le_left u0 big
  have cost : weylChordCost w i j≤diskUpper μ := by
    change log 2-log ‖node d (-s)‖≤farConstant+4*exp 1*u
    linarith only [logg,up,fac,farConstant_pos]
  exact cost.trans (reg hn)
#print axioms weyl_radial_majorant
#print axioms genuine_weyl_log_cap
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
