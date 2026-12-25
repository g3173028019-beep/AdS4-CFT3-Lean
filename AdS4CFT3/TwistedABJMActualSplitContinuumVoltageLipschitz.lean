import AdS4CFT3.TwistedABJMActualSplitUncenteredContinuumMinimax
import AdS4CFT3.TwistedABJMActualSplitJointPairPotential
/-! # Actual continuum physical voltage is globally Lipschitz, including tails

The literal half-open whole-line continuum profile has voltage −c
and a on the tails/exterior and w/r on the middle cell. It is exactly
a single middle-cell rational function evaluated at the affine
coordinate clamped to [0,1]. Both endpoint densities L,R are
strictly positive, even when either tail collapses. The exact
difference-of-ratios identity gives a global Lipschitz constant,
with no false positive density assumption on exterior regions.
Shrinking physical voltage toward zero makes every trial mark
strictly natural while preserving this Lipschitz bound.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open scoped Classical Topology
open Real Set
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

def actualSplitVoltageClamp(D:Charges)(μ t:ℝ):ℝ:=max 0 (min 1 (pull (tB D μ) (tC D μ) t))

def actualSplitMiddleVoltage(D:Charges)(μ z:ℝ):ℝ:=
  mix (-D.c*L D μ) (D.a*R D μ) z / mix (L D μ) (R D μ) z

theorem actual_split_voltage_clamp_mem(D:Charges)(μ t:ℝ):
    actualSplitVoltageClamp D μ t∈Icc 0 1:=by
  unfold actualSplitVoltageClamp
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem actual_split_voltage_clamp_left{D:Charges}(H:D.positive)(O:D.ordered){μ t:ℝ}(M:0<μ)
    (T:t≤tB D μ):
    actualSplitVoltageClamp D μ t=0:=by
  have E:tB D μ<tC D μ:=(chamber_order H O M).2.1
  have P:pull (tB D μ) (tC D μ) t≤0:=by
    unfold pull;exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr T) (sub_nonneg.mpr E.le)
  unfold actualSplitVoltageClamp
  rw [min_eq_right (P.trans (by norm_num)),max_eq_left P]

theorem actual_split_voltage_clamp_right{D:Charges}(H:D.positive)(O:D.ordered){μ t:ℝ}(M:0<μ)
    (T:tC D μ≤t):
    actualSplitVoltageClamp D μ t=1:=by
  have E:tB D μ<tC D μ:=(chamber_order H O M).2.1
  have P:1≤pull (tB D μ) (tC D μ) t:=by
    unfold pull;exact (one_le_div (sub_pos.mpr E)).mpr (by linarith)
  unfold actualSplitVoltageClamp
  rw [min_eq_left P,max_eq_right (by norm_num:0≤(1:ℝ))]

theorem actual_split_voltage_clamp_middle{D:Charges}{μ t:ℝ}
    (T:tB D μ≤t)(U:t<tC D μ):
    actualSplitVoltageClamp D μ t=pull (tB D μ) (tC D μ) t:=by
  have E:=pull_mem T U
  unfold actualSplitVoltageClamp
  rw [min_eq_right E.2,max_eq_right E.1]

theorem actual_split_middle_voltage_endpoints{D:Charges}(H:D.positive){μ:ℝ}(M:0<μ):
    actualSplitMiddleVoltage D μ 0= -D.c∧actualSplitMiddleVoltage D μ 1=D.a:=by
  have L0:0<L D μ:=by unfold L;rcases H with ⟨a,b,c,d⟩;positivity
  have R0:0<R D μ:=by unfold R;rcases H with ⟨a,b,c,d⟩;positivity
  unfold actualSplitMiddleVoltage mix
  constructor
  · simp only [sub_zero,one_mul,zero_mul,add_zero]
    exact mul_div_cancel_right₀ _ L0.ne'
  · simp only [sub_self,zero_mul,one_mul,zero_add]
    exact mul_div_cancel_right₀ _ R0.ne'

theorem actual_split_old_voltage_clamped{D:Charges}(H:D.positive)(O:D.ordered){μ:ℝ}(M:0<μ)(t:ℝ):
    phase D μ t=actualSplitMiddleVoltage D μ (actualSplitVoltageClamp D μ t):=by
  obtain ⟨ab,bc,cd⟩:=chamber_order H O M
  have Ends:=actual_split_middle_voltage_endpoints H M
  by_cases T:t<tB D μ
  · rw [actual_split_voltage_clamp_left H O M T.le,Ends.1]
    unfold phase site
    by_cases A:t<tA D μ <;>simp [A,T,siteL]
  · have BT:tB D μ≤t:=le_of_not_gt T
    have AT:tA D μ≤t:=ab.trans BT
    by_cases U:t<tC D μ
    · rw [actual_split_voltage_clamp_middle BT U]
      unfold phase site
      simp only [not_lt_of_ge AT,not_lt_of_ge BT,U,if_false,if_true]
      rfl
    · have CT:tC D μ≤t:=le_of_not_gt U
      rw [actual_split_voltage_clamp_right H O M CT,Ends.2]
      unfold phase site
      by_cases V:t<tD D μ <;>simp [not_lt_of_ge AT,T,U,V,siteR]

theorem actual_split_voltage_clamp_lipschitz{D:Charges}(H:D.positive)(O:D.ordered){μ:ℝ}(M:0<μ)(s t:ℝ):
    |actualSplitVoltageClamp D μ t-actualSplitVoltageClamp D μ s|≤|t-s|/(tC D μ-tB D μ):=by
  have E:tB D μ<tC D μ:=(chamber_order H O M).2.1
  let a:=pull (tB D μ) (tC D μ) t
  let b:=pull (tB D μ) (tC D μ) s
  have F:|a-b|=|t-s|/(tC D μ-tB D μ):=by
    unfold a b pull
    rw [←sub_div,abs_div,abs_of_pos (sub_pos.mpr E),show t-tB D μ-(s-tB D μ)=t-s by ring]
  have A:=abs_max_sub_max_le_max (0:ℝ) (min 1 a) 0 (min 1 b)
  have B:=abs_min_sub_min_le_max (1:ℝ) a 1 b
  simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (min 1 a-min 1 b))] at A
  simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (a-b))] at B
  change |max 0 (min 1 a)-max 0 (min 1 b)|≤_
  exact A.trans (B.trans_eq F)

theorem actual_split_middle_density_floor{D:Charges}(H:D.positive){μ z:ℝ}(M:0<μ)(Z:z∈Icc 0 1):
    min (L D μ) (R D μ)≤mix (L D μ) (R D μ) z:=by
  let m:=min (L D μ) (R D μ)
  have E:=mul_le_mul_of_nonneg_left (min_le_left (L D μ) (R D μ)) (sub_nonneg.mpr Z.2)
  have F:=mul_le_mul_of_nonneg_left (min_le_right (L D μ) (R D μ)) Z.1
  unfold mix
  linarith

theorem actual_split_middle_voltage_lipschitz{D:Charges}(H:D.positive){μ:ℝ}(M:0<μ)
    {x y:ℝ}(X:x∈Icc 0 1)(Y:y∈Icc 0 1):
    |actualSplitMiddleVoltage D μ y-actualSplitMiddleVoltage D μ x|≤
      (L D μ*R D μ*(D.a+D.c)/(min (L D μ) (R D μ))^2)*|y-x|:=by
  let l:=L D μ
  let r:=R D μ
  let m:=min l r
  let f(z:ℝ):ℝ:=mix l r z
  have L0:0<l:=by unfold l L;rcases H with ⟨a,b,c,d⟩;positivity
  have R0:0<r:=by unfold r R;rcases H with ⟨a,b,c,d⟩;positivity
  have M0:0<m:=lt_min L0 R0
  have X0:m≤f x:=actual_split_middle_density_floor H M X
  have Y0:m≤f y:=actual_split_middle_density_floor H M Y
  have FX:=M0.trans_le X0
  have FY:=M0.trans_le Y0
  have E:actualSplitMiddleVoltage D μ y-actualSplitMiddleVoltage D μ x=
    l*r*(D.a+D.c)*(y-x)/(f x*f y):=by
    unfold actualSplitMiddleVoltage
    change mix (-D.c*l) (D.a*r) y/f y-mix (-D.c*l) (D.a*r) x/f x=_
    field_simp [FX.ne',FY.ne']
    unfold f mix
    ring
  rw [E,abs_div,abs_mul,abs_of_pos (mul_pos (mul_pos L0 R0) (add_pos H.1 H.2.2.1)),abs_of_pos (mul_pos FX FY)]
  have N:m^2≤f x*f y:=by rw [pow_two];exact mul_le_mul X0 Y0 M0.le FX.le
  have Pos:0<l*r*(D.a+D.c):=mul_pos (mul_pos L0 R0) (add_pos H.1 H.2.2.1)
  have Q:=div_le_div_of_nonneg_left (mul_nonneg Pos.le (abs_nonneg (y-x))) (sq_pos_of_pos M0) N
  change l*r*(D.a+D.c)*|y-x|/(f x*f y)≤(l*r*(D.a+D.c)/m^2)*|y-x|
  exact Q.trans_eq (by ring)

theorem actual_split_old_voltage_global_lipschitz{D:Charges}(H:D.positive)(O:D.ordered){μ:ℝ}(M:0<μ):
    ∃C:ℝ,0≤C∧∀s t:ℝ,|phase D μ t-phase D μ s|≤C*|t-s|:=by
  let C0:=L D μ*R D μ*(D.a+D.c)/(min (L D μ) (R D μ))^2
  let C:=C0/(tC D μ-tB D μ)
  have L0:0<L D μ:=by unfold L;rcases H with ⟨a,b,c,d⟩;positivity
  have R0:0<R D μ:=by unfold R;rcases H with ⟨a,b,c,d⟩;positivity
  have C00:0≤C0:=by unfold C0;have A:=H.1;have B:=H.2.2.1;positivity
  have T0:0<tC D μ-tB D μ:=sub_pos.mpr (chamber_order H O M).2.1
  refine ⟨C,div_nonneg C00 T0.le,fun s t=>?_⟩
  rw [actual_split_old_voltage_clamped H O M t,actual_split_old_voltage_clamped H O M s]
  have E:=actual_split_middle_voltage_lipschitz H M (actual_split_voltage_clamp_mem D μ s) (actual_split_voltage_clamp_mem D μ t)
  have F:=mul_le_mul_of_nonneg_left (actual_split_voltage_clamp_lipschitz H O M s t) C00
  exact E.trans (F.trans_eq (by unfold C;ring))

theorem actual_split_uncentered_voltage_global_lipschitz{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    ∃C:ℝ,0≤C∧∀s t:ℝ,|actualSplitUncenteredVoltage D k t-actualSplitUncenteredVoltage D k s|≤C*|t-s|:=by
  obtain ⟨C,C0,L⟩:=actual_split_old_voltage_global_lipschitz H O (price_pos H)
  refine ⟨C*Real.sqrt k,by positivity,fun s t=>?_⟩
  unfold actualSplitUncenteredVoltage
  have H:=L (-(Real.sqrt k)*s) (-(Real.sqrt k)*t)
  rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)] at H
  simpa only [mul_assoc] using H

def actualSplitTrimmedNaturalVoltage(θ:Fin 4→ℝ)(k ε t:ℝ):ℝ:=
  (1-ε)*actualSplitUncenteredVoltage (actualSplitOrderedCharges θ) k t-actualSplitAngleCenter θ

theorem actual_split_trimmed_natural_voltage_allowed(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k ε:ℝ}(K:0<k)(E:ε∈Ioo 0 1)(t:ℝ):
    actualSplitTrimmedNaturalVoltage θ k ε t∈actualSplitAllowedAngles (actualSplitLowerAngle θ) (actualSplitUpperAngle θ):=by
  let D:=actualSplitOrderedCharges θ
  have H: D.positive:=(actual_split_ordered_charges θ P Bal).1
  have V:= (actual_split_uncentered_profile_angle H K t).2
  obtain ⟨A,B,C,D'⟩:=actual_split_physical_charge_center θ Bal
  have Pos:0<1-ε:=sub_pos.mpr E.2
  let v:=actualSplitUncenteredVoltage D k t
  have L:(-D.c)*(1-ε)≤v*(1-ε):=mul_le_mul_of_nonneg_right V.1 Pos.le
  have U:v*(1-ε)≤D.a*(1-ε):=mul_le_mul_of_nonneg_right V.2 Pos.le
  have L':-D.c<(1-ε)*v:=by nlinarith [L,mul_pos H.2.2.1 E.1]
  have U':(1-ε)*v<D.a:=by nlinarith [U,mul_pos H.1 E.1]
  change -actualSplitUpperAngle θ<(1-ε)*v-actualSplitAngleCenter θ∧
    (1-ε)*v-actualSplitAngleCenter θ<actualSplitLowerAngle θ
  exact ⟨by linarith [L',C],by linarith [U',A]⟩

theorem actual_split_trimmed_natural_voltage_lipschitz(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k ε:ℝ}(K:0<k)(E:ε∈Ioo 0 1):
    ∃C:ℝ,0≤C∧∀s t:ℝ,|actualSplitTrimmedNaturalVoltage θ k ε t-actualSplitTrimmedNaturalVoltage θ k ε s|≤C*|t-s|:=by
  obtain ⟨H,O,_⟩:=actual_split_ordered_charges θ P Bal
  obtain ⟨C,C0,L⟩:=actual_split_uncentered_voltage_global_lipschitz H O K
  refine ⟨C,C0,fun s t=>?_⟩
  unfold actualSplitTrimmedNaturalVoltage
  have F:(1-ε)*actualSplitUncenteredVoltage (actualSplitOrderedCharges θ) k t-actualSplitAngleCenter θ-
    ((1-ε)*actualSplitUncenteredVoltage (actualSplitOrderedCharges θ) k s-actualSplitAngleCenter θ)=
      (1-ε)*(actualSplitUncenteredVoltage (actualSplitOrderedCharges θ) k t-
        actualSplitUncenteredVoltage (actualSplitOrderedCharges θ) k s):=by ring
  rw [F,abs_mul,abs_of_nonneg (sub_nonneg.mpr E.2.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [E.1])).trans (L s t)

#print axioms actual_split_uncentered_voltage_global_lipschitz
#print axioms actual_split_trimmed_natural_voltage_allowed
#print axioms actual_split_trimmed_natural_voltage_lipschitz
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
