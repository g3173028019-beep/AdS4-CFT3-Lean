import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticBVP
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTransversePhysical
/-!
# Genuine static extremal mixed invariant boundary-value problem

The static physical class is a pair of actual original
transverse coupled waves with both canonical momenta and
fields decaying toward the throat. Exact signed-charge
normal eigenbasis isolates the two true positive-power
Dirichlet branches. Ordinary horizon C¹ is not imposed.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open ExtremeOuter

structure StaticMixedPair (K m:ℝ) (Y P A Q:ℝ→ℂ):Prop where
  equation:MixedSch 3 K m 0 Y P A Q
  yC:ContinuousOn Y (Ico 0 1)
  pC:ContinuousOn P (Ico 0 1)
  aC:ContinuousOn A (Ico 0 1)
  qC:ContinuousOn Q (Ico 0 1)
  yIR:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 0)
  pIR:Tendsto P (𝓝[<](1:ℝ)) (𝓝 0)
  aIR:Tendsto A (𝓝[<](1:ℝ)) (𝓝 0)
  qIR:Tendsto Q (𝓝[<](1:ℝ)) (𝓝 0)

def staticAxialSlope (P:ℝ→ℂ) (u:ℝ):ℂ:=P u/(f 3 u:ℂ)
lemma static_axial_momentum_cont {K c:ℝ} {Y D P:ℝ→ℂ} (A:AxialStaticRegular K c Y D P):
    ContinuousOn P (Ico 0 1):=by
  intro u U
  rcases U.1.eq_or_lt with h|h
  · subst u
    exact (continuousWithinAt_Ioi_iff_Ici.mp A.uvP).mono Ico_subset_Ici_self
  · exact (A.wave.equation u ⟨h,U.2⟩).continuousAt.continuousWithinAt

lemma static_axial_slope_cont {P:ℝ→ℂ} (C:ContinuousOn P (Ico 0 1)):
    ContinuousOn (staticAxialSlope P) (Ico 0 1):=
  C.div (fun u _=>(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt)
    (fun u U=>ofReal_ne_zero.mpr (extreme_f_pos U).ne')

theorem static_mixed_split {K m c:ℝ} (charge:m^2=4*3*K) (rt:rootEq 3 K c)
    {Y P A Q:ℝ→ℂ} (B:StaticMixedPair K m Y P A Q):
    AxialStaticRegular K c (splitField c m Y A)
      (staticAxialSlope (splitField c m P Q)) (splitField c m P Q):=by
  have C:ContinuousOn (splitField c m P Q) (Ico 0 1):=(B.pC.const_mul _).add (B.qC.const_mul _)
  refine ⟨?_,(B.yC.const_mul _).add (B.aC.const_mul _),static_axial_slope_cont C,
    axial_static_uv_cont C,?_,?_⟩
  · constructor
    · intro u U
      apply (((B.equation.fieldY u U).const_mul (c:ℂ)).fun_add
        ((B.equation.fieldA u U).const_mul (m:ℂ))).congr_deriv
      unfold staticAxialSlope splitField
      ring
    · intro u U
      have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (extreme_f_pos ⟨U.1.le,U.2⟩).ne'
      unfold staticAxialSlope;field_simp [f0]
    · intro u U
      apply (((B.equation.momY u U).const_mul (c:ℂ)).fun_add
        ((B.equation.momA u U).const_mul (m:ℂ))).congr_deriv
      have C:((m:ℂ)^2)=4*3*(K:ℂ):=by exact_mod_cast charge
      have R:(c:ℂ)^2-(c0 3:ℂ)*(c:ℂ)-4*3*(K:ℂ)=0:=by
        unfold rootEq at rt
        exact_mod_cast rt
      unfold splitField mixY mixA V
      push_cast
      simp only [zero_pow (by norm_num:2≠0),zero_div,zero_add,zero_mul,sub_zero]
      linear_combination (norm:=ring) (u:ℂ)*Y u*R-(u:ℂ)*Y u*C
  · unfold splitField
    simpa only [mul_zero,zero_add] using (B.yIR.const_mul (c:ℂ)).add (B.aIR.const_mul (m:ℂ))
  · unfold splitField
    simpa only [mul_zero,zero_add] using (B.pIR.const_mul (c:ℂ)).add (B.qIR.const_mul (m:ℂ))

theorem static_mixed_inverse {K m:ℝ} (K0:0<K) (m0:m≠0) (charge:m^2=4*3*K)
    {P DP PP M DM PM:ℝ→ℂ} (A:AxialStaticRegular K (rootP 3 K) P DP PP)
    (B:AxialStaticRegular K (rootM 3 K) M DM PM):
    StaticMixedPair K m (recoverY 3 K P M) (recoverY 3 K PP PM)
      (recoverA 3 K m P M) (recoverA 3 K m PP PM):=by
  have δ:(delta 3 K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos (by norm_num) K0.le).ne'
  have mC:(m:ℂ)≠0:=ofReal_ne_zero.mpr m0
  have md:((m*delta 3 K:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (mul_ne_zero m0 (delta_pos (by norm_num) K0.le).ne')
  have sum:=congrArg (fun x:ℝ=>(x:ℂ)) (root_sum 3 K)
  have prod:=congrArg (fun x:ℝ=>(x:ℂ))
    (show rootP 3 K*rootM 3 K= -m^2 by rw [root_product (by norm_num) K0.le,charge];ring)
  push_cast at sum prod
  have PC:=static_axial_momentum_cont A
  have MC:=static_axial_momentum_cont B
  refine ⟨?_,(A.fieldC.sub B.fieldC).div continuousOn_const (fun _ _=>δ),
    (PC.sub MC).div continuousOn_const (fun _ _=>δ),
    ((B.fieldC.const_mul _).sub (A.fieldC.const_mul _)).div continuousOn_const (fun _ _=>md),
    ((MC.const_mul _).sub (PC.const_mul _)).div continuousOn_const (fun _ _=>md),?_,?_,?_,?_⟩
  · constructor
    · intro u U
      apply (((A.wave.field u U).fun_sub (B.wave.field u U)).div_const (delta 3 K:ℂ)).congr_deriv
      have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (extreme_f_pos ⟨U.1.le,U.2⟩).ne'
      unfold recoverY
      rw [A.wave.momentum u U,B.wave.momentum u U]
      field_simp [δ,f0] <;>ring
    · intro u U
      apply (((((B.wave.field u U).const_mul (rootP 3 K:ℂ)).fun_sub
        ((A.wave.field u U).const_mul (rootM 3 K:ℂ))).div_const ((m*delta 3 K:ℝ):ℂ))).congr_deriv
      have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (extreme_f_pos ⟨U.1.le,U.2⟩).ne'
      unfold recoverA
      rw [A.wave.momentum u U,B.wave.momentum u U]
      field_simp [md,f0] <;>ring
    · intro u U
      apply (((A.wave.equation u U).fun_sub (B.wave.equation u U)).div_const (delta 3 K:ℂ)).congr_deriv
      unfold recoverY recoverA mixY V
      push_cast
      simp only [zero_pow (by norm_num:2≠0),zero_div,zero_add,zero_mul,sub_zero]
      field_simp [δ,mC]
      linear_combination (norm:=ring) -(u:ℂ)*(P u-M u)*sum
    · intro u U
      apply (((((B.wave.equation u U).const_mul (rootP 3 K:ℂ)).fun_sub
        ((A.wave.equation u U).const_mul (rootM 3 K:ℂ))).div_const ((m*delta 3 K:ℝ):ℂ))).congr_deriv
      unfold recoverY recoverA mixA V
      push_cast
      simp only [zero_pow (by norm_num:2≠0),zero_div,zero_add,zero_mul,sub_zero]
      field_simp [δ,mC]
      linear_combination (norm:=ring) (u:ℂ)*(P u-M u)*prod
  · unfold recoverY
    simpa only [sub_zero,zero_div] using (A.irY.sub B.irY).div_const (delta 3 K:ℂ)
  · unfold recoverY
    simpa only [sub_zero,zero_div] using (A.irP.sub B.irP).div_const (delta 3 K:ℂ)
  · unfold recoverA
    simpa only [mul_zero,sub_zero,zero_div] using
      (((B.irY.const_mul (rootP 3 K:ℂ)).sub (A.irY.const_mul (rootM 3 K:ℂ))).div_const ((m*delta 3 K:ℝ):ℂ))
  · unfold recoverA
    simpa only [mul_zero,sub_zero,zero_div] using
      (((B.irP.const_mul (rootP 3 K:ℂ)).sub (A.irP.const_mul (rootM 3 K:ℂ))).div_const ((m*delta 3 K:ℝ):ℂ))

theorem actual_static_mixed_pair {K m:ℝ} (K0:0<K) (charge:m^2=4*3*K) (SY SA:ℂ):
    ∃Y P A Q:ℝ→ℂ,StaticMixedPair K m Y P A Q∧Y 0=SY∧A 0=SA ∧
      ∀X E B J:ℝ→ℂ,StaticMixedPair K m X E B J→X 0=SY→B 0=SA→
        EqOn X Y (Ico 0 1)∧EqOn B A (Ico 0 1):=by
  have ha:0≤(3:ℝ):=by norm_num
  have m0:m≠0:=by intro e;rw [e] at charge;nlinarith
  obtain ⟨rp,rm⟩:=roots ha K0.le
  obtain ⟨R,DR,PR,Cp,AP,hp,_,_,_,_⟩:=actual_axial_static_outer K0 rp (lp_pos K0) (lp_mass K0)
    ((rootP 3 K:ℂ)*SY+(m:ℂ)*SA)
  obtain ⟨L,DL,PL,Cm,AM,hm,_,_,_,_⟩:=actual_axial_static_outer K0 rm (lm_pos K0) (lm_mass K0)
    ((rootM 3 K:ℂ)*SY+(m:ℂ)*SA)
  let Y:=recoverY 3 K R L
  let P:=recoverY 3 K PR PL
  let A:=recoverA 3 K m R L
  let Q:=recoverA 3 K m PR PL
  have B:=static_mixed_inverse K0 m0 charge AP AM
  obtain ⟨srcY,srcA⟩:=inverse_basis ha K0.le m0 (fun _=>SY) (fun _=>SA) 0
  have y0:Y 0=SY:=by unfold Y recoverY;rw [hp,hm];exact srcY
  have a0:A 0=SA:=by unfold A recoverA;rw [hp,hm];exact srcA
  refine ⟨Y,P,A,Q,B,y0,a0,?_⟩
  intro X E V J C x0 v0
  have XP:=static_mixed_split charge rp C
  have XM:=static_mixed_split charge rm C
  have YP:=static_mixed_split charge rp B
  have YM:=static_mixed_split charge rm B
  have EP:=axial_static_unique K0 rp XP YP (by
    change splitField (rootP 3 K) m X V 0=splitField (rootP 3 K) m Y A 0
    unfold splitField;rw [x0,v0,y0,a0])
  have EM:=axial_static_unique K0 rm XM YM (by
    change splitField (rootM 3 K) m X V 0=splitField (rootM 3 K) m Y A 0
    unfold splitField;rw [x0,v0,y0,a0])
  have δ:(delta 3 K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha K0.le).ne'
  have yEq:EqOn X Y (Ico 0 1):=by
    intro u U
    have ep:=EP.1 U
    have em:=EM.1 U
    change (rootP 3 K:ℂ)*X u+(m:ℂ)*V u=(rootP 3 K:ℂ)*Y u+(m:ℂ)*A u at ep
    change (rootM 3 K:ℂ)*X u+(m:ℂ)*V u=(rootM 3 K:ℂ)*Y u+(m:ℂ)*A u at em
    have H:(delta 3 K:ℂ)*(X u-Y u)=0:=by
      unfold delta;push_cast
      linear_combination (norm:=ring) ep-em
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left δ)
  refine ⟨yEq,?_⟩
  intro u U
  have ep:=EP.1 U
  change (rootP 3 K:ℂ)*X u+(m:ℂ)*V u=(rootP 3 K:ℂ)*Y u+(m:ℂ)*A u at ep
  rw [yEq U] at ep
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr m0) (add_left_cancel ep)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
