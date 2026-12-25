import AdS4CFT3.M2AllRankMirrorQuarticJet
import AdS4CFT3.M2AllRankMassHessianWard
/-! # Finite-rank analytic control through fourth order at arbitrary real FI
Every Cauchy mass derivative used here is an actual derivative of an
absolutely convergent determinant integral. Uniformity is in the real
displacement and every Cartan coordinate; rank is fixed during each
differentiation. The resulting quartic does not factorize a square of
a rank-dependent thermal trace. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Real Oscillatory
open M2FIRankTwo (sech)
variable {N:ℕ}
structure JControl (F:ℝ→Vec N→ℝ):Prop where
  spatial:∀b,Continuous (F b)
  finite:∃C:ℝ,0≤C∧∀b x,|F b x|≤C

theorem JControl.toTame {F:ℝ→Vec N→ℝ}(f:JControl F)(b:ℝ):Tame (fun x=>(F b x:ℂ)):=by
  obtain ⟨C,c,bound⟩:=f.finite
  exact ⟨Complex.continuous_ofReal.comp (f.spatial b),C,c,fun x=>by
    rw [Complex.norm_real,Real.norm_eq_abs];exact bound b x⟩

theorem jc_const (w:ℝ):JControl (fun _ (_:Vec N)=>w):=⟨fun _=>continuous_const,|w|,abs_nonneg _,fun _ _=>le_rfl⟩

theorem JControl.add {F G:ℝ→Vec N→ℝ}(f:JControl F)(g:JControl G):
    JControl (fun b x=>F b x+G b x):=by
  obtain ⟨C,c,fc⟩:=f.finite;obtain ⟨D,d,gd⟩:=g.finite
  exact ⟨fun b=>(f.spatial b).add (g.spatial b),C+D,add_nonneg c d,
    fun b x=>(abs_add_le _ _).trans (add_le_add (fc b x) (gd b x))⟩

theorem JControl.sub {F G:ℝ→Vec N→ℝ}(f:JControl F)(g:JControl G):
    JControl (fun b x=>F b x-G b x):=by
  obtain ⟨C,c,fc⟩:=f.finite;obtain ⟨D,d,gd⟩:=g.finite
  exact ⟨fun b=>(f.spatial b).sub (g.spatial b),C+D,add_nonneg c d,
    fun b x=>(show |F b x-G b x|≤|F b x|+|G b x| from by simpa only [Real.norm_eq_abs] using norm_sub_le (F b x) (G b x)).trans (add_le_add (fc b x) (gd b x))⟩

theorem JControl.mul {F G:ℝ→Vec N→ℝ}(f:JControl F)(g:JControl G):
    JControl (fun b x=>F b x*G b x):=by
  obtain ⟨C,c,fc⟩:=f.finite;obtain ⟨D,d,gd⟩:=g.finite
  refine ⟨fun b=>(f.spatial b).mul (g.spatial b),C*D,mul_nonneg c d,fun b x=>?_⟩
  rw [abs_mul];exact mul_le_mul (fc b x) (gd b x) (abs_nonneg _) c

theorem JControl.pow {F:ℝ→Vec N→ℝ}(f:JControl F)(k:ℕ):JControl (fun b x=>F b x^k):=by
  obtain ⟨C,c,fc⟩:=f.finite
  exact ⟨fun b=>(f.spatial b).pow _,C^k,pow_nonneg c _,fun b x=>by
    rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (fc b x) _⟩

theorem clock_mask:JControl (mirrorMask (N:=N)):=⟨spatial_mask_cont,1,by norm_num,fun b x=>by
  rw [abs_of_nonneg (mask_is_bounded b x).1.le];exact (mask_is_bounded b x).2⟩

theorem clock_tanh:JControl (tanhSum (N:=N)):=⟨spatial_score_cont,(N:ℝ)^2,sq_nonneg _,score_bound⟩

theorem clock_sech:JControl (sechSum (N:=N)):=⟨spatial_curve_cont,(N:ℝ)^2,sq_nonneg _,fun b x=>by
  rw [abs_of_nonneg (curvature_bound _ _).1];exact (curvature_bound b x).2⟩

theorem bounded_clock_sum {J:Type*}[Fintype J](H:J→ℝ→Vec N→ℝ)(B:ℝ)(bz:0≤B)
    (u:∀j b,Continuous (H j b))(hh:∀j b x,|H j b x|≤B):JControl (fun b x=>∑j:J,H j b x):=by
  refine ⟨fun b=>continuous_finsetSum _ (fun j _=>u j b),(Fintype.card J:ℝ)*B,by positivity,fun b x=>?_⟩
  change ‖∑j:J,H j b x‖≤_
  refine (norm_sum_le _ _).trans ?_
  simpa using (sum_le_sum (s:=univ) (fun j _=>hh j b x))

theorem point_sech_le (u:ℝ):0≤sech u∧sech u≤1:=
  ⟨(M2FIRankTwo.sech_pos _).le,M2FIRankTwo.sech_at_most_one _⟩

theorem clock_slope:JControl (slopeSum (N:=N)):=by
  apply bounded_clock_sum _ 2 (by norm_num)
  · intro p b;apply (M2FIRankTwo.slope_cont 2).comp;unfold pairGap;fun_prop
  · intro p b x
    let u:=pairGap x p+b
    change |-(2:ℝ)*tanh u*sech u^2|≤2
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_nonneg (sq_nonneg (sech u))]
    have q:(sech u)^2≤1:=pow_le_one₀ (point_sech_le u).1 (point_sech_le u).2
    calc (2:ℝ) * |tanh u| * sech u^2≤(2*1)*1:=
           mul_le_mul (mul_le_mul_of_nonneg_left (abs_tanh_lt_one u).le (by norm_num)) q (sq_nonneg _) (by norm_num)
         _=2:=by norm_num

theorem clock_quartic:JControl (quarticContact (N:=N)):=by
  apply bounded_clock_sum _ 1 (by norm_num)
  · intro p b;apply Continuous.pow;apply M2FIRankTwo.sech_cont.comp;unfold pairGap;fun_prop
  · intro p b x;rw [abs_pow,abs_of_nonneg (point_sech_le _).1]
    simpa using pow_le_pow_left₀ (point_sech_le _).1 (point_sech_le _).2 4

theorem clock_curve:JControl (curveSum (N:=N)):=by
  rw [show curveSum (N:=N)=(fun b x=>4*sechSum b x-6*quarticContact b x) from
    funext (fun b=>funext (fun x=>curve_thermal_evaluation b x))]
  exact ((jc_const 4).mul clock_sech).sub ((jc_const 6).mul clock_quartic)

theorem clock_third:JControl (maskThird (N:=N)):=by
  unfold maskThird thirdBell
  apply clock_mask.mul
  have d:=(((jc_const (N:=N) 0).sub (clock_tanh.pow 3)).add (((jc_const 3).mul clock_tanh).mul clock_sech)).sub clock_slope
  simpa only [zero_sub] using d

theorem clock_fourth:JControl (maskFourth (N:=N)):=by
  unfold maskFourth fourthBell;apply clock_mask.mul
  have e:=((clock_tanh (N:=N)).pow 4).sub (((jc_const 6).mul (clock_tanh.pow 2)).mul clock_sech)
  have f:=e.add ((jc_const 3).mul (clock_sech.pow 2))
  have g:=f.add (((jc_const 4).mul clock_tanh).mul clock_slope)
  exact g.sub clock_curve

theorem clock_second:JControl (maskSecond (N:=N)):=clock_mask.mul ((clock_tanh.pow 2).sub clock_sech)

theorem integral_controlled_jet {F G:ℝ→Vec N→ℝ}(f:JControl F)(g:JControl G)
    (d:∀b x,HasDerivAt (fun t=>F t x) (G b x) b)(ζ b:ℝ):
    HasDerivAt (fun t=>unnormalized ζ (fun x:Vec N=>(F t x:ℂ))) (unnormalized ζ (fun x=>(G b x:ℂ))) b:=by
  obtain ⟨B,_,bound⟩:=g.finite
  exact differentiate_cloud_gas ζ b F G f.toTame g.spatial B bound d

theorem third_shift_response (ζ b:ℝ):HasDerivAt (deriv (deriv (shiftedPartition N ζ)))
      (unnormalized ζ (fun x:Vec N=>(maskThird b x:ℂ))) b:=by
  rw [show deriv (deriv (shiftedPartition N ζ))=(fun t=>unnormalized ζ (fun x:Vec N=>(maskSecond t x:ℂ))) from
    funext (fun t=>(second_shift_response ζ t).deriv)]
  exact integral_controlled_jet clock_second clock_third genuine_third ζ b

theorem fourth_shift_response (ζ b:ℝ):HasDerivAt (deriv (deriv (deriv (shiftedPartition N ζ))))
      (unnormalized ζ (fun x:Vec N=>(maskFourth b x:ℂ))) b:=by
  rw [show deriv (deriv (deriv (shiftedPartition N ζ)))=(fun t=>unnormalized ζ (fun x:Vec N=>(maskThird t x:ℂ))) from
    funext (fun t=>(third_shift_response ζ t).deriv)]
  exact integral_controlled_jet clock_third clock_fourth genuine_fourth ζ b

#print axioms integral_controlled_jet
#print axioms fourth_shift_response
end AdS4CFT3.M2AllRankOrdered
