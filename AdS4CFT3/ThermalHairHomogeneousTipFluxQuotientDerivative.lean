import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Uniform derivative estimate for the regular horizon flux quotient

For A(R)=B(R)=0, B'≥c>0 and |A'|,Lip(A')≤Kδ,
|B'|,Lip(B')≤K, the ordinary ratio derivative stays bounded
by 2K²δ/c² up to the horizon. Cancellation of the first
order terms at the common zero is essential; dividing naïve
separate bounds by B² cannot give a uniform estimate.

This is the precise analytic tool for the actual KG gradient
p=(r²S p)/(r²S) at the moving nonextremal tip. Neither p'
nor its joint limit is assumed in the estimate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Real

theorem real_tip_flux_lipschitz_from_derivative
    {R a L:ℝ} {f f':ℝ→ℝ}
    (J:∀u∈Ioo R a,HasDerivAt f (f' u) u)
    (B:∀u∈Ioo R a,|f' u|≤L)
    {u v:ℝ} (U:u∈Ioo R a) (V:v∈Ioo R a) (h:u≤v):
    |f v-f u|≤L*|v-u|:=by
  rcases eq_or_lt_of_le h with e | hv
  · subst v
    simp
  · have inc:Icc u v⊆Ioo R a:=fun x hx=>⟨U.1.trans_le hx.1,hx.2.trans_lt V.2⟩
    obtain ⟨w,hw,wj⟩:=exists_hasDerivAt_eq_slope f f' hv
      (fun x hx=>(J x (inc hx)).continuousAt.continuousWithinAt)
      (fun x hx=>J x (inc (Ioo_subset_Icc_self hx)))
    have K:=B w (inc (Ioo_subset_Icc_self hw))
    rw [wj,abs_div,abs_of_pos (sub_pos.mpr hv)] at K
    rw [abs_of_pos (sub_pos.mpr hv)]
    exact (div_le_iff₀ (sub_pos.mpr hv)).mp K

theorem common_tip_flux_derivative_small
    {R a δ K c:ℝ} (δp:0≤δ) (Kp:0≤K) (cp:0<c)
    {A B f g:ℝ→ℝ}
    (Ac:ContinuousOn A (Icc R a)) (Bc:ContinuousOn B (Icc R a))
    (A0:A R=0) (B0:B R=0)
    (AJ:∀r∈Ioo R a,HasDerivAt A (f r) r)
    (BJ:∀r∈Ioo R a,HasDerivAt B (g r) r)
    (fb:∀r∈Ioo R a,|f r|≤K*δ)
    (gb:∀r∈Ioo R a,|g r|≤K)
    (gl:∀r∈Ioo R a,c≤g r)
    (fLip:∀u∈Ioo R a,∀v∈Ioo R a,u≤v→|f v-f u|≤K*δ*|v-u|)
    (gLip:∀u∈Ioo R a,∀v∈Ioo R a,u≤v→|g v-g u|≤K*|v-u|):
    ∀r∈Ioo R a,0<B r∧
      |deriv (fun t=>A t/B t) r|≤2*K^2*δ/c^2:=by
  intro r hr
  let t:=r-R
  have tp:0<t:=sub_pos.mpr hr.1
  have inc:Icc R r⊆Icc R a:=fun u hu=>⟨hu.1,hu.2.trans hr.2.le⟩
  have incO:Ioo R r⊆Ioo R a:=fun u hu=>⟨hu.1,hu.2.trans hr.2⟩
  obtain ⟨w,hw,e⟩:=exists_hasDerivAt_eq_slope B g hr.1 (Bc.mono inc) (fun u hu=>BJ u (incO hu))
  have L0:=gl w (incO hw)
  rw [e,B0,sub_zero] at L0
  have BL:c*t≤B r:=(le_div_iff₀ tp).mp L0
  have Bp:0<B r:=(mul_pos cp tp).trans_le BL
  let H:=fun u=>f r*B u-g r*A u
  let H':=fun u=>f r*g u-g r*f u
  have HC:ContinuousOn H (Icc R r):=(continuousOn_const.mul (Bc.mono inc)).sub (continuousOn_const.mul (Ac.mono inc))
  have HJ(u:ℝ)(hu:u∈Ioo R r):HasDerivAt H (H' u) u:=
    ((BJ u (incO hu)).const_mul (f r)).sub ((AJ u (incO hu)).const_mul (g r))
  obtain ⟨z,hz,HZ⟩:=exists_hasDerivAt_eq_slope H H' hr.1 HC HJ
  have dz:|r-z|≤t:=by
    rw [abs_of_pos (sub_pos.mpr hz.2)]
    dsimp [t]
    linarith [hz.1]
  have E:|H' z|≤2*K^2*δ*t:=by
    dsimp [H']
    rw [show f r*g z-g r*f z=f r*(g z-g r)+g r*(f r-f z) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_sub_comm (g z)]
    have a0:|g r-g z|≤K*t:=(gLip z (incO hz) r hr hz.2.le).trans (mul_le_mul_of_nonneg_left dz Kp)
    have b0:|f r-f z|≤K*δ*t:=(fLip z (incO hz) r hr hz.2.le).trans (mul_le_mul_of_nonneg_left dz (mul_nonneg Kp δp))
    have A1:=mul_le_mul (fb r hr) a0 (abs_nonneg _) (mul_nonneg Kp δp)
    have B1:=mul_le_mul (gb r hr) b0 (abs_nonneg _) Kp
    nlinarith only [A1,B1]
  have H0:H R=0:=by dsimp [H];rw [A0,B0];ring
  rw [HZ,H0,sub_zero,abs_div,abs_of_pos tp] at E
  have Num:|H r|≤2*K^2*δ*t^2:=by
    have e:=(div_le_iff₀ tp).mp E
    nlinarith only [e]
  have Bsq:(c*t)^2≤(B r)^2:= (sq_le_sq₀ (mul_pos cp tp).le Bp.le).mpr BL
  have D0:0≤2*K^2*δ/c^2:=by positivity
  refine ⟨Bp,?_⟩
  change |deriv (A/B) r|≤_
  rw [((AJ r hr).div (BJ r hr) Bp.ne').deriv,abs_div,abs_of_nonneg (sq_nonneg (B r))]
  rw [mul_comm (A r) (g r)]
  change |H r|/(B r)^2≤_
  apply (div_le_iff₀ (sq_pos_of_pos Bp)).mpr
  calc
    _≤2*K^2*δ*t^2:=Num
    _=(2*K^2*δ/c^2)*(c*t)^2:=by field_simp [cp.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left Bsq D0

#print axioms common_tip_flux_derivative_small
end AdS4CFT3.Scalar.Thermal.Homogeneous

