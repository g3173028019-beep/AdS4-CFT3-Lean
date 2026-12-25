import AdS4CFT3.DiskThermalShapeMinimum
/-! Control of the actual trial-surface thermal Taylor quotient all the
way to the AdS boundary. Compact parameter control is combined with
the exact O(t²) trial slope so the area quotient has an integrable majorant. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set Filter MeasureTheory
open scoped Topology

def smallMass:ℝ:=1/(2*exp 1)
def box : Set (ℝ×ℝ):=Icc 0 1 ×ˢ Icc (-smallMass) smallMass

theorem smallMass_pos:0<smallMass:=by unfold smallMass;positivity
theorem smallMass_le_one:smallMass≤1:=by
  unfold smallMass
  apply (div_le_iff₀ (by positivity)).mpr
  have h:1≤exp 1:=by simpa using exp_le_exp.mpr (show (0:ℝ)≤1 by norm_num)
  linarith

theorem trial_bounds {t:ℝ}(ht:t∈Icc 0 1):|trial t|≤1/4 ∧ |trialD t|≤t^2:=by
  have t3:0≤t^3:=pow_nonneg ht.1 _
  have t5:0≤t^5:=pow_nonneg ht.1 _
  have t3':t^3≤1:=pow_le_one₀ ht.1 ht.2
  have t5':t^5≤1:=pow_le_one₀ ht.1 ht.2
  have t4':t^4≤t^2:=by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 : t^2≤1))]
  unfold trial trialD
  constructor
  · rw [abs_of_nonpos (by linarith)];linarith
  · rw [abs_of_nonpos (show -(3*t^2+5*t^4)/8≤0 by nlinarith [sq_nonneg t,pow_nonneg ht.1 4])];linarith

theorem trial_black_bound {t m:ℝ}(ht:t∈Icc 0 1)(hm:|m|≤smallMass):
    1/2≤shapeBlack m t (m*trial t):=by
  have h:=trial_bounds ht
  have M:|m|≤1:=hm.trans smallMass_le_one
  have v:|3*(m*trial t)|≤1:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    nlinarith [mul_le_mul M h.1 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)]
  have X:exp (3*(m*trial t))≤exp 1:=exp_le_exp.mpr ((le_abs_self _).trans v)
  have T:0≤t^3:=pow_nonneg ht.1 _
  have T':t^3≤1:=pow_le_one₀ ht.1 ht.2
  have a:|m| *exp (3*(m*trial t))≤1/2:=by
    calc |m| *exp (3*(m*trial t))≤smallMass*exp 1:=
      mul_le_mul hm X (exp_pos _).le smallMass_pos.le
    _=_:=by unfold smallMass;field_simp [(exp_pos (1:ℝ)).ne']
  have b:m*exp (3*(m*trial t))*t^3≤1/2:=by
    calc m*exp (3*(m*trial t))*t^3≤|m| *exp (3*(m*trial t))*t^3:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self m) (exp_pos _).le) T
    _≤1/2*1:=mul_le_mul a T' T (by norm_num)
    _=_:=by ring
  unfold shapeBlack;linarith

def factorD (t v p m:ℝ):ℝ:=
    let E:=exp (3*m*v)
    let J:=1+t*m*p
    let B:=shapeBlack m t (m*v)
    ((3*v*E*J^2+E*(2*J*t*p))*B+E*J^2*(E*(1+3*m*v)*t^3))/B^2

theorem factor_derivative_all {t v p m:ℝ}(hf:shapeBlack m t (m*v)≠0):
    HasDerivAt (factor t v p) (factorD t v p m) m:=by
  have A:HasDerivAt (fun x:ℝ=>exp (3*x*v)) (3*v*exp (3*m*v)) m:=by
    convert ((((hasDerivAt_id' m).const_mul 3).mul_const v).exp) using 1 <;>ring
  have B:HasDerivAt (fun x:ℝ=>(1+t*x*p)^2) (2*(1+t*m*p)*t*p) m:=by
    convert ((((hasDerivAt_id' m).const_mul t).mul_const p).const_add 1).pow 2 using 1
    ring
  have D:HasDerivAt (fun x:ℝ=>shapeBlack x t (x*v)) (-(exp (3*m*v)*(1+3*m*v)*t^3)) m:=by
    unfold shapeBlack
    convert ((((hasDerivAt_id' m).fun_mul A).mul_const (t^3)).const_sub 1) using 1
    · funext x;change 1-x*exp (3*(x*v))*t^3=1-(x*exp (3*x*v))*t^3
      rw [show 3*(x*v)=3*x*v by ring]
    · ring
  unfold factor factorD
  convert (A.fun_mul B).fun_div D hf using 1 <;>ring

theorem box_compact:IsCompact box:=isCompact_Icc.prod isCompact_Icc
theorem box_fpos {x:ℝ×ℝ}(hx:x∈box):
    0<shapeBlack x.2 x.1 (x.2*trial x.1):=by
  have b:=trial_black_bound hx.1 (abs_le.mpr hx.2)
  linarith

theorem uniform_factor_derivative :
    ∃ C:ℝ,0≤C ∧ ∀t∈Icc (0:ℝ) 1,∀m∈Icc (-smallMass) smallMass,
      ‖factorD t (trial t) (trialD t) m‖≤C:=by
  have h:ContinuousOn (fun x:ℝ×ℝ=>‖factorD x.1 (trial x.1) (trialD x.1) x.2‖) box:=by
    apply ContinuousOn.norm
    let A:=fun x:ℝ×ℝ=>
      let v:=trial x.1
      let p:=trialD x.1
      let E:=exp (3*x.2*v)
      let J:=1+x.1*x.2*p
      let B:=shapeBlack x.2 x.1 (x.2*v)
      (3*v*E*J^2+E*(2*J*x.1*p))*B+E*J^2*(E*(1+3*x.2*v)*x.1^3)
    let B:=fun x:ℝ×ℝ=>(shapeBlack x.2 x.1 (x.2*trial x.1))^2
    have a:Continuous A:=by unfold A trial trialD shapeBlack;fun_prop
    have b:Continuous B:=by unfold B shapeBlack trial;fun_prop
    change ContinuousOn (fun x=>A x/B x) box
    exact a.continuousOn.div b.continuousOn (fun x hx=>pow_ne_zero 2 (box_fpos hx).ne')
  obtain ⟨C,hC⟩:=box_compact.bddAbove_image h
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro t ht m hm
  exact (hC (mem_image_of_mem _ (show (t,m)∈box from ⟨ht,hm⟩))).trans (le_max_right _ _)

theorem uniform_factor_quotient :
    ∃ C:ℝ,0≤C ∧ ∀ t∈Icc (0:ℝ) 1,∀ m:ℝ,|m|≤smallMass→m≠0→
      |(factor t (trial t) (trialD t) m-1)/m|≤C:=by
  obtain ⟨C,hC,B⟩:=uniform_factor_derivative
  refine ⟨C,hC,?_⟩
  intro t ht m hm nz
  have H:=Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=factor t (trial t) (trialD t)) (s:=Icc (-smallMass) smallMass)
    (fun x hx=>(factor_derivative_all (box_fpos (show (t,x)∈box from ⟨ht,hx⟩)).ne').differentiableAt)
    (fun x hx=>by rw [(factor_derivative_all (box_fpos (show (t,x)∈box from ⟨ht,hx⟩)).ne').deriv];exact B t ht x hx)
    (convex_Icc _ _) (show (0:ℝ)∈Icc (-smallMass) smallMass from ⟨by linarith [smallMass_pos],smallMass_pos.le⟩)
    (abs_le.mp hm)
  rw [factor_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at H
  rw [abs_div]
  exact (div_le_iff₀ (abs_pos.mpr nz)).mpr H

#print axioms trial_black_bound
#print axioms uniform_factor_quotient
end AdS4CFT3.DiskThermal
