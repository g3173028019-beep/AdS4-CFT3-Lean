import AdS4CFT3.D4FluxHalfWindingMeridian
import AdS4CFT3.D4FluxM2TorusFiniteCharges

/-! # Exact quadrature of the half-wound membrane current

At half winding inversion r↔1/r exchanges the two radial halves of
each physical sheet. Summing them *before* integration cancels the
remaining irrational radial weight. In the sinh chart the full
canonical current becomes an elementary even trigonometric moment. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfWindingCurrent
open Real Set MeasureTheory
open D4FluxHalfWindingMeridian
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusTopology (Window)
open D4FluxM2TorusSmoothSheets (height)
open D4FluxM2TorusCanonicalDensities (paired jNum both_J)
open D4FluxM2TorusNoether (J)
open D4FluxM2TorusFiniteCharges (charge integrable_paired)
def weight (r:ℝ):ℝ:=r^3/(1+r^2)
def symmetric (C x:ℝ):ℝ:=paired J w C x+paired J w C (-x)
theorem weights (x:ℝ):
    weight (exp x)+weight (exp (-x))=((2*cosh x)^2-2)/(2*cosh x) := by
  rw [cosh_eq,exp_neg];unfold weight
  have a:exp x≠0:=(exp_pos _).ne'
  have b:1+(exp x)^2≠0:=by positivity
  have c:exp x+(exp x)⁻¹≠0:=by positivity
  field_simp [a,b,c];ring
theorem one_site {C x:ℝ} (q:shape w x<C):
    paired J w C x=8*weight (exp x)*(amplitude w C x)^2/height w C x := by
  rw [paired,(both_J wpos q).1,(both_J wpos q).2,jNum,weight,w,D4FluxM2TorusCalibration.g]
  field_simp [show 1+(exp x)^2≠0 by positivity];ring
theorem amp_even (C x:ℝ):amplitude w C (-x)=amplitude w C x := by rw [profile,profile,cosh_neg]
theorem H_even (C x:ℝ):height w C (-x)=height w C x := by unfold height;rw [amp_even]
theorem single_window {C t:ℝ} (W:Window w C) (T:t∈Ioo 0 (π/2)):
    shape w (xcoord C t)<C ∧ shape w (-xcoord C t)<C := by
  obtain ⟨l,u⟩:=endpoints W;obtain ⟨v,p⟩:=chart_inside W T
  have pp:0<W.hi:=v.trans p
  refine ⟨(W.inside _).mpr ⟨by linarith,p⟩,(W.inside _).mpr ⟨by linarith,by linarith⟩⟩
theorem resolved {C t:ℝ} (W:Window w C) (T:t∈Ioo 0 (π/2)):
    symmetric C (xcoord C t)*dx C t=8/exp C*(2+4*(width C)^2*(sin t)^2) := by
  let x:=xcoord C t
  have wi:=weights x
  have cx:2*cosh x=2*scale C t:=by rw [show x=xcoord C t from rfl,xcoord,cosh_arsinh];rfl
  rw [cx] at wi
  have A:amplitude w C x=2*scale C t/exp C:=amplitude_chart ..
  have H:height w C x=2*width C*cos t/exp C:=height_chart W T
  obtain ⟨p,m⟩:=single_window W T
  have fac:symmetric C x=8*(weight (exp x)+weight (exp (-x)))*(amplitude w C x)^2/height w C x:=by
    rw [symmetric,one_site p,one_site m,amp_even,H_even];ring
  have co:0<cos t:=cos_pos_of_mem_Ioo ⟨by linarith [T.1,pi_pos],T.2⟩
  change symmetric C x*dx C t=_
  rw [fac,wi,A,H,dx]
  field_simp [(exp_pos C).ne',(width_pos (super W)).ne',co.ne',(scale_pos C t).ne']
  have z:=scale_sq C t
  nlinarith only [z]
private theorem reflect_int (f:ℝ→ℝ) (b:ℝ) (H:IntervalIntegrable f volume (-b) 0) :
    IntervalIntegrable (fun x=>f (-x)) volume 0 b := by
  simpa only [neg_zero,neg_neg] using
    (IntervalIntegrable.iff_comp_neg (f:=f) (a:=0) (b:=-b) (by finiteness)).mp H.symm
theorem integral_sym {C:ℝ} (W:Window w C):charge W J=∫x:ℝ in 0..W.hi,symmetric C x := by
  have d:=D4FluxM2TorusFoldIntegrability.pivot_inside wpos W;rw [origin] at d
  obtain ⟨l,u⟩:=endpoints W
  have mirror:-W.hi=W.lo:=by rw [l,u]
  have j:=(integrable_paired wpos W).1
  have jl:=j.mono_set (c:=W.lo) (d:=0) (by rw [uIcc_of_le d.1.le,uIcc_of_le W.gap.le];exact Icc_subset_Icc le_rfl d.2.le)
  have ju:=j.mono_set (c:=0) (d:=W.hi) (by rw [uIcc_of_le d.2.le,uIcc_of_le W.gap.le];exact Icc_subset_Icc d.1.le le_rfl)
  have jn:IntervalIntegrable (fun x=>paired J w C (-x)) volume 0 W.hi:=by
    apply reflect_int
    rw [mirror];exact jl
  change _=∫x:ℝ in 0..W.hi,(paired J w C x+paired J w C (-x))
  rw [charge,←intervalIntegral.integral_add_adjacent_intervals jl ju,intervalIntegral.integral_add ju jn,
    intervalIntegral.integral_comp_neg,neg_zero,mirror,add_comm]
theorem moment (b:ℝ):(∫t:ℝ in 0..(π/2),(2+4*b^2*(sin t)^2))=π*(1+b^2) := by
  let P:=fun t:ℝ=>2*t+2*b^2*t-b^2*sin (2*t)
  have jet (t:ℝ):HasDerivAt P (2+4*b^2*(sin t)^2) t:=by
    have two:HasDerivAt (fun s:ℝ=>2*s) 2 t:=by simpa using (hasDerivAt_id' t).const_mul 2
    have a:=(two.add ((hasDerivAt_id' t).const_mul (2*b^2))).sub (two.sin.const_mul (b^2))
    convert a using 1 <;> first |rfl|(rw [Real.cos_two_mul_eq_one_sub];ring)
  have i:IntervalIntegrable (fun t:ℝ=>2+4*b^2*(sin t)^2) volume 0 (π/2):=
    (continuous_const.add (continuous_const.mul (continuous_sin.pow 2))).intervalIntegrable ..
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>jet t) i]
  unfold P;rw [show 2*(π/2)=π by ring,sin_pi];simp only [mul_zero,sin_zero];ring
theorem exact_charge {C:ℝ} (W:Window w C):charge W J=2*π*exp C := by
  have c:Continuous (xcoord C):=continuous_iff_continuousAt.mpr fun t=>(cast_jet C t).continuousAt
  have h:0≤π/2:=by positivity
  have tr:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=symmetric C)
    (a:=0) (b:=π/2) c.continuousOn (fun t _=>cast_jet C t) (fun t ht=>
      (positive_dx (super W) (by simpa only [min_eq_left h,max_eq_right h] using ht)).le)
  rw [(chart_ends C).1,(chart_ends C).2,←(endpoints W).2] at tr
  rw [integral_sym W,←tr]
  calc
    _=∫t:ℝ in 0..(π/2),8/exp C*(2+4*(width C)^2*(sin t)^2):=
      intervalIntegral.integral_congr_Ioo_of_le h (fun t ht=>resolved W ht)
    _=2*π*exp C:=by
      rw [intervalIntegral.integral_const_mul,moment,width_sq (super W)]
      field_simp [(exp_pos _).ne'];ring
end AdS4CFT3.D4FluxHalfWindingCurrent
#print axioms AdS4CFT3.D4FluxHalfWindingCurrent.exact_charge
