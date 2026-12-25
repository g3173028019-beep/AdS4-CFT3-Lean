import AdS4CFT3.D4FluxM2TorusMovingSecant
import AdS4CFT3.D4FluxM2TorusMovingWindow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Uniform two-ended height curvature near the collapsing M2 circle

A single divided difference is not uniform as both equators coalesce.
An exact two-ended interpolation remainder resolves the problem: for each
interior log radius x, the positive factor F(x)/[(x−l)(u−x)] is exactly
−F''(ξ)/2 at some intermediate radius. Thus its critical value comes from
the actual curvature of the ABJM dual M2 profile, with no formal exchange
of a singular endpoint limit and a charge integral. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusCollapseCurvature
open Real Set
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusFoldIntegrability (F F_jet F_at F_positive)
open D4FluxM2TorusMovingSecant (rate)
open D4FluxM2TorusTopology (Window)
local notation "sl" => D4FluxM2TorusFirstIntegral.slope
def bend (w x:ℝ):ℝ:=exp (2*x)*(1+2*w)/(w*(1+exp (2*x))^2)
def curvature (w C x:ℝ):ℝ:= -4*(amplitude w C x)^2*(sl w x)^2-2*(amplitude w C x)^2*bend w x
def gauge (w C l u x:ℝ):ℝ:=F w C x/((x-l)*(u-x))
theorem slope_jet {w:ℝ} (h:0<w) (x:ℝ):HasDerivAt (sl w) (bend w x) x := by
  have a:HasDerivAt (fun z:ℝ=>2*z) 2 x:=by simpa using (hasDerivAt_id' x).const_mul 2
  have b:=(a.exp.sub_const (2*w)).div ((a.exp.const_add 1).const_mul (2*w))
    (show 2*w*(1+exp (2*x))≠0 by positivity)
  convert b using 1 <;> first |rfl|(unfold bend;field_simp [h.ne',(by positivity:1+exp (2*x)≠0)];ring)
theorem rate_jet {w:ℝ} (h:0<w) (C x:ℝ):HasDerivAt (rate w C) (curvature w C x) x := by
  have a:=D4FluxM2TorusSmoothSheets.amp_jet h C x
  have d:=((a.pow 2).const_mul (-2)).mul (slope_jet h x)
  convert d using 1 <;> first |rfl|(unfold curvature;simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat];ring)
theorem curvature_cont {X:Type*} [TopologicalSpace X] {w:ℝ} (h:0<w) {C x:X→ℝ}
    (c:Continuous C) (r:Continuous x):Continuous fun z=>curvature w (C z) (x z) := by
  have a:Continuous fun z=>amplitude w (C z) (x z):=continuous_exp.comp (((shape_continuous w).comp r).sub c)
  have e:Continuous (fun z=>exp (2*x z)):=continuous_exp.comp (continuous_const.mul r)
  have b:Continuous fun z=>bend w (x z):=(e.mul continuous_const).div
    (continuous_const.mul ((continuous_const.add e).pow 2))
    (fun z=>by change w*(1+exp (2*x z))^2≠0;positivity)
  exact ((continuous_const.mul (a.pow 2)).mul (((D4FluxM2TorusCanonicalDensities.continuous_slope h).comp r).pow 2)).sub
    ((continuous_const.mul (a.pow 2)).mul b)
theorem critical {w:ℝ} (h:0<w) : curvature w (shape w (pivot w)) (pivot w)= -4/(1+2*w) := by
  rw [curvature,(slope_zero h).mpr rfl,bend,exp_pivot h]
  simp only [amplitude,sub_self,exp_zero,one_pow,zero_pow (by decide : 2≠0),mul_zero,one_mul,neg_mul]
  field_simp [h.ne',(by positivity:1+2*w≠0)];ring
theorem interpolant {l u x:ℝ} {f f' f'':ℝ→ℝ} (d:∀t,HasDerivAt f (f' t) t)
    (d2:∀t,HasDerivAt f' (f'' t) t) (zl:f l=0) (zu:f u=0) (inside:x∈Ioo l u) :
    ∃ξ∈Ioo l u, f x/((x-l)*(u-x))= -f'' ξ/2 := by
  let k:=f x/((x-l)*(u-x))
  let m:=fun t=>f t-k*((t-l)*(u-t))
  let m':=fun t=>f' t-k*(u+l-2*t)
  let m'':=fun t=>f'' t+2*k
  have D (t:ℝ):HasDerivAt m (m' t) t:=by
    have b:=(((hasDerivAt_id' t).sub_const l).mul ((hasDerivAt_id' t).const_sub u)).const_mul k
    convert (d t).sub b using 1 <;> first |rfl|(unfold m';ring)
  have D2 (t:ℝ):HasDerivAt m' (m'' t) t:=by
    have b:=(((hasDerivAt_id' t).const_mul 2).const_sub (u+l)).const_mul k
    convert (d2 t).sub b using 1 <;> first |rfl|(unfold m'';ring)
  have c:Continuous m:=continuous_iff_continuousAt.mpr fun t=>(D t).continuousAt
  have c':Continuous m':=continuous_iff_continuousAt.mpr fun t=>(D2 t).continuousAt
  have L:m l=0:=by simp [m,zl]
  have U:m u=0:=by simp [m,zu]
  have X:m x=0:=by
    have nz:((x-l)*(u-x))≠0:=mul_ne_zero (sub_pos.mpr inside.1).ne' (sub_pos.mpr inside.2).ne'
    unfold m k;rw [div_mul_cancel₀ _ nz,sub_self]
  obtain ⟨a,A,ea⟩:=exists_hasDerivAt_eq_zero inside.1 c.continuousOn (L.trans X.symm) (fun t _=>D t)
  obtain ⟨b,B,eb⟩:=exists_hasDerivAt_eq_zero inside.2 c.continuousOn (X.trans U.symm) (fun t _=>D t)
  obtain ⟨z,Z,eq⟩:=exists_hasDerivAt_eq_zero (A.2.trans B.1) c'.continuousOn (ea.trans eb.symm) (fun t _=>D2 t)
  refine ⟨z,⟨A.1.trans Z.1,Z.2.trans B.2⟩,?_⟩
  change k= -f'' z/2;change f'' z+2*k=0 at eq;linarith
theorem at_radius {w C x:ℝ} (h:0<w) (W:Window w C) (hx:x∈Ioo W.lo W.hi) :
    ∃ξ∈Ioo W.lo W.hi, gauge w C W.lo W.hi x= -curvature w C ξ/2 :=
  interpolant (fun t=>F_jet h C t) (fun t=>rate_jet h C t) (F_at W.low) (F_at W.high) hx
theorem actual_positive {w C x:ℝ} (W:Window w C) (hx:x∈Ioo W.lo W.hi) :
    0<gauge w C W.lo W.hi x:=div_pos (F_positive ((W.inside _).mpr hx))
      (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
end AdS4CFT3.D4FluxM2TorusCollapseCurvature
#print axioms AdS4CFT3.D4FluxM2TorusCollapseCurvature.at_radius
