import AdS4CFT3.TwistedVacuumGridRows
/-! # Uniform angular stability for both physical kernels
On any compact angular strip the force, energy and their needed first
derivatives share one decaying majorant. This gives angular Lipschitz
control even on rows adjoining the edge of a finite trial cloud. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open MeasureTheory Set Real
structure KernelControl (F:ℝ→ℝ→ℝ)(mass:ℝ→ℝ)(R M:ℝ):Prop where
  nonneg:0≤M
  value:∀{a:ℝ},|a|≤R→∀s,|F s a|≤M*Real.exp (-s)
  radial:∀{a:ℝ},|a|≤R→∃d:ℝ→ℝ,(∀s,HasDerivAt (fun t=>F t a) (d s) s) ∧ ∀s,|d s|≤M*Real.exp (-s)
  angular:∀{a b:ℝ},|a|≤R→|b|≤R→∀s,|F s a-F s b|≤(M*Real.exp (-s))*|a-b|
  integral:∀{a:ℝ},|a|≤R→(∫s:ℝ in Ioi 0,F s a)=mass a
def compactMajor (R:ℝ):ℝ:=max maj (4/Real.cos R^2)
theorem kernel_control {R:ℝ}(rp:0≤R)(rs:R<Real.pi/2):
    KernelControl potential pairMass R (compactMajor R) ∧ KernelControl A (fun a=>Real.pi*a) R (compactMajor R):=by
  have c0:0<Real.cos R:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],rs⟩
  have inside{u:ℝ}(hu:|u|≤R):angle u:=⟨by linarith [(abs_le.mp hu).1],by linarith [(abs_le.mp hu).2]⟩
  have floor{u:ℝ}(hu:|u|≤R):Real.cos R≤Real.cos u:=by rw [←Real.cos_abs u];exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hu
  have m1:maj≤compactMajor R:=le_max_left ..;have m2:4/Real.cos R^2≤compactMajor R:=le_max_right ..
  have nn:0≤compactMajor R:=maj_pos.le.trans m1
  have p(s:ℝ){u:ℝ}(hu:|u|≤R):|potential s u|≤compactMajor R*Real.exp (-s):=by rw [abs_of_nonneg (potential_bounds s (inside hu)).1];exact (potential_bounds s (inside hu)).2.trans (mul_le_mul_of_nonneg_right m1 (Real.exp_pos _).le)
  have f(s:ℝ){u:ℝ}(hu:|u|≤R):|A s u|≤compactMajor R*Real.exp (-s):=(A_bound c0 (floor hu) (inside hu) s).trans (mul_le_mul_of_nonneg_right m2 (Real.exp_pos _).le)
  have e(s:ℝ){u:ℝ}(hu:|u|≤R):|ell s u|≤compactMajor R*Real.exp (-s):=by rw [abs_of_pos (ell_pos s (inside hu))];exact (ell_exp_bound s (inside hu)).trans (mul_le_mul_of_nonneg_right m1 (Real.exp_pos _).le)
  have c(s:ℝ){u:ℝ}(hu:|u|≤R):|crossK s u|≤compactMajor R*Real.exp (-s):=(cross_bound c0 (floor hu) (inside hu) s).trans (mul_le_mul_of_nonneg_right m2 (Real.exp_pos _).le)
  have k(s:ℝ){u:ℝ}(hu:|u|≤R):|pureK s u|≤compactMajor R*Real.exp (-s):=by rw [abs_of_pos (pure_pos s (inside hu))];exact (pure_bound c0 (floor hu) (inside hu) s).trans (mul_le_mul_of_nonneg_right m2 (Real.exp_pos _).le)
  have lip (F d:ℝ→ℝ)(M:ℝ)(D:∀x,|x|≤R→HasDerivAt F (d x) x)(B:∀x,|x|≤R→|d x|≤M){u v:ℝ}(hu:|u|≤R)(hv:|v|≤R):|F u-F v|≤M*|u-v|:=by
    exact (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht=>(D t (abs_le.mpr ht)).hasDerivWithinAt) (fun t ht=>B t (abs_le.mpr ht)) (abs_le.mp hv) (abs_le.mp hu)
  constructor
  · refine ⟨nn,fun h s=>p s h,fun h=>⟨_,fun s=>potential_s s (inside h),fun s=>by simpa only [abs_neg] using e s h⟩,?_,fun _=>rfl⟩
    intro a b ha hb s;apply lip (potential s) (fun u=> -A s u) _ (fun u h=>potential_a s (inside h)) _ ha hb
    exact fun u h=>by simpa only [abs_neg] using f s h
  · refine ⟨nn,fun h s=>f s h,fun h=>⟨_,fun s=>deriv_A_s s (inside h),fun s=>c s h⟩,?_,fun h=>force_mass_exact (inside h)⟩
    intro a b ha hb s;exact lip (A s) (pureK s) _ (fun u h=>deriv_A_a s (inside h)) (fun u h=>k s h) ha hb
#print axioms kernel_control
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

