import AdS4CFT3.ThermalBFScale
import Mathlib.Analysis.Complex.AbsMax

/-! Strict positivity of Re ψ'(z) throughout Re z>1/2: monotonicity
comes from the actual open-mass response followed by its BF limit,
then the complex maximum principle rules out any interior zero. This
gives a clean off-axis retarded stability test. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def bfH (y x:ℝ):ℝ:=(Complex.digamma (vertical x y)).re
def bfV (x y:ℝ):ℝ:=(Complex.digamma (vertical x y)).im
lemma bfH_time (x y:ℝ):bfEuclid (2*y) (2*x-1)=(Complex.digamma 1).re-bfH y x:=by
  rw[bfEuclid,bfZ,bfH,show (1+(2*x-1))/2=x by ring,show 2*y/2=y by ring]
lemma bfH_mono (y:ℝ):MonotoneOn (bfH y) (Ici (1/2:ℝ)):=by
  intro x X v V H
  have A:0≤2*x-1:=by linarith [show 1/2≤x from X]
  have B:0≤2*v-1:=by linarith [show 1/2≤v from V]
  have Z:=bf_time_anti (2*y) A B (by linarith)
  rw[bfH_time,bfH_time] at Z;linarith
lemma bfH_jet {x:ℝ}(X:0<x)(y:ℝ):
    HasDerivAt (bfH y) (deriv Complex.digamma (vertical x y)).re x:=by
  let z:=vertical x y;have A:0<z.re:=by rwa[vertical_re]
  have D:HasDerivAt (fun u:ℂ=>u+I*(y:ℂ)) 1 (x:ℂ):=by simpa only[id_eq] using (hasDerivAt_id (x:ℂ)).add_const (I*(y:ℂ))
  have Q:=((dg_analytic A).differentiableAt.hasDerivAt.comp_of_eq (x:ℂ) D (by rfl)).real_of_complex
  change HasDerivAt (fun t:ℝ=>(Complex.digamma ((t:ℂ)+I*(y:ℂ))).re) (deriv Complex.digamma z).re x
  simpa only[Function.comp_def,mul_one] using Q
lemma bfV_jet {x:ℝ}(X:0<x)(y:ℝ):
    HasDerivAt (bfV x) (deriv Complex.digamma (vertical x y)).re y:=by
  let z:=vertical x y;have A:0<z.re:=by rwa[vertical_re]
  have D:HasDerivAt (fun u:ℂ=>(x:ℂ)+I*u) I (y:ℂ):=by simpa only[id_eq,mul_one] using ((hasDerivAt_id' (y:ℂ)).const_mul I).const_add (x:ℂ)
  have Q:=((dg_analytic A).differentiableAt.hasDerivAt.comp_of_eq (y:ℂ) D (by rfl)).comp_ofReal
  have J:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt y Q
  change HasDerivAt (bfV x) ((deriv Complex.digamma z)*I).im y at J
  simpa only[Complex.mul_I_im] using J
lemma tri_real_nonneg {z:ℂ}(Z:1/2<z.re):0≤(deriv Complex.digamma z).re:=by
  have X:0<z.re:=by linarith
  have V:vertical z.re z.im=z:=Complex.ext (vertical_re _ _) (vertical_im _ _)
  have T:=(bfH_mono z.im).derivWithin_nonneg (x:=z.re)
  rw[derivWithin_of_mem_nhds (Ici_mem_nhds Z),(bfH_jet X z.im).deriv,V] at T;exact T
private lemma tri_slope_witness : ∃t:ℝ,1<t ∧ (deriv Complex.digamma (vertical t 0)).re=1:=by
  have V:bfH 0 2-bfH 0 1=1:=by
    have E:=Complex.digamma_apply_add_one (1:ℂ) (right_nat_avoid (by norm_num))
    have T:=congrArg Complex.re E
    norm_num at T
    unfold bfH;simpa only[vertical,Complex.ofReal_zero,mul_zero,add_zero,Complex.ofReal_one,Complex.ofReal_ofNat] using (show (Complex.digamma 2).re-(Complex.digamma 1).re=1 by linarith only[T])
  obtain ⟨t,H,J⟩:=exists_deriv_eq_slope (bfH 0) (by norm_num:(1:ℝ)<2)
    (fun t T=>(bfH_jet (by linarith [T.1] : 0<t) 0).continuousAt.continuousWithinAt)
    (fun t T=>(bfH_jet (by linarith [T.1] : 0<t) 0).differentiableAt.differentiableWithinAt)
  rw[V,(bfH_jet (by linarith [H.1] : 0<t) 0).deriv] at J
  exact ⟨t,H.1,by norm_num at J;exact J⟩

/-- A strict sign, not merely weak monotonicity obtained as the limit of
strict inequalities. It excludes pole collisions at positive growth rate. -/
theorem tri_real_pos {z:ℂ}(Z:1/2<z.re):0<(deriv Complex.digamma z).re:=by
  apply lt_of_le_of_ne (tri_real_nonneg Z);intro E
  let U:Set ℂ:={w|1/2<w.re};let h:ℂ→ℂ:=fun w=>Complex.exp (-(deriv Complex.digamma w))
  have O:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have H:DifferentiableOn ℂ h U:=fun w W=>((dg_analytic (by linarith [show 1/2<w.re from W] : 0<w.re)).deriv.differentiableAt.neg.cexp).differentiableWithinAt
  have N(w:ℂ):‖h w‖=Real.exp (-(deriv Complex.digamma w).re):=by unfold h;rw[Complex.norm_exp,Complex.neg_re]
  have S:‖h z‖=1:=by rw[N,←E,neg_zero,Real.exp_zero]
  have MX:IsMaxOn (norm ∘ h) U z:=by intro w W;change ‖h w‖≤‖h z‖;rw[N,S,Real.exp_le_one_iff];exact neg_nonpos.mpr (tri_real_nonneg W)
  have J:=Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_halfSpace_re_gt (1/2:ℝ)).isPreconnected O H Z MX
  obtain ⟨t,T,V⟩:=tri_slope_witness;have K:=J (show vertical t 0∈U by change 1/2<(vertical t 0).re;rw[vertical_re];linarith)
  change ‖h (vertical t 0)‖=‖h z‖ at K;rw[N,S,V,Real.exp_eq_one_iff] at K;norm_num at K
lemma bfV_strict {x:ℝ}(X:1/2<x):StrictMono (bfV x):=
  strictMono_of_hasDerivAt_pos (fun y=>bfV_jet (by linarith) y) (fun y=>tri_real_pos (by rwa[vertical_re]))
#print axioms tri_real_pos
end
end AdS4CFT3.Scalar.Thermal
