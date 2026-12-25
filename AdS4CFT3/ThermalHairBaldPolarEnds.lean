import AdS4CFT3.ThermalHairBaldPolarMaster
import AdS4CFT3.ThermalHairPolarFluxRegularTip
import AdS4CFT3.ThermalHairPolarFluxUVMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# True horizon and conformal-boundary data of the polar gravitational master

The horizon chart is the smooth advanced metric lift and the exact
tortoise phase of the massless saddle. At infinity the leading angular
metric is the Neumann drive for the master; its value is a *subleading*
stress combination. Mistaking this boundary condition for Dirichlet
would exchange the physical metric sources with responses.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Set Filter Complex
open scoped Topology ComplexConjugate

def tortoise (r : ℝ) := (Real.log (r-1)-Real.log (r+1))/2

theorem tortoise_jet {r : ℝ} (e : 1<r) : HasDerivAt tortoise (1/(r^2-1)) r := by
  have a:=((hasDerivAt_id' r).sub_const 1).log (by linarith : r-1≠0)
  have b:=((hasDerivAt_id' r).add_const 1).log (by linarith : r+1≠0)
  apply ((a.fun_sub b).div_const 2).congr_deriv
  have nz:r^2-1≠0:=by nlinarith [sq_nonneg (r-1)]
  field_simp [nz,show r-1≠0 by linarith,show r+1≠0 by linarith] <;> ring

theorem tortoise_tip : Tendsto tortoise (𝓝[>](1:ℝ)) atBot := by
  have x:Tendsto (fun a : ℝ=>a) (𝓝[>](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have a:Tendsto (fun r : ℝ=>r-1) (𝓝[>]1) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using x.sub_const 1,by filter_upwards [self_mem_nhdsWithin] with r e;change 0<r-1;exact sub_pos.mpr (show 1<r from e)⟩
  have b:=Real.continuousAt_log (x:=(1:ℝ)+1) (by norm_num)
  have y:=((b.tendsto.comp (x.add_const 1)).neg)
  have j:=(Real.tendsto_log_nhdsGT_zero.comp a).atBot_add y
  apply (j.const_mul_atBot (show 0<(2:ℝ)⁻¹ by norm_num)).congr'
  filter_upwards with r;dsimp [tortoise,Function.comp_def];ring

def phase (z : ℂ) (r : ℝ):=Complex.exp (z*(tortoise r:ℂ))

theorem phase_tip {z : ℂ} (zp : 0<z.re) : Tendsto (phase z) (𝓝[>]1) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have H:=Real.tendsto_exp_atBot.comp (tortoise_tip.const_mul_atBot zp)
  apply H.congr'
  filter_upwards with r;simp [phase,Complex.norm_exp]

def advancedMaster (r z : ℂ) (a : Advanced) :=
  r*a.size-(a.lapse+(f r)^2*a.shift)/(2*z)

theorem regular_master_lift {r z : ℂ} (fr : f r≠0) (zn : z≠0) (h : ℂ) (a : Advanced) :
    master r z (stationary r (f r) z h a)=h*advancedMaster r z a := by
  dsimp [master,advancedMaster,stationary,pack];field_simp [fr,zn] <;> ring

theorem horizon_inputs {γ lam z : ℂ} {w : ℝ→Cell} {a : ℝ→Advanced} {tip : Advanced} {h : ℝ→ℂ}
    (A : Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z w h a tip) (zn : z≠0)
    (zero : Tendsto h (𝓝[>]1) (𝓝 0)) :
    Tendsto (wave z w) (𝓝[>]1) (𝓝 0) ∧ Tendsto (push lam z w) (𝓝[>]1) (𝓝 0) := by
  have a0:Tendsto (fun r=>(a r).size) (𝓝[>]1) (𝓝 tip.size):=tendsto_pi_nhds.mp A.regular 0
  have a2:Tendsto (fun r=>(a r).shift) (𝓝[>]1) (𝓝 tip.shift):=tendsto_pi_nhds.mp A.regular 2
  have a4:Tendsto (fun r=>(a r).lapse) (𝓝[>]1) (𝓝 tip.lapse):=tendsto_pi_nhds.mp A.regular 4
  have t:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]1) (𝓝 (1:ℂ)):=by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have fs:Tendsto speed (𝓝[>]1) (𝓝 0):=by
    change Tendsto (fun r : ℝ=>(r:ℂ)^2-1) _ _
    simpa using (t.pow 2).sub_const 1
  have atip:= (t.mul a0).sub ((a4.add ((fs.pow 2).mul a2)).div_const (2*z))
  have wt:Tendsto (wave z w) (𝓝[>]1) (𝓝 0):=by
    apply (show Tendsto (fun r : ℝ=>h r*advancedMaster r z (a r)) (𝓝[>]1) (𝓝 0) by
      simpa only [advancedMaster,speed,zero_mul] using zero.mul atip).congr'
    filter_upwards [A.state,self_mem_nhdsWithin] with r e hr
    dsimp [wave];rw [e];exact (regular_master_lift (speed_nonzero hr) zn _ _).symm
  have ct:Tendsto (fun r=>w r 2) (𝓝[>]1) (𝓝 0):=by
    apply (show Tendsto (fun r=>h r*(a r).size) (𝓝[>]1) (𝓝 0) by simpa only [zero_mul] using zero.mul a0).congr'
    filter_upwards [A.state] with r he;rw [he];rfl
  refine ⟨wt,?_⟩
  have J:=(ct.const_mul (1+lam/2)).sub ((wt.const_mul lam).div (t.const_mul 2) (by norm_num : (2:ℂ)*1≠0))
  change Tendsto (fun r : ℝ=>(1+lam/2)*w r 2-lam*master r z (w r)/(2*(r:ℂ))) _ _
  simpa only [Pi.div_def,wave,mul_zero,zero_div,sub_zero] using J

theorem inverse_radius : Tendsto (fun r : ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))

def boundaryMaster (z h j : ℂ) := -h/2-j/(2*z)

theorem boundary_inputs {z m h j : ℂ} {w : ℝ→Cell} (T : MetricTrace z w m h j) (zn : z≠0) (lam : ℂ) :
    Tendsto (wave z w) atTop (𝓝 (boundaryMaster z h j)) ∧
    Tendsto (push lam z w) atTop (𝓝 ((1+lam/2)*m)) := by
  have sh:Tendsto (fun r=>w r 1) atTop (𝓝 0) := by
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)*w r 1*(r:ℂ)⁻¹) atTop (𝓝 0) by
      simpa only [mul_zero] using T.shift.mul inverse_radius).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r nr;field_simp [Complex.ofReal_ne_zero.mpr nr]
  have v:Tendsto (wave z w) atTop (𝓝 (boundaryMaster z h j)):=by
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(w r 2-m)-((r:ℂ)^2*w r 1-2*z*(r:ℂ)*m)/(2*z)+w r 1/(2*z))
        atTop (𝓝 (boundaryMaster z h j)) by
      simpa only [boundaryMaster,zero_div,add_zero] using (T.size.sub (T.current.div_const (2*z))).add (sh.div_const (2*z))).congr'
    filter_upwards with r;dsimp [wave,master,f];field_simp [zn] <;> ring
  have p:=(T.angular.const_mul (1+lam/2)).sub (((v.mul inverse_radius).const_mul lam).div_const 2)
  refine ⟨v,?_⟩
  apply (show Tendsto (fun r : ℝ=>(1+lam/2)*w r 2-lam*(wave z w r*(r:ℂ)⁻¹)/2)
    atTop (𝓝 ((1+lam/2)*m)) by simpa using p).congr'
  filter_upwards with r;dsimp [push,impulse,wave];ring

theorem source_is_neumann {lam : ℝ} (lp : 0≤lam) {z m h j : ℂ} {w : ℝ→Cell} (T : MetricTrace z w m h j) (zn : z≠0) :
    Tendsto (push lam z w) atTop (𝓝 0) ↔ m=0 := by
  have p:=(boundary_inputs T zn lam).2
  have n : (1+(lam:ℂ)/2)≠0:=by
    have v:1+lam/2≠0:=by linarith
    exact_mod_cast v
  constructor
  · intro e;exact (mul_eq_zero.mp (tendsto_nhds_unique p e)).resolve_left n
  · intro e;simpa [e] using p

#print axioms phase_tip
#print axioms horizon_inputs
#print axioms boundary_inputs
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
