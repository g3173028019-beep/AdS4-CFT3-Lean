import AdS4CFT3.HydroDiffusionPole
import AdS4CFT3.PlanarRNThermo
/-! # Dimensionful charged shear diffusion and its thermodynamic normalization
L,r_h,G4 are restored. The boundary angular frequency and momentum are
both measured in units Λ=r_h/L², not T or μ. The actual pole is damped for
positive small physical k². Matching η requires only the separately stated
first-order shear constitutive law D=η/(ε+p), not any input for the pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Units
def scale(r L:ℝ):=r/L^2
def diffus(a r L:ℝ):=L^2/(3*r*(1+a))
def temp(a r L:ℝ):=r*(3-a)/(4*Real.pi*L^2)
def chem(a r L:ℝ):=2*r*Real.sqrt a/L^2
def ent(r L G:ℝ):=r^2/(4*G*L^2)
def energy(a r L G:ℝ):=2*(1+a)*r^3/(16*Real.pi*G*L^4)
def press(a r L G:ℝ):=(1+a)*r^3/(16*Real.pi*G*L^4)
def visc(r L G:ℝ):=r^2/(16*Real.pi*G*L^2)
def physRate{a:ℝ}(h:0<a)(ha:a<3)(r L:ℝ)(x:ℂ):=(scale r L:ℂ)*rate h ha (x/(scale r L:ℂ)^2)
def omega{a:ℝ}(h:0<a)(ha:a<3)(r L:ℝ)(q:ℂ):=I*physRate h ha r L (q^2)
lemma scaling{a r L:ℝ}(rP:0<r)(lP:0<L):diff a/scale r L=diffus a r L:=by unfold diff scale diffus;field_simp[rP.ne',lP.ne'] <;> ring
theorem physical_derivative{a r L:ℝ}(h:0<a)(ha:a<3)(rP:0<r)(lP:0<L):
 HasDerivAt (physRate h ha r L) (-(diffus a r L:ℂ)) 0:=by
 have du:=((hasDerivAt_id' (0:ℂ)).div_const ((scale r L:ℂ)^2))
 have d:HasDerivAt (rate h ha) (-(diff a:ℂ)) ((0:ℂ)/(scale r L:ℂ)^2):=by rw[zero_div];exact exact_diffusion h ha
 apply (((d.comp (0:ℂ) du).const_mul (scale r L:ℂ))).congr_deriv
 rw[←scaling rP lP];push_cast;field_simp[show (scale r L:ℂ)≠0 by exact Complex.ofReal_ne_zero.mpr (div_pos rP (sq_pos_of_pos lP)).ne'] <;> ring
theorem dimensional_dispersion{a r L:ℝ}(h:0<a)(ha:a<3)(rP:0<r)(lP:0<L):
 ∃H:ℂ→ℂ,AnalyticAt ℂ H 0 ∧ ∀q:ℂ,omega h ha r L q= -I*(diffus a r L:ℂ)*q^2+q^4*H q:=by
 obtain ⟨R,ara,eq⟩:=analytic_remainder h ha
 let c:ℂ:=scale r L
 have cn:c≠0:=Complex.ofReal_ne_zero.mpr (div_pos rP (sq_pos_of_pos lP)).ne'
 let H:=fun q:ℂ=>I/c^3*R (q^2/c^2)
 refine ⟨H,?_,?_⟩
 · have ra:AnalyticAt ℂ R ((0:ℂ)^2/c^2):=by simpa using ara
   apply analyticAt_const.fun_mul (ra.comp (f:=fun q:ℂ=>q^2/c^2) (x:=0) _)
   exact (analyticAt_id.pow 2).fun_div analyticAt_const (pow_ne_zero 2 cn)
 · intro q;unfold omega physRate H;rw[eq,←scaling rP lP];push_cast;change I*(c*(_*(q^2/c^2)+(q^2/c^2)^2*R (q^2/c^2)))= -I*((diff a:ℂ)/c)*q^2+q^4*(I/c^3*R (q^2/c^2))
   field_simp[cn] <;> ring
theorem damping{a r L:ℝ}(h:0<a)(ha:a<3)(rP:0<r)(lP:0<L):∀ᶠx:ℝ in 𝓝[>]0,(physRate h ha r L x).re<0:=by
 let g:=physRate h ha r L
 have gd:HasDerivAt g (-(diffus a r L:ℂ)) 0:=physical_derivative h ha rP lP
 have u:g 0=0:=by simp[g,physRate,r0]
 have dp:0<diffus a r L:=by unfold diffus;positivity
 have d:=continuousAt_dslope_same.mpr gd.differentiableAt
 have lim:Tendsto (fun x:ℝ=>(dslope g 0 (x:ℂ)).re) (𝓝 0) (𝓝 (-(diffus a r L))):=by
   have p:ContinuousAt (fun x:ℝ=>(dslope g 0 (x:ℂ)).re) 0:=Complex.continuous_re.continuousAt.comp (by simpa only[Function.comp_def,Complex.ofReal_zero] using d.comp (f:=fun x:ℝ=>(x:ℂ)) (x:=0) Complex.continuous_ofReal.continuousAt)
   simpa only[Complex.ofReal_zero,dslope_same,gd.deriv,Complex.neg_re,Complex.ofReal_re] using p.tendsto
 filter_upwards[(lim.eventually_lt_const (neg_lt_zero.mpr dp)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x ex hx
 have p:=sub_smul_dslope g 0 (x:ℂ);rw[sub_zero,smul_eq_mul,u,sub_zero] at p
 change (g (x:ℂ)).re<0
 rw[←p,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];exact mul_neg_of_pos_of_neg hx ex
theorem thermodynamics{a r L G:ℝ}(h:0<a)(ha:a<3)(rP:0<r)(lP:0<L)(gP:0<G):
 0<temp a r L ∧ 0<diffus a r L ∧ (chem a r L)^2=4*(scale r L)^2*a ∧
 temp a r L=scale r L*DC.temp a ∧
 diffus a r L*(energy a r L G+press a r L G)=visc r L G ∧ visc r L G=ent r L G/(4*Real.pi):=by
 have ap:0<1+a:=by linarith
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · unfold temp;exact div_pos (mul_pos rP (sub_pos.mpr ha)) (by positivity)
 · unfold diffus;positivity
 · unfold chem scale;rw[div_pow,mul_pow,Real.sq_sqrt h.le];ring
 · unfold temp scale DC.temp;ring
 · unfold diffus energy press visc;field_simp[rP.ne',lP.ne',gP.ne',Real.pi_ne_zero,ap.ne'] <;> ring
 · unfold visc ent;ring
end AdS4CFT3.Planar.Hydro.Units
