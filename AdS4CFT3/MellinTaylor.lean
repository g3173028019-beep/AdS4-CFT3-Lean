import AdS4CFT3.MellinProjection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! # Genuine real Taylor derivatives under the unbounded Mellin contour
On V>0 the modulus of V^(a z+b−n) is independent of Im z. Every
polynomial Gamma moment is absolutely integrable, which permits all finite
V-derivatives to be moved through the integral without an OPE assumption. -/
namespace AdS4CFT3.MellinTaylor
open Real MeasureTheory Set Filter BarnesProfile BarnesFirst MellinExchangeMoment MellinQuadrature
open scoped Topology
noncomputable section
def ν (a b:ℚ) (y:ℝ):ℂ:=(a:ℂ)*z (1/4) y+(b:ℂ)
def e (a b:ℚ) (n:ℕ):ℝ:=(a:ℝ)/4+(b:ℝ)-n
theorem re (a b:ℚ) (n:ℕ) (y:ℝ):(ν a b y-(n:ℂ)).re=e a b n:=by
  simp [ν,z,e,Complex.mul_re,Complex.add_re,Complex.sub_re];ring
def adm (K:ℝ→ℂ):Prop:=∀p:List ℚ,Integrable (fun y=>evalAt (z (1/4) y) 0 p*K y)
def coeff (a b:ℚ)(n:ℕ)(K:ℝ→ℂ)(y:ℝ):=(n.factorial:ℂ)*binomC (ν a b y) n*K y
def density (a b:ℚ)(n:ℕ)(K:ℝ→ℂ)(v y:ℝ):=(v:ℂ)^(ν a b y-(n:ℂ))*coeff a b n K y
theorem coeff_int (a b:ℚ)(n:ℕ){K:ℝ→ℂ}(h:adm K):Integrable (coeff a b n K):=by
  apply ((h (taylor a b n)).const_mul (n.factorial:ℂ)).congr
  filter_upwards with y
  change (n.factorial:ℂ)*(evalAt (z (1/4) y) 0 (taylor a b n)*K y)=_
  rw [eval_taylor];unfold coeff ν;ring
theorem norm_density (a b:ℚ)(n:ℕ)(K:ℝ→ℂ){v:ℝ}(hv:0<v)(y:ℝ):
    ‖density a b n K v y‖=v^(e a b n)*‖coeff a b n K y‖:=by
  rw [density,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hv,re]
theorem d_int (a b:ℚ)(n:ℕ){K:ℝ→ℂ}(h:adm K){v:ℝ}(hv:0<v):Integrable (density a b n K v):=by
  have hne:(v:ℂ)≠0:=by exact_mod_cast hv.ne'
  have hc:Continuous (fun y=>(v:ℂ)^(ν a b y-(n:ℂ))):=by
    simp only [Complex.cpow_def_of_ne_zero hne,ν,z];fun_prop
  apply ((coeff_int a b n h).norm.const_mul (v^(e a b n))).mono' (hc.aestronglyMeasurable.mul (coeff_int a b n h).1)
  exact .of_forall (fun y=>(norm_density a b n K hv y).le)

theorem diff (a b:ℚ)(n:ℕ)(K:ℝ→ℂ){v:ℝ}(hv:0<v)(y:ℝ):
    HasDerivAt (fun x:ℝ=>density a b n K x y) (density a b (n+1) K v y) v:=by
  let q:=ν a b y-(n:ℂ)
  have hp:HasDerivAt (fun x:ℝ=>(x:ℂ)^q) (q*(v:ℂ)^(q-1)) v:=by
    by_cases hh:q=0
    · simpa [hh] using (hasDerivAt_const v (1:ℂ))
    · exact hasDerivAt_ofReal_cpow_const hv.ne' hh
  have H:=hp.mul_const (coeff a b n K y)
  convert! H using 1
  dsimp only [q];unfold density coeff;rw [binomC,Nat.factorial_succ];push_cast
  rw [show ν a b y-((n:ℂ)+1)=ν a b y-n-1 by ring]
  have hn:(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  field_simp [hn] <;> ring

theorem d_integral (a b:ℚ)(n:ℕ){K:ℝ→ℂ}(h:adm K){v:ℝ}(hv:0<v):
    HasDerivAt (fun x:ℝ=>B (density a b n K x)) (B (density a b (n+1) K v)) v:=by
  let E:=e a b (n+1)
  let S:Set ℝ:={x|0<x ∧ x^E<v^E+1}
  have hc:ContinuousAt (fun x:ℝ=>x^E) v:=by fun_prop (disch:=first|exact hv.ne'|exact Or.inl hv.ne')
  have hpos:∀ᶠ x in 𝓝 v,0<x:=Ioi_mem_nhds hv
  have hS:S∈𝓝 v:=hpos.and (hc.eventually_lt_const (by linarith))
  have hi:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=density a b n K)
    (F':=density a b (n+1) K) (bound:=fun y=>(v^E+1)*‖coeff a b (n+1) K y‖) hS
    (hpos.mono (fun _ hx=>(d_int a b n h hx).1)) (d_int a b n h hv) (d_int a b (n+1) h hv).1
    (.of_forall (fun y x hx=>by rw [norm_density a b (n+1) K hx.1 y];exact mul_le_mul_of_nonneg_right hx.2.le (norm_nonneg _)))
    ((coeff_int a b (n+1) h).norm.const_mul _) (.of_forall (fun y x hx=>diff a b n K hx.1 y))
  exact hi.2.const_mul _
def channel (a b:ℚ)(K:ℝ→ℂ)(v:ℝ):=B (fun y=>(v:ℂ)^(ν a b y)*K y)
theorem iter (a b:ℚ)(n:ℕ){K:ℝ→ℂ}(h:adm K){v:ℝ}(hv:0<v):
    iteratedDeriv n (channel a b K) v=B (density a b n K v):=by
  induction n generalizing v with
  | zero=>rw [iteratedDeriv_zero];unfold channel;apply congrArg B;funext y;simp [density,coeff,binomC]
  | succ n ih=>
    rw [iteratedDeriv_succ]
    have he:iteratedDeriv n (channel a b K)=ᶠ[𝓝 v] (fun x=>B (density a b n K x)):=
      (show ∀ᶠ x in 𝓝 v,0<x from Ioi_mem_nhds hv).mono (fun _ hx=>ih hx)
    exact he.deriv_eq.trans (d_integral a b n h hv).deriv

theorem at_one (a b:ℚ)(n:ℕ){K:ℝ→ℂ}(h:adm K):
    iteratedDeriv n (channel a b K) 1/(n.factorial:ℂ)=
      B (fun y=>binomC (ν a b y) n*K y):=by
  rw [iter a b n h (by norm_num)]
  simp only [B,density,Complex.ofReal_one,Complex.one_cpow,one_mul,coeff,mul_assoc,integral_const_mul]
  field_simp [show (n.factorial:ℂ)≠0 by exact_mod_cast n.factorial_ne_zero]
#print axioms at_one
end
end AdS4CFT3.MellinTaylor
