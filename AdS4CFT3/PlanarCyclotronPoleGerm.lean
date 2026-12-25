import AdS4CFT3.PlanarCyclotronHelicity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! # A simple cyclotron pole from a holomorphic electric response
The inverse-function theorem is applied to the *frequency as a function of
magnetic mixing*, not to a formal hydrodynamic denominator. The reciprocal
map controls uniqueness and the second-order damping of the actual zero. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon.Cyclotron.Pole
open Complex Filter Set
open scoped Topology
def K(b:ℂ)(A:ℂ→ℂ)(z:ℂ):=b-I*z*A z
def par(b:ℂ)(A:ℂ→ℂ)(z:ℂ):=z/K b A z
def D(b:ℂ)(A:ℂ→ℂ)(l z:ℂ):=z-l*K b A z
def N(b:ℂ)(A:ℂ→ℂ)(l z:ℂ):=I*b+z*A z+I*l*z
def response(b:ℂ)(A:ℂ→ℂ)(l z:ℂ):=N b A l z/D b A l z
@[simp] lemma kzero(b:ℂ)(A:ℂ→ℂ):K b A 0=b:=by simp [K]
@[simp] lemma pzero(b:ℂ)(A:ℂ→ℂ):par b A 0=0:=by simp [par]
lemma kAna{A:ℂ→ℂ}(a:AnalyticAt ℂ A 0)(b:ℂ):AnalyticAt ℂ (K b A) 0:=by
  unfold K;exact analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).mul a)
lemma parAna{A:ℂ→ℂ}(a:AnalyticAt ℂ A 0){b:ℂ}(bn:b≠0):AnalyticAt ℂ (par b A) 0:=by
  unfold par;exact analyticAt_id.fun_div (kAna a b) (by simpa using bn)
lemma parD{A:ℂ→ℂ}(a:AnalyticAt ℂ A 0){b:ℂ}(bn:b≠0):HasDerivAt (par b A) (1/b) 0:=by
  apply ((hasDerivAt_id' (0:ℂ)).fun_div (kAna a b).differentiableAt.hasDerivAt (by simpa using bn)).congr_deriv
  rw [kzero];field_simp [bn] <;> ring
structure Branch(b:ℂ)(A:ℂ→ℂ) where
  root:ℂ→ℂ
  zero:root 0=0
  hol:AnalyticAt ℂ root 0
  right:∀ᶠ l:ℂ in 𝓝 0,par b A (root l)=l
  left:∀ᶠ z:ℂ in 𝓝 0,root (par b A z)=z
theorem branch_exists {A:ℂ→ℂ}(a:AnalyticAt ℂ A 0){b:ℂ}(bn:b≠0):Nonempty (Branch b A):=by
  have h:=parAna a bn;have dz:=parD a bn
  have nz:deriv (par b A) 0≠0:=by rw [dz.deriv];exact one_div_ne_zero bn
  let j:=h.hasStrictDerivAt.localInverse (par b A) (deriv (par b A) 0) 0 nz
  have rev:∀ᶠ l:ℂ in 𝓝 (par b A 0),par b A (j l)=l:=h.hasStrictDerivAt.eventually_right_inverse nz
  have fwd:∀ᶠ z:ℂ in 𝓝 0,j (par b A z)=z:=h.hasStrictDerivAt.eventually_left_inverse nz
  have z0:j (par b A 0)=0:=fwd.self_of_nhds
  exact ⟨⟨j,by simpa using z0,by simpa using h.analyticAt_localInverse nz,by simpa using rev,fwd⟩⟩
lemma root_limit {A:ℂ→ℂ}{b:ℂ}(p:Branch b A):Tendsto p.root (𝓝 0) (𝓝 0):=by
  have h:=p.hol.continuousAt.tendsto;rw [p.zero] at h;exact h
lemma zero_source {A:ℂ→ℂ}(a:AnalyticAt ℂ A 0){b:ℂ}(bn:b≠0)(p:Branch b A):
    ∀ᶠ l:ℂ in 𝓝 0,D b A l (p.root l)=0:=by
  have z:=((kAna a b).continuousAt.tendsto.comp (root_limit p));rw [kzero] at z
  filter_upwards [z.eventually_ne bn,p.right] with l n e
  exact sub_eq_zero.mpr ((div_eq_iff n).mp e)
theorem quadratic_shift {A:ℂ→ℂ}(a:AnalyticAt ℂ A 0){b:ℂ}(bn:b≠0)(p:Branch b A):
    Tendsto (fun l:ℂ=>p.root l/l) (𝓝[≠] 0) (𝓝 b) ∧
    Tendsto (fun l:ℂ=>(p.root l-b*l)/l^2) (𝓝[≠] 0) (𝓝 (-I*b*A 0)):=by
  have r:=root_limit p;have sl:=(zero_source a bn p).filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
  have k:=((kAna a b).continuousAt.tendsto.comp r).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ));rw [kzero] at k
  have line:Tendsto (fun l:ℂ=>p.root l/l) (𝓝[≠] 0) (𝓝 b):=by
    apply k.congr';filter_upwards [sl,self_mem_nhdsWithin] with l e h
    have ll:l≠0:=h;change K b A (p.root l)=_;unfold D at e
    apply (eq_div_iff ll).2;linear_combination (norm:=ring) -e
  refine ⟨line,?_⟩
  have z:= (line.const_mul (-I)).mul ((a.continuousAt.tendsto.comp r).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ)))
  apply z.congr';filter_upwards [sl,self_mem_nhdsWithin] with l e h
  have ll:l≠0:=h;unfold D K at e
  change -I*(p.root l/l)*A (p.root l)=(p.root l-b*l)/l^2
  field_simp [ll];linear_combination (norm:=ring) -e
lemma punctured_residue {f n:ℂ→ℂ}{z d:ℂ}(df:HasDerivAt f d z)(nz:d≠0)(fz:f z=0)(nc:ContinuousAt n z):
    Tendsto (fun x=>(x-z)*(n x/f x)) (𝓝[≠] z) (𝓝 (n z/d)):=by
  have s:Tendsto (fun x=>(f x)/(x-z)) (𝓝[≠] z) (𝓝 d):=by simpa only [slope_fun_def_field,fz,sub_zero] using df.tendsto_slope
  apply ((nc.tendsto.mono_left nhdsWithin_le_nhds).div s nz).congr;intro x
  change n x/(f x/(x-z))=(x-z)*(n x/f x);rw [div_div_eq_mul_div];ring
end AdS4CFT3.Planar.Dyon.Cyclotron.Pole
