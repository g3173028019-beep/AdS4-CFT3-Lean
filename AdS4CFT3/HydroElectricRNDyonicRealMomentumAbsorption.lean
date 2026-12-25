import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
/-!
# From the two genuine ingoing horizon intensities to finite-k absorption

Unlike the chaos point, real k²>0 and nonzero real ω admit a strictly
positive flux interpretation. The Robin coordinate in the sourced EJL
row equals K times the normalized Evans source D; keeping this K
removes a spurious factor of momentum from the longitudinal spectrum.
No positivity assumption about complex momentum is used.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.RealAbsorption

def bracket (a b:ℂ):ℝ:=a.re*b.im-a.im*b.re
lemma bracket_quot (a b:ℂ):(b/a).im=bracket a b/Complex.normSq a:=by
  rw [Complex.div_im];unfold bracket;ring

lemma real_transform (V N:ℂ) (A B C D:ℝ):
    bracket ((A:ℂ)*V+(B:ℂ)*N) ((C:ℂ)*V+(D:ℂ)*N)=(A*D-B*C)*bracket V N:=by
  simp only [bracket,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero];ring

structure Boundary where
  value : ℂ
  normal : ℂ

def D (K b ω:ℝ) (x:Boundary):ℂ:=
  ((-ω^2+K/2:ℝ):ℂ)*x.value+((-b:ℝ):ℂ)*x.normal
def A (K m b:ℝ) (x:Boundary):ℂ:=
  ((-(b*K+m):ℝ):ℂ)*x.value+(K:ℂ)*x.normal
def longitudinal (γ K m b ω:ℝ) (x:Boundary):ℂ:=
  (I*(γ:ℂ)*(ω:ℂ))*(A K m b x/((K:ℂ)*D K b ω x))
def transverse (ω:ℝ) (x:Boundary):ℂ:=x.normal/x.value/(I*(ω:ℂ))

lemma transformed_flux {K m b:ℝ} (k:2*m*b=K^2) (ω:ℝ) (x:Boundary):
    bracket (D K b ω x) (A K m b x)= -K*(ω^2+b^2)*bracket x.value x.normal:=by
  unfold D A;rw [real_transform]
  linear_combination (norm:=ring) -(bracket x.value x.normal/2)*k

theorem branch_absorption {γ K m b ω:ℝ} (rn:2*m*b=K^2) (kp:0<K) (wn:ω≠0)
    (x:Boundary) (flux:bracket x.value x.normal=ω):
    x.value≠0 ∧ D K b ω x≠0 ∧
    (transverse ω x).re=1/Complex.normSq x.value ∧
    (longitudinal γ K m b ω x).re=γ*ω^2*(ω^2+b^2)/Complex.normSq (D K b ω x):=by
  have w2:0<ω^2+b^2:=add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero wn) (sq_nonneg _)
  have d:=transformed_flux rn ω x;rw [flux] at d
  have nv:x.value≠0:=by intro z;rw [z] at flux;simp [bracket] at flux;exact wn flux.symm
  have dv:D K b ω x≠0:=by
    intro z;rw [z] at d;simp only [bracket,Complex.zero_re,Complex.zero_im,zero_mul,sub_zero] at d
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr kp.ne') w2.ne') wn d.symm
  have nω:=Complex.ofReal_ne_zero.mpr wn
  have nK:=Complex.ofReal_ne_zero.mpr kp.ne'
  have reT:(transverse ω x).re=(x.normal/x.value).im/ω:=by
    unfold transverse;rw [←div_div,Complex.div_ofReal_re,Complex.div_I]
    simp [Complex.mul_re]
  have reL:(longitudinal γ K m b ω x).re= -(γ*ω/K)*(A K m b x/D K b ω x).im:=by
    unfold longitudinal
    have eq:I*(γ:ℂ)*(ω:ℂ)*(A K m b x/((K:ℂ)*D K b ω x))=
        (I*((γ*ω/K:ℝ):ℂ))*(A K m b x/D K b ω x):=by
      push_cast;field_simp [nK,dv] <;> ring
    rw [eq];simp [Complex.mul_re,Complex.mul_im]
  refine ⟨nv,dv,?_,?_⟩
  · rw [reT,bracket_quot,flux];field_simp [wn,(Complex.normSq_pos.mpr nv).ne']
  · rw [reL,bracket_quot,d];field_simp [kp.ne',(Complex.normSq_pos.mpr dv).ne'] <;>ring

def mixture (c e:ℝ) (plus minus:ℂ):ℂ:=
  ((-e/(c-e):ℝ):ℂ)*plus+((c/(c-e):ℝ):ℂ)*minus
lemma mixture_parts {c e:ℝ} (cp:0<c) (en:e<0) (plus minus:ℂ):
    (mixture c e plus minus).re= -e/(c-e)*plus.re+c/(c-e)*minus.re ∧
    (0<plus.re→0<minus.re→0<(mixture c e plus minus).re):=by
  have gap:0<c-e:=sub_pos.mpr (en.trans cp)
  have h:(mixture c e plus minus).re= -e/(c-e)*plus.re+c/(c-e)*minus.re:=by
    simp only [mixture,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact ⟨h,fun a b=>h ▸ add_pos (mul_pos (div_pos (neg_pos.mpr en) gap) a)
    (mul_pos (div_pos cp gap) b)⟩

/-- Both laboratory parity-channel absorptions are strictly positive at
real nonzero frequency. The only input for each normalized radial wave
is its conserved flux at the actual horizon, with no empirical fit. -/
theorem both_positive {γ K c e bp bm ω:ℝ} (gp:0<γ) (kp:0<K) (cp:0<c) (en:e<0) (wn:ω≠0)
    (np:2*c*bp=K^2) (nm:2*e*bm=K^2) (p m:Boundary)
    (fp:bracket p.value p.normal=ω) (fm:bracket m.value m.normal=ω):
    0<(mixture c e (longitudinal γ K c bp ω p) (longitudinal γ K e bm ω m)).re ∧
    0<(mixture c e (transverse ω p) (transverse ω m)).re:=by
  obtain ⟨zp,dp,rp,lp⟩:=branch_absorption (γ:=γ) np kp wn p fp
  obtain ⟨zm,dm,rm,lm⟩:=branch_absorption (γ:=γ) nm kp wn m fm
  have ω2:=sq_pos_of_ne_zero wn
  constructor
  · apply (mixture_parts cp en _ _).2 <;> first | rw [lp] | rw [lm]
    · exact div_pos (mul_pos (mul_pos gp ω2) (add_pos_of_pos_of_nonneg ω2 (sq_nonneg _))) (Complex.normSq_pos.mpr dp)
    · exact div_pos (mul_pos (mul_pos gp ω2) (add_pos_of_pos_of_nonneg ω2 (sq_nonneg _))) (Complex.normSq_pos.mpr dm)
  · apply (mixture_parts cp en _ _).2
    · rw [rp];exact one_div_pos.mpr (Complex.normSq_pos.mpr zp)
    · rw [rm];exact one_div_pos.mpr (Complex.normSq_pos.mpr zm)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.RealAbsorption
