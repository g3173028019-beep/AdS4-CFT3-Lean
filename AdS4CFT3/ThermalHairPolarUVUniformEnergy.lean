import AdS4CFT3.ThermalHairPolarUVSemigroup
import Mathlib.Topology.Order.Compact

/-!
# Uniform amplitude and transient estimates on unbounded frequency tails

Work in the logarithmic radial variable s=log r. If the actual matrix
error on one common frequency disk has norm ≤K exp(−s), then one initial
bound controls the entire five-component evolution for every frequency
on that disk. The four nonsource rows acquire exp(−3s/4) uniformly.
No bound on the unknown solution at infinity enters the comparison.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.SpectralUV
open Set Filter Real
open scoped Topology

/-- Explicit comparison primitive for an exponentially decaying velocity.
Its use on a finite segment does not require the velocity to be integrable
on an open spectral product set. -/
theorem decreasing_driver {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u t a A : ℝ} (ut : u≤t) (ap : 0<a) (p : 0≤A) {f j : ℝ→E}
    (D : ∀s∈Icc u t,HasDerivAt f (j s) s)
    (B : ∀s∈Icc u t,‖j s‖≤A*Real.exp (-a*s)) :
    ‖f t‖≤‖f u‖+(A/a)*Real.exp (-a*u) := by
  let C:=fun s=>‖f u‖+A/a*(Real.exp (-a*u)-Real.exp (-a*s))
  have d (s : ℝ) : HasDerivAt C (A*Real.exp (-a*s)) s:=by
    have v:=((hasDerivAt_id' s).const_mul (-a)).exp
    apply ((((hasDerivAt_const s (Real.exp (-a*u))).fun_sub v).const_mul (A/a)).const_add ‖f u‖).congr_deriv
    field_simp [ap.ne'];ring
  have b:=image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f:=f) (a:=u) (b:=t) (B:=C)
    (fun r h=>(D r h).continuousAt.continuousWithinAt) (fun r h=>(D r ⟨h.1,h.2.le⟩).hasDerivWithinAt)
    (show ‖f u‖≤C u by simp [C]) (fun r _=>(d r).continuousAt.continuousWithinAt)
    (fun r _=>(d r).hasDerivWithinAt) (fun r h=>B r ⟨h.1,h.2.le⟩) (right_mem_Icc.mpr ut)
  exact b.trans (by dsimp [C];have n:=mul_nonneg (div_nonneg p ap.le) (Real.exp_pos (-a*t)).le;linarith)

variable {u K : ℝ} {y f : ℝ→Cell}
structure LogFlow (u K : ℝ) (y f : ℝ→Cell) : Prop where
  velocity : ∀s,u≤s → HasDerivAt y (gen (y s)+f s) s
  source : ∀s,u≤s → ‖f s‖≤K*Real.exp (-s)*‖y s‖

theorem LogFlow.free_bound (F : LogFlow u K y f) (k : 0≤K) {t : ℝ} (ut : u≤t) {M : ℝ}
    (m : 0≤M) (max : ∀s∈Icc u t,‖y s‖≤M) :
    ‖y t‖≤‖y u‖+(K*Real.exp (-u))*M := by
  have cap (s : ℝ) (p : s∈Icc u t):‖step (t-s) (f s)‖≤(K*M)*Real.exp (-(1:ℝ)*s):=by
    apply (step_norm (sub_nonneg.mpr p.2) (f s)).trans
    apply (F.source _ p.1).trans
    exact (mul_le_mul_of_nonneg_left (max s p) (mul_nonneg k (Real.exp_pos _).le)).trans_eq (by ring_nf)
  have v:=decreasing_driver ut (show (0:ℝ)<1 by norm_num) (mul_nonneg k m)
    (fun s p=>reverse_jet (T:=t) (F.velocity s p.1)) cap
  simp only [sub_self,step_zero,div_one,neg_one_mul] at v
  exact v.trans ((add_le_add (step_norm (sub_nonneg.mpr ut) (y u)) (le_refl (K*M*Real.exp (-u)))).trans_eq (by ring))

theorem LogFlow.uniform_amplitude (F : LogFlow u K y f) (k : 0≤K)
    (small : K*Real.exp (-u)≤1/2) {t : ℝ} (p : u≤t) : ‖y t‖≤2*‖y u‖:=by
  have c:ContinuousOn (fun s=>‖y s‖) (Icc u t):=fun s h=>(F.velocity s h.1).continuousAt.norm.continuousWithinAt
  obtain ⟨m,hm,dom⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p) c
  have e:=F.free_bound k hm.1 (norm_nonneg (y m)) (fun s hs=>dom ⟨hs.1,hs.2.trans hm.2⟩)
  have b:=mul_le_mul_of_nonneg_right small (norm_nonneg (y m))
  exact (dom (right_mem_Icc.mpr p)).trans (by linarith)

theorem LogFlow.uniform_transient (F : LogFlow u K y f) (k : 0≤K) (small : K*Real.exp (-u)≤1/2)
    {t : ℝ} (p : u≤t) {i : Fin 5} (n : i≠2) :
    ‖y t i‖≤Real.exp (-(3/4:ℝ)*t)*
      (2*Real.exp ((3/4:ℝ)*u)+16*K*Real.exp (-(1/4:ℝ)*u))*‖y u‖:=by
  let A:=4*K*‖y u‖*Real.exp (-(3/4:ℝ)*t)
  have an:0≤A:=by dsimp [A];positivity
  have cap (s : ℝ) (h : s∈Icc u t) : ‖step (t-s) (f s) i‖≤A*Real.exp (-(1/4:ℝ)*s):=by
    apply (step_transient (sub_nonneg.mpr h.2) (f s) n).trans
    have fs:‖f s‖≤K*Real.exp (-s)*(2*‖y u‖):=(F.source _ h.1).trans
      (mul_le_mul_of_nonneg_left (F.uniform_amplitude k small h.1) (mul_nonneg k (Real.exp_pos _).le))
    apply (mul_le_mul_of_nonneg_left fs (by positivity)).trans_eq
    dsimp [A]
    have e:Real.exp (-(3/4:ℝ)*(t-s))*Real.exp (-s)=Real.exp (-(3/4:ℝ)*t)*Real.exp (-(1/4:ℝ)*s):=by
      rw [←Real.exp_add,←Real.exp_add];congr 1;ring
    linear_combination (norm:=ring) 4*K*‖y u‖*e
  have q:=decreasing_driver (E:=ℂ) p (show (0:ℝ)<1/4 by norm_num) an
    (fun s h=>hasDerivAt_pi.mp (reverse_jet (T:=t) (F.velocity s h.1)) i) cap
  simp only [sub_self,step_zero] at q
  have ini:=step_transient (sub_nonneg.mpr p) (y u) n
  have e:Real.exp (-(3/4:ℝ)*(t-u))=Real.exp (-(3/4:ℝ)*t)*Real.exp ((3/4:ℝ)*u):=by
    rw [←Real.exp_add];congr 1;ring
  apply q.trans ((add_le_add ini (le_refl (A/(1/4)*Real.exp (-(1/4:ℝ)*u)))).trans_eq ?_)
  dsimp [A];rw [e];ring

#print axioms LogFlow.uniform_amplitude
#print axioms LogFlow.uniform_transient
end AdS4CFT3.Scalar.Thermal.Polar.Flux.SpectralUV
