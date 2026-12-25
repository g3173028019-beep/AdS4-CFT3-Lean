import AdS4CFT3.ThermalHairBaldPolarStaticBoundary
import AdS4CFT3.ThermalHairPolarHermitianPower

/-!
# Static uniqueness at fixed conformal metric and signed static susceptibility

Taking a zero-frequency limit of a positive growth multiplier loses its
coercivity. Use the time-independent Green identity directly. Its
angular coefficient λ/r² is strictly positive for the compact
nonconstant scalar harmonic, while physical regularity sets the horizon
momentum, not its coordinate value, to zero. The resulting statement
also gives the sign of the static shear readout relative to a metric
source. It asserts neither a static scalar sign nor a finite-hair theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
open Set Filter Complex
open scoped Topology ComplexConjugate

def energyPair (u p : ℝ→ℂ) (r : ℝ):=(p r*conj (u r)).re

theorem static_polarization (k b : ℝ) (u p : ℂ) :
    (((b:ℂ)*u)*conj u+p*conj ((k:ℂ)*p)).re=k*normSq p+b*normSq u := by
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply];ring

theorem static_jet {lam : ℝ} {u p : ℝ→ℂ} (M : Propagates lam 0 u p) {r : ℝ} (e : 1<r) :
    HasDerivAt (energyPair u p) (normSq (p r)/(r^2-1)+lam/r^2*normSq (u r)) r := by
  have k:=Power.multiplier_jet (M.field r e) (M.normal r e) (1:ℂ)
  simp only [one_mul] at k
  apply k.congr_deriv
  change (((((0:ℂ)^2/f r+(lam:ℂ)/(r:ℂ)^2)*u r)*conj (u r))+p r*conj (p r/f r)).re=_
  have k : p r/f r=(((r^2-1)⁻¹:ℝ):ℂ)*p r:=by dsimp [f];push_cast;ring
  rw [show (0:ℂ)^2=0 by norm_num,zero_div,zero_add,k,
    show (lam:ℂ)/(r:ℂ)^2=((lam/r^2:ℝ):ℂ) by push_cast;rfl,static_polarization]
  ring

theorem physical_static_work {lam : ℝ} (lp : 0<lam) {γ m h j : ℂ} {M : ℝ→ℂ} {w : ℝ→Cell}
    {a : ℝ→Advanced} {tip : Advanced} (E : Equations lam γ M w) (A : Regular w a tip) (B : MetricTrace 0 w m h j) :
    let val:=((1+(lam:ℂ)/2)*m*conj (((lam:ℂ)+2)/(2*(lam:ℂ))*h)).re
    0≤val ∧ (val=0 → ∀r : ℝ,1<r → w r 0=0 ∧ w r 1=0 ∧ w r 2=0) := by
  have ln:(lam:ℂ)≠0:=Complex.ofReal_ne_zero.mpr lp.ne'
  have lb:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  have S:=actual_static_master E ln
  obtain ⟨ui,pi⟩:=geometric_horizon ln E A
  obtain ⟨ue,pe⟩:=geometric_infinity (lam:=(lam:ℂ)) B
  have lim {l : Filter ℝ} {u p : ℝ→ℂ} {v q : ℂ} (hu : Tendsto u l (𝓝 v)) (hp : Tendsto p l (𝓝 q)) :
      Tendsto (energyPair u p) l (𝓝 (q*conj v).re):=
    Complex.continuous_re.continuousAt.tendsto.comp (hp.mul (Complex.continuous_conj.continuousAt.tendsto.comp hu))
  have ir:=lim ui pi;have uv:=lim ue pe;simp only [zero_mul,Complex.zero_re] at ir
  have pos (r : ℝ) (e : 1<r):0<r^2-1:=by nlinarith [sq_nonneg (r-1)]
  have mono:MonotoneOn (energyPair (field lam w) (push lam w)) (Ioi 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 1)
    · exact fun r e=>(static_jet S e).continuousAt.continuousWithinAt
    · exact fun r e=>(static_jet S (interior_subset e)).differentiableAt.differentiableWithinAt
    · intro r e;have er:1<r:=interior_subset e
      rw [(static_jet S er).deriv]
      exact add_nonneg (div_nonneg (normSq_nonneg _) (pos r er).le) (mul_nonneg (div_nonneg lp.le (sq_nonneg _)) (normSq_nonneg _))
  have bounds (r : ℝ) (e : 1<r) :
      0≤energyPair (field lam w) (push lam w) r ∧
      energyPair (field lam w) (push lam w) r≤((1+(lam:ℂ)/2)*m*conj (((lam:ℂ)+2)/(2*(lam:ℂ))*h)).re:=by
    constructor
    · apply le_of_tendsto ir;filter_upwards [Ioo_mem_nhdsGT e] with t et using mono et.1 e et.2.le
    · apply ge_of_tendsto uv;filter_upwards [eventually_ge_atTop r] with t et using mono e (e.trans_le et) et
  have b:=bounds 2 (by norm_num)
  refine ⟨b.1.trans b.2,?_⟩
  intro eq r er
  have van (t : ℝ) (et : 1<t):energyPair (field lam w) (push lam w) t=0:=by
    have q:=bounds t et;rw [eq] at q;exact le_antisymm q.2 q.1
  have j:HasDerivAt (energyPair (field lam w) (push lam w)) 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds er] with t et using van t et)
  have k:0<lam/r^2:=div_pos lp (sq_pos_of_pos (by linarith))
  have e:=(static_jet S er).unique j
  obtain ⟨p,u⟩:=(add_eq_zero_iff_of_nonneg (div_nonneg (normSq_nonneg _) (pos r er).le) (mul_nonneg k.le (normSq_nonneg _))).mp e
  exact no_lost_metric (nonzero_radius er) (speed_nonzero er) ln lb (w r) (E.mixed r er)
    (normSq_eq_zero.mp ((mul_eq_zero.mp u).resolve_left k.ne'))
    (normSq_eq_zero.mp ((div_eq_zero_iff.mp p).resolve_right (pos r er).ne'))

theorem no_static_normalizable {lam : ℝ} (lp : 0<lam) {γ h j : ℂ} {M : ℝ→ℂ} {w : ℝ→Cell}
    {a : ℝ→Advanced} {tip : Advanced} (E : Equations lam γ M w) (A : Regular w a tip) (B : MetricTrace 0 w 0 h j) :
    ∀r : ℝ,1<r → w r 0=0 ∧ w r 1=0 ∧ w r 2=0 := by
  apply (physical_static_work lp E A B).2;simp

#print axioms physical_static_work
#print axioms no_static_normalizable
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
