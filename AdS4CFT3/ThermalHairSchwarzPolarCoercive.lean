import AdS4CFT3.ThermalHairSchwarzPolarDeformation
import AdS4CFT3.ThermalHairPolarHermitianPower

/-!
# Coercive longitudinal power for the entire hyperbolic vacuum family

The original Zerilli potential need not be shown pointwise positive.
For the deformed canonical pair (X,Q), the kinetic weights L²/f and
1/(f L²) are positive and the angular term λ(λ+2)/(r² L³) is
nonnegative. With a conjugate-frequency multiplier this excludes all
growing oscillatory modes as well as positive-real exponential ones
once the physical horizon and boundary work are zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex
open scoped Topology ComplexConjugate

def work (z : ℂ) (u p : ℝ→ℂ) (r : ℝ) :=(conj z*(p r*conj (u r))).re

def kinetic (r s L lam : ℝ) (z u p : ℂ) :=
    (L^2/s)*normSq p+(normSq z/s+lam*(lam+2)/(r^2*L))/L^2*normSq u

theorem Propagates.work_jet {R lam : ℝ} {s L : ℝ→ℝ} {z : ℂ} {u p : ℝ→ℂ}
    (H : Propagates R lam s L z u p) (r : ℝ) (er : R<r) :
    HasDerivAt (work z u p) (z.re*kinetic r (s r) (L r) lam z (u r) (p r)) r := by
  apply (Power.multiplier_jet (H.scalar r er) (H.normal r er) (conj z)).congr_deriv
  let k:=(L r)^2/s r;let a:=1/s r/(L r)^2;let b:=lam*(lam+2)/(r^2*L r)/(L r)^2
  have B:load r (s r) (L r) lam z=(a:ℂ)*z^2+(b:ℂ):=by
    dsimp [load,a,b];push_cast;ring
  change (conj z*((load r (s r) (L r) lam z*u r)*conj (u r)+p r*conj (((L r:ℂ)^2/(s r:ℂ))*p r))).re=_
  rw [B,show ((L r:ℂ)^2/(s r:ℂ))=(k:ℂ) by dsimp [k];push_cast;rfl,Power.polarization]
  dsimp [k,a,b,kinetic];ring

theorem kinetic_coefficients {r s L lam : ℝ} (rp : 0<r) (sp : 0<s) (lp : 0<L) (angular : 0≤lam) (z : ℂ) (zp : 0<z.re) :
    0<L^2/s ∧ 0<(normSq z/s+lam*(lam+2)/(r^2*L))/L^2 := by
  have nz:z≠0:=fun e=>by simpa only [e,Complex.zero_re,lt_irrefl] using zp
  have q:=normSq_pos.mpr nz
  constructor <;> positivity

theorem positive_work {R lam : ℝ} {s d L : ℝ→ℝ} (G : VacuumProfile R lam s d L)
    {z : ℂ} {u p : ℝ→ℂ} (H : Propagates R lam s L z u p) (lp : 0≤lam) (zp : 0<z.re)
    {U : ℝ} (ir : Tendsto (work z u p) (𝓝[>]R) (𝓝 0)) (uv : Tendsto (work z u p) atTop (𝓝 U)) :
    0≤U ∧ (U=0 → ∀r,R<r → u r=0 ∧ p r=0) := by
  have coef (r : ℝ) (e : R<r):=kinetic_coefficients (G.radius.trans e) (G.speed r e) (G.angular r e) lp z zp
  have mono:MonotoneOn (work z u p) (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    · exact fun r e=>(H.work_jet r e).continuousAt.continuousWithinAt
    · exact fun r e=>(H.work_jet r (interior_subset e)).differentiableAt.differentiableWithinAt
    · intro r e;have h:R<r:=interior_subset e
      rw [(H.work_jet r h).deriv]
      obtain ⟨k,a⟩:=coef r h
      exact mul_nonneg zp.le (add_nonneg (mul_nonneg k.le (normSq_nonneg _)) (mul_nonneg a.le (normSq_nonneg _)))
  have between (r : ℝ) (e : R<r) : 0≤work z u p r ∧ work z u p r≤U:=by
    constructor
    · apply le_of_tendsto ir;filter_upwards [Ioo_mem_nhdsGT e] with s h using mono h.1 e h.2.le
    · apply ge_of_tendsto uv;filter_upwards [eventually_ge_atTop r] with s h using mono e (e.trans_le h) h
  obtain ⟨a,b⟩:=between (R+1) (lt_add_one _)
  refine ⟨a.trans b,?_⟩
  rintro rfl r er
  have zero (t : ℝ) (e : R<t) : work z u p t=0:=le_antisymm (between t e).2 (between t e).1
  have j:HasDerivAt (work z u p) 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds er] with t h using zero t h)
  have e:=(mul_eq_zero.mp ((H.work_jet r er).unique j)).resolve_left zp.ne'
  have k:=coef r er
  obtain ⟨w,v⟩:= (add_eq_zero_iff_of_nonneg (mul_nonneg k.1.le (normSq_nonneg _)) (mul_nonneg k.2.le (normSq_nonneg _))).mp e
  exact ⟨normSq_eq_zero.mp ((mul_eq_zero.mp v).resolve_left k.2.ne'),normSq_eq_zero.mp ((mul_eq_zero.mp w).resolve_left k.1.ne')⟩

#print axioms Propagates.work_jet
#print axioms positive_work
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
