import AdS4CFT3.ThermalHairBaldPolarMaster
import AdS4CFT3.ThermalHairPolarHermitianPower

/-!
# A coercive master-energy balance off the real frequency axis

For z=s+iω with s>0, Re(conj z P conj Ψ) is monotone. The factor
conj z, rather than merely taking the real part of the master equation,
produces |z|² (not s²−ω²) in the energy. Thus the endpoint argument
works for an arbitrary growing oscillatory mode, without assuming square
integrability, integrating by parts across a singular horizon, or
postulating an entire Green function.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Set Filter Complex
open scoped Topology ComplexConjugate

def work (z : ℂ) (ψ p : ℝ→ℂ) (r : ℝ) :=
  (conj z*(p r*conj (ψ r))).re

def kinetic (lam : ℝ) (z ψ p : ℂ) (r : ℝ) :=
  normSq p/(r^2-1)+(normSq z/(r^2-1)+lam/r^2)*normSq ψ

theorem work_algebra (S L : ℝ) (z u p : ℂ) :
    (conj z*((((z^2/(S:ℂ)+(L:ℂ))*u)*conj u)+p*conj (p/(S:ℂ)))).re=
      z.re*(normSq p/S+(normSq z/S+L)*normSq u) := by
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.normSq_apply]
  ring

theorem work_jet {lam : ℝ} {z : ℂ} {ψ p : ℝ→ℂ} (M : Propagates lam z ψ p) {r : ℝ} (er : 1<r) :
    HasDerivAt (work z ψ p) (z.re*kinetic lam z (ψ r) (p r) r) r := by
  apply (Power.multiplier_jet (M.field r er) (M.normal r er) (conj z)).congr_deriv
  change (conj z*((((z^2/f (r:ℂ)+(lam:ℂ)/(r:ℂ)^2)*ψ r)*conj (ψ r))+p r*conj (p r/f (r:ℂ)))).re=_
  have ff : f (r:ℂ)=((r^2-1:ℝ):ℂ):=by unfold f;push_cast;rfl
  have aa : (lam:ℂ)/(r:ℂ)^2=((lam/r^2:ℝ):ℂ):=by push_cast;rfl
  rw [ff,aa,work_algebra]
  rfl

theorem kinetic_nonnegative {lam r : ℝ} (lp : 0≤lam) (er : 1<r) (z u p : ℂ) :
    0≤kinetic lam z u p r := by
  have sp:0<r^2-1:=by nlinarith [sq_nonneg (r-1)]
  unfold kinetic
  positivity [normSq_nonneg p,normSq_nonneg z,normSq_nonneg u]

theorem kinetic_zero {lam r : ℝ} (lp : 0≤lam) (er : 1<r) {z u p : ℂ} (zp : 0<z.re)
    (zero : kinetic lam z u p r=0) : u=0 ∧ p=0 := by
  have sp:0<r^2-1:=by nlinarith [sq_nonneg (r-1)]
  have zn : z≠0:=fun e=>by simpa only [e,Complex.zero_re,lt_irrefl] using zp
  have a:0<normSq z/(r^2-1)+lam/r^2:=add_pos_of_pos_of_nonneg (div_pos (normSq_pos.mpr zn) sp) (by positivity)
  have b:=normSq_nonneg p;have c:=normSq_nonneg u
  unfold kinetic at zero
  obtain ⟨P,U⟩:=add_eq_zero_iff_of_nonneg (div_nonneg b sp.le) (mul_nonneg a.le c) |>.mp zero
  exact ⟨normSq_eq_zero.mp ((mul_eq_zero.mp U).resolve_left a.ne'),normSq_eq_zero.mp ((div_eq_zero_iff.mp P).resolve_right sp.ne')⟩

theorem nondecreasing_work {lam : ℝ} {z : ℂ} {ψ p : ℝ→ℂ} (M : Propagates lam z ψ p) (lp : 0≤lam) (zp : 0≤z.re) :
    MonotoneOn (work z ψ p) (Ioi 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 1)
  · exact fun r e=>(work_jet M e).continuousAt.continuousWithinAt
  · exact fun r e=>(work_jet M (interior_subset e)).differentiableAt.differentiableWithinAt
  · intro r e;have h:1<r:=interior_subset e
    rw [(work_jet M h).deriv];exact mul_nonneg zp (kinetic_nonnegative lp h _ _ _)

theorem work_bounds {lam : ℝ} {z : ℂ} {ψ p : ℝ→ℂ} (M : Propagates lam z ψ p) (lp : 0≤lam) (zp : 0≤z.re)
    {h k : ℝ} (ir : Tendsto (work z ψ p) (𝓝[>]1) (𝓝 h)) (uv : Tendsto (work z ψ p) atTop (𝓝 k))
    (r : ℝ) (er : 1<r) : h≤work z ψ p r ∧ work z ψ p r≤k := by
  have H:=nondecreasing_work M lp zp
  constructor
  · apply le_of_tendsto ir
    filter_upwards [Ioo_mem_nhdsGT er] with a e using H e.1 er e.2.le
  · apply ge_of_tendsto uv
    filter_upwards [eventually_ge_atTop r] with a e using H er (er.trans_le e) e

theorem no_growing_master {lam : ℝ} {z : ℂ} {ψ p : ℝ→ℂ} (M : Propagates lam z ψ p) (lp : 0≤lam) (zp : 0<z.re)
    (ir : Tendsto (work z ψ p) (𝓝[>]1) (𝓝 0)) (uv : Tendsto (work z ψ p) atTop (𝓝 0)) :
    ∀r : ℝ,1<r → ψ r=0 ∧ p r=0 := by
  have vanish (r : ℝ) (e : 1<r) : work z ψ p r=0:=by
    obtain ⟨a,b⟩:=work_bounds M lp zp.le ir uv r e;exact le_antisymm b a
  intro r e
  have j:HasDerivAt (work z ψ p) 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds e] with t h using vanish t h)
  have eq:=(mul_eq_zero.mp ((work_jet M e).unique j)).resolve_left zp.ne'
  exact kinetic_zero lp e zp eq

#print axioms work_jet
#print axioms no_growing_master
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
