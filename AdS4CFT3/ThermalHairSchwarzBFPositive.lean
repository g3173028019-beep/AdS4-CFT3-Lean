import AdS4CFT3.ThermalHairSchwarzBFPhysicalEnds
import AdS4CFT3.ThermalHairPolarHermitianPower

/-!
# Complex-frequency Dirichlet BF mode exclusion in a genuine vacuum sector

A single conjugate-frequency multiplier excludes oscillatory exponential
growth as well as purely real growth. The sufficient angular threshold
4λ+9R²≥6 is derived from the true BF ground-state remainder for every
exterior radius; no claim of necessity is made. In particular R²≥2/3
covers every nonnegative compact harmonic, including the massless saddle.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF
open Set Filter Complex
open scoped Topology ComplexConjugate

def effective (R lam r : ℝ) :=lam+3/4+9*mass R/(4*r)
def weightV (R lam r : ℝ) (z : ℂ) :=1/(r*f R r)*normSq z+effective R lam r/r^3
def density (R lam r : ℝ) (z u p : ℂ) :=z.re*(r/f R r*normSq p+weightV R lam r z*normSq u)

theorem current_jet {R lam : ℝ} {z : ℂ} {u p : ℝ→ℂ}
    (H : Canonical R (mass R) lam (f R) z u p) {r : ℝ} (er : R<r) :
    HasDerivAt (fun t=>(conj z*(p t*conj (u t))).re) (density R lam r z (u r) (p r)) r := by
  apply (Power.multiplier_jet (H.scalar r er) (H.momentum r er) (conj z)).congr_deriv
  have k:((r/(f R r):ℝ):ℂ)=(r:ℂ)/(f R r:ℂ):=by push_cast;rfl
  have a:z^2/((r:ℂ)*(f R r:ℂ))+angular (mass R) lam r/(r:ℂ)^3=
      ((1/(r*f R r):ℝ):ℂ)*z^2+((effective R lam r/r^3:ℝ):ℂ):=by
    dsimp [angular,effective];push_cast;ring
  rw [a,←k,Power.polarization];rfl

theorem bounds {R lam r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0≤lam) (sector : 0≤4*lam+9*R^2-6)
    (er : R<r) {z : ℂ} (zp : 0<z.re) : 0<r/f R r ∧ 0<weightV R lam r z := by
  have rr:=rp.trans er;have sp:=physical_speed rp hot er
  have nz:z≠0:=by intro e;simp [e] at zp
  have b:0≤effective R lam r:=angular_nonnegative rp er.le lp sector
  constructor
  · exact div_pos rr sp
  · exact add_pos_of_pos_of_nonneg (mul_pos (div_pos zero_lt_one (mul_pos rr sp)) (normSq_pos.mpr nz))
      (div_nonneg b (pow_nonneg rr.le _))

theorem scalar_no_growth {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0≤lam) (sector : 0≤4*lam+9*R^2-6)
    {z : ℂ} (zp : 0<z.re) {u p : ℝ→ℂ} {β : ℂ}
    (H : Canonical R (mass R) lam (f R) z u p)
    (ui : Tendsto u (𝓝[>]R) (𝓝 0)) (pi : Tendsto p (𝓝[>]R) (𝓝 0))
    (uv : Tendsto u atTop (𝓝 β)) (pu : Tendsto p atTop (𝓝 0)) :
    ∀r : ℝ,R<r → u r=0 ∧ p r=0 := by
  let val:=fun r : ℝ=>(conj z*(p r*conj (u r))).re
  have i:Tendsto val (𝓝[>]R) (𝓝 0):=by simpa [val] using Power.multiplier_limit ui pi (conj z)
  have v:Tendsto val atTop (𝓝 0):=by simpa [val] using Power.multiplier_limit uv pu (conj z)
  have positive (r : ℝ) (e : R<r) : 0≤density R lam r z (u r) (p r):=by
    have b:=bounds rp hot lp sector e zp
    exact mul_nonneg zp.le (add_nonneg (mul_nonneg b.1.le (normSq_nonneg _)) (mul_nonneg b.2.le (normSq_nonneg _)))
  have eq:=Power.zero_ends (work:=val) (fun _ e=>current_jet H e) positive i v
  intro r e
  have b:=bounds rp hot lp sector e zp
  have q:=((mul_eq_zero.mp (eq r e).2).resolve_left zp.ne')
  obtain ⟨s,t⟩:=(add_eq_zero_iff_of_nonneg (mul_nonneg b.1.le (normSq_nonneg _)) (mul_nonneg b.2.le (normSq_nonneg _))).mp q
  exact ⟨normSq_eq_zero.mp ((mul_eq_zero.mp t).resolve_left b.2.ne'),normSq_eq_zero.mp ((mul_eq_zero.mp s).resolve_left b.1.ne')⟩

theorem invert_zero {r : ℝ} (rp : 0<r) (s : ℝ→ℝ) (w : ℝ→Cell) (u : field w r=0) (v : normal s w r=0) : w r 3=0 ∧ w r 4=0 := by
  have rn:=Complex.ofReal_ne_zero.mpr rp.ne'
  have bn:sqrtC r≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr rp).ne'
  have a:w r 3=0:=(mul_eq_zero.mp u).resolve_left (mul_ne_zero rn bn)
  unfold normal sp at v;rw [a,mul_zero,add_zero] at v
  exact ⟨a,(mul_eq_zero.mp v).resolve_left (div_ne_zero bn (pow_ne_zero _ rn))⟩

#print axioms scalar_no_growth
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF
