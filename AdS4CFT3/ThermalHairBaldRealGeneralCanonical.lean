import AdS4CFT3.ThermalHairSchwarzBFRealPhysicalEndpoints
import AdS4CFT3.ThermalHairBaldBFSeriesOriginalKG

/-!
# General-radius physical Einstein–BF scalar canonical transformation

At any positive nonextremal hyperbolic Schwarzschild radius, the
original scalar KG pair with mass squared −9/4 and λ angular load
is conjugate to the true RealWeyl canonical system. The mass term
9 M/(4 r) enters the deformed angular potential exactly. This
transformation is an algebraic consequence of f and f′, not a
unit-radius or near-horizon approximation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

def load (lam r : ℝ):=lam-9*r^2/4
def mass (R : ℝ):=R*(R^2-1)
def canonicalY (φ : ℝ→ℝ) (r : ℝ):=r*sqrt r*φ r
def canonicalP (R : ℝ) (φ mom : ℝ→ℝ) (r : ℝ):=
  (mom r+(3/2)*(r*RealWeyl.f R r*φ r))/(r*sqrt r)
def originalN (R : ℝ) (φ mom : ℝ→ℝ) (r : ℝ):=
  r*sqrt r*((3/2)*φ r+mom r/(r*RealWeyl.f R r))

structure PhysicalScalar (R lam z : ℝ) (φ mom : ℝ→ℝ) : Prop where
  value : ∀r>R,HasDerivAt φ (mom r/(r^2*RealWeyl.f R r)) r
  normal : ∀r>R,HasDerivAt mom ((z^2*r^2/RealWeyl.f R r+load lam r)*φ r) r

theorem actual_speed_jet {R r : ℝ} (rp : 0<r):
    HasDerivAt (RealWeyl.f R) (2*r+mass R/r^2) r:=by
  have j:HasDerivAt (fun t : ℝ=>mass R/t) (-mass R/r^2) r:=by
    convert (hasDerivAt_const r (mass R)).fun_div (hasDerivAt_id' r) rp.ne' using 1 <;> ring
  apply ((((hasDerivAt_id' r).fun_pow 2).sub_const 1).fun_sub j).congr_deriv
  ring

theorem actual_master_transform {R lam z : ℝ} {φ mom : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (H : PhysicalScalar R lam z φ mom):
    RealWeyl.Mode R lam z (canonicalY φ) (canonicalP R φ mom):=by
  constructor
  · intro r h
    have p:=rp.trans h
    have t:=sqrt_pos.mpr p
    have f:=RealWeyl.exterior_speed_pos rp hot h
    apply ((ZeroBalanced.radius_weight_jet p).fun_mul (H.value r h)).congr_deriv
    dsimp [canonicalP,RealWeyl.kinetic];field_simp [p.ne',t.ne',f.ne']
    ring_nf;rw [sq_sqrt p.le];ring
  · intro r h
    have p:=rp.trans h
    have t:=sqrt_pos.mpr p
    have f:=RealWeyl.exterior_speed_pos rp hot h
    have j:=((hasDerivAt_id' r).fun_mul (actual_speed_jet (R:=R) p)).fun_mul (H.value r h)
    apply (((H.normal r h).fun_add (j.const_mul (3/2:ℝ))).fun_div (ZeroBalanced.radius_weight_jet p)
      (mul_ne_zero p.ne' t.ne')).congr_deriv
    dsimp [canonicalY,RealWeyl.potential,RealWeyl.angular,load,mass]
    -- Clear the physical f without expanding its rational definition too early.
    field_simp [p.ne',t.ne',f.ne'];rw [show RealWeyl.f R r=r^2-1-R*(R^2-1)/r from rfl]
    field_simp [p.ne'];ring_nf;rw [sq_sqrt p.le];ring

theorem canonical_normal_reading {R r : ℝ} {φ mom : ℝ→ℝ} (rp : 0<R) (hot : 1<3*R^2) (h : R<r):
    canonicalP R φ mom r=RealWeyl.f R r/r^2*originalN R φ mom r:=by
  have p:=rp.trans h
  have f:=RealWeyl.exterior_speed_pos rp hot h
  dsimp [canonicalP,originalN];field_simp [p.ne',(sqrt_pos.mpr p).ne',f.ne']
  ring_nf;rw [sq_sqrt p.le];ring

theorem physical_BF_to_canonical {R μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (mp : 0<μ)
    {φ mom : ℝ→ℝ} {a b : ℝ}
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY φ) (originalN R φ mom) a b):
    RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY φ) (canonicalP R φ mom) a b:=by
  have G:=RealWeyl.strong_momentum_trace (R:=R) mp B
  refine ⟨G.finite,G.normal.congr' ?_⟩
  filter_upwards [eventually_gt_atTop R] with r h
  rw [canonical_normal_reading rp hot h]

theorem canonical_BF_to_physical {R μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (mp : 0<μ)
    {φ mom : ℝ→ℝ} {a b : ℝ}
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY φ) (canonicalP R φ mom) a b):
    RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY φ) (originalN R φ mom) a b:=by
  refine ⟨B.finite,?_⟩
  let S:=fun r=>RealWeyl.f R r/r^2
  let L:=fun r=>log (r/μ)
  have t:=((B.normal.sub ((RealWeyl.logarithmic_speed_tail mp R).mul_const a))).div
    (RealWeyl.speed_relative_limit R) one_ne_zero
  change Tendsto (fun r=>(L r*(canonicalP R φ mom r-a)-L r*(S r-1)*a)/S r) atTop (𝓝 _) at t
  have T:Tendsto (fun r=>(L r*(canonicalP R φ mom r-a)-L r*(S r-1)*a)/S r) atTop (𝓝 0):=by simpa using t
  apply T.congr'
  filter_upwards [eventually_gt_atTop R] with r h
  have p:=rp.trans h
  have f:=RealWeyl.exterior_speed_pos rp hot h
  rw [canonical_normal_reading rp hot h];dsimp [L,S]
  field_simp [p.ne',f.ne'] <;> ring

theorem master_nontrivial_iff {R : ℝ} {φ mom : ℝ→ℝ} (rp : 0<R):
    (∃r>R,canonicalY φ r≠0 ∨ canonicalP R φ mom r≠0) ↔ (∃r>R,φ r≠0 ∨ mom r≠0):=by
  constructor
  · rintro ⟨r,h,N⟩
    refine ⟨r,h,?_⟩
    by_contra! e
    exact N.elim (fun j=>j (by simp [canonicalY,e.1])) (fun j=>j (by simp [canonicalP,e.1,e.2]))
  · rintro ⟨r,h,N⟩
    have p:=rp.trans h
    refine ⟨r,h,?_⟩
    by_contra! e
    have y:φ r=0:=(mul_eq_zero.mp e.1).resolve_left (mul_ne_zero p.ne' (sqrt_pos.mpr p).ne')
    have v:=e.2
    simp only [canonicalP,y,mul_zero,add_zero,div_eq_zero_iff] at v
    exact N.elim (fun j=>j y) (fun j=>j (v.resolve_right (mul_ne_zero p.ne' (sqrt_pos.mpr p).ne')))

#print axioms actual_master_transform
#print axioms canonical_BF_to_physical
#print axioms master_nontrivial_iff
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
