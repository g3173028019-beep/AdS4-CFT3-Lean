import AdS4CFT3.ThermalHairSchwarzPolarDeformation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The ground-state transform for the physical BF scalar on a hyperbolic vacuum

Write u=r^(3/2)ϕ and π=(f/r)u′ at m²=−9/4. From the two true Klein–Gordon
rows, not a renormalized energy ansatz, one gets π′=[z²/(rf)+
(λ+3/4+9μ/(4r))/r³]u. This form uses a finite endpoint pair even when
a physical scalar decays exactly at the BF rate. It will allow the
scalar *and* longitudinal metric to be excluded simultaneously for a
fixed boundary metric and Dirichlet BF source, without treating general
Robin data as a vanishing endpoint current.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF
open Set Filter Complex
open scoped Topology

def bg (mu r : ℂ) :=r^2-1-mu/r
def bgD (mu r : ℂ) :=2*r+mu/r^2
def angular (mu lam r : ℂ) :=lam+3/4+9*mu/(4*r)
def sf (r b v : ℂ) :=r*b*v
def sp (r b s v p : ℂ) :=b/r^2*(p+3/2*r*s*v)
def sqrtC (r : ℝ):ℂ:=Real.sqrt r

def field (w : ℝ→Cell) (r : ℝ) :=sf r (sqrtC r) (w r 3)
def normal (s : ℝ→ℝ) (w : ℝ→Cell) (r : ℝ) :=sp r (sqrtC r) (s r) (w r 3) (w r 4)

theorem sqrt_jets {r : ℝ} (rp : 0<r) :
    HasDerivAt (fun t : ℝ=>(t:ℂ)*sqrtC t) (3/2*sqrtC r) r ∧
    HasDerivAt (fun t : ℝ=>sqrtC t/(t:ℂ)^2) (-3*sqrtC r/(2*(r:ℂ)^3)) r := by
  have rd:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have n:=Complex.ofReal_ne_zero.mpr rp.ne'
  have bv:HasDerivAt sqrtC (sqrtC r/(2*(r:ℂ))) r:=by
    apply (Real.hasDerivAt_sqrt rp.ne').ofReal_comp.congr_deriv
    unfold sqrtC
    exact_mod_cast (show 1/(2*Real.sqrt r)=Real.sqrt r/(2*r) by
      field_simp [rp.ne',(Real.sqrt_pos.mpr rp).ne'] <;> nlinarith [Real.sq_sqrt rp.le])
  constructor
  · apply (rd.fun_mul bv).congr_deriv;field_simp [n] <;> ring
  · apply (bv.fun_div (rd.fun_pow 2) (pow_ne_zero _ n)).congr_deriv;field_simp [n] <;> ring

theorem local_kg {r mu lam z : ℂ} (rp : r≠0) (spn : bg mu r≠0) (b v p : ℂ) :
    let s:=bg mu r;let d:=bgD mu r;let vp:=p/(r^2*s)
    let pp:=(z^2*r^2/s+lam-9*r^2/4)*v
    3/2*b*v+(r*b)*vp=r/s*sp r b s v p ∧
    (-3*b/(2*r^3))*(p+3/2*r*s*v)+b/r^2*(pp+3/2*((s+r*d)*v+r*s*vp))=
       (z^2/(r*s)+angular mu lam r/r^3)*sf r b v := by
  dsimp only [sp,sf,angular]
  constructor <;> field_simp [rp,spn] <;> dsimp [bg,bgD] <;> field_simp [rp] <;> ring

structure ScalarRows (R lam : ℝ) (s : ℝ→ℝ) (z : ℂ) (w : ℝ→Cell) : Prop where
  field : ∀r : ℝ,R<r → HasDerivAt (fun t=>w t 3) (w r 4/((r:ℂ)^2*(s r:ℂ))) r
  normal : ∀r : ℝ,R<r → HasDerivAt (fun t=>w t 4)
    ((z^2*(r:ℂ)^2/(s r:ℂ)+(lam:ℂ)-9*(r:ℂ)^2/4)*w r 3) r

theorem true_scalar_rows {R lam : ℝ} {s d : ℝ→ℝ} {γ z : ℂ} {w : ℝ→Cell}
    (E : Einstein R s d (fun _=> -(9/4:ℂ)) γ lam z w) : ScalarRows R lam s z w := by
  constructor
  · exact fun r er=>E.wave r er 3
  · intro r er;apply (E.wave r er 4).congr_deriv
    dsimp [velocity,pack];ring

structure Canonical (R mu lam : ℝ) (s : ℝ→ℝ) (z : ℂ) (u p : ℝ→ℂ) : Prop where
  scalar : ∀r : ℝ,R<r → HasDerivAt u ((r:ℂ)/(s r:ℂ)*p r) r
  momentum : ∀r : ℝ,R<r → HasDerivAt p ((z^2/((r:ℂ)*(s r:ℂ))+angular mu lam r/(r:ℂ)^3)*u r) r

theorem actual_BF_master {R mu lam : ℝ} {s : ℝ→ℝ} {z : ℂ} {w : ℝ→Cell}
    (rp : 0<R) (pos : ∀r,R<r → 0<s r) (val : ∀r,R<r → (s r:ℂ)=bg mu r)
    (jet : ∀r,R<r → HasDerivAt (fun t=>(s t:ℂ)) (bgD mu r) r) (E : ScalarRows R lam s z w) :
    Canonical R mu lam s z (field w) (normal s w) := by
  have t (r : ℝ):HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  constructor
  · intro r er
    have rn:=Complex.ofReal_ne_zero.mpr (rp.trans er).ne'
    have sn:=Complex.ofReal_ne_zero.mpr (pos r er).ne';rw [val r er] at sn
    apply ((sqrt_jets (rp.trans er)).1.fun_mul (E.field r er)).congr_deriv
    dsimp only [normal];rw [val r er]
    exact (local_kg (lam:=(lam:ℂ)) (z:=z) rn sn (sqrtC r) (w r 3) (w r 4)).1
  · intro r er
    have rn:=Complex.ofReal_ne_zero.mpr (rp.trans er).ne'
    have sn:=Complex.ofReal_ne_zero.mpr (pos r er).ne';rw [val r er] at sn
    have d:=((((t r).fun_mul (jet r er)).fun_mul (E.field r er)).const_mul (3/2:ℂ))
    have m:=(sqrt_jets (rp.trans er)).2.fun_mul ((E.normal r er).fun_add d)
    convert m using 1
    · funext x;dsimp [normal,sp];ring
    · dsimp only [field];rw [val r er];simp only [one_mul]
      linear_combination (norm:=ring) -(local_kg (lam:=(lam:ℂ)) (z:=z) rn sn (sqrtC r) (w r 3) (w r 4)).2

theorem angular_nonnegative {R r lam : ℝ} (rp : 0<R) (er : R≤r) (lp : 0≤lam) (hot : 0≤4*lam+9*R^2-6) :
    0≤lam+3/4+9*(R*(R^2-1))/(4*r) := by
  have rr:=rp.trans_le er
  have eq:4*r*(lam+3/4+9*(R*(R^2-1))/(4*r))=
    (4*lam+3)*(r-R)+R*(4*lam+9*R^2-6):=by field_simp [rr.ne'] <;> ring
  have h:=add_nonneg (mul_nonneg (by linarith : 0≤4*lam+3) (sub_nonneg.mpr er)) (mul_nonneg rp.le hot)
  rw [←eq] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

#print axioms actual_BF_master
#print axioms angular_nonnegative
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF
