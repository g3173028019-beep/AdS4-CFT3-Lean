import AdS4CFT3.MonopoleWeakCharge
import AdS4CFT3.S3Bogomolny
/-! Weak horizontal Dirac equations on the charged Hilbert spaces.
Tests are **all ambient smooth representatives** on the unit circle
bundle, not an already selected list of harmonics. -/
noncomputable section
namespace AdS4CFT3.MonopoleWeakDirac
open OneLoop.Frame OneLoop.MatrixModes OneLoop.BPS MonopoleHorizontal MonopoleWeakCharge MeasureTheory
open scoped BigOperators ComplexConjugate ContDiff
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
def restr:Sm→ₗ[ℂ]CC where
  toFun f:=⟨fun q=>f.val q.val,(sc f).continuous.comp continuous_subtype_val⟩
  map_add' f g:=rfl
  map_smul' c f:=rfl
def lift:Sm→ₗ[ℂ]Hilb:=embed.toLinearMap.comp restr
def up (f:Sm):Sm:=(Complex.I/2:ℂ) • dv 0 f-(1/2:ℂ) • dv 1 f
def down (f:Sm):Sm:=(Complex.I/2:ℂ) • dv 0 f+(1/2:ℂ) • dv 1 f
theorem up_apply (f:Sm) (q:H):(up f).val q=raise f.val q:=by
  change (Complex.I/2)*E 0 f.val q-1/2*E 1 f.val q=_;unfold raise;ring
theorem down_apply (f:Sm) (q:H):(down f).val q=lower f.val q:=by
  change (Complex.I/2)*E 0 f.val q+1/2*E 1 f.val q=_;unfold lower;ring
theorem inner_mean (f g:Sm):inner ℂ (lift f) (lift g)=mean (star f*g):=by
  change SphereHilbertCasimir.cPair area (restr f) (restr g)=_
  rw [SphereHilbertCasimir.cPair_integral];unfold mean;apply integral_congr_ae;filter_upwards with q
  change inner ℂ (f.val q.val) (g.val q.val)=conj (f.val q.val)*g.val q.val
  simp [RCLike.inner_apply,mul_comm]
theorem star_dv (i:Fin 3) (f:Sm):dv i (star f)=star (dv i f):=by
  ext q
  have h:=Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp q ((sc f).differentiable (by simp) q).hasFDerivAt
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ f.val) q (frame i q)=Complex.conjCLE (E i f.val q)
  rw [h.fderiv];rfl
private theorem mean_add (f g:Sm):mean (f+g)=mean f+mean g:=by
  unfold mean;exact integral_add (integrable_sm f) (integrable_sm g)
theorem skew (i:Fin 3) (f g:Sm):inner ℂ (lift (dv i f)) (lift g)+inner ℂ (lift f) (lift (dv i g))=0:=by
  have h:=stokes i (star f*g);rw [dv_mul,star_dv,mean_add] at h;simpa only [inner_mean] using h
theorem adjoints (f g:Sm):inner ℂ (lift (up f)) (lift g)=inner ℂ (lift f) (lift (down g)) ∧
    inner ℂ (lift (down f)) (lift g)=inner ℂ (lift f) (lift (up g)):=by
  unfold up down;simp only [map_sub,map_add,map_smul,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,map_div₀,Complex.conj_I,map_ofNat,map_one]
  constructor
  · linear_combination (-Complex.I/2)*skew 0 f g-1/2*skew 1 f g
  · linear_combination (-Complex.I/2)*skew 0 f g+1/2*skew 1 f g

def modeSm (z:ℂ) (r s:ℕ):Sm:=⟨mode 1 z r s,by change ContDiff ℝ ∞ (fun q:H=>(aCL 1 z q)^r*(bCL 1 z q)^s); exact ((aCL 1 z).contDiff.pow r).mul ((bCL 1 z).contDiff.pow s)⟩
theorem lift_mode (z:ℂ) (r s:ℕ):lift (modeSm z r s)=embed (actual z r s):=rfl
theorem mode_up (z:ℂ) (r s:ℕ):up (modeSm z r s)=(s:ℂ) • modeSm z (r+1) (s-1):=by
  ext q;rw [up_apply];exact (basic 1 z r s q).1
theorem mode_down (z:ℂ) (r s:ℕ):down (modeSm z r s)=(r:ℂ) • modeSm z (r-1) (s+1):=by
  ext q;rw [down_apply];exact (basic 1 z r s q).2

def test (b:Bool) (g:Sm):Sm:=if b then down g else up g
def weak (b:Bool):Submodule ℂ Hilb where
  carrier:={v|∀g:Sm,inner ℂ v (lift (test b g))=0}
  zero_mem':=by simp
  add_mem':=by intro x y hx hy g;rw [inner_add_left,hx g,hy g,add_zero]
  smul_mem':=by intro c x hx g;rw [inner_smul_left,hx g,mul_zero]
def kernel (b:Bool) (w:ℤ):Submodule ℂ Hilb:=sector w ⊓ weak b
theorem up_edge (z:ℂ) (r:ℕ):embed (actual z r 0)∈kernel true r:=by
  refine ⟨by simpa using actual_charge z r 0,?_⟩
  intro g;change inner ℂ (lift (modeSm z r 0)) (lift (down g))=0
  rw [←(adjoints _ _).1,mode_up];simp
theorem down_edge (z:ℂ) (s:ℕ):embed (actual z 0 s)∈kernel false (-(s:ℤ)):=by
  refine ⟨by simpa using actual_charge z 0 s,?_⟩
  intro g;change inner ℂ (lift (modeSm z 0 s)) (lift (up g))=0
  rw [←(adjoints _ _).2,mode_down];simp

theorem nonedge_up {w:ℤ} {v:Hilb} (hv:v∈kernel true w) (z:ℂ) (r s:ℕ):
    inner ℂ v (embed (actual z r (s+1)))=0:=by
  have h:=hv.2 (modeSm z (r+1) s)
  change inner ℂ v (lift (down (modeSm z (r+1) s)))=0 at h
  rw [mode_down,map_smul,inner_smul_right,Nat.add_one_sub_one,lift_mode] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero r)
theorem nonedge_down {w:ℤ} {v:Hilb} (hv:v∈kernel false w) (z:ℂ) (r s:ℕ):
    inner ℂ v (embed (actual z (r+1) s))=0:=by
  have h:=hv.2 (modeSm z r (s+1))
  change inner ℂ v (lift (up (modeSm z r (s+1))))=0 at h
  rw [mode_up,map_smul,inner_smul_right,Nat.add_one_sub_one,lift_mode] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero s)

end AdS4CFT3.MonopoleWeakDirac
#print axioms AdS4CFT3.MonopoleWeakDirac.adjoints
#print axioms AdS4CFT3.MonopoleWeakDirac.nonedge_up
