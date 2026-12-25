import AdS4CFT3.D4FluxPolarizedGaussLayers

/-! # Polarized harmonic ring: complete Gram kernel and normalized fusion

The two holomorphic and two antiholomorphic coordinate supports
are disjoint. The general mixed-monomial angular integral thus
becomes strictly diagonal for *all* four exponents, even across
different homogeneous degrees on the same unit sphere. A product
of normalized modes is a single normalized mode with its explicit
factorial angular Clebsch coefficient. This bulk overlap is not
identified with an interacting ABJM OPE coefficient. -/
noncomputable section
namespace AdS4CFT3.D4FluxPolarizedAngularFusion
open MeasureTheory Gravity
open scoped ComplexConjugate
open D4FluxPolarizedLensRing (Word pos neg degree charge fuse allowed angular descend eval_P multiplication fused_allowed)
open HarmonicNorm (Row weight moment mon overlap mixedMon Allowed mixed_gram lensProbability multiFact)
def hol (w:Word):Row:=![w.a,w.b,0,0]
def anti (w:Word):Row:=![0,0,w.c,w.d]
def sumrow (w:Word):Row:=![w.a,w.b,w.c,w.d]
theorem permitted {k:ℕ} (w:Word) (h:allowed k w):Allowed k (hol w) (anti w):=by
  simpa [Allowed,weight,hol,anti,Fin.sum_univ_four,allowed,charge,pos,neg] using h
theorem raw_wave {k:ℕ} [NeZero k] (w:Word) (h:allowed k w):angular k w h=mixedMon _ _ (permitted w h) := by
  funext x;induction x using Quotient.inductionOn with | _ s=>
    change ABJM.mixedEval (fun i=>s.val i) (D4FluxPolarizedLensRing.P w)=overlap (hol w) (anti w) s
    rw [eval_P];simp [overlap,mon,hol,anti,Fin.prod_univ_four];ring
theorem matching {u v:Word}:hol u+anti v=anti u+hol v ↔ u=v := by
  constructor
  · intro h
    have a:u.a=v.a:=by simpa [hol,anti] using congrFun h 0
    have b:u.b=v.b:=by simpa [hol,anti] using congrFun h 1
    have c:v.c=u.c:=by simpa [hol,anti] using congrFun h 2
    have d:v.d=u.d:=by simpa [hol,anti] using congrFun h 3
    cases u;cases v;simp_all [Word.mk.injEq]
  · rintro rfl;exact add_comm _ _
theorem joinrows (w:Word):hol w+anti w=sumrow w:=by funext i;fin_cases i <;>simp [hol,anti,sumrow]
def size (w:Word):ℝ:=6*w.a.factorial*w.b.factorial*w.c.factorial*w.d.factorial/(degree w+3).factorial
theorem norm_factor (w:Word):moment (sumrow w)=size w := by
  simp [size,moment,multiFact,weight,sumrow,Fin.sum_univ_four,Fin.prod_univ_four,degree,pos,neg,add_assoc];ring
theorem pos_size (w:Word):0<size w:=by unfold size;positivity
theorem gram {k:ℕ} [NeZero k] {u v:Word} (U:allowed k u) (V:allowed k v):
    (∫x,angular k u U x*conj (angular k v V x) ∂lensProbability k)=if u=v then (size u:ℂ) else 0 := by
  rw [raw_wave u U,raw_wave v V,mixed_gram]
  by_cases h:u=v
  · subst v;rw [if_pos (add_comm (hol u) (anti u)),if_pos rfl,joinrows,norm_factor]
  · simp [matching,h]
def radius (w:Word):ℝ:=Real.sqrt (size w)
theorem positive (w:Word):0<radius w:=Real.sqrt_pos.mpr (pos_size w)
def normalized {k:ℕ} [NeZero k] {w:Word} (h:allowed k w) (x:Lens k):ℂ:=(radius w:ℂ)⁻¹*angular k w h x
def angularCoupling (u v:Word):ℝ:=radius (fuse u v)/(radius u*radius v)
theorem fusion {k:ℕ} [NeZero k] {u v:Word} (U:allowed k u) (V:allowed k v) (x:Lens k):
    normalized U x*normalized V x=(angularCoupling u v:ℂ)*normalized (fused_allowed U V) x := by
  unfold normalized angularCoupling;push_cast;rw [multiplication U V]
  have N:(radius (fuse u v):ℂ)≠0:=by exact_mod_cast (positive (fuse u v)).ne'
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination -(radius u:ℂ)⁻¹*(radius v:ℂ)⁻¹*angular k u U x*angular k v V x*(mul_inv_cancel₀ N)
theorem normalized_gram {k:ℕ} [NeZero k] {u v:Word} (U:allowed k u) (V:allowed k v):
    (∫x,normalized U x*conj (normalized V x) ∂lensProbability k)=if u=v then 1 else 0 := by
  have E (x:Lens k):normalized U x*conj (normalized V x)=
      ((radius u:ℂ)⁻¹*(radius v:ℂ)⁻¹)*(angular k u U x*conj (angular k v V x)):=by simp [normalized];ring
  simp_rw [E];rw [integral_const_mul,gram]
  by_cases h:u=v
  · subst v;simp only [ite_true];have N:(radius u:ℂ)^2=(size u:ℂ):=by exact_mod_cast Real.sq_sqrt (pos_size u).le
    rw [←N];field_simp [show (radius u:ℂ)≠0 by exact_mod_cast (positive u).ne']
  · simp [h]
theorem extremal_three {k:ℕ} [NeZero k] {u v w:Word} (U:allowed k u) (V:allowed k v) (W:allowed k w):
    (∫x,normalized U x*normalized V x*conj (normalized W x) ∂lensProbability k)=
    if fuse u v=w then (angularCoupling u v:ℂ) else 0 := by
  simp_rw [fusion U V,mul_assoc];rw [integral_const_mul,normalized_gram];split_ifs <;>simp
end AdS4CFT3.D4FluxPolarizedAngularFusion
#print axioms AdS4CFT3.D4FluxPolarizedAngularFusion.extremal_three
