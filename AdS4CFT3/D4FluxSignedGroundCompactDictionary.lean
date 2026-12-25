import AdS4CFT3.D4FluxAllStrataCompactProjection
import AdS4CFT3.D4FluxStackDeterminantDressing

/-! # Cancellation of the actual signed Chern–Simons determinant character

A negative magnetic stack uses reverse-oriented matter, interchanging
the two compact color nodes. Its positive binary determinant weight
is k|m|, yet its character measured in a fixed physical node order
is (det U/det V)^{km}, as required. After tensoring with the bare
monopole, simultaneous compact singlets are precisely the unique
full-matrix dressing polynomials already classified at every
occupied flux. This is a concrete gauge projection, not an assumption
that matched flux sectors are made of independent branes. -/
noncomputable section
namespace AdS4CFT3.D4FluxSignedGroundCompactDictionary
open D4FluxAllStrataDressingSpace (Blocks Fields Labels)
open D4FluxAllStrataRegularOperators (Ring entries regular)
open D4FluxAllStrataCompactProjection (Group Gauges act phase covariant)
open D4FluxGNOStackBifundamental (character char_ne)
abbrev Strata:=List (ℕ×ℤ)
@[reducible] def blocks (k:ℕ):Strata→Blocks
  | []=>[]
  | a::t=>(a.1,k*a.2.natAbs)::blocks k t
def order {n:ℕ} (m:ℤ) (g:Group n):Group n:=if m<0 then (g.2,g.1) else g
theorem order_twice {n:ℕ} (m:ℤ) (g:Group n):order m (order m g)=g := by
  by_cases h:m<0 <;>simp [order,h]
theorem local_charge {n:ℕ} (k:ℕ) (m:ℤ) (g:Group n):
    character (order m g).1 (order m g).2^(k*m.natAbs)=character g.1 g.2^((k:ℤ)*m) := by
  by_cases h:m<0
  · simp only [order,h,ite_true]
    rw [D4FluxStackDeterminantDressing.inverse_char g.1 g.2,inv_pow,←zpow_natCast,←zpow_neg];congr 1;rw [Nat.cast_mul,Int.natCast_natAbs,abs_of_neg h];ring
  · simp only [order,h,ite_false];rw [←zpow_natCast,Nat.cast_mul,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]
def oriented (k:ℕ):(t:Strata)→Gauges (blocks k t)→Gauges (blocks k t)
  | [],g=>g
  | a::t,g=>(order a.2 g.1,oriented k t g.2)
def chargePhase (k:ℕ):(t:Strata)→Gauges (blocks k t)→ℂ
  | [],_=>1
  | a::t,g=>character g.1.1 g.1.2^((k:ℤ)*a.2)*chargePhase k t g.2
theorem twice (k:ℕ) (t:Strata) (g:Gauges (blocks k t)):oriented k t (oriented k t g)=g := by
  induction t with
  | nil=>rfl
  | cons a t ih=>rcases g with ⟨g,h⟩;simp [oriented,order_twice,ih]
theorem oriented_phase (k:ℕ) (t:Strata) (g:Gauges (blocks k t)):
    phase (blocks k t) (oriented k t g)=chargePhase k t g := by
  induction t with
  | nil=>rfl
  | cons a t ih=>rcases g with ⟨g,h⟩;exact congrArg₂ (·*·) (local_charge k a.2 g) (ih h)
theorem nonzero (k:ℕ) (t:Strata) (g:Gauges (blocks k t)):chargePhase k t g≠0 := by
  induction t with
  | nil=>exact one_ne_zero
  | cons a t ih=>rcases g with ⟨g,h⟩;exact mul_ne_zero (zpow_ne_zero _ (char_ne g.1 g.2)) (ih h)
def invariant (k:ℕ) (t:Strata) (f:Fields (blocks k t)→ℂ):Prop:=
  ∀g x,(chargePhase k t g)⁻¹*f (act (blocks k t) (oriented k t g) x)=f x
theorem cancellation (k:ℕ) (t:Strata) (f:Fields (blocks k t)→ℂ):
    invariant k t f ↔ covariant (blocks k t) f := by
  constructor
  · intro H g x
    have e:=H (oriented k t g) x
    rw [←oriented_phase,twice] at e
    have ne:phase (blocks k t) g≠0:=by rw [←twice k t g,oriented_phase];exact nonzero k t (oriented k t g)
    calc f (act (blocks k t) g x)=phase (blocks k t) g*((phase (blocks k t) g)⁻¹*f (act (blocks k t) g x)):=by field_simp
         _=phase (blocks k t) g*f x:=by rw [e]
  · intro H g x;rw [H,oriented_phase,←mul_assoc,inv_mul_cancel₀ (nonzero k t g),one_mul]
theorem operators (k:ℕ) (t:Strata) (F:Ring (blocks k t)):
    invariant k t (fun z=>MvPolynomial.eval (entries (blocks k t) z) F) ↔
      ∃!q:Labels (blocks k t)→ℂ,regular (blocks k t) q=F :=
  (cancellation k t _).trans (D4FluxAllStrataCompactProjection.classification _ F)
end AdS4CFT3.D4FluxSignedGroundCompactDictionary
#print axioms AdS4CFT3.D4FluxSignedGroundCompactDictionary.operators
