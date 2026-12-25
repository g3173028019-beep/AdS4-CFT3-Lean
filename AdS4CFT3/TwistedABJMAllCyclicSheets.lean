import Mathlib.FieldTheory.KummerExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
/-! # All cyclic fixed sectors of the multiplicative ABJM Bethe equations
At N=d m, k=d κ a complete center cycle is {ω^s x : s<d} at
each node. Multiplication over the d actual rational scattering factors
gives the same four-flavor ratio evaluated at the powered fugacities,
not at the original chemical potentials. Both regularity and the
Bethe row identities are exact, with no denominator cancellation or
assumption that a nontrivial sheet determinant is nonzero. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Polynomial
abbrev Flavors:=Fin 4→ℂ
def numerator (Y:Flavors)(r:ℂ):ℂ:=(1-Y 2*r)*(1-Y 3*r)
def denominator (Y:Flavors)(r:ℂ):ℂ:=(Y 0-r)*(Y 1-r)
def matter (Y:Flavors)(r:ℂ):ℂ:=(Y 0*Y 1)*(numerator Y r/denominator Y r)

def regular (Y:Flavors)(r:ℂ):Prop:=numerator Y r≠0 ∧ denominator Y r≠0
def powered (d:ℕ)(Y:Flavors):Flavors:=fun a=>Y a^d
def sheet {d:ℕ}(ω:ℂ)(s:Fin d)(x:ℂ):ℂ:=ω^s.val*x

variable {d m:ℕ}{ω:ℂ}

theorem all_linear_factors (hω:IsPrimitiveRoot ω d)(hd:0<d)(a x:ℂ):
    (∏s:Fin d,(a-sheet ω s x))=a^d-x^d:=by
  have e:=congrArg (Polynomial.eval a) (X_pow_sub_C_eq_prod hω hd (rfl:x^d=x^d))
  change (∏s:Fin d,(a-ω^s.val*x))=_
  rw [Fin.prod_univ_eq_prod_range (fun s:ℕ=>a-ω^s*x) d]
  simpa only [eval_sub,eval_pow,eval_X,eval_C,eval_prod] using e.symm

theorem positive_chiral_factors (hω:IsPrimitiveRoot ω d)(hd:0<d)(a x:ℂ):
    (∏s:Fin d,(1-a*sheet ω s x))=1-a^d*x^d:=by
  have eq(s:Fin d):a*sheet ω s x=sheet ω s (a*x):=by unfold sheet;ring
  simp only [eq,all_linear_factors hω hd,one_pow,mul_pow]

theorem numerator_cycles (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(r:ℂ):
    (∏s:Fin d,numerator Y (sheet ω s r))=numerator (powered d Y) (r^d):=by
  simp only [numerator,prod_mul_distrib,positive_chiral_factors hω hd,powered]

theorem denominator_cycles (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(r:ℂ):
    (∏s:Fin d,denominator Y (sheet ω s r))=denominator (powered d Y) (r^d):=by
  simp only [denominator,prod_mul_distrib,all_linear_factors hω hd,powered]

theorem all_scattering_cycles (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(r:ℂ):
    (∏s:Fin d,matter Y (sheet ω s r))=matter (powered d Y) (r^d):=by
  simp only [matter,prod_mul_distrib,Finset.prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    numerator_cycles hω hd,denominator_cycles hω hd,mul_pow,powered]

theorem no_hidden_sheet_poles (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(r:ℂ):
    (∀s:Fin d,regular Y (sheet ω s r))↔regular (powered d Y) (r^d):=by
  simp only [regular,←numerator_cycles hω hd,←denominator_cycles hω hd,Finset.prod_ne_zero_iff,
    mem_univ,true_implies];constructor
  · intro h;exact ⟨fun s=>(h s).1,fun s=>(h s).2⟩
  · rintro ⟨h,j⟩ s;exact ⟨h s,j s⟩

theorem forget_sheet (hω:IsPrimitiveRoot ω d)(s:Fin d)(x:ℂ):(sheet ω s x)^d=x^d:=by
  unfold sheet;rw [mul_pow,←pow_mul,Nat.mul_comm s.val d,pow_mul,hω.pow_eq_one,one_pow,one_mul]

theorem distinguished_lower (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(x y:ℂ)(q:Fin d):
    (∏s:Fin d,matter Y (sheet ω s y/sheet ω q x))=matter (powered d Y) (y^d/x^d):=by
  have eq(s:Fin d):sheet ω s y/sheet ω q x=sheet ω s (y/sheet ω q x):=by unfold sheet;ring
  simp only [eq,all_scattering_cycles hω hd,div_pow,forget_sheet hω]

theorem distinguished_upper (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(x y:ℂ)(q:Fin d):
    (∏s:Fin d,matter Y (sheet ω q y/sheet ω s x))=matter (powered d Y) (y^d/x^d):=by
  have eq(s:Fin d):sheet ω q y/sheet ω s x=sheet ω⁻¹ s (sheet ω q y/x):=by
    simp only [sheet,div_eq_mul_inv,mul_inv_rev,inv_pow];ring
  simp only [eq,all_scattering_cycles hω.inv hd,div_pow,forget_sheet hω]

variable {J:Type*}[Fintype J]
def lowRow (k:ℕ)(Y:Flavors)(x y:J→ℂ)(i:J):ℂ:=
  x i^k*∏j:J,matter Y (y j/x i)
def highRow (k:ℕ)(τ:ℂ)(Y:Flavors)(x y:J→ℂ)(j:J):ℂ:=
  τ*(y j^k*∏i:J,matter Y (y j/x i))
def solutions (k:ℕ)(τ:ℂ)(Y:Flavors)(x y:J→ℂ):Prop:=
  (∀i,lowRow k Y x y i=1) ∧ ∀j,highRow k τ Y x y j=1
def configurationRegular (Y:Flavors)(x y:J→ℂ):Prop:=(∀i,x i≠0)∧(∀j,y j≠0)∧∀i j,regular Y (y j/x i)
def spread (ω:ℂ)(x:J→ℂ):J×Fin d→ℂ:=fun p=>sheet ω p.2 (x p.1)
def quotientPoint (d:ℕ)(x:J→ℂ):J→ℂ:=fun i=>x i^d

theorem entire_low_row (hω:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(Y:Flavors)(x y:J→ℂ)(i:J)(s:Fin d):
    lowRow (d*κ) Y (spread ω x) (spread ω y) (i,s)=
      lowRow κ (powered d Y) (quotientPoint d x) (quotientPoint d y) i:=by
  unfold lowRow;rw [Fintype.prod_prod_type];simp only [spread,quotientPoint,pow_mul,forget_sheet hω,
    distinguished_lower hω hd]

theorem entire_high_row (hω:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(τ:ℂ)(Y:Flavors)(x y:J→ℂ)(j:J)(s:Fin d):
    highRow (d*κ) τ Y (spread ω x) (spread ω y) (j,s)=
      highRow κ τ (powered d Y) (quotientPoint d x) (quotientPoint d y) j:=by
  unfold highRow;rw [Fintype.prod_prod_type];simp only [spread,quotientPoint,pow_mul,forget_sheet hω,
    distinguished_upper hω hd]

theorem quotient_bethe_iff (hω:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(τ:ℂ)(Y:Flavors)(x y:J→ℂ):
    solutions (d*κ) τ Y (spread ω x:J×Fin d→ℂ) (spread ω y) ↔
      solutions κ τ (powered d Y) (quotientPoint d x) (quotientPoint d y):=by
  let s:Fin d:=⟨0,hd⟩
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun i=>(entire_low_row hω hd _ _ _ _ i s).symm.trans (a _),
      fun j=>(entire_high_row hω hd _ _ _ _ _ j s).symm.trans (b _)⟩
  · rintro ⟨a,b⟩
    exact ⟨fun p=>(entire_low_row hω hd _ _ _ _ p.1 p.2).trans (a _),
      fun p=>(entire_high_row hω hd _ _ _ _ _ p.1 p.2).trans (b _)⟩

theorem lift_all_reduced_vacua (hω:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(τ:ℂ)(Y:Flavors)(u v:J→ℂ)
    (h:solutions κ τ (powered d Y) u v):
    ∃x y:J→ℂ,quotientPoint d x=u∧quotientPoint d y=v∧
      solutions (d*κ) τ Y (spread ω x:J×Fin d→ℂ) (spread ω y):=by
  choose x hx using fun i=>IsAlgClosed.exists_pow_nat_eq (u i) hd
  choose y hy using fun i=>IsAlgClosed.exists_pow_nat_eq (v i) hd
  have ex:quotientPoint d x=u:=funext hx;have ey:quotientPoint d y=v:=funext hy
  exact ⟨x,y,ex,ey,(quotient_bethe_iff hω hd _ _ _ _ _).mpr (by simpa only [ex,ey] using h)⟩

#print axioms no_hidden_sheet_poles
#print axioms entire_high_row
#print axioms lift_all_reduced_vacua
end AdS4CFT3.Twisted.CyclicSector
