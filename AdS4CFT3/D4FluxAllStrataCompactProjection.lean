import AdS4CFT3.D4FluxAllStrataRegularOperators

/-! # The full residual compact gauge projector, without a factorization ansatz

The tensor-product multiplicity formula is valid for an honest
joint polynomial with the complete product-unitary transformation
law, not merely for wavefunctions already given in a factored basis.
Fixing arbitrary other blocks preserves polynomial regularity, and
turning on one color gauge transformation at a time recovers the
independent sector conditions. In the opposite direction these
conditions recombine into the simultaneous determinant character. -/
noncomputable section
namespace AdS4CFT3.D4FluxAllStrataCompactProjection
open MvPolynomial
open ABJM (UN bifundamental)
open D4FluxGNOStackBifundamental (character)
open D4FluxTwoFlavorColorLaw (P Ind inputs first second packs val law)
open D4FluxAllStrataDressingSpace (Blocks Fields Labels sector dictionary)
open D4FluxAllStrataRegularOperators (Vars Ring entries regular exact_normal_form)
open D4FluxIndependentBlockSeparation (Field tabulate)
abbrev Group (n:ℕ):=UN n×UN n
def transform {n:ℕ} (g:Group n) (x:Field n):Field n:=inputs (bifundamental g (first x)) (bifundamental g (second x))
@[reducible] def Gauges:Blocks→Type
  | []=>Unit
  | a::t=>Group a.1×Gauges t
def identity:(t:Blocks)→Gauges t
  | []=>()
  | _::t=>((1,1),identity t)
def act:(t:Blocks)→Gauges t→Fields t→Fields t
  | [],_,x=>x
  | _::t,g,x=>(transform g.1 x.1,act t g.2 x.2)
def phase:(t:Blocks)→Gauges t→ℂ
  | [],_=>1
  | a::t,g=>(character g.1.1 g.1.2)^a.2*phase t g.2
theorem first_inputs {n:ℕ} (A B:ABJM.ColorMatrix n):first (inputs A B)=A:=by ext i j;rfl
theorem second_inputs {n:ℕ} (A B:ABJM.ColorMatrix n):second (inputs A B)=B:=by ext i j;rfl
theorem neutral {n:ℕ} (x:Field n):transform (1,1) x=x := by simp [transform,bifundamental,packs]
theorem id_action (t:Blocks) (x:Fields t):act t (identity t) x=x := by
  induction t with
  | nil=>rfl
  | cons a t ih=>rcases x with ⟨u,v⟩;simp [identity,act,neutral,ih] <;>rfl
theorem id_phase (t:Blocks):phase t (identity t)=1 := by
  induction t with
  | nil=>rfl
  | cons a t ih=>simp [identity,phase,character,ih]
def covariant (t:Blocks) (f:Fields t→ℂ):Prop:=∀g x,f (act t g x)=phase t g*f x
theorem head_law {n p:ℕ} (F:D4FluxAnyRankWeylCoefficientSpace.space n p) (g:Group n) (x:Field n):
    tabulate n p F (transform g x)=character g.1 g.2^p*tabulate n p F x := by
  simpa [tabulate,transform,val,packs] using F.property g.1 g.2 (first x) (second x)
theorem all {t:Blocks} {f:Fields t→ℂ} (H:f∈sector t):covariant t f := by
  induction t with
  | nil=>intro g x;simp [act,phase]
  | cons a t ih=>
    intro g x;rcases g with ⟨g,h⟩;rcases x with ⟨u,v⟩
    obtain ⟨F,eq⟩:=H.1 (act t h v)
    calc f (act (a::t) (g,h) (u,v))=tabulate a.1 a.2 F (transform g u):=(congrFun eq _).symm
         _=character g.1 g.2^a.2*f (u,act t h v):=by rw [head_law,congrFun eq u]
         _=phase (a::t) (g,h)*f (u,v):=by
           have E:f (u,act t h v)=phase t h*f (u,v):=ih (H.2 u) h v
           exact (congrArg (character g.1 g.2^a.2*·) E).trans (mul_assoc _ _ _).symm
def rightSlice {a:ℕ×ℕ} {t:Blocks} (F:Ring (a::t)) (y:Fields t):P a.1:=
  eval₂Hom C (Sum.elim X (fun i=>C (entries t y i))) F
def leftSlice {a:ℕ×ℕ} {t:Blocks} (F:Ring (a::t)) (x:Field a.1):Ring t:=
  eval₂Hom C (Sum.elim (fun i=>C (x i)) X) F
theorem eval_right {a:ℕ×ℕ} {t:Blocks} (F:Ring (a::t)) (x:Field a.1) (y:Fields t):
    eval x (rightSlice F y)=eval (entries (a::t) (x,y)) F := by
  change eval x (eval₂Hom C (Sum.elim X (fun i=>C (entries t y i))) F)=eval (Sum.elim x (entries t y)) F
  rw [map_eval₂Hom];congr 2
  · ext;simp
  · funext i;cases i <;>simp
theorem eval_left {a:ℕ×ℕ} {t:Blocks} (F:Ring (a::t)) (x:Field a.1) (y:Fields t):
    eval (entries t y) (leftSlice F x)=eval (entries (a::t) (x,y)) F := by
  change eval (entries t y) (eval₂Hom C (Sum.elim (fun i=>C (x i)) X) F)=eval (Sum.elim x (entries t y)) F
  rw [map_eval₂Hom];congr 2
  · ext;simp
  · funext i;cases i <;>simp
theorem iff_joint (t:Blocks) (F:Ring t):
    covariant t (fun z=>eval (entries t z) F) ↔ (fun z=>eval (entries t z) F)∈sector t := by
  refine ⟨?_,fun h=>all h⟩
  induction t with
  | nil=>intro _;exact Submodule.mem_top
  | cons a t ih=>
    intro H;constructor
    · intro y
      have A:law a.2 (rightSlice F y):=by
        intro U V A B
        have eq:=H ((U,V),identity t) (inputs A B,y)
        change eval (entries (a::t) (transform (U,V) (inputs A B),act t (identity t) y)) F=
          character U V^a.2*phase t (identity t)*_ at eq
        rw [id_action,id_phase,mul_one] at eq
        simpa only [val,eval_right,transform,first_inputs,second_inputs] using eq
      exact ⟨⟨rightSlice F y,A⟩,funext (fun x=>eval_right F x y)⟩
    · intro x
      have A:covariant t (fun y=>eval (entries t y) (leftSlice F x)):=by
        intro g y;change eval (entries t (act t g y)) (leftSlice F x)=phase t g*eval (entries t y) (leftSlice F x);rw [eval_left,eval_left]
        have eq:=H (((1,1),g):Gauges (a::t)) (x,y)
        simpa [act,phase,neutral,character] using eq
      have E:(fun y=>eval (entries t y) (leftSlice F x))=fun y=>eval (entries (a::t) (x,y)) F:=funext (eval_left F x)
      rw [←E];exact ih _ A
theorem classification (t:Blocks) (F:Ring t):
    covariant t (fun z=>eval (entries t z) F) ↔ ∃!q:Labels t→ℂ,regular t q=F :=
  (iff_joint t F).trans (exact_normal_form t F)
end AdS4CFT3.D4FluxAllStrataCompactProjection
#print axioms AdS4CFT3.D4FluxAllStrataCompactProjection.classification
