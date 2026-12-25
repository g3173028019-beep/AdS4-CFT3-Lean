import AdS4CFT3.PlanarDyonicDuality
/-! # Maxwell and Bianchi equations are interchanged by the actual electromagnetic rotation
These are derivatives of the fields at the same coordinate point: neither
constitutive response nor a conductivity Möbius transform is postulated. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon
open Complex
abbrev X:=I4→ℝ
abbrev Field:=X→Pair
def part(a:I4)(G:X→ℂ)(x:X):=deriv (fun t=>G (Function.update x a t)) (x a)
def Max(P:Field)(x:X)(i:I4):=∑a:I4,part a (fun p=>entry (P p).J a i) x
def Bianchi(P:Field)(x:X)(i:I4):=∑a:I4,part a (fun p=>entry (swap (P p).F) a i) x
def transformed(c s:ℂ)(P:Field):Field:=fun x=>rotate c s (P x)
structure Smooth(P:Field)(x:X):Prop where
  flux:∀a i,DifferentiableAt ℝ (fun t=>entry (P (Function.update x a t)).J a i) (x a)
  form:∀a i,DifferentiableAt ℝ (fun t=>entry (swap (P (Function.update x a t)).F) a i) (x a)
lemma star_lin(c s:ℂ)(p q:Two):swap (lin c s p q)=lin c s (swap p) (swap q):=rfl
lemma star_star(p:Two):swap (swap p)=p:=rfl
lemma differential(c s:ℂ)(P:Field)(x:X)(h:Smooth P x)(i:I4):
    Max (transformed c s P) x i=c*Max P x i+s*Bianchi P x i ∧
    Bianchi (transformed c s P) x i=c*Bianchi P x i-s*Max P x i:=by
  constructor
  · unfold Max Bianchi;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro a _
    unfold part transformed rotate;simp_rw [entry_lin]
    exact (((h.flux a i).hasDerivAt.const_mul c).fun_add ((h.form a i).hasDerivAt.const_mul s)).deriv
  · unfold Max Bianchi;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro a _
    unfold part transformed rotate;simp_rw [star_lin,star_star,entry_lin]
    have d:=(((h.form a i).hasDerivAt.const_mul c).fun_add ((h.flux a i).hasDerivAt.const_mul (-s))).deriv
    rw [d];ring
theorem rotated_solution {c s:ℂ}(angle:c^2+s^2=1)(P:Field)(x:X)(h:Smooth P x)
    (m:∀i,Max P x i=0)(b:∀i,Bianchi P x i=0):
    (∀i,Max (transformed c s P) x i=0 ∧ Bianchi (transformed c s P) x i=0) ∧
    (∀i j,stress (transformed c s P x) i j=stress (P x) i j):=by
  refine ⟨fun i=>?_,fun i j=>unchanged angle _ i j⟩
  simpa only [m,b,mul_zero,add_zero,sub_zero] using differential c s P x h i
end AdS4CFT3.Planar.Dyon
