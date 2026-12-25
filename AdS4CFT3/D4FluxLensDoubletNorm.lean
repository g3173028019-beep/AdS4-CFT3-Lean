import AdS4CFT3.D4FluxExtremalKKDoublet
import AdS4CFT3.HarmonicNorm

/-! # Exact L² metric of the extremal monopole/KK occupation modes

Under the actual round probability measure on S⁷/Zₖ the two
coordinate occupations have diagonal Gram matrix. The norm is
6(p−u)!u!/(p+3)!, not a unit factor guessed from matching
characters. Different signed GNO momenta are orthogonal. This
metric is a scalar angular overlap, not an assumed interacting
SCFT two-point coefficient. -/
noncomputable section
namespace AdS4CFT3.D4FluxLensDoubletNorm
open MeasureTheory Gravity ABJM
open scoped ComplexConjugate
open D4FluxExtremalKKDoublet (Mode wave level reverse poly hd ad left right momentum)
open HarmonicNorm (Row multiFact weight Allowed mixedMon overlap mon mixed_gram lensProbability moment)
def row (b:Bool) (p:ℕ) (u:Fin (p+1)):Row:=if b then ![0,0,p-u.val,u.val] else ![p-u.val,u.val,0,0]
def hol (b:Bool) (p:ℕ) (u:Fin (p+1)):Row:=if b then 0 else row b p u
def anti (b:Bool) (p:ℕ) (u:Fin (p+1)):Row:=if b then row b p u else 0
theorem weight_row (b:Bool) (p:ℕ) (u:Fin (p+1)):weight (row b p u)=p := by
  cases b <;>simp [row,weight,Fin.sum_univ_four] <;>omega
theorem weights (b:Bool) (p:ℕ) (u:Fin (p+1)):
    weight (hol b p u)=hd b p ∧ weight (anti b p u)=ad b p := by
  cases b <;>simp [hol,anti,hd,ad,weight_row,show weight (0:Row)=0 by simp [weight]]
theorem allowed (k:ℕ) (m:ℤ) (u:Mode k m):
    Allowed k (hol (reverse m) (level k m) u) (anti (reverse m) (level k m) u) := by
  unfold Allowed;rw [(weights _ _ _).1,(weights _ _ _).2,momentum];exact dvd_mul_right _ _
theorem single_formula (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m):
    wave k m u=mixedMon _ _ (allowed k m u) := by
  funext x;induction x using Quotient.inductionOn with | _ s=>
    change mixedEval (fun i=>s.val i) (poly (reverse m) (level k m) u)=
      overlap (hol (reverse m) (level k m) u) (anti (reverse m) (level k m) u) s
    cases e:reverse m <;>simp [poly,hol,anti,row,left,right,overlap,mon,Fin.prod_univ_four,mixedEval,Complex.star_def]
theorem row_inj (b:Bool) (p:ℕ):Function.Injective (row b p) := by
  intro i j h;apply Fin.ext
  cases b with
  | false=>exact congrFun h 1
  | true=>exact congrFun h 3
def size (p:ℕ) (u:Fin (p+1)):ℝ:=6*(p-u.val).factorial*u.val.factorial/(p+3).factorial
theorem moment_size (b:Bool) (p:ℕ) (u:Fin (p+1)):moment (row b p u)=size p u := by
  rw [moment,weight_row];cases b <;>simp [multiFact,row,Fin.prod_univ_four,size] <;>ring
theorem gram (k:ℕ) [NeZero k] (m:ℤ) (u v:Mode k m):
    (∫x,wave k m u x*conj (wave k m v x) ∂lensProbability k)=if u=v then (size (level k m) u:ℂ) else 0 := by
  rw [single_formula k m u,single_formula k m v,mixed_gram]
  by_cases h:u=v
  · subst v;cases e:reverse m <;>simp [hol,anti,moment_size]
  · cases e:reverse m <;>simp [hol,anti,(row_inj _ _).eq_iff,h,Ne.symm h]
theorem additive (a b:Row):weight (a+b)=weight a+weight b:=by simp [weight,Finset.sum_add_distrib]
theorem charge_orthogonal (k:ℕ) [NeZero k] {m l:ℤ} (neq:m≠l) (u:Mode k m) (v:Mode k l):
    (∫x,wave k m u x*conj (wave k l v x) ∂lensProbability k)=0 := by
  rw [single_formula k m u,single_formula k l v,mixed_gram,if_neg]
  intro e;have H:=congrArg weight e
  rw [additive,additive,(weights _ _ _).1,(weights _ _ _).2,(weights _ _ _).2,(weights _ _ _).1] at H
  have C: (k:ℤ)*m=(k:ℤ)*l:=by rw [←momentum k m,←momentum k l];omega
  exact neq ((mul_left_cancel₀ (show (k:ℤ)≠0 by exact_mod_cast NeZero.ne k)) C)
theorem size_pos (p:ℕ) (u:Fin (p+1)):0<size p u := by unfold size;positivity
end AdS4CFT3.D4FluxLensDoubletNorm
#print axioms AdS4CFT3.D4FluxLensDoubletNorm.gram
#print axioms AdS4CFT3.D4FluxLensDoubletNorm.charge_orthogonal
