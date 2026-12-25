import AdS4CFT3.DiskBlackBraneOpticalHeightGap

/-!
# Signed optical height cost of arbitrarily many ordered folds

A separating surface seen along an upward vertical ray has odd local
degree one: sheets appear with alternating orientation as height
increases. The signed sum of individual supporting-plane gaps need not
be a sum of positive terms. Its nonnegativity follows from the actual
single-valley structure of the optical warp gap, by peeling adjacent
pairs below or above the reference height. No uniform sheet-count bound
and no smallness of the folds are used.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

inductive SheetStack (X : Type*) where
  | single (x : X)
  | prepend (x y : X) (tail : SheetStack X)

namespace SheetStack
variable {X : Type*}

def first : SheetStack X→X
  | .single x => x
  | .prepend x _ _ => x

def all (P : X→Prop) : SheetStack X→Prop
  | .single x => P x
  | .prepend x y t => P x ∧ P y ∧ all P t

def ordered (z : X→ℝ) : SheetStack X→Prop
  | .single _ => True
  | .prepend x y t => z x≤z y ∧ z y≤z (first t) ∧ ordered z t

def signed (f : X→ℝ) : SheetStack X→ℝ
  | .single x => f x
  | .prepend x y t => f x-f y+signed f t

def unsigned (f : X→ℝ) : SheetStack X→ℝ
  | .single x => f x
  | .prepend x y t => f x+f y+unsigned f t

theorem first_all {P : X→Prop} {t : SheetStack X} (h : all P t) : P (first t) := by
  cases t with | single _ => exact h | prepend _ _ _ => exact h.1

theorem all_mono {t : SheetStack X} {P Q : X→Prop} (H : all P t) (f : ∀x,P x→Q x) : all Q t := by
  induction t with
  | single x => exact f x H
  | prepend x y t K => exact ⟨f x H.1,f y H.2.1,K H.2.2⟩

theorem signed_add (t : SheetStack X) (f g : X→ℝ) : signed (fun x=>f x+g x) t=signed f t+signed g t := by
  induction t with
  | single _ => rfl
  | prepend x y t K => simp only [signed,K]; ring

theorem signed_sub (t : SheetStack X) (f g : X→ℝ) : signed (fun x=>f x-g x) t=signed f t-signed g t := by
  induction t with
  | single _ => rfl
  | prepend x y t K => simp only [signed,K]; ring

theorem signed_scale (t : SheetStack X) (a : ℝ) (f : X→ℝ) :
    signed (fun x=>a*f x) t=a*signed f t := by
  induction t with
  | single _ => rfl
  | prepend x y t K => simp only [signed,K]; ring

theorem signed_const (t : SheetStack X) (c : ℝ) : signed (fun _=>c) t=c := by
  induction t with | single _ => rfl | prepend x y t K => simp [signed,K]

theorem abs_comparison {t : SheetStack X} {A F : X→ℝ} (H : all (fun x=>|F x|≤A x) t) :
    |signed F t|≤unsigned A t := by
  induction t with
  | single x => exact H
  | prepend x y t K =>
    have P := abs_add_le (F x-F y) (signed F t)
    have Q := abs_sub (F x) (F y)
    change |F x-F y+signed F t|≤A x+A y+unsigned A t
    linarith only [P,Q,H.1,H.2.1,K H.2.2]

private theorem increasing_tail {z f : X→ℝ} {t : SheetStack X} {h : ℝ} (ord : ordered z t)
    (ex : all (fun x=>0≤f x) t) (up : ∀a b, h≤z a → z a≤z b → f a≤f b)
    (H : h≤z (first t)) : f (first t)≤signed f t := by
  induction t with
  | single x => exact le_rfl
  | prepend x y t K =>
    have hy : h≤z y := H.trans ord.1
    have W := K ord.2.2 ex.2.2 (hy.trans ord.2.1)
    have V := up y t.first hy ord.2.1
    change f x≤f x-f y+signed f t; linarith only [W,V]

theorem valley_signed_nonneg {z f : X→ℝ} {t : SheetStack X} {h : ℝ} (ord : ordered z t)
    (ex : all (fun x=>0≤f x) t) (down : ∀a b,z a≤z b → z b≤h → f b≤f a)
    (up : ∀a b,h≤z a → z a≤z b → f a≤f b) : 0≤signed f t := by
  induction t with
  | single x => exact ex
  | prepend x y t K =>
    change 0≤f x-f y+signed f t
    rcases le_total (z y) h with small|large
    · exact add_nonneg (sub_nonneg.mpr (down x y ord.1 small)) (K ord.2.2 ex.2.2)
    · have W := increasing_tail ord.2.2 ex.2.2 up (large.trans ord.2.1)
      have U := up y (first t) large ord.2.1
      linarith only [W,U,ex.1]

end SheetStack
end AdS4CFT3.DiskThermal.BlackBrane
