import AdS4CFT3.D4FluxBareCasimirMatching

/-! # A sharp color potential for the ordinary S²×S¹ ABJM index

For matched GNO data of either sign, attach to each color at either
node its magnetic sign. The corresponding holonomy charge is a
linear lower bound on the localized degree of every *actual* matter
or vector letter, including fermions and derivative shells.
Strictness excludes all flux-changing gauge roots even at a
positive/negative interface. This strengthened signed bound works
when the total topological charge vanishes and the naive center
charge estimate would give no information. Gradings below are four
times the physical index exponent to avoid fractional arithmetic. -/
namespace AdS4CFT3.D4FluxAllRankIndexLetterBound
def sign (a:ℤ):ℤ:=if 0<a then 1 else if a<0 then -1 else 0
def orientation (rev:Bool):ℤ:=if rev then -1 else 1
theorem bounds (a:ℤ):-1≤sign a ∧ sign a≤1 := by unfold sign;split_ifs <;>omega
theorem calibrated (a:ℤ):sign a*a=|a| := by
  rcases lt_trichotomy a 0 with h|h|h
  · simp [sign,h,not_lt_of_gt h,abs_of_neg h]
  · simp [h,sign]
  · simp [sign,h,abs_of_pos h]
def matterDegree (a b:ℤ) (fermion:Bool) (shell:ℕ):ℤ:=2+4*|a-b|+4*fermion.toNat+8*shell
def matterScore (a b:ℤ) (rev:Bool):ℤ:=orientation rev*(sign a+sign b)
def scalarGround (a b:ℤ) (rev fermion:Bool) (shell:ℕ):Prop:=
  a=b ∧ fermion=false ∧ shell=0 ∧ ((0<a ∧ rev=false) ∨ (a<0 ∧ rev=true))
theorem matter_bound (a b:ℤ) (rev fermion:Bool) (shell:ℕ):
    matterScore a b rev≤matterDegree a b fermion shell := by
  have h:=bounds a;have j:=bounds b;have z:=abs_nonneg (a-b)
  cases rev <;>cases fermion <;>simp [matterScore,matterDegree,orientation] <;>omega
theorem matter_equal (a b:ℤ) (rev fermion:Bool) (shell:ℕ):
    matterDegree a b fermion shell=matterScore a b rev ↔ scalarGround a b rev fermion shell := by
  by_cases eq:a=b
  · subst b
    rcases lt_trichotomy a 0 with h|h|h
    · cases rev <;>cases fermion <;>simp [matterDegree,matterScore,orientation,sign,scalarGround,h,not_lt_of_gt h] <;>omega
    · subst a;cases rev <;>cases fermion <;>simp [matterDegree,matterScore,orientation,sign,scalarGround] <;>omega
    · cases rev <;>cases fermion <;>simp [matterDegree,matterScore,orientation,sign,scalarGround,h,not_lt_of_gt h] <;>omega
  · have z:=abs_pos.mpr (sub_ne_zero.mpr eq);have h:=bounds a;have j:=bounds b
    cases rev <;>cases fermion <;>simp [matterScore,matterDegree,scalarGround,eq,orientation] <;>omega
def vectorDegree (a b:ℤ):ℤ:=4*|a-b|
def vectorScore (a b:ℤ):ℤ:=sign a-sign b
theorem vector_bound (a b:ℤ):vectorScore a b≤vectorDegree a b := by
  by_cases q:a=b
  · simp [q,vectorDegree,vectorScore]
  · have h:=abs_pos.mpr (sub_ne_zero.mpr q);have i:=bounds a;have j:=bounds b
    unfold vectorScore vectorDegree;omega
theorem vector_equal (a b:ℤ):vectorDegree a b=vectorScore a b ↔ a=b := by
  by_cases q:a=b
  · simp [q,vectorDegree,vectorScore]
  · have h:=abs_pos.mpr (sub_ne_zero.mpr q);have i:=bounds a;have j:=bounds b
    unfold vectorScore vectorDegree;omega
inductive Mode (N:ℕ)
  | matter (i j:Fin N) (reverse fermion:Bool) (shell:ℕ) (flavor:Fin 2)
  | vector (node:Bool) (i j:Fin N)
  deriving DecidableEq
def degree {N:ℕ} (m:Fin N→ℤ):Mode N→ℤ
  | .matter i j _ f t _=>matterDegree (m i) (m j) f t
  | .vector _ i j=>vectorDegree (m i) (m j)
def score {N:ℕ} (m:Fin N→ℤ):Mode N→ℤ
  | .matter i j r _ _ _=>matterScore (m i) (m j) r
  | .vector _ i j=>vectorScore (m i) (m j)
def pure {N:ℕ} (m:Fin N→ℤ):Mode N→Prop
  | .matter i j r f t _=>scalarGround (m i) (m j) r f t
  | .vector _ i j=>m i=m j
theorem estimate {N:ℕ} (m:Fin N→ℤ) (x:Mode N):score m x≤degree m x := by
  cases x with
  | matter i j r f t _=>exact matter_bound _ _ _ _ _
  | vector _ i j=>exact vector_bound _ _
theorem sharp {N:ℕ} (m:Fin N→ℤ) (x:Mode N):degree m x=score m x ↔ pure m x := by
  cases x with
  | matter i j r f t _=>exact matter_equal _ _ _ _ _
  | vector _ i j=>exact vector_equal _ _
end AdS4CFT3.D4FluxAllRankIndexLetterBound
#print axioms AdS4CFT3.D4FluxAllRankIndexLetterBound.sharp
