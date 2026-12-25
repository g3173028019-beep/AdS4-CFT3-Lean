import AdS4CFT3.MellinOddKKConnectedMomentCircuit
import AdS4CFT3.MellinOddKKConnectedRadialNormalization
/-!
# Exact charge arithmetic for the two Gamma consistency determinants

The first determinant compares connected orders one, two and three.
The second never uses the mean and is therefore invariant as a zero
test under translation. Exact rational charge computations are valid
for physical entries by scalar extension of the ordinary logarithmic
moment recursion; no probability model for OPE weights is assumed.
-/
namespace AdS4CFT3.MellinOddKKFiniteGammaArithmetic
open MellinOddKKConnectedMomentCircuit (conn terms expression monomial)
open MellinOddKKConnectedRadialNormalization (raw)
def k1 (m:ℕ→ℚ):ℚ := m 1
def k2 (m:ℕ→ℚ):ℚ := m 2-k1 m*m 1
def k3 (m:ℕ→ℚ):ℚ := m 3-k1 m*m 2-2*k2 m*m 1
def k4 (m:ℕ→ℚ):ℚ := m 4-k1 m*m 3-3*k2 m*m 2-3*k3 m*m 1
def cumul (m:ℕ→ℚ) : ℕ→ℚ | 1=>k1 m | 2=>k2 m | 3=>k3 m | 4=>k4 m | _=>0
def rawAt (p:ℚ) (l:ℕ) : ℕ→ℚ := fun k=>raw p k l
def finiteDisc (r l:ℕ) (p:ℚ) : ℚ :=
  let m:=rawAt p l
  if r=3 then k1 m*k3 m-2*(k2 m)^2 else 2*k2 m*k4 m-3*(k3 m)^2

theorem cast_cumul (m:ℕ→ℚ) {k:ℕ} (a:1≤k) (b:k≤4) :
    (cumul m k:ℝ)=conn k (fun q=>(m q:ℝ)) := by
  interval_cases k <;> norm_num [cumul,k1,k2,k3,k4,conn,terms,expression,monomial] <;> ring

/-- A Horner form centred at the last sign threshold. Only positivity
of the argument and of the coefficient vector is needed thereafter. -/
def horner : List ℤ→ℚ→ℚ
  | [],_=>0
  | a::s,x=>(a:ℚ)+x*horner s x

theorem horner_nonnegative {s:List ℤ} {x:ℚ} (hx:0≤x) (h:s.all (fun a=>decide (0≤a))=true) :
    0≤horner s x := by
  induction s with
  | nil=>simp [horner]
  | cons a s ih=>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (ih h.2))
theorem horner_positive {a:ℤ} {s:List ℤ} {x:ℚ} (hx:0≤x) (ha:0<a)
    (h:s.all (fun z=>decide (0≤z))=true) : 0<horner (a::s) x :=
  add_pos_of_pos_of_nonneg (by exact_mod_cast ha) (mul_nonneg hx (horner_nonnegative hx h))
#print axioms cast_cumul
end AdS4CFT3.MellinOddKKFiniteGammaArithmetic
