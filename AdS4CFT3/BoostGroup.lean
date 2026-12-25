import AdS4CFT3.BoostUnitary

/-! # Global rapidity by exact subdivision
A locally multiplicative family on a real interval has a unique extension to
the full additive real line. Common subdivisions are used explicitly, so no
choice of a logarithm, a closure, or a full group action is assumed. -/
namespace AdS4CFT3.BoostGroup
open HilbertPackets BoostUnitary
noncomputable section

structure Germ (G : Type*) [Group G] where
  val : (t : ℝ) → small t → G
  zero : val 0 small_zero=1
  add : ∀ {s t : ℝ} (hs : small s) (ht : small t) (hst : small (s+t)),val s hs*val t ht=val (s+t) hst

namespace Germ
variable {G : Type*} [Group G] (g : Germ G)

theorem congr_val {s t : ℝ} (he : s=t) (hs : small s) (ht : small t) : g.val s hs=g.val t ht := by
  subst t;rfl

def count (t : ℝ) := ⌈2*|t|⌉₊+1
theorem count_pos (t : ℝ) : 0<count t := Nat.succ_pos _

theorem valid {t : ℝ} {m : ℕ} (hm : count t≤m) : small (t/m) := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast lt_of_lt_of_le (count_pos t) hm
  have hc : 2*|t|≤(⌈2*|t|⌉₊:ℝ) := Nat.le_ceil _
  have hm'' : (⌈2*|t|⌉₊:ℝ)+1≤m := by exact_mod_cast hm
  change 2*|t/(m:ℝ)|<1
  rw [abs_div,abs_of_pos hm',←mul_div_assoc,div_lt_iff₀ hm'];linarith

theorem frac_small {s : ℝ} (hs : small s) {m j : ℕ} (hm : 0<m) (hj : j≤m) :
    small ((j:ℝ)*(s/m)) := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hj' : (j:ℝ)≤m := by exact_mod_cast hj
  change 2*|((j:ℝ)*(s/m))|<1
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_div,abs_of_pos hm']
  have hle : (j:ℝ)*(|s|/m)≤|s| := by
    rw [←mul_div_assoc,div_le_iff₀ hm'];nlinarith only [mul_le_mul_of_nonneg_right hj' (abs_nonneg s)]
  change 2*|s|<1 at hs;linarith

theorem frac_one {s : ℝ} (hs : small s) {m : ℕ} (hm : 0<m) : small (s/m) := by
  simpa using frac_small hs hm (j:=1) hm

theorem frac_pow {s : ℝ} (hs : small s) (m : ℕ) (hm : 0<m) (j : ℕ) (hj : j≤m) :
    g.val (s/m) (frac_one hs hm)^j=g.val ((j:ℝ)*(s/m)) (frac_small hs hm hj) := by
  induction j with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul,g.zero]
  | succ j ih =>
    have hj' : j≤m := by omega
    rw [pow_succ,ih hj',g.add (frac_small hs hm hj') (frac_one hs hm) (by
      have h:=frac_small hs hm hj
      simpa only [Nat.cast_succ,add_mul,one_mul] using h)]
    apply g.congr_val;push_cast;ring

theorem subdivide {s : ℝ} (hs : small s) (m : ℕ) (hm : 0<m) :
    g.val (s/m) (frac_one hs hm)^m=g.val s hs := by
  rw [g.frac_pow hs m hm m (le_refl _)]
  apply g.congr_val
  field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne']

/-- Two admissible subdivisions give literally the same group element. -/
theorem independent (s : ℝ) {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (hms : small (s/m)) (hns : small (s/n)) :
    g.val (s/m) hms^m=g.val (s/n) hns^n := by
  have he : s/m/n=s/n/m := by ring
  let u := g.val (s/m/n) (frac_one hms hn)
  have hm' : u^n=g.val (s/m) hms := g.subdivide hms n hn
  have hn' : u^m=g.val (s/n) hns := by
    dsimp only [u];rw [g.congr_val he _ (frac_one hns hm)];exact g.subdivide hns m hm
  rw [←hm',←hn',←pow_mul,←pow_mul,mul_comm]

def run (t : ℝ) : G := g.val (t/count t) (valid (le_refl _))^(count t)
theorem run_eq (t : ℝ) {m : ℕ} (hm : 0<m) (ht : small (t/m)) :
    g.run t=g.val (t/m) ht^m := g.independent t (count_pos t) hm _ _
theorem run_small {t : ℝ} (ht : small t) : g.run t=g.val t ht := g.subdivide ht _ (count_pos t)
theorem run_zero : g.run 0=1 := (g.run_small small_zero).trans g.zero

theorem run_add (s t : ℝ) : g.run (s+t)=g.run s*g.run t := by
  let m := max (max (count s) (count t)) (count (s+t))
  have hms : count s≤m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmt : count t≤m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmst : count (s+t)≤m := le_max_right _ _
  have hm := (count_pos s).trans_le hms
  have hs := valid hms
  have ht := valid hmt
  have hst := valid hmst
  have hu : small (s/m+t/m) := by simpa only [add_div] using hst
  have huv : g.val (s/m) hs*g.val (t/m) ht=g.val ((s+t)/m) hst :=
    (g.add hs ht hu).trans (g.congr_val (add_div ..).symm _ _)
  have hC : Commute (g.val (s/m) hs) (g.val (t/m) ht) := by
    change _=_
    rw [huv,g.add ht hs (by simpa [add_comm] using hu)]
    apply g.congr_val;ring
  rw [g.run_eq _ hm hst,g.run_eq _ hm hs,g.run_eq _ hm ht,←huv,hC.mul_pow]
end Germ

def localFamily (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) : Germ (H d ≃ₗᵢ[ℂ] H d) where
  val t ht := unitary d i ha ht
  zero := by ext x;exact local_zero d i ha x
  add hs ht hst := by ext x;exact local_add d i ha hs ht hst x

def boost (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (t : ℝ) : H d ≃ₗᵢ[ℂ] H d :=
  (localFamily d i ha).run t

theorem boost_zero (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) :
    boost d i ha 0=1 := (localFamily d i ha).run_zero
theorem boost_add (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (s t : ℝ) :
    boost d i ha (s+t)=boost d i ha s*boost d i ha t := (localFamily d i ha).run_add _ _
theorem boost_core (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {t : ℝ} (ht : small t) (p : Boundary d) :
    boost d i ha t (↑p:H d)=E d i a t p := by
  rw [boost,Germ.run_small _ ht];exact local_core d i ha ht p

#print axioms boost_add
#print axioms boost_core
end
end AdS4CFT3.BoostGroup
