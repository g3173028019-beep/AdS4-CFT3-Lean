import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Solid spherical harmonics in weight coordinates
Let u=x+iy, v=x-iy and w=z.  For m≥0, homog. degree l, a weight m
polynomial is supported on u^(m+j) v^j w^(l-m-2j).
The Laplacian in these coordinates is 4∂ᵤ∂ᵥ+∂𝓌².  We first prove
the exact monomial derivatives and recurrence, then construct actual
harmonic polynomials rather than postulating a multiplet count.
-/
namespace AdS4CFT3.SphericalHarmonics
open MvPolynomial Finsupp
noncomputable section

abbrev P := MvPolynomial (Fin 3) ℝ

def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
    single 0 a + single 1 b + single 2 c

def mono (a b c : ℕ) (r : ℝ) : P := monomial (exp3 a b c) r

theorem exp3_apply0 (a b c : ℕ) : exp3 a b c 0 = a := by simp [exp3]
theorem exp3_apply1 (a b c : ℕ) : exp3 a b c 1 = b := by simp [exp3]
theorem exp3_apply2 (a b c : ℕ) : exp3 a b c 2 = c := by simp [exp3]

theorem pderiv_u (a b c : ℕ) (r : ℝ) :
    pderiv 0 (mono a b c r) = mono (a-1) b c (r*a) := by
  unfold mono
  rw [pderiv_monomial, exp3_apply0]
  have h : exp3 a b c - single 0 1 = exp3 (a-1) b c := by
    ext j
    fin_cases j <;> simp [exp3, Finsupp.tsub_apply]
  rw [h]

theorem pderiv_v (a b c : ℕ) (r : ℝ) :
    pderiv 1 (mono a b c r) = mono a (b-1) c (r*b) := by
  unfold mono
  rw [pderiv_monomial, exp3_apply1]
  have h : exp3 a b c - single 1 1 = exp3 a (b-1) c := by
    ext j
    fin_cases j <;> simp [exp3, Finsupp.tsub_apply]
  rw [h]

theorem pderiv_w (a b c : ℕ) (r : ℝ) :
    pderiv 2 (mono a b c r) = mono a b (c-1) (r*c) := by
  unfold mono
  rw [pderiv_monomial, exp3_apply2]
  have h : exp3 a b c - single 2 1 = exp3 a b (c-1) := by
    ext j
    fin_cases j <;> simp [exp3, Finsupp.tsub_apply]
  rw [h]

def laplace (p : P) : P :=
    4 • pderiv 0 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

theorem laplace_mono (a b c : ℕ) (r : ℝ) :
    laplace (mono a b c r) =
      4 • mono (a-1) (b-1) c (r*b*a) +
      mono a b (c-1-1) (r*c*(↑(c-1):ℝ)) := by
  rw [laplace, pderiv_v, pderiv_u, pderiv_w, pderiv_w]


theorem laplace_add (p q : P) : laplace (p+q) = laplace p + laplace q := by
  simp [laplace, map_add, smul_add, add_assoc, add_left_comm, add_comm]

def weightCoeff (m d : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => -(↑(d-2*j):ℝ)*↑(d-2*j-1)*weightCoeff m d j /
      (4*(j+1)*(m+j+1))

def partialHarmonic (m d : ℕ) : ℕ → P
  | 0 => mono m 0 d 1
  | j+1 => partialHarmonic m d j +
      mono (m+j+1) (j+1) (d-2*(j+1)) (weightCoeff m d (j+1))

def residualTerm (m d j : ℕ) : P :=
    mono (m+j) j (d-2*j-1-1)
      (weightCoeff m d j * ↑(d-2*j) * ↑(d-2*j-1))

theorem mono_zero (a b c : ℕ) : mono a b c 0 = 0 := by simp [mono]
theorem mono_add (a b c : ℕ) (r s : ℝ) :
    mono a b c r + mono a b c s = mono a b c (r+s) := by
  unfold mono
  exact (map_add (monomial _) _ _).symm

theorem mono_four (a b c : ℕ) (r : ℝ) :
    4 • mono a b c r = mono a b c (4*r) := by
  unfold mono
  rw [smul_monomial]
  norm_num [nsmul_eq_mul]

theorem laplace_partialHarmonic (m d j : ℕ) :
    laplace (partialHarmonic m d j) = residualTerm m d j := by
  induction j with
  | zero =>
    rw [partialHarmonic, laplace_mono]
    simp [residualTerm, weightCoeff, mono_zero]
  | succ j ih =>
    rw [partialHarmonic, laplace_add, ih, laplace_mono, residualTerm]
    rw [mono_four]
    have hexp : d - 2*j - 1 - 1 = d-2*(j+1) := by omega
    have hidx : m+j+1-1 = m+j := by omega
    simp only [Nat.add_sub_cancel, hidx]
    rw [hexp, ← add_assoc, mono_add]
    have hc : weightCoeff m d j * ↑(d-2*j) * ↑(d-2*j-1) +
        4 * (weightCoeff m d (j+1) * ↑(j+1) * ↑(m+j+1)) = 0 := by
      rw [weightCoeff]
      push_cast
      have hj : (j:ℝ)+1 ≠ 0 := by positivity
      have hm : (m:ℝ)+j+1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hc, mono_zero, zero_add]
    rfl

def harmonic (m d : ℕ) : P := partialHarmonic m d (d/2)

theorem harmonic_laplace_zero (m d : ℕ) : laplace (harmonic m d) = 0 := by
  rw [harmonic, laplace_partialHarmonic, residualTerm]
  have hz : d-2*(d/2)-1 = 0 := by omega
  rw [hz]
  simp [mono_zero]


theorem partial_leading_coeff (m d j : ℕ) :
    (partialHarmonic m d j).coeff (exp3 m 0 d) = 1 := by
  induction j with
  | zero => simp [partialHarmonic, mono]
  | succ j ih =>
    rw [partialHarmonic, MvPolynomial.coeff_add, ih, mono, MvPolynomial.coeff_monomial]
    have h : exp3 m 0 d ≠ exp3 (m+j+1) (j+1) (d-2*(j+1)) := by
      intro he
      have h1 := congrArg (fun e : Fin 3 →₀ ℕ => e 1) he
      rw [exp3_apply1,exp3_apply1] at h1
      omega
    simp [h]

theorem partial_weight_support (m d j : ℕ) (hj : 2*j ≤ d)
    (n : Fin 3 →₀ ℕ) (hn : (partialHarmonic m d j).coeff n ≠ 0) :
    n 0+n 1+n 2 = m+d ∧ n 0 = m+n 1 := by
  induction j with
  | zero =>
    rw [partialHarmonic, mono, MvPolynomial.coeff_monomial] at hn
    by_cases h : n = exp3 m 0 d
    · subst n; simp [exp3_apply0, exp3_apply1, exp3_apply2]
    · simp [h] at hn
  | succ j ih =>
    rw [partialHarmonic, MvPolynomial.coeff_add] at hn
    by_cases h : (partialHarmonic m d j).coeff n ≠ 0
    · exact ih (by omega) h
    · have hnew : (mono (m+j+1) (j+1) (d-2*(j+1))
          (weightCoeff m d (j+1))).coeff n ≠ 0 := by
        simp only [not_ne_iff] at h
        simpa [h] using hn
      rw [mono, MvPolynomial.coeff_monomial] at hnew
      have he : n = exp3 (m+j+1) (j+1) (d-2*(j+1)) := by
        by_contra hh
        simp [hh] at hnew
      subst n
      simp only [exp3_apply0, exp3_apply1, exp3_apply2]
      omega

theorem harmonic_nonzero_and_weight (m d : ℕ) :
    (harmonic m d).coeff (exp3 m 0 d) = 1 ∧
      laplace (harmonic m d) = 0 ∧
      ∀ n : Fin 3 →₀ ℕ, (harmonic m d).coeff n ≠ 0 →
        n 0+n 1+n 2 = m+d ∧ n 0 = m+n 1 := by
  refine ⟨partial_leading_coeff _ _ _, harmonic_laplace_zero _ _, ?_⟩
  intro n hn
  exact partial_weight_support m d (d/2) (by omega) n hn


def uvSwap : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

theorem uvSwap_vals : uvSwap 0 = 1 ∧ uvSwap 1 = 0 ∧ uvSwap 2 = 2 := by decide

theorem laplace_rename_swap (p : P) :
    laplace (rename uvSwap p) = rename uvSwap (laplace p) := by
  unfold laplace
  have h01 := pderiv_rename (R := ℝ) uvSwap.injective 0 p
  have h10 := pderiv_rename (R := ℝ) uvSwap.injective 1 (pderiv 0 p)
  have h22 := pderiv_rename (R := ℝ) uvSwap.injective 2 p
  have h22' := pderiv_rename (R := ℝ) uvSwap.injective 2 (pderiv 2 p)
  rw [uvSwap_vals.1] at h01
  rw [uvSwap_vals.2.1] at h10
  rw [uvSwap_vals.2.2] at h22 h22'
  rw [h01,h10,h22,h22', pderiv_comm 1 0]
  simp only [map_add, map_nsmul]

def signedHarmonic (m : ℤ) (l : ℕ) : P :=
  if 0 ≤ m then harmonic m.natAbs (l-m.natAbs) else
    rename uvSwap (harmonic m.natAbs (l-m.natAbs))

theorem signed_harmonic_nonzero (m : ℤ) (l : ℕ) :
    signedHarmonic m l ≠ 0 := by
  have h : harmonic m.natAbs (l-m.natAbs) ≠ 0 := by
    intro hz
    have he := (harmonic_nonzero_and_weight m.natAbs (l-m.natAbs)).1
    simpa [hz] using he
  unfold signedHarmonic
  split_ifs with hm
  · exact h
  · intro hz
    have hi := rename_injective (R := ℝ) uvSwap uvSwap.injective
    apply h
    apply hi
    simpa using hz

theorem signed_harmonic_laplace (m : ℤ) (l : ℕ) :
    laplace (signedHarmonic m l) = 0 := by
  unfold signedHarmonic
  split_ifs
  · exact harmonic_laplace_zero _ _
  · rw [laplace_rename_swap, harmonic_laplace_zero, map_zero]


theorem signed_harmonic_weight (m : ℤ) (l : ℕ) (hm : m.natAbs ≤ l)
    (n : Fin 3 →₀ ℕ) (hn : (signedHarmonic m l).coeff n ≠ 0) :
    n 0+n 1+n 2 = l ∧ (n 0 : ℤ) - (n 1 : ℤ) = m := by
  unfold signedHarmonic at hn
  split_ifs at hn with hm0
  · have h := (harmonic_nonzero_and_weight m.natAbs (l-m.natAbs)).2.2 n hn
    omega
  · obtain ⟨d, rfl, hd⟩ := coeff_rename_ne_zero uvSwap (harmonic m.natAbs (l-m.natAbs)) n hn
    have h := (harmonic_nonzero_and_weight m.natAbs (l-m.natAbs)).2.2 d hd
    have h0 : d.mapDomain uvSwap 0 = d 1 := by
      rw [← uvSwap_vals.2.1, Finsupp.mapDomain_apply_of_injective uvSwap.injective]
    have h1 : d.mapDomain uvSwap 1 = d 0 := by
      rw [← uvSwap_vals.1, Finsupp.mapDomain_apply_of_injective uvSwap.injective]
    have h2 : d.mapDomain uvSwap 2 = d 2 := by
      conv_lhs => rw [← uvSwap_vals.2.2]
      exact Finsupp.mapDomain_apply_of_injective uvSwap.injective d 2
    rw [h0,h1,h2]
    omega


def magneticIndex (l : ℕ) (i : Fin (2*l+1)) : ℤ := (i.val:ℤ)-l

theorem magneticIndex_bound (l : ℕ) (i : Fin (2*l+1)) :
    (magneticIndex l i).natAbs ≤ l := by
  unfold magneticIndex
  have h := i.isLt
  omega

theorem magneticIndex_injective (l : ℕ) : Function.Injective (magneticIndex l) := by
  intro i j h
  apply Fin.ext
  unfold magneticIndex at h
  omega

/-- Constructed 2l+1 magnetic solid harmonics are linearly independent,
because their actual polynomial supports are disjoint by signed weight. -/
theorem solid_multiplet_independent (l : ℕ) :
    LinearIndependent ℝ (fun i : Fin (2*l+1) => signedHarmonic (magneticIndex l i) l) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hne := signed_harmonic_nonzero (magneticIndex l i) l
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 →₀ ℕ, (signedHarmonic (magneticIndex l i) l).coeff n ≠ 0 := by
    by_contra! hz
    apply hne
    ext n
    simpa using hz n
  have hw := (signed_harmonic_weight (magneticIndex l i) l (magneticIndex_bound l i) n hn).2
  have hother (j : Fin (2*l+1)) (hj : j ≠ i) :
      (signedHarmonic (magneticIndex l j) l).coeff n = 0 := by
    by_contra hz
    have hjw := (signed_harmonic_weight (magneticIndex l j) l (magneticIndex_bound l j) n hz).2
    exact hj ((magneticIndex_injective l) (hjw.symm.trans hw))
  have hh := congrArg (fun p : P => p.coeff n) ha
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hh
  rw [Finset.sum_eq_single i] at hh
  · exact (mul_eq_zero.mp hh).resolve_right hn
  · intro j hj hji
    rw [hother j hji, mul_zero]
  · simp


theorem coeff_laplace (p : P) (a b c : ℕ) :
    (laplace p).coeff (exp3 a b c) =
      4 * p.coeff (exp3 (a+1) (b+1) c) * (a+1) * (b+1) +
      p.coeff (exp3 a b (c+2)) * (c+2) * (c+1) := by
  unfold laplace
  rw [MvPolynomial.coeff_add]
  rw [MvPolynomial.coeff_smul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, coeff_pderiv, exp3_apply0, exp3_apply2]
  have h1 : exp3 a b c + single 0 1 + single 1 1 = exp3 (a+1) (b+1) c := by
    ext i; fin_cases i <;> simp [exp3]
  have h2 : exp3 a b c + single 2 1 + single 2 1 = exp3 a b (c+2) := by
    ext i; fin_cases i <;> simp [exp3] <;> omega
  have h3 : (exp3 a b c + single 0 1 : Fin 3 →₀ ℕ) 1 = b := by simp [exp3]
  have h4 : (exp3 a b c + single 2 1 : Fin 3 →₀ ℕ) 2 = c+1 := by simp [exp3]
  rw [h1,h2,h3,h4]
  push_cast
  ring

theorem harmonic_coefficient_recurrence (p : P) (hp : laplace p = 0)
    (m d j : ℕ) (hj : 2*(j+1) ≤ d) :
    p.coeff (exp3 (m+j+1) (j+1) (d-2*(j+1))) =
      -(↑(d-2*j):ℝ)*↑(d-2*j-1)*p.coeff (exp3 (m+j) j (d-2*j)) /
        (4*(j+1)*(m+j+1)) := by
  have he := coeff_laplace p (m+j) j (d-2*(j+1))
  rw [hp] at he
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at he
  have h1 : d-2*(j+1)+2 = d-2*j := by omega
  have h2 : d-2*(j+1)+1 = d-2*j-1 := by omega
  have h1r : (↑(d-2*(j+1)):ℝ)+2 = ↑(d-2*j) := by exact_mod_cast h1
  have h2r : (↑(d-2*(j+1)):ℝ)+1 = ↑(d-2*j-1) := by exact_mod_cast h2
  rw [h1] at he
  rw [h1r,h2r] at he
  have hj' : (↑j:ℝ)+1 ≠ 0 := by positivity
  have hm' : (↑m:ℝ)+↑j+1 ≠ 0 := by positivity
  push_cast at he
  field_simp
  nlinarith only [he]

theorem all_positive_weight_coefficients (p : P) (hp : laplace p = 0)
    (m d j : ℕ) (hj : 2*j ≤ d) :
    p.coeff (exp3 (m+j) j (d-2*j)) =
      weightCoeff m d j * p.coeff (exp3 m 0 d) := by
  induction j with
  | zero => simp [weightCoeff]
  | succ j ih =>
    have ih' := ih (by omega)
    have he := harmonic_coefficient_recurrence p hp m d j hj
    rw [Nat.add_succ]
    rw [he,weightCoeff,ih']
    ring


theorem exp3_eta (n : Fin 3 →₀ ℕ) : exp3 (n 0) (n 1) (n 2) = n := by
  ext i
  fin_cases i <;> simp [exp3]

theorem exp3_mapDomain_swap (a b c : ℕ) :
    (exp3 a b c).mapDomain uvSwap = exp3 b a c := by
  ext i
  fin_cases i
  · change (exp3 a b c).mapDomain uvSwap 0 = exp3 b a c 0
    rw [← uvSwap_vals.2.1, Finsupp.mapDomain_apply_of_injective uvSwap.injective,
      uvSwap_vals.2.1,exp3_apply1,exp3_apply0]
  · change (exp3 a b c).mapDomain uvSwap 1 = exp3 b a c 1
    rw [← uvSwap_vals.1, Finsupp.mapDomain_apply_of_injective uvSwap.injective,
      uvSwap_vals.1,exp3_apply0,exp3_apply1]
  · change (exp3 a b c).mapDomain uvSwap 2 = exp3 b a c 2
    conv_lhs => rw [← uvSwap_vals.2.2]
    rw [Finsupp.mapDomain_apply_of_injective uvSwap.injective, exp3_apply2, exp3_apply2]

theorem coeff_swap (p : P) (a b c : ℕ) :
    (rename uvSwap p).coeff (exp3 a b c) = p.coeff (exp3 b a c) := by
  rw [← exp3_mapDomain_swap b a c, coeff_rename_mapDomain uvSwap uvSwap.injective]

theorem all_negative_weight_coefficients (p : P) (hp : laplace p = 0)
    (m d j : ℕ) (hj : 2*j ≤ d) :
    p.coeff (exp3 j (m+j) (d-2*j)) =
      weightCoeff m d j * p.coeff (exp3 0 m d) := by
  have hswap : laplace (rename uvSwap p) = 0 := by
    rw [laplace_rename_swap,hp,map_zero]
  simpa only [coeff_swap] using
    all_positive_weight_coefficients (rename uvSwap p) hswap m d j hj

/-- All coefficients of any homogeneous harmonic polynomial are uniquely
determined by its leading positive and negative magnetic coefficients. -/
theorem harmonic_ext_leading (l : ℕ) (p : P)
    (hp : laplace p = 0)
    (hh : ∀ n : Fin 3 →₀ ℕ, p.coeff n ≠ 0 → n 0+n 1+n 2=l)
    (hpos : ∀ m ≤ l, p.coeff (exp3 m 0 (l-m)) = 0)
    (hneg : ∀ m ≤ l, p.coeff (exp3 0 m (l-m)) = 0) : p = 0 := by
  ext n
  change p.coeff n = 0
  by_contra hn
  have hdeg := hh n hn
  by_cases horder : n 1 ≤ n 0
  · let m := n 0 - n 1
    let d := l - m
    have hm : m ≤ l := by dsimp [m]; omega
    have hj : 2*(n 1) ≤ d := by dsimp [d,m]; omega
    have he : exp3 (m+n 1) (n 1) (d-2*(n 1)) = n := by
      rw [show m+n 1=n 0 by dsimp [m]; omega,
        show d-2*(n 1)=n 2 by dsimp [d,m]; omega]
      exact exp3_eta _
    have hrec := all_positive_weight_coefficients p hp m d (n 1) hj
    rw [he,hpos m hm,mul_zero] at hrec
    exact hn hrec
  · let m := n 1 - n 0
    let d := l-m
    have hm : m ≤ l := by dsimp [m]; omega
    have hj : 2*(n 0) ≤ d := by dsimp [d,m]; omega
    have he : exp3 (n 0) (m+n 0) (d-2*(n 0)) = n := by
      rw [show m+n 0=n 1 by dsimp [m]; omega,
        show d-2*(n 0)=n 2 by dsimp [d,m]; omega]
      exact exp3_eta _
    have hrec := all_negative_weight_coefficients p hp m d (n 0) hj
    rw [he,hneg m hm,mul_zero] at hrec
    exact hn hrec


def leadExp (m : ℤ) (l : ℕ) : Fin 3 →₀ ℕ :=
    if 0 ≤ m then exp3 m.natAbs 0 (l-m.natAbs) else exp3 0 m.natAbs (l-m.natAbs)

theorem leadExp_weight (m : ℤ) (l : ℕ) :
    ((leadExp m l) 0 : ℤ)-((leadExp m l) 1 : ℤ) = m := by
  unfold leadExp
  split_ifs <;> simp only [exp3_apply0,exp3_apply1] <;> omega

theorem signed_harmonic_leading (m : ℤ) (l : ℕ) :
    (signedHarmonic m l).coeff (leadExp m l) = 1 := by
  unfold signedHarmonic leadExp
  split_ifs
  · exact (harmonic_nonzero_and_weight m.natAbs (l-m.natAbs)).1
  · rw [coeff_swap]
    exact (harmonic_nonzero_and_weight m.natAbs (l-m.natAbs)).1

theorem signed_harmonic_cross_leading (m m' : ℤ) (l : ℕ)
    (hm : m.natAbs ≤ l) (hne : m ≠ m') :
    (signedHarmonic m l).coeff (leadExp m' l) = 0 := by
  by_contra h
  have h' := (signed_harmonic_weight m l hm _ h).2
  rw [leadExp_weight] at h'
  exact hne h'.symm

def magneticIndexOf (m : ℤ) (l : ℕ) (hm : m.natAbs ≤ l) : Fin (2*l+1) :=
    ⟨(m+l).toNat, by omega⟩

theorem magneticIndexOf_spec (m : ℤ) (l : ℕ) (hm : m.natAbs ≤ l) :
    magneticIndex l (magneticIndexOf m l hm) = m := by
  unfold magneticIndex magneticIndexOf
  simp
  omega

def laplaceLinear : P →ₗ[ℝ] P where
  toFun := laplace
  map_add' := laplace_add
  map_smul' a p := by
    unfold laplace
    simp only [Derivation.map_smul, smul_add, RingHom.id_apply]
    rw [smul_comm a (4:ℕ)]

theorem solid_multiplet_spans (l : ℕ) (p : P)
    (hp : laplace p = 0)
    (hh : ∀ n : Fin 3 →₀ ℕ, p.coeff n ≠ 0 → n 0+n 1+n 2=l) :
    p = ∑ i : Fin (2*l+1),
      (p.coeff (leadExp (magneticIndex l i) l)) • signedHarmonic (magneticIndex l i) l := by
  classical
  let q : P := ∑ i : Fin (2*l+1),
      (p.coeff (leadExp (magneticIndex l i) l)) • signedHarmonic (magneticIndex l i) l
  have hq : laplace q = 0 := by
    change laplaceLinear q = 0
    dsimp [q]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    change _ • laplace _ = _
    rw [signed_harmonic_laplace, smul_zero]
  have hqdeg : ∀ n : Fin 3 →₀ ℕ, q.coeff n ≠ 0 → n 0+n 1+n 2=l := by
    intro n hn
    by_contra hbad
    apply hn
    dsimp [q]
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hz : (signedHarmonic (magneticIndex l i) l).coeff n = 0 := by
      by_contra hne
      exact hbad (signed_harmonic_weight _ _ (magneticIndex_bound l i) n hne).1
    simp [hz]
  have hqlead (m : ℤ) (hm : m.natAbs ≤ l) : q.coeff (leadExp m l) = p.coeff (leadExp m l) := by
    let i := magneticIndexOf m l hm
    have hi : magneticIndex l i = m := magneticIndexOf_spec m l hm
    dsimp [q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · simp [hi,signed_harmonic_leading]
    · intro j _ hj
      have hne : magneticIndex l j ≠ m := by
        intro h; exact hj ((magneticIndex_injective l) (h.trans hi.symm))
      simp [signed_harmonic_cross_leading _ _ _ (magneticIndex_bound l j) hne]
    · simp
  have hzero : p-q = 0 := by
    apply harmonic_ext_leading l (p-q)
    · change laplaceLinear (p-q) = 0
      rw [map_sub]
      change laplace p - laplace q = 0
      rw [hp,hq,sub_zero]
    · intro n hn
      by_contra hb
      have hp0 : p.coeff n = 0 := by by_contra hc; exact hb (hh n hc)
      have hq0 : q.coeff n = 0 := by by_contra hc; exact hb (hqdeg n hc)
      exact hn (by simp [hp0,hq0])
    · intro m hm
      have h := hqlead (m:ℤ) (by simpa)
      have he : leadExp (m:ℤ) l = exp3 m 0 (l-m) := by simp [leadExp]
      rw [he] at h
      simp [h]
    · intro m hm
      have h := hqlead (-(m:ℤ)) (by simpa)
      have he : leadExp (-(m:ℤ)) l = exp3 0 m (l-m) := by
        unfold leadExp
        split_ifs with hh'
        · have hm0 : m = 0 := by omega
          subst m; simp
        · simp
      rw [he] at h
      simp [h]
  exact sub_eq_zero.mp hzero


def solidHarmonicSpace (l : ℕ) : Submodule ℝ P :=
    laplaceLinear.ker ⊓
    ⨅ n : {n : Fin 3 →₀ ℕ // n 0+n 1+n 2 ≠ l}, (MvPolynomial.lcoeff ℝ n.val).ker

theorem mem_solidHarmonicSpace (l : ℕ) (p : P) :
    p ∈ solidHarmonicSpace l ↔ laplace p = 0 ∧
      ∀ n : Fin 3 →₀ ℕ, p.coeff n ≠ 0 → n 0+n 1+n 2=l := by
  simp only [solidHarmonicSpace, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_iInf,
    MvPolynomial.lcoeff_apply]
  change laplace p = 0 ∧ (∀ n : {n : Fin 3 →₀ ℕ // n 0+n 1+n 2 ≠ l}, p.coeff n.val = 0) ↔ _
  constructor
  · rintro ⟨hp, hh⟩
    refine ⟨hp, ?_⟩
    intro n hn
    by_contra hbad
    exact hn (hh ⟨n,hbad⟩)
  · rintro ⟨hp,hh⟩
    refine ⟨hp,?_⟩
    rintro ⟨n,hn⟩
    by_contra hbad
    exact hn (hh n hbad)

theorem solidHarmonicSpace_eq_span (l : ℕ) :
    solidHarmonicSpace l =
      Submodule.span ℝ (Set.range (fun i : Fin (2*l+1) => signedHarmonic (magneticIndex l i) l)) := by
  apply le_antisymm
  · intro p hp
    have ⟨hl,hh⟩ := (mem_solidHarmonicSpace l p).1 hp
    rw [solid_multiplet_spans l p hl hh]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span (Set.mem_range_self i)
  · apply Submodule.span_le.mpr
    rintro p ⟨i,rfl⟩
    apply (mem_solidHarmonicSpace l _).2
    exact ⟨signed_harmonic_laplace _ _, fun n hn =>
      (signed_harmonic_weight _ _ (magneticIndex_bound l i) n hn).1⟩

/-- The actual finite-dimensional homogeneous harmonic polynomial space,
not a label type, has dimension 2l+1. -/
theorem solid_harmonic_dimension (l : ℕ) :
    Module.finrank ℝ (solidHarmonicSpace l) = 2*l+1 := by
  rw [solidHarmonicSpace_eq_span, finrank_span_eq_card (solid_multiplet_independent l), Fintype.card_fin]

end
end AdS4CFT3.SphericalHarmonics
#print axioms AdS4CFT3.SphericalHarmonics.laplace_mono

#print axioms AdS4CFT3.SphericalHarmonics.harmonic_laplace_zero

#print axioms AdS4CFT3.SphericalHarmonics.harmonic_nonzero_and_weight

#print axioms AdS4CFT3.SphericalHarmonics.signed_harmonic_nonzero
#print axioms AdS4CFT3.SphericalHarmonics.signed_harmonic_laplace

#print axioms AdS4CFT3.SphericalHarmonics.signed_harmonic_weight

#print axioms AdS4CFT3.SphericalHarmonics.solid_multiplet_independent

#print axioms AdS4CFT3.SphericalHarmonics.all_positive_weight_coefficients

#print axioms AdS4CFT3.SphericalHarmonics.harmonic_ext_leading

#print axioms AdS4CFT3.SphericalHarmonics.solid_multiplet_spans

#print axioms AdS4CFT3.SphericalHarmonics.solid_harmonic_dimension
