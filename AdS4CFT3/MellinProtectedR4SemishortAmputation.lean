import Mathlib.Data.Real.Basic
import Mathlib.Tactic
/-!
# Protected descendants or semishort primaries? Inversion of the twist-two 22pp trace

This is the finite, coefficientwise lightcone OPE of the published N=8
superblocks (Chester–Lee–Pufu–Yacoby, arXiv:1406.4814, Appendix C).
Both charge differences are zero for 22pp. We use the established
superblock decomposition and bosonic head convention as physical inputs.
We do not assume positivity of the mixed OPE products. The [0040]
and [0200] tensor polynomials are independently evaluated in the
Barnes source. The measured spin two in [0200] is not an independent
semishort: it has exactly the normalization of the (B,2) descendant.
-/
namespace AdS4CFT3.MellinProtectedR4SemishortAmputation
noncomputable section

/-- Positive initial collinear coefficient in the CLPY block convention,
(1/2)_j/(4^(j+2) j!). The extra 4^(-2) is the twist-two normalization. -/
def head : ℕ → ℝ
  | 0 => 1/16
  | j+1 => head j * ((j:ℝ)+1/2) / (4*((j:ℝ)+1))

theorem head_pos (j:ℕ):0<head j:=by
  induction j with
  | zero => norm_num [head]
  | succ n ih => change 0<head n*((n:ℝ)+1/2)/(4*((n:ℝ)+1));positivity

/-- The leading spin-two coefficient in the known short superblock.
Supermultiplet factors act on the normalized blocks, not on unit-head
hypergeometric functions. Omitting their ratio would give 64/45. -/
theorem short_descendant :
    head 0=1/16 ∧ head 2=3/2048 ∧ (64/45)*head 2=head 0/30:=by
  norm_num [head]

/-- Hypergeometric coefficients of the unit-head twist-two bosonic
collinear block, (j+1)_m²/((2j+2)_m m!). -/
def hyper (j:ℕ) : ℕ → ℝ
  | 0=>1
  | n+1=> hyper j n * (((j:ℝ)+(n:ℝ)+1)^2/(((2:ℝ)*j+n+2)*((n:ℝ)+1)))

def wave (j n:ℕ):ℝ:=if j≤n then hyper j (n-j) else 0

@[simp] theorem wave_diag (j:ℕ):wave j j=1:=by simp [wave,hyper]
theorem wave_below {j n:ℕ} (h:n<j):wave j n=0:=by simp [wave,not_le.mpr h]

theorem hyper0 (n:ℕ):hyper 0 n=1/((n:ℝ)+1):=by
  induction n with
  | zero=>norm_num [hyper]
  | succ k ih=>
    rw [hyper,ih]
    push_cast
    field_simp <;> ring

theorem hyper2 (n:ℕ):hyper 2 n=
    30*((n:ℝ)+1)*(n+2)/((n+3)*(n+4)*(n+5)):=by
  induction n with
  | zero=>norm_num [hyper]
  | succ k ih=>
    rw [hyper,ih]
    push_cast
    field_simp <;> ring

/-- True Barnes moment of the quadratic harmonic at (1−V)^n,
after dividing by n!. It is not obtained by fitting n=0,2. -/
def quadratic (n:ℕ):ℝ:=
  3*((n:ℝ)+1)*(n+2)/(n+3)-6*(n+1)^2/(n+2)+(3*n^2+3*n+2)/(n+1)

theorem spectrum (n:ℕ):quadratic n=wave 0 n+wave 2 n/30:=by
  cases n with
  | zero=>norm_num [quadratic,wave,hyper]
  | succ n=>cases n with
    | zero=>norm_num [quadratic,wave,hyper]
    | succ n=>
      rw [wave,wave,if_pos (Nat.zero_le _),if_pos (by omega),Nat.sub_zero,
        show n+1+1-2=n by omega,hyper0,hyper2]
      unfold quadratic
      push_cast
      field_simp <;> ring

/-- (A,+)_{j}, j even: the sole twist-two A22 coefficient. -/
def aPlus22 (j:ℕ):ℝ:=16/3
/-- (A,+)_{j}→A20 at J=j+2. Its spin-j and next spin-(j+2)
terms have twist four and are not part of the measured pole. -/
def aPlus20 (j:ℕ):ℝ:=32*((j:ℝ)+2)*(j+3)/(3*(2*j+3)*(2*j+7))
/-- (A,2)_{j}, j odd, second A20 twist-two descendant at J=j+3.
The first one at J=j+1 has the constant coefficient 4. -/
def aTwoSecond (j:ℕ):ℝ:=
  64*((j:ℝ)+2)^2*(j+3)^2/((2*j+3)*(2*j+5)^2*(2*j+7))

/-- The lagged J=j+3 contribution of the preceding odd semishort;
there is no negative parent spin at the first J=2 bin. -/
def previous (b:ℕ→ℝ):ℕ→ℝ
  | 0=>0
  | k+1=>aTwoSecond (2*k+1)*b k

def row22 (a:ℕ→ℝ) (k:ℕ):ℝ:=head (2*k+2)*aPlus22 (2*k)*a k
def row20 (a b:ℕ→ℝ) (k:ℕ):ℝ:=
  head (2*k+2)*(aPlus20 (2*k)*a k+4*b k+previous b k)

/-- Only finitely many unknown semishorts occur at a fixed Taylor order.
The two integer spins associated to k are (A,+)_{2k} and (A,2)_{2k+1}. -/
def sever (f:ℕ→ℝ) (n:ℕ):ℝ:=∑i∈Finset.range (n/2),f i*wave (2*i+2) n

/-- Difference of two such collinear correlators has trivial
coefficientwise kernel. The proof uses even coefficients only. -/
theorem inject_source {f:ℕ→ℝ} (H:∀k,sever f (2*k+2)=0):∀k,f k=0:=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih=>
    have E:=H k
    unfold sever at E
    rw [show (2*k+2)/2=k+1 by omega,Finset.sum_range_succ] at E
    have Z:(∑i∈Finset.range k,f i*wave (2*i+2) (2*k+2))=0:=
      Finset.sum_eq_zero (fun i hi=>by rw [ih i (Finset.mem_range.mp hi),zero_mul])
    rwa [Z,wave_diag,zero_add,mul_one] at E

/-- Measurable leading lightcone columns in the CLPY convention.
u and t are the two mixed protected OPE products; a,b are the
semishort products at successive admissible superprimary spins. -/
def predicted22 (u:ℝ) (a:ℕ→ℝ) (n:ℕ):ℝ:=
  head 0*u*wave 0 n+sever (row22 a) n
def predicted20 (t:ℝ) (a b:ℕ→ℝ) (n:ℕ):ℝ:=
  head 0*t*wave 0 n+(64/45)*head 2*t*wave 2 n+sever (row20 a b) n

theorem resolve {u t plus two:ℝ} {a b:ℕ→ℝ}
    (P:∀n,predicted22 u a n=plus*wave 0 n)
    (T:∀n,predicted20 t a b n=two*quadratic n):
    u=16*plus ∧ t=16*two ∧ (∀k,a k=0) ∧ (∀k,b k=0):=by
  have U:=P 0
  have V:=T 0
  norm_num [predicted22,predicted20,quadratic,sever,head,wave,hyper] at U V
  have hu:u=16*plus:=by linarith
  have ht:t=16*two:=by linarith
  have H22:∀k,row22 a k=0:=by
    apply inject_source;intro k
    have H:=P (2*k+2)
    rw [predicted22,hu,short_descendant.1] at H
    linear_combination H
  have A:∀k,a k=0:=by
    intro k
    have E:=H22 k
    have L:=head_pos (2*k+2)
    unfold row22 aPlus22 at E
    exact (mul_eq_zero.mp E).resolve_left (by positivity)
  have H20:∀k,row20 a b k=0:=by
    apply inject_source;intro k
    have H:=T (2*k+2)
    rw [predicted20,ht,spectrum,short_descendant.2.2,short_descendant.1] at H
    linear_combination H
  have B:∀k,b k=0:=by
    intro k
    induction k with
    | zero=>
      have H:=H20 0
      simp only [row20,A,previous,mul_zero,zero_add,add_zero] at H
      exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (head_pos _).ne')).resolve_left (by norm_num)
    | succ k ih=>
      have H:=H20 (k+1)
      simp only [row20,A,previous,ih,mul_zero,zero_add,add_zero] at H
      exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (head_pos _).ne')).resolve_left (by norm_num)
  exact ⟨hu,ht,A,B⟩

#print axioms spectrum
#print axioms resolve
end
end AdS4CFT3.MellinProtectedR4SemishortAmputation
