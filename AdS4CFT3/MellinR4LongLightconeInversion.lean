import AdS4CFT3.MellinProtectedR4SemishortAmputation
/-!
# Unmix the singlet long superprimary from its spin-four daughter

The CLPY A00 long superblock has two twist-two pieces: the primary
g_{j+2,j} and g_{j+6,j+4}. Other A00 terms are strictly higher
twist. This is a triangular inversion for repeated-pole log data (no
protected anomalous dimensions), or for ordinary mixed OPE data once
the semishorts were separately removed. It does not divide by unknown
mixed norms or presume that all higher-spin corrections have a sign.
-/
namespace AdS4CFT3.MellinR4LongLightconeInversion
open MellinProtectedR4SemishortAmputation (head head_pos wave wave_diag wave_below)
noncomputable section

/-- The full CLPY spin-j+4 coefficient, with Δ=j+2 inserted after
reading the long block. This is not normalized to a unit-head wave. -/
def daughter (j:ℕ):ℝ:=
  16*((j:ℝ)+1)*(j+2)*(j+3)*(j+4)/((2*j+1)*(2*j+3)*(2*j+5)*(2*j+7))*
    ((2*j+2)*(2*j+4)*(2*j+6)*(2*j+8)/((2*j+3)*(2*j+5)*(2*j+7)*(2*j+9)))

theorem four_normalization:daughter 0=16384/11025 ∧
    daughter 0*head 4=head 0/630:=by norm_num [daughter,head]

def signal (n k:ℕ):ℝ:=
  head (2*k)*wave (2*k) n+daughter (2*k)*head (2*k+4)*wave (2*k+4) n

theorem head_signal (k:ℕ):signal (2*k) k=head (2*k):=by
  rw [signal,wave_diag,wave_below (by omega)];ring

def correlate (f:ℕ→ℝ) (n:ℕ):ℝ:=
  ∑k∈Finset.range (n/2+1),f k*signal n k

theorem injective {f g:ℕ→ℝ} (H:∀n,correlate f n=correlate g n):∀k,f k=g k:=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih=>
    have E:=H (2*k)
    unfold correlate at E
    rw [show (2*k)/2=k by omega,Finset.sum_range_succ,Finset.sum_range_succ,head_signal] at E
    have S:(∑i∈Finset.range k,f i*signal (2*k) i)=∑i∈Finset.range k,g i*signal (2*k) i:=
      Finset.sum_congr rfl (fun i hi=>by rw [ih i (Finset.mem_range.mp hi)])
    rw [S] at E
    have P:=add_left_cancel E
    exact (mul_right_cancel₀ (head_pos _).ne') P

def onlyScalar (s:ℝ) (k:ℕ):ℝ:=if k=0 then s else 0

theorem pure (s:ℝ) (n:ℕ):correlate (onlyScalar s) n=
    s*head 0*(wave 0 n+wave 4 n/630):=by
  unfold correlate
  rw [Finset.sum_eq_single 0]
  · simp only [onlyScalar,ite_true,signal,Nat.mul_zero,Nat.zero_add,four_normalization.2]
    ring
  · intro i hi ne;simp [onlyScalar,ne]
  · simp

/-- If the original singlet moments comprise K0+K4/630, then the
entire second contribution is the same scalar multiplet. There is no
spin-four (or higher) long *primary* left in this order. -/
theorem extract {L:ℝ} {f:ℕ→ℝ}
    (M:∀n,correlate f n=L*(wave 0 n+wave 4 n/630)):
    f 0=16*L ∧ ∀k,0<k→f k=0:=by
  have H:∀k,f k=onlyScalar (16*L) k:=by
    apply injective;intro n
    rw [M,pure]
    norm_num only [head]
    ring
  refine ⟨by simpa [onlyScalar] using H 0,?_⟩
  intro k hk;simpa [onlyScalar,hk.ne'] using H k

/-- Generalized-free A00 scalar head: the singlet Wick coefficient is
2/35 while the CLPY head b0 is 1/16. -/
theorem wick_normalization {norm0:ℝ} (H:head 0*norm0=2/35):norm0=32/35:=by
  norm_num [head] at H;linarith

/-- Measured identical-charge K0 log mass, after the standard
common units have been removed. The OPE uses half of λ²γ. -/
theorem long_gamma {norm0 γ:ℝ} (H:head 0*norm0=2/35) {f:ℕ→ℝ}
    (F:f 0=norm0*γ/2)
    (M:∀n,correlate f n=(-6144)*(wave 0 n+wave 4 n/630)):
    γ= -215040 ∧ norm0*γ= -196608 ∧ ∀k,0<k→f k=0:=by
  obtain ⟨S,Z⟩:=extract M
  rw [F,wick_normalization H] at S
  rw [wick_normalization H]
  refine ⟨by linarith,by linarith,Z⟩

#print axioms extract
#print axioms long_gamma
end
end AdS4CFT3.MellinR4LongLightconeInversion
