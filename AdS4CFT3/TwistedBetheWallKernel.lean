import AdS4CFT3.TwistedBetheSparseDissipation
/-!
# All null modes of the amputated self-interaction return

Dissipation on the off-diagonal edges makes the return matrix's only
null mode the uniform mode, despite the generally non-Hermitian Cartan
operator. A zero-readout response is paired at every color, hence the
two node powers cancel. Every positive off-diagonal edge must then
carry zero difference, so all Cartan potentials coincide. A signed left
Ward identity also makes the return balanced. Together these facts imply
that grounding any one color gives a nonsingular relative return.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Complex Matrix Finset RelativeCartan
open scoped Matrix ComplexConjugate

theorem input_low {N : ℕ} (q : Fin N → ℂ) (i : Fin N) :
    (pairedInput N *ᵥ q) (low i) = q i := by
  simp [pairedInput, low, Matrix.mulVec, dotProduct, ite_mul]

theorem input_high {N : ℕ} (q : Fin N → ℂ) (i : Fin N) :
    (pairedInput N *ᵥ q) (high i) = q i := by
  simp [pairedInput, high, Matrix.mulVec, dotProduct, ite_mul]

theorem read_value {N : ℕ} (x : Point N) (i : Fin N) :
    (pairedRead N *ᵥ x) i = x (high i)-x (low i) := by
  simp [Matrix.mulVec, dotProduct, pairedRead, Fintype.sum_sum_type, ite_mul, low, high]
  ring

theorem read_zero_iff {N : ℕ} (x : Point N) :
    pairedRead N *ᵥ x = 0 ↔ ∀ i,x (high i)=x (low i) := by
  constructor
  · intro h i
    exact sub_eq_zero.mp (by simpa [read_value] using congrFun h i)
  · intro h
    funext i
    simp [read_value,h]

/-- With a source inserted equally at the two gauge nodes, their signed
imaginary powers cancel whenever the response is paired. The graph
energy then controls every individual edge, not just the total. -/
theorem equal_forcing_dissipation {N : ℕ} (k : ℝ)
    (g : Fin N → Fin N → ℂ) (q : Fin N → ℂ) (x : Point N)
    (Y : ∀ i j,0 ≤ -(g i j).im)
    (paired : pairedRead N *ᵥ x = 0)
    (eqn : jMatrix (k:ℂ) g *ᵥ x = pairedInput N *ᵥ q) :
    ∀ i j, 0 < -(g i j).im → x (high j)=x (low i) := by
  have E := signed_edge_work k g x
  rw [eqn] at E
  simp_rw [input_high, input_low, (read_zero_iff x).1 paired, sub_self] at E
  let w (i j : Fin N) := -(g i j).im * ‖x (high j)-x (low i)‖^2
  have pos (i j : Fin N) : 0≤w i j := mul_nonneg (Y i j) (sq_nonneg _)
  intro i j hy
  have l : w i j ≤ ∑ b,w i b := single_le_sum (fun b _ => pos i b) (mem_univ j)
  have u : (∑ b,w i b) ≤ ∑ a,∑ b,w a b :=
    single_le_sum (fun a _ => sum_nonneg fun b _ => pos a b) (mem_univ i)
  have nonpos : w i j ≤ 0 := (l.trans u).trans_eq (by simpa only [w, (read_zero_iff x).1 paired] using E)
  have sq : ‖x (high j)-x (low i)‖^2 ≤ 0 := nonpos_of_mul_nonpos_right nonpos hy
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (x (high j)-x (low i))]

theorem excised_transfer_kernel {N : ℕ} (hn : 0<N) {k : ℝ} (hk : k ≠ 0)
    (g : Fin N → Fin N → ℂ) (Y : ∀ i j, i≠j → 0 < -(g i j).im)
    (q : Fin N → ℂ) :
    wallTransfer (jMatrix (k:ℂ) (removeSelf g)) *ᵥ q = 0 ↔ ∃ c : ℂ, q = fun _ => c := by
  let J := jMatrix (k:ℂ) (removeSelf g)
  have Jnz : J.det ≠ 0 := excised_regular hk Y
  have hc : (k:ℂ)≠0 := by exact_mod_cast hk
  constructor
  · intro null
    let x := J⁻¹ *ᵥ (pairedInput N *ᵥ q)
    have eqn : J *ᵥ x = pairedInput N *ᵥ q := by
      rw [show x = J⁻¹ *ᵥ (pairedInput N *ᵥ q) from rfl,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr Jnz), Matrix.one_mulVec]
    have paired : pairedRead N *ᵥ x = 0 := by
      simpa only [x, J, wallTransfer, ←Matrix.mulVec_mulVec] using null
    have allY (i j : Fin N) : 0 ≤ -((removeSelf g) i j).im := by
      by_cases e : i=j
      · simp [removeSelf,e]
      · simpa [removeSelf,e] using (Y i j e).le
    have dif := equal_forcing_dissipation k (removeSelf g) q x allY paired eqn
    have all (i j : Fin N) : x (high j)=x (low i) := by
      by_cases e : i=j
      · subst j; exact (read_zero_iff x).1 paired i
      · exact dif i j (by simpa [removeSelf,e] using Y i j e)
    let i₀ : Fin N := ⟨0,hn⟩
    let c := x (low i₀)
    have constant : x = c • (1 : Point N) := by
      funext u
      rcases u with i|j
      · have e := (all i i₀).symm.trans (all i₀ i₀)
        simpa [low, c] using e
      · simpa [high, c] using all i₀ j
    rw [constant, Matrix.mulVec_smul, common_shift] at eqn
    refine ⟨c*(k:ℂ), ?_⟩
    funext i
    have z := congrFun eqn (low i)
    simpa [input_low] using z.symm
  · rintro ⟨c,rfl⟩
    have eq : (fun _ : Fin N => c) = c • (1 : Fin N → ℂ) := by ext; simp
    rw [eq, Matrix.mulVec_smul, transfer_null hc _ Jnz, smul_zero]

theorem signed_read_sum (N : ℕ) :
    (1 : Fin N → ℂ) ᵥ* pairedRead N = nodeOrientation N := by
  ext u
  rcases u with i|j <;> simp [Matrix.vecMul, dotProduct, pairedRead, nodeOrientation]

theorem signed_input_zero (N : ℕ) :
    nodeOrientation N ᵥ* pairedInput N = 0 := by
  ext i
  simp [Matrix.vecMul, dotProduct, pairedInput, nodeOrientation, Fintype.sum_sum_type]

theorem inverse_trace_difference {N : ℕ} {k : ℂ} (hk : k≠0) (g : Fin N → Fin N → ℂ)
    (Jnz : (jMatrix k g).det ≠ 0) :
    nodeOrientation N ᵥ* (jMatrix k g)⁻¹ = k⁻¹ • nodeOrientation N := by
  have raw := trace_difference k g
  rw [Matrix.mulVec_transpose] at raw
  have f := congrArg (fun u => u ᵥ* (jMatrix k g)⁻¹) raw
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr Jnz),
    Matrix.vecMul_one, Matrix.smul_vecMul] at f
  have ee := congrArg (fun z : Point N => k⁻¹ • z) f
  simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using ee.symm

theorem transfer_column_balance {N : ℕ} {k : ℂ} (hk : k≠0) (g : Fin N → Fin N → ℂ)
    (h : (jMatrix k g).det ≠ 0) :
    (1 : Fin N → ℂ) ᵥ* wallTransfer (jMatrix k g) = 0 := by
  rw [wallTransfer, ←Matrix.vecMul_vecMul, ←Matrix.vecMul_vecMul, signed_read_sum,
    inverse_trace_difference hk g h, Matrix.smul_vecMul, signed_input_zero, smul_zero]

#print axioms excised_transfer_kernel
#print axioms transfer_column_balance
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
