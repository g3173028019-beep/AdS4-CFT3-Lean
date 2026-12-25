import AdS4CFT3.ThermalHairTransferEstimate

/-!
# Absence of nonzero real-frequency BF normal modes with ingoing horizon

An optical current alone only enforces zero absorption: it is possible
in other singular problems for a nonzero solution to have vanishing
endpoint amplitude. Here this loophole is closed using transfer energy.
We also obtain nonvanishing input and output of *every* nonzero-frequency
ingoing scattering solution with a nontrivial exterior value, without
assuming its horizon normalization in advance.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

theorem bald_scattering_energy_transfer {R lam ω a b : ℝ} {u v : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (W : ω≠0) (Q : QSchwFrequencyPair R lam 0 ω u v)
    (I : QSchwIngoingPair R 0 ω u v a b) {r : ℝ} (U : R<r) :
    let C:=qRWTransferRate R lam ω; let h:=2*R^2*ω^2*(a^2+b^2)
    Real.exp (-(C*(r-R)))*h≤qRWPairEnergy R ω u v r ∧
      qRWPairEnergy R ω u v r≤Real.exp (C*(r-R))*h := by
  obtain ⟨x,y⟩:=qSchwFrequencyPair_scattering_axis Q
  apply qRW_horizon_comparison _ (fun _ p=>qRWPairEnergy_deriv_bound P N p W Q) (qRWPairEnergy_tip P N I) U
  intro r p
  exact ((qRWTransferEnergy_jet P N p x).fun_add (qRWTransferEnergy_jet P N p y)).differentiableAt

theorem bald_ingoing_zero_amplitude {R lam ω a b : ℝ} {u v : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (W : ω≠0) (Q : QSchwFrequencyPair R lam 0 ω u v)
    (I : QSchwIngoingPair R 0 ω u v a b) (Z : a=0 ∧ b=0) : ∀ r, R<r → u r=0 ∧ v r=0 := by
  intro r p
  have J:=(bald_scattering_energy_transfer P N W Q I p).2
  rw [Z.1,Z.2] at J
  simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_zero] at J
  unfold qRWPairEnergy at J
  have x:=qRWTransferEnergy_nonneg R ω u r
  have y:=qRWTransferEnergy_nonneg R ω v r
  exact ⟨qRWTransferEnergy_zero u (P.trans p).ne' W (by linarith),qRWTransferEnergy_zero v (P.trans p).ne' W (by linarith)⟩

theorem bald_ingoing_nondark {R lam ω a b : ℝ} {u v : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (W : ω≠0) (Q : QSchwFrequencyPair R lam 0 ω u v)
    (I : QSchwIngoingPair R 0 ω u v a b) (B : ∃ r, R<r ∧ (u r≠0 ∨ v r≠0)) : 0<a^2+b^2 := by
  apply lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
  intro e
  have H:=bald_ingoing_zero_amplitude P N W Q I (by constructor <;> nlinarith [sq_nonneg a,sq_nonneg b])
  obtain ⟨r,p,n⟩:=B
  exact n.elim (fun f=>f (H r p).1) (fun f=>f (H r p).2)

/-- No *undamped* nonstatic eigenmode, for every real κ, λ and ω≠0 in
every nonextremal exterior. This applies on the cold side too; it does
not forbid a purely real growing exponent there. -/
theorem bald_no_real_frequency_eigenmode {R μ κ lam ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (W : ω≠0)
    (Q : QSchwFrequencyPair R lam 0 ω u v) (I : QSchwIngoingPair R 0 ω u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (BX : x.response=κ*x.source) (BY : y.response=κ*y.source) : ∀ r, R<r → u r=0 ∧ v r=0 :=
  bald_ingoing_zero_amplitude P N W Q I (bald_conservative_real_frequency_dark_tip P N M W Q I X Y BX BY)

theorem bald_ingoing_strict_absorption {R μ lam ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (W : ω≠0)
    (Q : QSchwFrequencyPair R lam 0 ω u v) (I : QSchwIngoingPair R 0 ω u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) (κ : ℝ)
    (B : ∃ r, R<r ∧ (u r≠0 ∨ v r≠0)) :
    0<qMixedDriveSquare κ x y ∧ 0<qBFSourceSquare x y ∧ -(qMixedSusceptImag κ x y)/ω>0 ∧
      qMixedInverseImag κ x y/ω>0 := by
  have h:=bald_ingoing_nondark P N W Q I B
  obtain ⟨j,z,c,d⟩:=bald_absorptive_susceptibility P N M Q I X Y κ W h
  exact ⟨j,z,c ▸ div_pos (mul_pos (sq_pos_of_pos P) h) j,d ▸ div_pos (mul_pos (sq_pos_of_pos P) h) z⟩

/-- On Re(z)=0, a zero logarithmic *Dirichlet* datum also supplies zero
current; the endpoint-uniqueness argument works without ever forming β/α. -/
theorem bald_no_undamped_zero_log {R μ lam ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (W : ω≠0)
    (Q : QSchwFrequencyPair R lam 0 ω u v) (I : QSchwIngoingPair R 0 ω u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (BX : x.source=0) (BY : y.source=0) : ∀ r, R<r → u r=0 ∧ v r=0 := by
  have e:=bald_scattering_optical_identity P N M Q I X Y
  simp only [QBFTrace.pair,BX,BY,mul_zero,sub_zero] at e
  have h:=(mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (sq_pos_of_pos P).ne' W)
  exact bald_ingoing_zero_amplitude P N W Q I (by constructor <;> nlinarith [sq_nonneg a,sq_nonneg b])

#print axioms bald_no_real_frequency_eigenmode
#print axioms bald_ingoing_strict_absorption
end
end AdS4CFT3.Scalar.Thermal
