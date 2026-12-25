import AdS4CFT3.ProtectedWard
import AdS4CFT3.MassGasProtectedJets

/-! # Exact finite-rank protected data from the mass-dependent integral
Triples are squared stress, (B,+), and (B,2) OPE coefficients, in that
order. Only the named topological Ward/crossing bridge interprets matrix
derivatives as OPE data. Equivalence of one-source partitions or OPE data
does not assert equivalence of full CFTs. -/
noncomputable section
namespace AdS4CFT3.MassGas.Protected
open AdS4CFT3.MassGas.Two Real

theorem scaled_reconstruct {f:ℝ→ℝ} {s b c u v:ℝ} (hf:EvenJet4 f (u*π^2) (v*π^4)) (hu:u≠0) :
    Bridge f s b c ↔ s= -4/u ∧ b=16/9*(-1/u+v/u^2) ∧ c=16*(-1+4/(9*u)+5/9*(v/u^2)) := by
  have h2:=hf.ev 2 (by decide);have h4:=hf.ev 4 (by decide)
  change iteratedDeriv 2 f 0=u*π^2 at h2
  change iteratedDeriv 4 f 0=v*π^4 at h4
  rw [reconstruct h2 h4 (mul_ne_zero hu (pow_ne_zero _ pi_pos.ne'))]
  have hr : π^2/(u*π^2)=1/u := by field_simp [hu,pi_pos.ne']
  have hq : v*π^4/(u*π^2)^2=v/u^2 := by field_simp [hu,pi_pos.ne'] <;> ring
  rw [hr,hq,show -4*(1/u)= -4/u by ring,show -(1/u)= -1/u by ring,show 4/9*(1/u)=4/(9*u) by ring]

theorem full_k1_ope (s b c:ℝ) :
    Bridge (normPartition 1 2) s b c ↔ s=48/7 ∧ b=2384/245 ∧ c=256/49 := by
  have h : EvenJet4 (normPartition 1 2) ((-7/12)*π^2) ((307/240)*π^4) := by convert k1_jet using 1 <;> ring
  rw [scaled_reconstruct h (by norm_num)];norm_num

theorem full_k2_ope (s b c:ℝ) :
    Bridge (normPartition 2 2) s b c ↔ s=6 ∧ b=136/15 ∧ c=16/3 := by
  have h : EvenJet4 (normPartition 2 2) ((-2/3)*π^2) ((8/5)*π^4) := by convert k2_jet using 1 <;> ring
  rw [scaled_reconstruct h (by norm_num)];norm_num

theorem stripped_k1_ope (s b c:ℝ) :
    Bridge stripped s b c ↔ s=12 ∧ b=64/5 ∧ c=0 := by
  have h : EvenJet4 stripped ((-1/3)*π^2) ((7/15)*π^4) := by convert stripped_jet using 1 <;> ring
  rw [scaled_reconstruct h (by norm_num)];norm_num

theorem free_ope (s b c:ℝ) :
    Bridge freeFactor s b c ↔ s=16 ∧ b=16 ∧ c=0 := by
  have h : EvenJet4 freeFactor ((-1/4)*π^2) ((5/16)*π^4) := by convert free_jet using 1 <;> ring
  rw [scaled_reconstruct h (by norm_num)];norm_num

/-- Vanishing of the actual real coefficient, not merely its square. -/
theorem stripped_B2_absent {s b ell:ℝ} (h:Bridge stripped s b (ell^2)) : ell=0 := by
  have sq:ell^2=0 := ((stripped_k1_ope s b (ell^2)).mp h).2.2
  nlinarith

/-- For every real source, the level-two normalized partition equals
the square of the free-stripped level-one normalized partition.
This is a protected one-observable identity, not a full CFT duality. -/
theorem level_two_factor (m:ℝ) : normPartition 2 2 m=(stripped m)^2 := by
  rw [normalized_k2,stripped_eq];ring

end AdS4CFT3.MassGas.Protected
