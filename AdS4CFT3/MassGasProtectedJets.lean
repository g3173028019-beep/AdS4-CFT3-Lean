import AdS4CFT3.MassGasFourJet
import AdS4CFT3.MassGasTwoWard
import AdS4CFT3.MassGasFourMoments
import AdS4CFT3.RankOneMass

/-! # Unconditional finite-rank four-point mass derivatives
At k=1 we also divide the normalized two-body partition by the
rank-one partition independently obtained from its original matrix
integral. The resulting quotient is defined without assuming any
factorization theorem for the microscopic SCFT. -/
noncomputable section
namespace AdS4CFT3.MassGas.Two
open AdS4CFT3.MassGas Real

def interactingFactor (m:ℝ) := (sinhc (π*m))⁻¹
def freeFactor (m:ℝ) := (cosh (π/2*m))⁻¹
lemma freeFactor_rank_one (m:ℝ) : RankOneMass.Z 1 0 m/RankOneMass.Z 1 0 0=freeFactor m := by
  unfold RankOneMass.Z freeFactor;rw [show π/2*m=π*m/2 by ring];simp

lemma normalized_k1 : normPartition 1 2=fun m=>interactingFactor m*freeFactor m := by
  funext m;rw [normPartition,re1,re1];simp only [mul_zero,sinhc_zero,cosh_zero,mul_one]
  unfold interactingFactor freeFactor;field_simp [pi_pos.ne',(sinhc_pos _).ne',(cosh_pos _).ne']
lemma normalized_k2 : normPartition 2 2=fun m=>interactingFactor m*interactingFactor m := by
  funext m;rw [normPartition,re2,re2];simp only [mul_zero,sinhc_zero,one_pow,mul_one]
  unfold interactingFactor;field_simp [pi_pos.ne',(sinhc_pos _).ne'] <;> ring

def stripped (m:ℝ) := normPartition 1 2 m/(RankOneMass.Z 1 0 m/RankOneMass.Z 1 0 0)
theorem stripped_eq : stripped=interactingFactor := by
  funext m;rw [stripped,freeFactor_rank_one,normalized_k1];exact mul_div_cancel_right₀ _ (inv_ne_zero (cosh_pos _).ne')

lemma interacting_jet : EvenJet4 interactingFactor (-π^2/3) (7*π^4/15) := by
  have H := ((sinhc_jet.scale π).inv (fun x=>(sinhc_pos _).ne'))
  convert H using 1 <;> first | rfl | ring
lemma free_jet : EvenJet4 freeFactor (-π^2/4) (5*π^4/16) := by
  have H := ((cosh_jet.scale (π/2)).inv (fun x=>(cosh_pos _).ne'))
  convert H using 1 <;> first | rfl | ring

theorem k1_jet : EvenJet4 (normPartition 1 2) (-7*π^2/12) (307*π^4/240) := by
  rw [normalized_k1];convert interacting_jet.mul free_jet using 1 <;> ring
theorem k2_jet : EvenJet4 (normPartition 2 2) (-2*π^2/3) (8*π^4/5) := by
  rw [normalized_k2];convert interacting_jet.mul interacting_jet using 1 <;> ring
theorem stripped_jet : EvenJet4 stripped (-π^2/3) (7*π^4/15) := stripped_eq ▸ interacting_jet

theorem fourth_k1 : moment 1 2 4=307*π^4/15 := by
  have h:=fourth_moment (k:=1) (by decide) 2
  have hh:=k1_jet.ev 4 (by decide);change iteratedDeriv 4 (normPartition 1 2) 0=307*π^4/240 at hh
  linarith
theorem fourth_k2 : moment 2 2 4=128*π^4/5 := by
  have h:=fourth_moment (k:=2) (by decide) 2
  have hh:=k2_jet.ev 4 (by decide);change iteratedDeriv 4 (normPartition 2 2) 0=8*π^4/5 at hh
  linarith

end AdS4CFT3.MassGas.Two
