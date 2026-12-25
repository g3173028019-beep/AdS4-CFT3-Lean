import AdS4CFT3.MellinMixedKKGaussianNodes
/-!
# The upper optical extremizer: endpoint masses and two interior angles

The matching four-atom law is given in radicals. Its endpoint masses
are nonzero (128/525 and 1/21), so excluding endpoint events would
change the inverse problem. All six moments are checked exactly in ℝ.
-/
namespace AdS4CFT3.MellinMixedKKLobattoNodes
open Real Set Finset
open MellinMixedKKSixMomentHermite (lobatto moments upper signed_lobatto)
open MellinMixedKKAtomicSaturation (Rule)
noncomputable section

def radical:ℝ:=sqrt 15
theorem square:radical^2=15:=sq_sqrt (by norm_num)
theorem bounds:0≤radical ∧ radical≤4:=by
  refine ⟨sqrt_nonneg _,?_⟩;nlinarith only [square,sq_nonneg (radical-4)]

def nodes:Fin 4→ℝ:=![1/2,(24-radical)/33,(24+radical)/33,1]
def weights:Fin 4→ℝ:=![128/525,radical/50+62/175,62/175-radical/50,1/21]

theorem allowed (i:Fin 4):nodes i∈Icc (1/2:ℝ) 1:=by
  obtain ⟨lo,hi⟩:=bounds
  fin_cases i <;> norm_num [nodes] <;> constructor <;> linarith

theorem positive (i:Fin 4):0<weights i:=by
  obtain ⟨lo,hi⟩:=bounds
  fin_cases i <;> norm_num [weights] <;> linarith

theorem lower_interior:lobatto ((24-radical)/33)=0:=by
  unfold lobatto;linear_combination (1/33)*square
theorem upper_interior:lobatto ((24+radical)/33)=0:=by
  unfold lobatto;linear_combination (1/33)*square

theorem zero (i:Fin 4):MellinMixedKKSixMomentHermite.poly .lobatto (nodes i)=0:=by
  rw [signed_lobatto]
  fin_cases i <;> norm_num [nodes,lower_interior,upper_interior]

theorem exact_six (k:ℕ) (small:k≤5):∑i,weights i*nodes i^k=moments k:=by
  have r3:radical^3=15*radical:=by rw [pow_succ,square]
  have r4:radical^4=225:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,square];norm_num
  have r5:radical^5=225*radical:=by rw [pow_succ,r4]
  have r6:radical^6=3375:=by rw [show (6:ℕ)=2*3 by decide,pow_mul,square];norm_num
  rcases k with _|_|_|_|_|_|k
  any_goals omega
  all_goals norm_num [Fin.sum_univ_succ,weights,nodes,moments]
  all_goals ring_nf
  all_goals norm_num [square,r3,r4,r5,r6] <;> ring

def rule:Rule 4:=⟨nodes,weights,positive,allowed,exact_six⟩

theorem extremal {x:ℝ} (hx:0<x) (hu:x≤1):
    MellinMixedKKSixMomentAngularEnvelope.signal nodes rule.law x=upper x :=
  rule.upper_law zero hx hu

#print axioms extremal
end
end AdS4CFT3.MellinMixedKKLobattoNodes
