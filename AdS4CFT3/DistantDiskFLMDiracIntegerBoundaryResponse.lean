import AdS4CFT3.DistantDiskFLMDiracResponseBranch

/-!
# Fixed-source integer-mass Dirac boundary response

For m≥0 integer, the exact source and response branches have
opposite reflection parity in each chiral component. The source
coefficient of the horizon-regular solution is −c_m/p^m.
After fixing it, the response coefficient at physical dimension
Δ=3/2+m is (−1)^(m+1) p^(2m)/c_m² times the source amplitude in
the paired chiral basis. The actual momentum-spinor map restores
the normalized slash polarization; this is not a scalar correlator.
The parity projection separates the local/source expansion rather
than subtracting arbitrary finite terms.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracRadial

theorem growth_reflection (p z : ℝ) (m : ℕ) :
    (growing p m).f z=(-1:ℝ)^m*(decaying p m).f (-z) ∧
    (growing p m).g z= -(-1:ℝ)^m*(decaying p m).g (-z) := by
  rw [(growing_exact p z m).1,(growing_exact p z m).2,(decaying_exact p (-z) m).1,(decaying_exact p (-z) m).2]
  rw [show -p*(-z)=p*z by ring,show 1/(p*(-z))= -(1/(p*z)) by simp]
  constructor <;> ring

theorem reflection_parities (p z : ℝ) (m : ℕ) :
    (response p m).f (-z)=(-1:ℝ)^m*(response p m).f z ∧
    (response p m).g (-z)= -(-1:ℝ)^m*(response p m).g z ∧
    (sourcePart p m).f (-z)= -(-1:ℝ)^m*(sourcePart p m).f z ∧
    (sourcePart p m).g (-z)=(-1:ℝ)^m*(sourcePart p m).g z := by
  obtain ⟨F,G⟩:=growth_reflection p z m
  obtain ⟨U,V⟩:=growth_reflection p (-z) m
  rw [neg_neg] at U V
  have S : ((-1:ℝ)^m)^2=1 := by rw [←pow_mul, mul_comm m 2,pow_mul]; simp
  unfold response sourcePart linearComb; dsimp
  rw [U,V,F,G]; constructor
  · linear_combination (norm:=ring_nf) -((decaying p m).f (-z))/2*S
  constructor
  · linear_combination (norm:=ring_nf) -((decaying p m).g (-z))/2*S
  constructor
  · linear_combination (norm:=ring_nf) -((decaying p m).f (-z))/2*S
  · linear_combination (norm:=ring_nf) -((decaying p m).g (-z))/2*S

theorem exact_decomposition (p z : ℝ) (m : ℕ) :
    (decaying p m).f z=(sourcePart p m).f z+(response p m).f z ∧
    (decaying p m).g z=(sourcePart p m).g z+(response p m).g z := by
  unfold sourcePart response linearComb; dsimp; constructor <;> ring

def normalizedResponse (p s : ℝ) (m : ℕ) (z : ℝ) :=
  s/(-leading m/p^m)*(response p m).f z
def boundaryCoefficient (p : ℝ) (m : ℕ) := (-1:ℝ)^(m+1)*p^(2*m)/(leading m)^2

theorem exact_fixed_source_response {p : ℝ} (P : 0<p) (m : ℕ) (s : ℝ) :
    Tendsto (fun z:ℝ=>normalizedResponse p s m z/z^m) (𝓝[>] (0:ℝ)) (𝓝 (s*boundaryCoefficient p m)) := by
  have H:=(response_UV P m).1.const_mul (s/(-leading m/p^m))
  have E : s/(-leading m/p^m)*UVresponse p m=s*boundaryCoefficient p m := by
    unfold UVresponse boundaryCoefficient; rw [show 2*m=m*2 by omega,pow_mul,pow_succ]
    field_simp [P.ne',(leading_positive m).ne'] <;> ring
  rw [E] at H; apply H.congr; intro z; unfold normalizedResponse; ring

theorem dimension_zero : ∀p:ℝ,boundaryCoefficient p 0= -1 := by intro p; norm_num [boundaryCoefficient,leading]
theorem dimension_one : ∀p:ℝ,boundaryCoefficient p 1=p^2 := by intro p; norm_num [boundaryCoefficient,leading]
theorem dimension_two : ∀p:ℝ,boundaryCoefficient p 2= -p^4/9 := by intro p; norm_num [boundaryCoefficient,leading]

#print axioms reflection_parities
#print axioms exact_fixed_source_response
end AdS4CFT3.DistantDiskFLM.DiracRadial
