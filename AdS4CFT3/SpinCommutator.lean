import AdS4CFT3.FullKosmann
/-! Common associative-algebra identities for the active orbital bracket. -/
namespace AdS4CFT3.SpinCommutator
def br {A : Type*} [Ring A] (x y : A) := x*y-y*x
def left (𝕜 : Type*) [CommRing 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A] (S : A) : A→ₗ[𝕜]A where
  toFun := br S
  map_add' x y := by simp only [br,mul_add,add_mul];abel
  map_smul' t x := by simp only [br,mul_smul_comm,smul_mul_assoc,smul_sub,RingHom.id_apply]

theorem deriv_rule {A : Type*} [Ring A] (S U V : A) : br S (br U V)=br (br S U) V+br U (br S V) := by
  simp only [br,mul_sub,sub_mul,mul_assoc];abel
theorem jacobi {A : Type*} [Ring A] (S U V : A) : br (br S U) V=br S (br U V)-br U (br S V) := by
  rw [deriv_rule S U V];abel
end AdS4CFT3.SpinCommutator
