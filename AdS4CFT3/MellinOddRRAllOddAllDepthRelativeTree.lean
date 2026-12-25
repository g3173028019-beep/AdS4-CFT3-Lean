import AdS4CFT3.MellinOddKKAllDepthRelativePrimary
import AdS4CFT3.MellinOddRRAllOddUniversalTreeLeading
import AdS4CFT3.MellinOddRRAllOddTreeCut
/-!
# All-depth independent tree cut relative to the first odd shell

The absolute free spinning Gram norms, leading charge gains
and actual all-depth tree primaries are separately normalized
by their original first-shell quantities. The remaining
dimensionless coefficient is a true charge sum whose product
lengths are bounded by depth, independent of the incoming
spin label. There is no RR loop source in this definition.
-/
namespace AdS4CFT3.MellinOddRRAllOddAllDepthRelativeTree
open Finset
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddKKAllDepthRelativePrimary (gain)
open MellinOddRRAllOddUniversalTreeLeading (leadRatio)
open MellinOddRRAllOddUniversalTreeNormLadders (normRatio)
open MellinOddRRAllOddTreeCut (vertex prediction)
noncomputable section

def vertexRatio (r b l:ℕ):ℚ:=
    gravity b/gravity 0*leadRatio b (2*l)*gain (2*b+3) (r-b) l

theorem gravity0:gravity 0≠0:=by
  norm_num [gravity,MellinOddKKFiniteTwistCutFrame.h,MellinOddKKFiniteTwistCutFrame.f,
    Nat.doubleFactorial,Nat.factorial]

theorem vertex_exact (r b l:ℕ):
    vertex r b l=(gravity 0*spectrum 3 0 l)*vertexRatio r b l:=by
  let p:=2*b+3
  have P:1<((p:ℕ):ℚ):=by unfold p;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have C:((p:ℕ):ℚ)=2*(b:ℚ)+3:=by unfold p;push_cast;ring
  unfold vertex vertexRatio
  rw [←C,MellinOddKKAllDepthRelativePrimary.actual p (r-b) l P]
  unfold p
  rw [MellinOddRRAllOddUniversalTreeLeading.leading_actual]
  field_simp [gravity0] <;> ring

def relative (r l:ℕ):ℚ:=
    ∑b∈range (r+1),vertexRatio r b l^2/normRatio r b (2*l)

theorem actual (r l:ℕ):prediction r l=prediction 0 l*relative r l:=by
  rw [MellinOddRRAllOddTreeCut.zero]
  unfold prediction relative
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro b B
  have H:b≤r:=by have:=mem_range.mp B;omega
  rw [vertex_exact,MellinOddRRAllOddUniversalTreeNormLadders.exact r b (2*l) H]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddAllDepthRelativeTree
