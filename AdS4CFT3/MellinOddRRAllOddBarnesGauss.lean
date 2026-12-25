import AdS4CFT3.MellinOddRRAllOddBarnesWeights
import AdS4CFT3.MellinOddRRAllOddMoments
/-!
# Exact all-twist, all-Barnes-column unweighted Gauss sum

The true reciprocal-factorial ladder has a finite telescoper
(k+1)W(k+1)-kW(k). Its coefficients are the physical
Gamma denominator differences. The old signed base sum
and the genuine vanishing boundary fix every extra column.
The proof retains the negative r=0,k=0 term explicitly.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesGauss
open Real Filter Finset
open scoped Topology
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddRRAllOddBarnesWeights (W lower lower_real)
open MellinOddRRAllOddMomentCoefficients (D₀)
noncomputable section

def D (r j:ℕ):ℚ:=((r:ℚ)+j+5/2)*((j:ℚ)+9/2)

def base (r:ℕ):ℚ:=128/(105*D₀ r)
def S (r j:ℕ):ℚ:=base r*poch 3 j/(poch ((r:ℚ)+5/2) j*poch (9/2) j)

theorem diff (r j k:ℕ):((k:ℚ)+1)*W r j (k+1)-k*W r j k=
    -((j:ℚ)+3)*W r j k+D r j*W r (j+1) k:=by
  rw [MellinOddRRAllOddBarnesWeights.radial_step,W]
  unfold D
  field_simp (disch:=positivity) <;> ring

theorem telescope (r j N:ℕ):
    D r j*(∑k∈range N,W r (j+1) k)=N*W r j N+((j:ℚ)+3)*(∑k∈range N,W r j k):=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ,sum_range_succ,mul_add,ih]
    push_cast
    linear_combination -(diff r j N)

theorem prefix_sum (r j N:ℕ):
    ∑k∈range N,(W r (j+1) k:ℝ)=
      ((N:ℝ)*(W r j N:ℝ)+((j:ℝ)+3)*∑k∈range N,(W r j k:ℝ))/(D r j:ℝ):=by
  have H:=congrArg (fun x:ℚ=>(x:ℝ)) (telescope r j N)
  push_cast at H
  have P:0<(D r j:ℝ):=by unfold D;push_cast;positivity
  apply (eq_div_iff P.ne').2
  linear_combination H

theorem S_base (r:ℕ):S r 0=base r:=by simp [S,poch]

theorem S_step (r j:ℕ):S r (j+1)=((j:ℚ)+3)*S r j/D r j:=by
  unfold S D
  rw [poch,poch,poch]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem hasSum_signed {f:ℕ→ℝ} {v:ℝ}
    (P:∀k,0≤f (k+1)) (H:Tendsto (fun N:ℕ=>∑k∈range N,f k) atTop (𝓝 v)):
    HasSum f v:=by
  have E:(fun N:ℕ=>∑k∈range N,f (k+1))=
      fun N:ℕ=>(∑k∈range (N+1),f k)-f 0:=by
    funext N
    rw [sum_range_succ',add_sub_cancel_right]
  have H':HasSum (fun k=>f (k+1)) (v-f 0):=by
    apply (hasSum_iff_tendsto_nat_of_nonneg P _).2
    rw [E]
    exact (H.comp (tendsto_add_atTop_nat 1)).sub_const (f 0)
  convert H'.zero_add using 1 <;> ring

theorem summed (r j:ℕ):HasSum (fun k:ℕ=>(W r j k:ℝ)) ((S r j:ℝ)/π):=by
  induction j with
  | zero=>
    rw [S_base]
    unfold base
    push_cast
    convert MellinOddRRAllOddMoments.summed0 r using 1 <;> (try simp only [W]) <;> ring
  | succ j ih=>
    apply hasSum_signed (fun k=>by exact_mod_cast MellinOddRRAllOddBarnesWeights.tail_nonnegative r (j+1) k)
    simp only [prefix_sum]
    have H:=((MellinOddRRAllOddBarnesWeights.boundary r j).add
      (ih.tendsto_sum_nat.const_mul ((j:ℝ)+3))).div_const (D r j:ℝ)
    rw [S_step]
    convert H using 2 <;> push_cast <;> ring

#print axioms summed
end
end AdS4CFT3.MellinOddRRAllOddBarnesGauss
