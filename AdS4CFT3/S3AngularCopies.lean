import AdS4CFT3.S3Spectator
import AdS4CFT3.CurlIntertwiner
/-! # Derivatives on the individual spectator modes of the actual sphere
Lagrange interpolation supplies a single weighted family at each degree and
left index. The weights are independent of the right orbital index; consequently
each true differential operator repeats its matrix on all ℓ+1 spectator copies.
-/
noncomputable section
namespace AdS4CFT3.OneLoop.MatrixModes
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.Angular AdS4CFT3.OneLoop.Angular.Vector
def weighted {n:ℕ} (w:Fin n→ℂ) (f:Fin n→H→ℂ) (q:H) : ℂ := ∑i,w i*f i q
private theorem wdiff {n:ℕ} (w:Fin n→ℂ) {f:Fin n→H→ℂ} {q:H}
    (hf:∀i,DifferentiableAt ℝ (f i) q) : DifferentiableAt ℝ (weighted w f) q :=
  DifferentiableAt.fun_sum fun i _ => (hf i).const_mul (w i)
theorem E_weighted {n:ℕ} (w:Fin n→ℂ) {f:Fin n→H→ℂ} {q:H}
    (hf:∀i,DifferentiableAt ℝ (f i) q) (j:Fin 3) :
    E j (weighted w f) q=∑i,w i*E j (f i) q := by
  unfold E weighted
  rw [fderiv_fun_sum (fun i _ => (hf i).const_mul (w i))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl;intro i _
  rw [((hf i).hasFDerivAt.const_mul (w i)).fderiv];simp
def weight (l m : ℕ) (i:Fin (l+1)) : ℂ := (Lagrange.basis Finset.univ node i).coeff m
def physicalY {l:ℕ} (m r:Fin (l+1)) : H→ℂ :=
  weighted (weight l m.val) (fun i => orbital 1 (node i) r)
theorem physicalY_restrict {l:ℕ} (m r:Fin (l+1)) (q:S3) :
    physicalY m r q.val=Y l (r,m) q := by
  have he:r.val+(l-r.val)=l:=by have:=r.isLt;omega
  have h:=congrArg (fun f:CC => f q) (interpolation_le l r.val (l-r.val) m.val he.le)
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] at h
  exact h.symm
def spinVec (s:Fin 2) (f:H→ℂ) : SpinField := if s=0 then up f else down f
private theorem spin_weighted {n:ℕ} (w:Fin n→ℂ) {f:Fin n→H→ℂ} {q:H} (hq:‖q‖=1)
    (hf:∀i,DifferentiableAt ℝ (f i) q) (s a:Fin 2) :
    geometricDirac (spinVec s (weighted w f)) q a=
      ∑i,w i*geometricDirac (spinVec s (f i)) q a := by
  fin_cases s <;> fin_cases a <;>
    simp [spinVec,geometricDirac_up _ hq,geometricDirac_down _ hq,E_weighted w hf,
      weighted,Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring
private theorem curl_weighted {n:ℕ} (w:Fin n→ℂ) {f:Fin n→H→ℂ} {q:H} (hq:‖q‖=1)
    (hf:∀i,DifferentiableAt ℝ (f i) q) (s a:Fin 3) :
    geoCurl (polarForm s (weighted w f)) q a=
      ∑i,w i*geoCurl (polarForm s (f i)) q a := by
  rw [polar_curl _ hq (wdiff w hf)]
  simp_rw [polar_curl _ hq (hf _)]
  fin_cases a <;> simp [cartCurl,weighted,E_weighted w hf,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring
private theorem coeff_swap {n k:ℕ} (w:Fin n→ℂ) (d:Fin k→ℂ) (f:Fin n→Fin k→ℂ) :
    (∑i,w i*∑z,d z*f i z)=∑z,d z*∑i,w i*f i z := by
  simp only [Finset.mul_sum];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro z _
  apply Finset.sum_congr rfl;intro i _;ring
private theorem mix_sum {n:ℕ} (w A B C:Fin n→ℂ) (k:Fin 3) :
    (∑i,w i*basisMix (A i) (B i) (C i) k)=
      basisMix (∑i,w i*A i) (∑i,w i*B i) (∑i,w i*C i) k := by
  fin_cases k <;> simp [basisMix,Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> ring
theorem dirac_on_spectator {l:ℕ} (m:Fin (l+1)) (b:Raw l) {q:H} (hq:‖q‖=1) :
    geometricDirac (spinVec b.1 (physicalY m b.2)) q=
      (fun a=>∑z:Fin (l+1),diracMatrix l (a,z) b*physicalY m z q) := by
  let w:=weight l m.val
  have hf (i:Fin (l+1)): DifferentiableAt ℝ (orbital 1 (node i) b.2) q:=mode_diff ..
  funext a
  rw [physicalY,spin_weighted w hq hf]
  have he (i:Fin (l+1)): geometricDirac (spinVec b.1 (orbital 1 (node i) b.2)) q a=
      ∑z,diracMatrix l (a,z) b*orbital 1 (node i) z q :=
    congrFun (dirac_intertwines 1 (node i) b hq) a
  simp_rw [he]
  exact coeff_swap w _ _
def curlRow {l:ℕ} (m b:Fin (l+1)) (a s:Fin 3) (q:H) : ℂ :=
  ∑z:Fin (l+1),curlMatrix l (a,z) (s,b)*physicalY m z q
theorem curl_on_spectator {l:ℕ} (m b:Fin (l+1)) (s:Fin 3) {q:H} (hq:‖q‖=1) :
    geoCurl (polarForm s (physicalY m b)) q=
      basisMix (curlRow m b 0 s q) (curlRow m b 1 s q) (curlRow m b 2 s q) := by
  let w:=weight l m.val
  have hf (i:Fin (l+1)): DifferentiableAt ℝ (orbital 1 (node i) b) q:=mode_diff ..
  funext a
  rw [physicalY,curl_weighted w hq hf]
  simp_rw [curl_intertwines 1 _ s b hq]
  rw [mix_sum]
  have he (k:Fin 3) : (∑i,w i*synthesizedRow 1 (node i) k s b q)=curlRow m b k s q:=
    coeff_swap w _ _
  rw [he,he,he]
#print axioms dirac_on_spectator
#print axioms curl_on_spectator
end AdS4CFT3.OneLoop.MatrixModes
