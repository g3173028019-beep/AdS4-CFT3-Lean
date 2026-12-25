import AdS4CFT3.TiltedCoerciveTent
import AdS4CFT3.QuantumFreeEnergyLower

/-! # Global finite-particle energy bound for the imaginary-mass ensemble
Uses the same finite exponential-mode expansion of the exact logarithm
as in QuantumFreeEnergyLower. The asymmetry alters the cubic certificate
by precisely (1−w²)⁻¹, leaving the boundary-gradient cost unchanged. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Set Filter
open scoped Topology

/-- Abstract Gram square completion, valid for every square-integrable
reproducing test, not just a symmetric or asymmetric tent. -/
theorem gram_dual {c : ℝ} (hc:0<c) (h ψ:ℝ→ℝ)
    (hI : ∀a:ℝ,Integrable (fun t=>feature c a t*ψ t))
    (hR : ∀a:ℝ,(∫t,feature c a t*ψ t)=h a)
    (hQ : Integrable (fun t=>ψ t^2)) {n:ℕ} (x:Fin n→ℝ) (u:ℝ) :
    u*(∑i,h (x i))-u^2*(∫t,ψ t^2)/(4*c) ≤ (∑i,∑j,exp (-c*|x i-x j|))/2 := by
  let G (t : ℝ) := ∑ i, feature c (x i) t
  have hg (t : ℝ) : G t ^ 2 = ∑ i, ∑ j, feature c (x i) t*feature c (x j) t := by
    simp only [G,sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; exact mul_comm _ _
  have hgI : Integrable (fun t => G t^2) := by
    simp_rw [hg]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => feature_product_integrable hc _ _
  have hgV : (∫ t, G t^2) = (∑ i, ∑ j, Real.exp (-c*|x i-x j|))/(2*c) := by
    simp_rw [hg]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => feature_product_integrable hc _ _))]
    simp_rw [integral_finsetSum _ (fun j _ => feature_product_integrable hc _ _),feature_gram hc,
      ← Finset.sum_div]
  have htI : Integrable (fun t => G t*ψ t) := by
    simp only [G,Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => hI _
  have htV : (∫ t, G t*ψ t) = ∑ i, h (x i) := by
    simp only [G,Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => hI _)]
    simp_rw [hR]
  have hpos : 0 ≤ ∫ t, ((2*c)^2*G t^2 - (4*c*u)*(G t*ψ t)) +
      u^2*ψ t^2 := by
    apply integral_nonneg; intro t
    change 0 ≤ (2*c)^2*G t^2 - (4*c*u)*(G t*ψ t) + u^2*(ψ t)^2
    calc 0 ≤ (2*c*G t - u*ψ t)^2 := sq_nonneg _
         _ = _ := by ring
  have hi₁ : Integrable (fun t => (2*c)^2*G t^2 - (4*c*u)*(G t*ψ t)) :=
    (hgI.const_mul _).sub (htI.const_mul _)
  rw [integral_add hi₁ ((hQ).const_mul (u^2)),
    integral_sub (hgI.const_mul _) (htI.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,hgV,htV] at hpos
  field_simp at hpos ⊢
  nlinarith only [hpos]

theorem exp_tent_W {w c A:ℝ} (hw:|w|<1) (hc:0<c) (hA:0≤A) {n:ℕ} (x:Fin n→ℝ) (u:ℝ) :
    u*(∑i,tentW w A (x i))-u^2*(A/(2*c)+c*A^3/(6*gap w))≤(∑i,∑j,exp (-c*|x i-x j|))/2 := by
  have hh:=gram_dual hc (tentW w A) (testW w c A) (feature_int w c A) (reproduce hw hA c) (test_sq_int w c A) x u
  rw [test_sq_mass hw hA] at hh
  apply le_trans (le_of_eq ?_) hh
  have hg:0<gap w := (slopes hw).2.2
  field_simp <;> ring

private theorem single_mode_W {w k A : ℝ} (hw:|w|<1) (hk : 0 < k) (hA : 0 ≤ A) {n : ℕ}
    (x : Fin n → ℝ) (v : ℝ) (j : ℕ) :
    v*(2*strength j/modeRate k j)/2*(∑ i, tentW w A (x i))
      -v^2*A/2*(strength j/modeRate k j^3)
      -v^2*A^3/(12*gap w)*(2*strength j/modeRate k j)
      -(n:ℝ)/2*strength j ≤ pairSum (fun i l => mode k j (x i - x l)) := by
  let c := modeRate k j
  let a := strength j
  have hc : 0 < c := div_pos (oddFreq_pos _) hk
  have ha : 0 < a := div_pos (by norm_num) (oddFreq_pos _)
  let K (i l : Fin n) := Real.exp (-c*|x i-x l|)
  have hS (i l : Fin n) : K i l = K l i := by unfold K; rw [abs_sub_comm]
  have hZ : (∑ i, ∑ l, K i l) = (n:ℝ)+2*pairSum K := by
    rw [diagonal_pair_decomposition K hS]; simp [K]
  have h := mul_le_mul_of_nonneg_left (exp_tent_W hw hc hA x (v/c)) ha.le
  change a*(_ - _) ≤ a*((∑ i, ∑ l, K i l)/2) at h
  rw [hZ] at h
  have hp : pairSum (fun i l => mode k j (x i - x l)) = a*pairSum K := by
    simp only [pairSum,mode,a,K,c,strength,modeRate,Finset.mul_sum]
  rw [hp]
  change v*(2*a/c)/2*_ - v^2*A/2*(a/c^3) - v^2*A^3/(12*gap w)*(2*a/c) -
    (n:ℝ)/2*a ≤ a*pairSum K
  have hg:0<gap w := (slopes hw).2.2
  field_simp at h ⊢
  nlinarith only [h]

/-- Sharp coefficient and explicit finite-configuration error; applies to the *exact* logarithm
of the pair factor. No empirical measure limit, equilibrium assumption, or Weyl law is postulated. -/
theorem interaction_W {w k A : ℝ} (hw:|w|<1) (hk : 0 < k) (hA : 0 ≤ A) {n : ℕ}
    (x : Fin n → ℝ) (hx : Function.Injective x) (v : ℝ) (m : ℕ) :
    v*partialMass k m/2*(∑ i, tentW w A (x i))
      -v^2*A/2*boundaryCost k m -v^2*A^3/(12*gap w)*partialMass k m
      -(n:ℝ)/2*selfCost m ≤ pairSum (fun i j => interaction k (x i-x j)) := by
  have hb := Finset.sum_le_sum (s := Finset.range m) (fun j _ => single_mode_W hw hk hA x v j)
  have hle : (∑ j ∈ Finset.range m, pairSum fun i l => mode k j (x i-x l)) ≤
      pairSum (fun i l => interaction k (x i-x l)) := by
    unfold pairSum
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro l hl
    have hil : i < l := (Finset.mem_filter.mp hl).2
    exact finite_modes_le hk (sub_ne_zero.mpr (fun h => hil.ne (hx h))) m
  apply le_trans _ (hb.trans hle)
  unfold partialMass boundaryCost selfCost
  simp only [Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div,Finset.sum_mul,
    mul_div_assoc]
  apply le_of_eq
  ring_nf
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range m)]
  ring

/-- Deterministic energy inequality in the rescaled linear trap. -/
theorem trap_energy_W {w k A : ℝ} (hw:|w|<1) (hk : 0 < k) (hA : 0 ≤ A) {n m : ℕ}
    (hm : 0 < m) (x : Fin n → ℝ) (hx : Function.Injective x) (s : ℝ) (hs : 0 ≤ s) :
    s*(n:ℝ)*A/2 - (s/partialMass k m)^2*A/2*boundaryCost k m
      -(s/partialMass k m)^2*A^3/(12*gap w)*partialMass k m -(n:ℝ)/2*selfCost m ≤
      s/2*(∑ i, trap w (x i))+pairSum (fun i j => interaction k (x i-x j)) := by
  have h := interaction_W hw hk hA x hx (s/partialMass k m) m
  have hm' := partialMass_pos hk hm
  rw [div_mul_cancel₀ _ hm'.ne'] at h
  have ht : (n:ℝ)*A ≤ (∑ i, trap w (x i)) + ∑ i, tentW w A (x i) := by
    rw [← Finset.sum_add_distrib]
    calc (n:ℝ)*A = ∑ _i : Fin n, A := by simp
         _ ≤ _ := Finset.sum_le_sum (fun i _ => by unfold tentW; linarith [le_max_left (A-trap w (x i)) 0])
  nlinarith only [h,mul_le_mul_of_nonneg_left ht hs]

end AdS4CFT3.MassGas.Tilt
