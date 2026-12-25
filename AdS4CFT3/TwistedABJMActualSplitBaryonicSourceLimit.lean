import AdS4CFT3.TwistedABJMActualSplitBaryonicEnvelope
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! # Exact actual baryonic difference-source coefficient

A real four-flavor tangent source changes the two lower angles by
+d and the two upper angles by -d, holding the natural strip
fixed. Comparison of nearby *actual* finite global saddles, together
with the exact independently proved continuum energy limit, squeezes
the physical real-row sum between finite difference quotients.

This is a difference-flux, not the universal all-ones flux. In
particular the vector-Weyl and wall-determinant terms in the
universal log handle are not determined by this result.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset Filter Real

def actualSplitBaryonicInverseDifference(a b d:ℝ):ℝ:=
  1/(a+d)+1/(Real.pi-a+d)-1/(b-d)-1/(Real.pi-b-d)

theorem actual_split_baryonic_continuum_derivative{k:ℕ}(hk:0<k){a b d:ℝ}
    (P:actualSplitNaturalParameters a b)(D:d∈actualSplitBaryonicDomain a b):
    HasDerivAt (actualSplitBaryonicContinuumValue k a b)
      (actualSplitBaryonicContinuumValue k a b d/2*actualSplitBaryonicInverseDifference a b d) d:=by
  have Par:=actual_split_baryonic_parameters P D
  have A:0<a+d:=Par.1 0 |>.1
  have B:0<Real.pi-a+d:=Par.1 1 |>.1
  have C:0<b-d:=Par.1 2 |>.1
  have F:0<Real.pi-b-d:=Par.1 3 |>.1
  have K:0<(k:ℝ):=by exact_mod_cast hk
  have M:0<actualSplitBaryonicProd a b d:=by unfold actualSplitBaryonicProd;positivity
  have L1:HasDerivAt (fun t:ℝ=>a+t) 1 d:=(hasDerivAt_id d).const_add a
  have L2:HasDerivAt (fun t:ℝ=>Real.pi-a+t) 1 d:=(hasDerivAt_id d).const_add _
  have L3:HasDerivAt (fun t:ℝ=>b-t) (-1) d:=(hasDerivAt_id d).const_sub b
  have L4:HasDerivAt (fun t:ℝ=>Real.pi-b-t) (-1) d:=(hasDerivAt_id d).const_sub _
  have J:=((L1.mul L2).mul L3).mul L4
  have X:HasDerivAt (actualSplitBaryonicProd a b)
      (actualSplitBaryonicProd a b d*actualSplitBaryonicInverseDifference a b d) d:=by
    convert J using 1
    · rfl
    · unfold actualSplitBaryonicProd actualSplitBaryonicInverseDifference
      dsimp
      field_simp [A.ne',B.ne',C.ne',F.ne'] <;>ring
  have Y:=X.const_mul (2*(k:ℝ))
  have Z:= (Y.sqrt (by exact (mul_pos (by positivity) M).ne')).div_const (3*Real.pi)
  let U:=2*(k:ℝ)*actualSplitBaryonicProd a b d
  have U0:0<U:=by unfold U;positivity
  have Sq:Real.sqrt U^2=U:=Real.sq_sqrt U0.le
  have NZ:Real.sqrt U≠0:=(Real.sqrt_pos.mpr U0).ne'
  convert Z using 1
  · rfl
  · unfold actualSplitBaryonicContinuumValue
    change Real.sqrt U/(3*Real.pi)/2*actualSplitBaryonicInverseDifference a b d=
      (2*(k:ℝ)*(actualSplitBaryonicProd a b d*actualSplitBaryonicInverseDifference a b d)/
        (2*Real.sqrt U))/(3*Real.pi)
    field_simp [NZ,Real.pi_ne_zero]
    nlinarith [congrArg (fun z:ℝ=>z*actualSplitBaryonicInverseDifference a b d) Sq]

theorem actual_split_baryonic_source_limit{k:ℕ}(hk:0<k){a b d:ℝ}
    (P:actualSplitNaturalParameters a b)(D:d∈actualSplitBaryonicDomain a b)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k a b d):
    Tendsto (fun n=>actualSplitBaryonicSource (Nat.succ_pos n) (S n)) atTop
      (𝓝 (actualSplitBaryonicContinuumValue k a b d/2*actualSplitBaryonicInverseDifference a b d)):=by
  let V:=actualSplitBaryonicContinuumValue k a b
  let v:=V d/2*actualSplitBaryonicInverseDifference a b d
  have H:HasDerivAt V v d:=actual_split_baryonic_continuum_derivative hk P D
  have ⟨Left,Right⟩:=hasDerivAt_iff_tendsto_slope_left_right.mp H
  have C:=actual_split_baryonic_actual_energy_limit hk P D S
  let p(n:ℕ):=actualSplitBaryonicSource (Nat.succ_pos n) (S n)
  have Domain:actualSplitBaryonicDomain a b∈𝓝 d:=isOpen_Ioo.mem_nhds D
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro q Q
    have Dom:∀ᶠ e:ℝ in 𝓝[>] d,e∈actualSplitBaryonicDomain a b:=
      mem_nhdsWithin_of_mem_nhds Domain
    have Pos:∀ᶠ e:ℝ in 𝓝[>] d,d<e:=self_mem_nhdsWithin
    obtain ⟨e,⟨E,ED⟩,qe⟩:=((Dom.and Pos).and (Right.eventually (Ioi_mem_nhds Q))).exists
    let T(n:ℕ):ActualSplitControlledSaddle (n+1) k a b e:=
      Classical.choice (actual_split_controlled_saddle_exists a b e P
        (actual_split_baryonic_center_allowed E) hk (Nat.succ_pos n))
    have B:=actual_split_baryonic_actual_energy_limit hk P E T
    have Q0:0<e-d:=sub_pos.mpr ED
    have Hs:q<(V e-V d)/(e-d):=by
      change q<slope V d e at qe
      simpa only [slope,smul_eq_mul,vsub_eq_sub,div_eq_mul_inv,mul_comm (e-d)⁻¹] using qe
    have L:Tendsto (fun n=>(actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (T n)-
        actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n))/(e-d)) atTop
        (𝓝 ((V e-V d)/(e-d))):=(B.sub C).div_const _
    filter_upwards [L.eventually (Ioi_mem_nhds Hs)] with n hn
    have I:=actual_split_baryonic_finite_supergradient (Nat.succ_pos n) hk P
      (actual_split_baryonic_center_allowed D) (actual_split_baryonic_center_allowed E) (S n) (T n)
    have J:(actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (T n)-
        actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n))/(e-d)≤p n:=
      (div_le_iff₀ Q0).mpr (by unfold p;linarith)
    exact lt_of_lt_of_le hn J
  · intro q Q
    have Dom:∀ᶠ e:ℝ in 𝓝[<] d,e∈actualSplitBaryonicDomain a b:=
      mem_nhdsWithin_of_mem_nhds Domain
    have Neg:∀ᶠ e:ℝ in 𝓝[<] d,e<d:=self_mem_nhdsWithin
    obtain ⟨e,⟨E,ED⟩,eq⟩:=((Dom.and Neg).and (Left.eventually (Iio_mem_nhds Q))).exists
    let T(n:ℕ):ActualSplitControlledSaddle (n+1) k a b e:=
      Classical.choice (actual_split_controlled_saddle_exists a b e P
        (actual_split_baryonic_center_allowed E) hk (Nat.succ_pos n))
    have B:=actual_split_baryonic_actual_energy_limit hk P E T
    have Q0:e-d<0:=sub_neg.mpr ED
    have Hs:(V e-V d)/(e-d)<q:=by
      change slope V d e<q at eq
      simpa only [slope,smul_eq_mul,vsub_eq_sub,div_eq_mul_inv,mul_comm (e-d)⁻¹] using eq
    have L:Tendsto (fun n=>(actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (T n)-
        actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n))/(e-d)) atTop
        (𝓝 ((V e-V d)/(e-d))):=(B.sub C).div_const _
    filter_upwards [L.eventually (Iio_mem_nhds Hs)] with n hn
    have I:=actual_split_baryonic_finite_supergradient (Nat.succ_pos n) hk P
      (actual_split_baryonic_center_allowed D) (actual_split_baryonic_center_allowed E) (S n) (T n)
    have J:p n≤(actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (T n)-
        actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n))/(e-d):=
      (le_div_iff_of_neg Q0).mpr (by unfold p;linarith)
    exact lt_of_le_of_lt J hn

theorem actual_split_baryonic_real_matter_rows_limit{k:ℕ}(hk:0<k){a b d:ℝ}
    (P:actualSplitNaturalParameters a b)(D:d∈actualSplitBaryonicDomain a b)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k a b d):
    Tendsto (fun n:ℕ=>(∑i:Fin (n+1),∑j:Fin (n+1),actualSplitPairedR a b
      (actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)) (S n).δ i j)/
        (2*Real.pi*(((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ)))) atTop
      (𝓝 (actualSplitBaryonicContinuumValue k a b d/2*actualSplitBaryonicInverseDifference a b d)):=by
  apply (actual_split_baryonic_source_limit hk P D S).congr
  intro n
  exact actual_split_baryonic_original_source_exact (Nat.succ_pos n) hk P
    (actual_split_baryonic_center_allowed D) (S n)

#print axioms actual_split_baryonic_continuum_derivative
#print axioms actual_split_baryonic_real_matter_rows_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
