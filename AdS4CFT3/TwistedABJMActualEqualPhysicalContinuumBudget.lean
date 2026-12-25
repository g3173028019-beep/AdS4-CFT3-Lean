import AdS4CFT3.TwistedABJMActualEqualPhysicalHistogram
import Mathlib.Algebra.Order.Chebyshev
/-! # Actual empirical macroscopic interval and tail bounds

The physical unit-bin L² estimate bounds the square of the
occupation in any real interval of length L by
(L+2) times the actual global squared-bin budget. In physical
scaled radii x/sqrt N this becomes a uniform modulus
(constant * (length+2/sqrt N)) for squared probability.
The actual first moment separately controls all tails.
This establishes the main finite-rank compactness estimates
without assuming a priori root-density regularity.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N k:ℕ}

def actualEqualPhysicalInterval(x:ActualPairedRealPoint N)(a b:ℝ):Finset (Fin N):=
  univ.filter (fun i=>a≤x i∧x i≤b)

theorem actual_equal_physical_interval_histogram_card(x:ActualPairedRealPoint N){a b:ℝ}(H:a≤b):
    ((actualEqualPhysicalInterval x a b).card:ℝ)^2≤
      (b-a+2)*(∑m∈actualEqualPhysicalBinSupport x,((actualEqualPhysicalBinFiber x m).card:ℝ)^2):=by
  let J:=actualEqualPhysicalInterval x a b
  let K:=Finset.Icc (⌊a⌋:ℤ) ⌊b⌋
  let T:=K∩actualEqualPhysicalBinSupport x
  let f:=fun m:ℤ=>((actualEqualPhysicalBinFiber x m).card:ℝ)
  have Maps:∀i∈J,actualEqualPhysicalBin x i∈T:=by
    intro i hi
    obtain ⟨L,U⟩: a≤x i∧x i≤b:=(mem_filter.mp hi).2
    exact mem_inter.mpr ⟨mem_Icc.mpr ⟨Int.floor_mono L,Int.floor_mono U⟩,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have S:(J.card:ℝ)≤∑m∈T,f m:=by
    have E:=Finset.sum_fiberwise_of_maps_to Maps (fun _=>1:Fin N→ℝ)
    have E':(J.card:ℝ)=∑m∈T,((J.filter fun i=>actualEqualPhysicalBin x i=m).card:ℝ):=by
      simpa using E.symm
    rw [E']
    apply Finset.sum_le_sum
    intro m _
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have C:(T.card:ℝ)≤b-a+2:=by
    have E:(T.card:ℝ)≤(K.card:ℝ):=by
      exact_mod_cast Finset.card_le_card (inter_subset_left (s₁:=K) (s₂:=actualEqualPhysicalBinSupport x))
    have Z:((K.card:ℕ):ℤ)=⌊b⌋+1-⌊a⌋:=
      Int.card_Icc_of_le _ _ (by linarith [Int.floor_mono H])
    have Q:(K.card:ℝ)=((⌊b⌋:ℤ):ℝ)+1-((⌊a⌋:ℤ):ℝ):=by exact_mod_cast Z
    linarith [Int.floor_le b,Int.lt_floor_add_one a]
  have D:(∑m∈T,f m^2)≤∑m∈actualEqualPhysicalBinSupport x,f m^2:=
    Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _=>sq_nonneg _)
  have SC:(∑m∈T,f m)^2≤(T.card:ℝ)*(∑m∈T,f m^2):=sq_sum_le_card_mul_sum_sq
  calc
    _≤(∑m∈T,f m)^2:=pow_le_pow_left₀ (by positivity) S 2
    _≤_:=SC
    _≤_:=mul_le_mul C D (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by linarith)

theorem actual_equal_physical_scaled_interval_mass(hN:0<N)(S:ActualEqualPairedControlledSaddle N k)
    {a b:ℝ}(H:a≤b):
    (((actualEqualPhysicalInterval S.x (Real.sqrt (N:ℝ)*a) (Real.sqrt (N:ℝ)*b)).card:ℝ)/(N:ℝ))^2≤
      (actualEqualEnergyCapConstant k/actualEqualCentralPhaseDefect 2)*(b-a+2/Real.sqrt (N:ℝ)):=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have s2:=Real.sq_sqrt n0.le
  have E:=actual_equal_physical_interval_histogram_card S.x (mul_le_mul_of_nonneg_left H s0.le)
  have P:=actual_equal_physical_histogram_l2 hN S
  have Q:=E.trans (mul_le_mul_of_nonneg_left P (by nlinarith [mul_nonneg s0.le (sub_nonneg.mpr H)]))
  rw [div_pow,div_le_iff₀ (by positivity)]
  have N2:(N:ℝ)^2=Real.sqrt (N:ℝ)*(N:ℝ)*Real.sqrt (N:ℝ):=by
    calc
      _=(N:ℝ)*(Real.sqrt (N:ℝ))^2:=by rw [s2];ring
      _=_:=by ring
  have ID:(actualEqualEnergyCapConstant k/actualEqualCentralPhaseDefect 2)*
      (b-a+2/Real.sqrt (N:ℝ))*(N:ℝ)^2=
      (Real.sqrt (N:ℝ)*b-Real.sqrt (N:ℝ)*a+2)*
        (actualEqualEnergyCapConstant k/actualEqualCentralPhaseDefect 2*(N:ℝ)*Real.sqrt (N:ℝ)):=by
    rw [N2]
    field_simp [ne_of_gt s0]
    <;> ring
  rw [ID]
  exact Q

def actualEqualPhysicalOuterLabels(x:ActualPairedRealPoint N)(R:ℝ):Finset (Fin N):=
  univ.filter (fun i=>R*Real.sqrt (N:ℝ)≤|x i|)

theorem actual_equal_physical_scaled_tail_mass(hN:0<N)(hk:0<k)(S:ActualEqualPairedControlledSaddle N k)
    {R:ℝ}(r0:0<R):
    ((actualEqualPhysicalOuterLabels S.x R).card:ℝ)/(N:ℝ)≤
      (8*actualEqualEnergyCapConstant k/(k:ℝ))/R:=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  let J:=actualEqualPhysicalOuterLabels S.x R
  have A:(J.card:ℝ)*(R*Real.sqrt (N:ℝ))≤∑i:Fin N,|S.x i|:=calc
    _=(∑i∈J,R*Real.sqrt (N:ℝ)):=by simp [nsmul_eq_mul]
    _≤∑i∈J,|S.x i|:=Finset.sum_le_sum fun i hi=>(mem_filter.mp hi).2
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _=>abs_nonneg _)
  have B:=A.trans (actual_equal_physical_first_moment hN hk S)
  rw [←mul_assoc] at B
  have C:=le_of_mul_le_mul_right B s0
  change (J.card:ℝ)/(N:ℝ)≤_
  rw [div_le_div_iff₀ n0 r0]
  linarith

#print axioms actual_equal_physical_scaled_interval_mass
#print axioms actual_equal_physical_scaled_tail_mass
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
