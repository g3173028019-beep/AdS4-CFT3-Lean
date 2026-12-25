import AdS4CFT3.TwistedABJMActualEqualPhysicalConcentration
/-! # Finite unit-bin L² control from the actual interacting saddle

For any partition of the radial labels into unit cells, the
sum of squared occupations is paid for by the true central
two-body potential. This is stronger than only controlling
the worst shell; after physical x/sqrt N scaling, it bounds
the histogram L² density uniformly, without presupposing
a smooth continuum root density.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N k:ℕ}

def actualEqualPhysicalBin(x:ActualPairedRealPoint N)(i:Fin N):ℤ:=⌊x i⌋

def actualEqualPhysicalBinSupport(x:ActualPairedRealPoint N):Finset ℤ:=univ.image (actualEqualPhysicalBin x)

def actualEqualPhysicalBinFiber(x:ActualPairedRealPoint N)(a:ℤ):Finset (Fin N):=
  univ.filter (fun i=>actualEqualPhysicalBin x i=a)

theorem actual_equal_physical_same_bin_close(x:ActualPairedRealPoint N)
    {i j:Fin N}(H:actualEqualPhysicalBin x i=actualEqualPhysicalBin x j):
    |x j-x i|≤1:=by
  have a:=Int.floor_le (x i)
  have b:=Int.floor_le (x j)
  have c:=Int.lt_floor_add_one (x i)
  have d:=Int.lt_floor_add_one (x j)
  unfold actualEqualPhysicalBin at H
  rw [H] at a c
  exact (abs_lt.mpr ⟨by linarith,by linarith⟩).le

theorem actual_equal_physical_histogram_identity(x:ActualPairedRealPoint N):
    actualEqualCentralPhaseDefect 2*
      (∑a∈actualEqualPhysicalBinSupport x,((actualEqualPhysicalBinFiber x a).card:ℝ)^2)=
      ∑i:Fin N,∑j∈actualEqualPhysicalBinFiber x (actualEqualPhysicalBin x i),
        actualEqualCentralPhaseDefect 2:=by
  have M:∀i∈(univ:Finset (Fin N)),actualEqualPhysicalBin x i∈actualEqualPhysicalBinSupport x:=by
    intro i hi
    exact mem_image.mpr ⟨i,hi,rfl⟩
  rw [Finset.mul_sum,←Finset.sum_fiberwise_of_maps_to M
    (fun i=>(∑j∈actualEqualPhysicalBinFiber x (actualEqualPhysicalBin x i),actualEqualCentralPhaseDefect 2))]
  apply Finset.sum_congr rfl
  intro a _
  have E:(∑i∈actualEqualPhysicalBinFiber x a,∑j∈actualEqualPhysicalBinFiber x
      (actualEqualPhysicalBin x i),actualEqualCentralPhaseDefect 2)=
      ∑i∈actualEqualPhysicalBinFiber x a,∑j∈actualEqualPhysicalBinFiber x a,
        actualEqualCentralPhaseDefect 2:=by
    apply Finset.sum_congr rfl
    intro i hi
    have H:actualEqualPhysicalBin x i=a:=(mem_filter.mp hi).2
    rw [H]
  change actualEqualCentralPhaseDefect 2*((actualEqualPhysicalBinFiber x a).card:ℝ)^2=_
  rw [show (univ.filter fun i=>actualEqualPhysicalBin x i=a)=actualEqualPhysicalBinFiber x a from rfl,E]
  simp [nsmul_eq_mul];ring

theorem actual_equal_physical_histogram_l2(hN:0<N)(S:ActualEqualPairedControlledSaddle N k):
    (∑a∈actualEqualPhysicalBinSupport S.x,((actualEqualPhysicalBinFiber S.x a).card:ℝ)^2)≤
      (actualEqualEnergyCapConstant k/actualEqualCentralPhaseDefect 2)*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have H:actualEqualCentralPhaseDefect 2*
      (∑a∈actualEqualPhysicalBinSupport S.x,((actualEqualPhysicalBinFiber S.x a).card:ℝ)^2)≤
        actualEqualCentralPairEnergy S.x:=by
    rw [actual_equal_physical_histogram_identity]
    unfold actualEqualCentralPairEnergy
    apply Finset.sum_le_sum
    intro i _
    calc
      _≤∑j∈actualEqualPhysicalBinFiber S.x (actualEqualPhysicalBin S.x i),
        actualEqualCentralShortKernel (S.x j-S.x i):=
        Finset.sum_le_sum fun j hj=>actual_equal_central_local_kernel_floor _
          (actual_equal_physical_same_bin_close _ ((mem_filter.mp hj).2.symm))
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _=>(actual_equal_central_kernel_bounds _).1)
  have J:=H.trans (actual_equal_physical_central_pair_cap hN S)
  rw [show actualEqualEnergyCapConstant k/actualEqualCentralPhaseDefect 2*(N:ℝ)*Real.sqrt (N:ℝ)=
    (actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ))/actualEqualCentralPhaseDefect 2 by ring,
    le_div_iff₀ (actual_equal_central_defect_positive 2),mul_comm]
  exact J

theorem actual_equal_physical_histogram_total_mass(x:ActualPairedRealPoint N):
    (∑a∈actualEqualPhysicalBinSupport x,(actualEqualPhysicalBinFiber x a).card)=N:=by
  have M:∀i∈(univ:Finset (Fin N)),actualEqualPhysicalBin x i∈actualEqualPhysicalBinSupport x:=by
    intro i hi;exact mem_image.mpr ⟨i,hi,rfl⟩
  have E:=Finset.sum_fiberwise_of_maps_to M (fun _=>1:Fin N→ℕ)
  simpa [actualEqualPhysicalBinFiber] using E

#print axioms actual_equal_physical_histogram_l2
#print axioms actual_equal_physical_histogram_total_mass
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
