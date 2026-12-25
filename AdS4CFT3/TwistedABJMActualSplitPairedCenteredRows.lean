import AdS4CFT3.TwistedABJMActualSplitPairedStationarity
/-! # Simultaneous true paired phase and real stationarity at arbitrary split

All angular stationarity rows are a single common residual. The
actual real translation of both gauge nodes leaves every pair log and
every phase row unchanged and shifts each real row by k times that
translation. Thus no residual assumption remains at finite N and
positive k: all genuine paired real and imaginary equations vanish.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N k:ℕ}

def actualSplitCommonShift(x:ActualPairedRealPoint N)(c:ℝ):ActualPairedRealPoint N:=
  fun i=>x i+c

theorem actual_split_shift_diff(x:ActualPairedRealPoint N)(c:ℝ)(i j:Fin N):
    actualPairedRadialDiff (actualSplitCommonShift x c) i j=actualPairedRadialDiff x i j:=by
  unfold actualPairedRadialDiff actualSplitCommonShift
  ring

theorem actual_split_shift_phase(k:ℕ)(A B d c:ℝ)(x δ:ActualPairedRealPoint N)(i:Fin N):
    actualSplitPairedPhaseGradient k A B d (actualSplitCommonShift x c) δ i=
      actualSplitPairedPhaseGradient k A B d x δ i:=by
  unfold actualSplitPairedPhaseGradient actualSplitPairedW
  simp_rw [actual_split_shift_diff]

theorem actual_split_shift_real(k:ℕ)(A B c:ℝ)(x δ:ActualPairedRealPoint N)(i:Fin N):
    actualSplitPairedRealRow k A B (actualSplitCommonShift x c) δ i=
      actualSplitPairedRealRow k A B x δ i+(k:ℝ)*c:=by
  unfold actualSplitPairedRealRow actualSplitPairedR
  simp_rw [actual_split_shift_diff]
  unfold actualSplitCommonShift
  ring

theorem actual_split_paired_exact_rows_exists(A B d:ℝ)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(hk:0<k)(hN:0<N):
    ∃x δ:ActualPairedRealPoint N,δ∈actualSplitPairedAllowed N A B∧
      (∑i:Fin N,δ i)= -(N:ℝ)*d∧
      (∀i:Fin N,actualSplitPairedPhaseGradient k A B d x δ i=0)∧
      (∀i:Fin N,actualSplitPairedRealRow k A B x δ i=0):=by
  obtain ⟨S⟩:=actual_split_controlled_saddle_exists A B d P D hk hN
  let i0:Fin N:=⟨0,hN⟩
  let r:=actualSplitPairedRealRow k A B S.x S.δ i0
  let c:= -r/(k:ℝ)
  refine ⟨actualSplitCommonShift S.x c,S.δ,actual_split_saddle_allowed S,
    ((actual_split_angle_box_mem _ _ _ _).mp S.δ_mem).2,?_,?_⟩
  · intro i
    rw [actual_split_shift_phase]
    exact actual_split_saddle_phase_stationarity S P i
  · intro i
    rw [actual_split_shift_real,actual_split_saddle_real_rows_equal hN S P D i i0]
    change r+(k:ℝ)*(-r/(k:ℝ))=0
    have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    field_simp [K]
    ring

#print axioms actual_split_paired_exact_rows_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
