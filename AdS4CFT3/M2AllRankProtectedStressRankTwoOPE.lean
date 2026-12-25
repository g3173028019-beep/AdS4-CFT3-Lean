import AdS4CFT3.M2AllRankProtectedStressRankTwoGapBridge
/-!
# Exact N=2 actual stress OPE and its center-stripped exception

Both independent actual normalized gap integrals enter the full
finite-rank quadratic/fourth source. The exact special rank N=2
relative sector therefore has recovered (B,2) squared coefficient
zero, unlike N≥3. This is calculated directly from the original
localized matrix density, not inferred from a previously stored
OPE number or an extrapolated inequality.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Oscillatory M2AllRankOrdered
open M2FIRankTwo (gap gapMoment)
noncomputable section

theorem rank_two_G_exact:G 2=7/6:=by
  rw [G_actual]
  simp_rw [rank_two_q]
  rw [show (fun x:Vec 2=>1+gapMoment 1 (gap x))=
      (fun x=>1*gapMoment 1 (gap x)+1) by funext x;ring,
    average_affine actual_gap1_tame,rank_two_gap1]
  norm_num

theorem rank_two_A_exact:A 2=149/30:=by
  rw [A_actual]
  simp_rw [rank_two_four]
  rw [show (fun x:Vec 2=>4+4*gapMoment 1 (gap x)+4*gapMoment 2 (gap x))=
    (fun x=>(4*gapMoment 1 (gap x)+4)+(4*gapMoment 2 (gap x)+0)) by
      funext x;ring]
  rw [average_add (affine_tame actual_gap1_tame 4 4) (affine_tame actual_gap2_tame 4 0),
    average_affine actual_gap1_tame,average_affine actual_gap2_tame,
    rank_two_gap1,rank_two_gap2]
  norm_num

theorem rank_two_actual_relative:relativeG 2=2/3∧relativeA 2=32/15:=by
  unfold relativeG relativeA
  rw [rank_two_G_exact,rank_two_A_exact]
  norm_num

theorem rank_two_full_OPE:stressSquared 2=48/7∧shortPlusSquared 2=2384/245∧
    shortTwoSquared 2=256/49:=by
  unfold stressSquared shortPlusSquared shortTwoSquared
  rw [rank_two_G_exact,rank_two_A_exact]
  norm_num

theorem rank_two_relative_OPE:
    relativeStressSquared 2=12∧relativePlusSquared 2=64/5∧relativeTwoSquared 2=0:=by
  unfold relativeStressSquared relativePlusSquared relativeTwoSquared
  rw [rank_two_actual_relative.1,rank_two_actual_relative.2]
  norm_num

theorem relative_Btwo_zero_iff_rank_two {N:ℕ} (H:2≤N):
    relativeTwoSquared N=0↔N=2:=by
  constructor
  · intro Z
    by_contra K
    have P:=relative_Btwo_strict (by omega:3≤N)
    rw [Z] at P
    norm_num at P
  · intro E
    rw [E,rank_two_relative_OPE.2.2]

theorem physical_relative_Btwo_zero_iff_rank_two {N:ℕ} (H:2≤N) {s b ell:ℝ}
    (W:RelativeWardValues N s b (ell^2)):
    ell=0↔N=2:=by
  constructor
  · intro Z
    have E:=W.2.2
    rw [Z,zero_pow (by decide:2≠0)] at E
    exact (relative_Btwo_zero_iff_rank_two H).1 E.symm
  · intro K
    have E:=W.2.2.trans ((relative_Btwo_zero_iff_rank_two H).2 K)
    nlinarith

end
end AdS4CFT3.M2AllRankProtectedStressBounds
