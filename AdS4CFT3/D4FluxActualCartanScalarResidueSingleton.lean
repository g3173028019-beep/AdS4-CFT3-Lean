import AdS4CFT3.D4FluxActualCartanScalarResidueSplit

/-! # Exact large-level scalar residue multiplicity, no aliasing

For a given homogeneous degree and integer weight, the
finite actual residue window contains at most the target
weight once k>n+|q|₁. If the target lies outside the box,
the window is empty and its actual admissible multiplicity
is zero. Therefore the scalar residue rank stabilizes
exactly at its true continuous integer harmonic rank.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarResidueSingleton
open D4FluxActualCartanScalarResidueWindow (weightWindow window_mem weightBox box_mem_iff residue)
open D4FluxActualCartanScalarResidueSplit (Window scalarMultiplicity actual_scalar_joint_finite_sum)
open D4FluxActualCartanScalarShellCount (admissible)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualTensorCartanRankSequence (hs)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

local instance (n k:ℕ) (q:Fin 4→ℤ):Fintype (Window n k q):=
  inferInstanceAs (Fintype {r:Fin 4→ℤ//r∈weightWindow n k q})

theorem window_unique (n k:ℕ) (q r:Fin 4→ℤ) (B:n+absWeight q<k) (R:r∈weightWindow n k q):
    r=q:=by
  funext a
  have H:=(window_mem _ _ _ _).mp R
  have V:(r a).natAbs≤n:=H.1 a
  have Q:(q a).natAbs≤absWeight q:=by
    unfold absWeight
    exact Finset.single_le_sum (fun b _=>Nat.zero_le (q b).natAbs) (Finset.mem_univ a)
  have E:(r a-q a).natAbs<k:=(Int.natAbs_sub_le _ _).trans_lt (by omega)
  have D:(k:ℤ)∣r a-q a:=H.2 a
  have W:=Int.natAbs_dvd_natAbs.mpr D
  simp only [Int.natAbs_natCast] at W
  by_contra N
  have P:0<(r a-q a).natAbs:=Int.natAbs_pos.mpr (sub_ne_zero.mpr N)
  have L:=Nat.le_of_dvd P W
  omega

theorem target_in_window (n k:ℕ) (q:Fin 4→ℤ) (Q:∀a:Fin 4,(q a).natAbs≤n):
    q∈weightWindow n k q:=by
  apply (window_mem _ _ _ _).mpr
  exact ⟨Q,fun a=>by rw [sub_self];exact dvd_zero _⟩

theorem outside_box_mult_zero (n:ℕ) (q:Fin 4→ℤ) (Q:¬∀a:Fin 4,(q a).natAbs≤n):
    scalarMultiplicity n q=0:=by
  classical
  unfold scalarMultiplicity
  refine if_neg ?_
  intro A
  apply Q
  intro a
  have H:(q a).natAbs≤absWeight q:=by
    unfold absWeight
    exact Finset.single_le_sum (fun b _=>Nat.zero_le (q b).natAbs) (Finset.mem_univ a)
  exact H.trans A.1

theorem exact_scalar_residue_stabilization (n k:ℕ) (q:Fin 4→ℤ) (B:n+absWeight q<k):
    hs n k q=scalarMultiplicity n q:=by
  classical
  rw [actual_scalar_joint_finite_sum n (by omega) q]
  by_cases Q:∀a:Fin 4,(q a).natAbs≤n
  · let j:Window n k q:=⟨q,target_in_window n k q Q⟩
    rw [Finset.sum_eq_single j]
    · intro i _ N
      exact (N (Subtype.ext (window_unique n k q i.val B i.2))).elim
    · simp
  · rw [outside_box_mult_zero n q Q]
    apply Finset.sum_eq_zero
    intro i _
    exact (Q (by
      have E:=window_unique n k q i.val B i.2
      rw [←E]
      exact ((window_mem _ _ _ _).mp i.2).1)).elim

end D4FluxActualCartanScalarResidueSingleton
#print axioms AdS4CFT3.D4FluxActualCartanScalarResidueSingleton.exact_scalar_residue_stabilization
