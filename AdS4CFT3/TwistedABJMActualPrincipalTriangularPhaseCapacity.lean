import AdS4CFT3.TwistedABJMActualPrincipalPhaseCapacity
import AdS4CFT3.TwistedABJMActualPrincipalCenterBallMargin
import Mathlib.Data.Fintype.Fin
/-! # Explicit genuine fixed-angle phase-feasible label family

At rank N take the triangular capacity 1 above the color-index
diagonal, 1/2 on it, 0 below. Mix by a positive mix with the
constant 1/2 matrix. The two exact margins are
  row = (1−mix)(N−i−1/2)+mixN/2,
  column = (1−mix)(j+1/2)+mixN/2.
These are the actual physical imaginary row targets for the
distinct integer bands n_L=i−N, n_U=−j−1 and an explicit pair
of opposite affine angular meshes. At η=0 the physical pair
angle difference equals (2π/k) mix(N−i−j−1), so sufficiently
small positive mix gives an actual strict principal profile
for every N and every balanced positive set of four angles.
This is a concrete capacity witness, not an existential
assumption of feasible margins or an arbitrary root sampler.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N k:ℕ}

def actualTriangularPhaseCapacityBase(i j:Fin N):ℝ:=
  (if i.val < j.val then 1 else 0)+(if i=j then 1/2 else 0)

def actualTriangularPhaseCapacity(mix:ℝ)(i j:Fin N):ℝ:=
  (1-mix)*actualTriangularPhaseCapacityBase i j+mix/2

theorem actual_triangular_capacity_base_range(i j:Fin N):
    0≤actualTriangularPhaseCapacityBase i j∧actualTriangularPhaseCapacityBase i j≤1:=by
  by_cases E:i=j
  · subst j;simp [actualTriangularPhaseCapacityBase];norm_num
  · by_cases L:i.val < j.val <;>simp [actualTriangularPhaseCapacityBase,E,L]

theorem actual_triangular_capacity_strict(mix:ℝ)(L:0<mix)(U:mix≤1)(i j:Fin N):
    0<actualTriangularPhaseCapacity mix i j∧actualTriangularPhaseCapacity mix i j<1:=by
  have E:=actual_triangular_capacity_base_range i j
  unfold actualTriangularPhaseCapacity
  have A:=mul_nonneg (show 0≤1-mix by linarith) E.1
  have B:=mul_le_mul_of_nonneg_left E.2 (show 0≤1-mix by linarith)
  constructor <;>linarith

theorem actual_triangular_above_card(i:Fin N):
    (Finset.univ.filter fun j:Fin N=>i.val < j.val).card=N-i.val-1:=by
  have E: (Finset.univ.filter fun j:Fin N=>i.val < j.val).card+
      (Finset.univ.filter fun j:Fin N=>¬ i.val < j.val).card=(Finset.univ:Finset (Fin N)).card:=
    Finset.card_filter_add_card_filter_not _
  have H:(Finset.univ.filter fun j:Fin N=>¬ i.val < j.val)=Finset.univ.filter (fun j:Fin N=>j.val < i.val+1):=by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_lt]
    omega
  rw [H,Fin.card_filter_val_lt,Nat.min_eq_right (by omega:i.val+1 ≤ N),Finset.card_univ,Fintype.card_fin] at E
  have H':i.val<N:=i.isLt
  omega

theorem actual_triangular_capacity_base_row(i:Fin N):
    (∑j:Fin N,actualTriangularPhaseCapacityBase i j)=(N:ℝ)-i.val-1/2:=by
  unfold actualTriangularPhaseCapacityBase
  rw [Finset.sum_add_distrib,←Finset.sum_filter]
  have B:(∑j:Fin N,if i=j then (1/2:ℝ) else 0)=1/2:=by simp
  rw [B,Finset.sum_const,nsmul_eq_mul,mul_one,actual_triangular_above_card]
  have H:i.val+1 ≤ N:=by omega
  rw [Nat.cast_sub (by omega:N-i.val ≥ 1),Nat.cast_sub (by omega:i.val ≤ N)]
  norm_num
  ring

theorem actual_triangular_capacity_base_column(j:Fin N):
    (∑i:Fin N,actualTriangularPhaseCapacityBase i j)=(j.val:ℝ)+1/2:=by
  unfold actualTriangularPhaseCapacityBase
  rw [Finset.sum_add_distrib,←Finset.sum_filter]
  have B:(∑i:Fin N,if i=j then (1/2:ℝ) else 0)=1/2:=by simp
  rw [B,Finset.sum_const,nsmul_eq_mul,mul_one,Fin.card_filter_val_lt,Nat.min_eq_right j.isLt.le]

theorem actual_triangular_capacity_row(mix:ℝ)(i:Fin N):
    (∑j:Fin N,actualTriangularPhaseCapacity mix i j)=(1-mix)*((N:ℝ)-i.val-1/2)+mix*(N:ℝ)/2:=by
  unfold actualTriangularPhaseCapacity
  rw [Finset.sum_add_distrib,←Finset.mul_sum,actual_triangular_capacity_base_row]
  simp
  ring

theorem actual_triangular_capacity_column(mix:ℝ)(j:Fin N):
    (∑i:Fin N,actualTriangularPhaseCapacity mix i j)=(1-mix)*((j.val:ℝ)+1/2)+mix*(N:ℝ)/2:=by
  unfold actualTriangularPhaseCapacity
  rw [Finset.sum_add_distrib,←Finset.mul_sum,actual_triangular_capacity_base_column]
  simp
  ring

def actualTriangularPhaseLabels(N:ℕ):CoeffIndex N→ℤ:=
  Sum.elim (fun i=>(i.val:ℤ)-(N:ℤ)) (fun j=> -(j.val:ℤ)-1)

def actualTriangularPhaseAngles(k:ℕ)(mix:ℝ):ActualAngularPoint N:=
  Sum.elim (fun i=>(2*Real.pi/(k:ℝ))*(-1/2+mix*((i.val:ℝ)-(N:ℝ)/2+1/2)))
    (fun j=>(2*Real.pi/(k:ℝ))*(-1/2+mix*((N:ℝ)/2-(j.val:ℝ)-1/2)))

theorem actual_triangular_phase_capacity_witness(hk:0<k)(mix:ℝ)(L:0<mix)(U:mix≤1):
    actualPhysicalStrictPhaseCapacity k 0 (actualTriangularPhaseAngles (N:=N) k mix)
      (actualTriangularPhaseLabels N) (actualTriangularPhaseCapacity mix):=by
  refine ⟨fun i j=>actual_triangular_capacity_strict mix L U i j,fun i=>?_,fun j=>?_⟩
  · rw [actual_triangular_capacity_row]
    unfold actualPhysicalPhaseTarget actualTriangularPhaseAngles actualTriangularPhaseLabels
    simp only [Sum.elim_inl,Int.cast_sub,Int.cast_natCast]
    have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    field_simp [K,Real.pi_ne_zero] <;>ring
  · rw [actual_triangular_capacity_column]
    unfold actualPhysicalPhaseTarget actualTriangularPhaseAngles actualTriangularPhaseLabels
    simp only [Sum.elim_inr,Complex.zero_im,add_zero,Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one]
    have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    field_simp [K,Real.pi_ne_zero] <;>ring

theorem actual_triangular_phase_pair_angle(k:ℕ)(mix:ℝ)(i j:Fin N):
    actualFixedAngularPairDifference (actualTriangularPhaseAngles k mix) i j=
      (2*Real.pi/(k:ℝ))*mix*((N:ℝ)-(i.val:ℝ)-(j.val:ℝ)-1):=by
  unfold actualFixedAngularPairDifference actualTriangularPhaseAngles
  simp only [Sum.elim_inl,Sum.elim_inr]
  ring

theorem actual_triangular_phase_pair_angle_bound(hk:0<k)(mix:ℝ)(L:0≤mix)(i j:Fin N):
    |actualFixedAngularPairDifference (actualTriangularPhaseAngles k mix) i j|≤
      (2*Real.pi/(k:ℝ))*mix*(N:ℝ):=by
  rw [actual_triangular_phase_pair_angle,abs_mul,abs_mul,abs_of_nonneg L,
    abs_of_nonneg (show 0≤2*Real.pi/(k:ℝ) by positivity)]
  have U:(i.val:ℝ)+1≤N:=by exact_mod_cast (show i.val+1 ≤ N by omega)
  have V:(j.val:ℝ)+1≤N:=by exact_mod_cast (show j.val+1≤N by omega)
  have A:|(N:ℝ)-(i.val:ℝ)-(j.val:ℝ)-1|≤(N:ℝ):=
    abs_le.mpr ⟨by linarith,by linarith [show (0:ℝ) ≤ (i.val:ℝ) by positivity,show (0:ℝ) ≤ (j.val:ℝ) by positivity]⟩
  exact mul_le_mul_of_nonneg_left A (by positivity)

theorem actual_triangular_phase_capacity_allowed_strip(hk:0<k)(θ:Fin 4→ℝ)(mix α:ℝ)(L:0≤mix)
    (A:actualPrincipalPairedLower θ+α<0∧0<actualPrincipalPairedUpper θ-α)
    (B:(2*Real.pi/(k:ℝ))*mix*(N:ℝ)≤α):
    actualPhysicalFixedAngularStrip θ (actualTriangularPhaseAngles (N:=N) k mix):=by
  intro i j
  rw [actual_principal_edge_strip_interval]
  have C:=abs_le.mp ((actual_triangular_phase_pair_angle_bound hk mix L i j).trans B)
  simp only [actualFixedAngleLogPoint,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,zero_add,add_zero]
  exact ⟨by linarith [A.1,C.1],by linarith [A.2,C.2]⟩

theorem actual_triangular_phase_capacity_exists(hk:0<k)(hN:0<N)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi):
    ∃mix:ℝ,0<mix∧mix≤1/2∧actualPhysicalFixedAngularStrip θ (actualTriangularPhaseAngles (N:=N) k mix)∧
      actualPhysicalStrictPhaseCapacity k 0 (actualTriangularPhaseAngles (N:=N) k mix)
        (actualTriangularPhaseLabels N) (actualTriangularPhaseCapacity mix):=by
  obtain ⟨α,α0,α2,A1,A2,_,_⟩:=actual_principal_paired_has_positive_interior_margin θ P
  let c:ℝ:=(2*Real.pi/(k:ℝ))*(N:ℝ)
  have c0:0<c:=by unfold c;positivity
  let mix:=min (1/2:ℝ) (α/c)
  have L:0<mix:=lt_min (by norm_num) (div_pos α0 c0)
  have U:mix≤1/2:=min_le_left _ _
  have B:mix*c≤α:=(le_div_iff₀ c0).mp (min_le_right _ _)
  have D:(2*Real.pi/(k:ℝ))*mix*(N:ℝ)≤α:=by unfold c at B;convert B using 1 <;>ring
  exact ⟨mix,L,U,actual_triangular_phase_capacity_allowed_strip hk θ mix α L.le ⟨A1,A2⟩ D,
    actual_triangular_phase_capacity_witness hk mix L (by linarith)⟩

#print axioms actual_triangular_phase_capacity_witness
#print axioms actual_triangular_phase_capacity_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
