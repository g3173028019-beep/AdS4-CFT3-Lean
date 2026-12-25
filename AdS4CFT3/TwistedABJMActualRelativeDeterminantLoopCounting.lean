import AdS4CFT3.TwistedABJMActualDeterminantSectorCounting
import AdS4CFT3.TwistedABJMActualRelativeDeterminantUnitLoopObstruction
/-! # Necessary k² divisibility for coprime complete regular holonomy loop

At coprime rank and level every actual center block contains k
distinct Weyl vacua in the same determinant sector. A complete
continuous regular continuation around the unit topological
phase circle permutes the determinant sector labels transitively
because gcd(N,k)=1 and the normalization winds primitively.
Consequently the entire active spectrum cardinality must be
divisible by k²: k sectors of equal population, each divisible
by k. This is a checkable obstruction to such a global loop if
a physical finite-rank population count violates it. It does
not claim that equal or divisible population is sufficient for
global regular continuation. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y:Flavors}

theorem actual_active_count_k_square_of_equal_det_sectors(hk:0<k)(Cop:Nat.Coprime N k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)
    (E:∀ρ:ℂ,ρ^k=1→Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)=
      Nat.card (ActualRelativeDeterminantSector N k τ Y a 1)):
    k^2∣actualActiveOrbitCard N k τ Y:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let V:=Nat.card (ActualRelativeDeterminantSector N k τ Y a 1)
  have H:actualActiveOrbitCard N k τ Y=k*V:=by
    rw [←actual_det_sector_card_partition hk A ny B]
    simp_rw [fun ρ:rootsOfUnity k ℂ=>E ρ.val (actual_center_root_phase ρ)]
    rw [sum_const,card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity,nsmul_eq_mul]
    simp [V]
  obtain ⟨m,M⟩:=actual_det_sector_card_dvd_by_k_at_coprime (a:=a) hk Cop ny B 1
  refine ⟨m,?_⟩
  rw [H,show V=k*m from M,pow_two,mul_assoc]

theorem actual_active_count_k_square_necessary_unit_loop
    {J:Type*}(hk:0<k)(Cop:Nat.Coprime N k)(A:a^k=τ)(ny:∀b,Y b≠0)(B:balanced Y)
    (zt:J→RelativeDetUnitLoopInterval→CoeffPoint N)(ZC:∀i:J,Continuous (zt i))
    (R:∀(i:J)(t:RelativeDetUnitLoopInterval),
      configurationRegular Y (lowerTuple (zt i t)) (upperTuple (zt i t))∧
      solutions k (τ*relativeUnitPhase t.val) Y (lowerTuple (zt i t)) (upperTuple (zt i t)))
    (V0:∀i:J,ActiveOriginalVacuum k τ Y (zt i relativeDetLoopStart))
    (V1:∀i:J,ActiveOriginalVacuum k τ Y (zt i relativeDetLoopEnd))
    (B0:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid N k τ Y)
      (⟨zt i relativeDetLoopStart,V0 i⟩:ActiveOriginalPoint N k τ Y)))
    (B1:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid N k τ Y)
      (⟨zt i relativeDetLoopEnd,V1 i⟩:ActiveOriginalPoint N k τ Y))):
    k^2∣actualActiveOrbitCard N k τ Y:=by
  apply actual_active_count_k_square_of_equal_det_sectors hk Cop A ny B
  intro ρ Rρ
  exact actual_det_sector_unit_loop_coprime_equal hk Cop A zt ZC R V0 V1 B0 B1 Rρ (one_pow k)

#print axioms actual_active_count_k_square_of_equal_det_sectors
#print axioms actual_active_count_k_square_necessary_unit_loop
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
