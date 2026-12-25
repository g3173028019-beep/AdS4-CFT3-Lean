import AdS4CFT3.TwistedABJMActualDeterminantTorusPopulation
import AdS4CFT3.TwistedABJMActualRelativeDeterminantUnitLoopObstruction
import AdS4CFT3.TwistedABJMActualSignedWindingCenterProjection
/-! # Torus Wilson readout of global regular continuation obstruction

The zero-flux torus determinant moments are a complete Fourier
measurement of actual sector populations. They vanish in every
nontrivial channel if and only if all k populations are equal.
At coprime rank and level the complete regular topological unit
loop requires exactly this condition. Thus a single nonzero true
torus determinant winding moment obstructs that full nonsingular
continuation. It is not a criterion for nonsingularity of an
individual local branch.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

theorem actual_torus_det_equal_population_iff_nontrivial_moments_zero(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y):
    (∀ρ:ℂ,ρ^k=1→
      Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)=
        Nat.card (ActualRelativeDeterminantSector N k τ Y a 1))↔
    (∀m:ℕ,0<m→m<k→actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
        actual_torus_zero_flux_balance ny B H a m=0):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0) actual_torus_zero_flux_balance ny B H a
  let Z:=actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
    actual_torus_zero_flux_balance ny B H a
  have pop(ρ:ℂ):Z ρ=(Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ):ℂ):=
    actual_torus_determinant_sector_is_population ny B a ρ
  constructor
  · intro E m hm mk
    have E'(ρ:rootsOfUnity k ℂ):Z ρ.val=Z 1:=by
      rw [pop,pop,E ρ.val (actual_center_root_phase ρ)]
    change M m=0
    rw [show M m=∑ρ:rootsOfUnity k ℂ,(ρ.val:ℂ)^m*Z ρ.val from
        actual_determinant_moment_sector_decomposition hk A ny B 1 (fun _=>0) actual_torus_zero_flux_balance m]
    simp_rw [E']
    rw [←sum_mul]
    have D:¬(k:ℤ)∣(m:ℤ):=by
      intro F
      have G:k∣m:=by exact_mod_cast F
      exact (not_le_of_gt mk) (Nat.le_of_dvd hm G)
    have F:=signed_center_character_sum hk (m:ℤ)
    rw [if_neg D] at F
    simp only [zpow_natCast] at F
    rw [F,zero_mul]
  · intro E ρ R
    have F(r:ℂ)(P:r^k=1):Z r=M 0/(k:ℂ):=by
      have T:Z r=(∑m∈range k,r⁻¹^m*M m)/(k:ℂ):=
        actual_determinant_sector_fourier hk A P ny B 1 (fun _=>0) actual_torus_zero_flux_balance
      rw [T,sum_eq_single 0]
      · simp
      · intro m hm h0
        rw [show M m=0 from E m (Nat.pos_of_ne_zero h0) (mem_range.mp hm),mul_zero]
      · intro h
        exact False.elim (h (mem_range.mpr hk))
    have Q:Z ρ=Z 1:=(F ρ R).trans (F 1 (one_pow k)).symm
    rw [pop,pop] at Q
    exact_mod_cast Q

theorem actual_torus_nonzero_det_moment_blocks_coprime_unit_loop
    {J:Type*}(hk:0<k)(Cop:Nat.Coprime N k)(A:a^k=τ)(ny:∀b,Y b≠0)(B:balanced Y)
    {m:ℕ}(hm:0<m)(mk:m<k)
    (nonzero:actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
        actual_torus_zero_flux_balance ny B H a m≠0)
    (zt:J→RelativeDetUnitLoopInterval→CoeffPoint N)(ZC:∀i:J,Continuous (zt i))
    (R:∀(i:J)(t:RelativeDetUnitLoopInterval),
      configurationRegular Y (lowerTuple (zt i t)) (upperTuple (zt i t))∧
      solutions k (τ*relativeUnitPhase t.val) Y (lowerTuple (zt i t)) (upperTuple (zt i t)))
    (V0:∀i:J,ActiveOriginalVacuum k τ Y (zt i relativeDetLoopStart))
    (V1:∀i:J,ActiveOriginalVacuum k τ Y (zt i relativeDetLoopEnd))
    (B0:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid N k τ Y)
      (⟨zt i relativeDetLoopStart,V0 i⟩:ActiveOriginalPoint N k τ Y)))
    (B1:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid N k τ Y)
      (⟨zt i relativeDetLoopEnd,V1 i⟩:ActiveOriginalPoint N k τ Y))):False:=by
  apply nonzero
  apply (actual_torus_det_equal_population_iff_nontrivial_moments_zero (H:=H) hk A ny B).mp _ m hm mk
  intro ρ Rρ
  exact actual_det_sector_unit_loop_coprime_equal hk Cop A zt ZC R V0 V1 B0 B1 Rρ (one_pow k)

#print axioms actual_torus_det_equal_population_iff_nontrivial_moments_zero
#print axioms actual_torus_nonzero_det_moment_blocks_coprime_unit_loop
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
