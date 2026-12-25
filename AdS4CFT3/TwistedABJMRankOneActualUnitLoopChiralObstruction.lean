import AdS4CFT3.TwistedABJMActualRelativeDeterminantUnitLoopObstruction
import AdS4CFT3.TwistedABJMRankOneActualDeterminantCoherence
import AdS4CFT3.TwistedABJMActualRelativeTopologicalPrincipalPeriod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! # Actual rank-one obstruction to a nonempty complete regular unit loop

The preceding determinant monodromy criterion is a necessary
condition at general rank. At rank one one can go further, because
the actual Cartan determinant ratio is the unique relative root.
With all fugacities unitary, a full topological circle necessarily
passes the chiral resonance τ=Y₀^(-k). If a nonempty complete
regular continuation existed, rank/level coprimality would force
every normalized determinant label to be occupied initially. The
label corresponding to Y₀ at resonance would therefore hit the
genuine chiral pole there, contradicting regularity. This excludes
that whole loop without an asymptotic or positivity assumption. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Set
variable {k:ℕ}{τ a:ℂ}{Y:Flavors}

theorem relative_unit_phase_interval_surjective {z:ℂ}(U:‖z‖=1):
    ∃t:RelativeDetUnitLoopInterval,relativeUnitPhase t.val=z:=by
  let s:=Complex.arg z/(2*Real.pi)
  have P:0<2*Real.pi:=by positivity
  have Lo:-1/2<s:=(lt_div_iff₀ P).mpr (by
    have F:=Complex.neg_pi_lt_arg z
    linarith)
  have Hi:s≤1/2:=(div_le_iff₀ P).mpr (by
    have F:=Complex.arg_le_pi z
    linarith)
  have E:relativeUnitPhase s=z:=by
    unfold relativeUnitPhase
    have G:2*(Real.pi:ℂ)*I*(s:ℂ)=(Complex.arg z:ℂ)*I:=by
      unfold s
      push_cast
      field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
    rw [G]
    simpa only [U,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  by_cases L:0≤s
  · exact ⟨⟨s,⟨L,by linarith⟩⟩,E⟩
  · refine ⟨⟨s+1,⟨by linarith,by linarith⟩⟩,?_⟩
    change relativeUnitPhase (s+1)=z
    simpa only [Int.cast_one] using (relative_unit_phase_period s 1).trans E

theorem actual_rank_one_nonempty_regular_unit_loop_impossible
    {J:Type*}[Nonempty J](hk:0<k)(A:a^k=τ)(T:‖τ‖=1)
    (U:∀b,‖Y b‖=1)(B:balanced Y)
    (zt:J→RelativeDetUnitLoopInterval→CoeffPoint 1)(ZC:∀i:J,Continuous (zt i))
    (R:∀(i:J)(t:RelativeDetUnitLoopInterval),
      configurationRegular Y (lowerTuple (zt i t)) (upperTuple (zt i t))∧
      solutions k (τ*relativeUnitPhase t.val) Y (lowerTuple (zt i t)) (upperTuple (zt i t)))
    (V0:∀i:J,ActiveOriginalVacuum k τ Y (zt i relativeDetLoopStart))
    (V1:∀i:J,ActiveOriginalVacuum k τ Y (zt i relativeDetLoopEnd))
    (B0:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid 1 k τ Y)
      (⟨zt i relativeDetLoopStart,V0 i⟩:ActiveOriginalPoint 1 k τ Y)))
    (B1:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid 1 k τ Y)
      (⟨zt i relativeDetLoopEnd,V1 i⟩:ActiveOriginalPoint 1 k τ Y))):False:=by
  letI:PreconnectedSpace RelativeDetUnitLoopInterval:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let ny:=unit_chemical_ne_zero U
  letI:Finite (Quotient (activeWeylSetoid 1 k τ Y)):=finite_original_active_Weyl_spectrum 1 k τ ny B
  have nt:τ≠0:=by intro E;rw [E,norm_zero] at T;exact zero_ne_one T
  have F:‖(Y 0 ^ k)⁻¹/τ‖=1:=by rw [norm_div,norm_inv,norm_pow,U,one_pow,inv_one,T,div_one]
  obtain ⟨tc,C⟩:=relative_unit_phase_interval_surjective F
  let αt(t:RelativeDetUnitLoopInterval):ℂ:=a*relativeUnitPhase (t.val*(1/(k:ℝ)))
  let τt(t:RelativeDetUnitLoopInterval):ℂ:=τ*relativeUnitPhase t.val
  have AC:Continuous αt:=by unfold αt relativeUnitPhase;fun_prop
  have AQ(t:RelativeDetUnitLoopInterval):(αt t)^k=τt t:=by
    simpa only [one_mul] using relative_principal_joint_normalization_valid hk A 1 t.val
  have E0:αt relativeDetLoopStart=a:=by simp [αt,relativeDetLoopStart,relativeUnitPhase]
  have Tc:τt tc=(Y 0 ^ k)⁻¹:=by
    unfold τt
    rw [C,mul_comm,div_mul_cancel₀ _ nt]
  let ξ:=αt tc*Y 0
  have X:ξ^k=1:=by
    rw [show ξ=αt tc*Y 0 from rfl,mul_pow,AQ,Tc,inv_mul_cancel₀ (pow_ne_zero _ (ny 0))]
  let j₀:J:=Classical.choice inferInstance
  let o₀:Quotient (activeWeylSetoid 1 k τ Y):=Quotient.mk _ ⟨zt j₀ relativeDetLoopStart,V0 j₀⟩
  let d:=actualNormalizedRelativeDet a o₀
  have D:d^k=1:=actual_normalized_relative_det_root A o₀
  have Pop:Nat.card (ActualRelativeDeterminantSector 1 k τ Y a d)=
      Nat.card (ActualRelativeDeterminantSector 1 k τ Y a ξ):=
    actual_det_sector_unit_loop_coprime_equal hk (Nat.coprime_one_left k) A
      zt ZC R V0 V1 B0 B1 D X
  have P:0<Nat.card (ActualRelativeDeterminantSector 1 k τ Y a d):=
    (Finite.card_pos_iff).mpr ⟨⟨o₀,rfl⟩⟩
  rw [Pop] at P
  obtain ⟨o⟩:Nonempty (ActualRelativeDeterminantSector 1 k τ Y a ξ):=(Finite.card_pos_iff).mp P
  obtain ⟨j,J⟩:=B0.surjective o.val
  have Initial:actualRootNormalizedDet a (zt j relativeDetLoopStart)=ξ:=by
    change actualNormalizedRelativeDet a (Quotient.mk (activeWeylSetoid 1 k τ Y)
      (⟨zt j relativeDetLoopStart,V0 j⟩:ActiveOriginalPoint 1 k τ Y))=ξ
    dsimp only at J
    rw [J]
    exact o.property
  have Charge:=actual_root_det_charge_global_constant (Yt:=fun _=>Y) hk AC (ZC j) AQ (R j)
    relativeDetLoopStart tc
  rw [E0,Initial] at Charge
  have nz:αt tc≠0:=by
    intro E
    have F:=AQ tc
    rw [E,zero_pow hk.ne',Tc] at F
    exact (inv_ne_zero (pow_ne_zero _ (ny 0))) F.symm
  change αt tc^1*actualRelativeCartanDet (zt j tc)=αt tc*Y 0 at Charge
  simp only [pow_one] at Charge
  have Ratio:upperTuple (zt j tc) 0/lowerTuple (zt j tc) 0=Y 0:=by
    have Q:=mul_left_cancel₀ nz Charge
    simpa only [rank_one_actual_relative_det_eq_ratio] using Q
  have Reg:regular Y (Y 0):=Ratio ▸ (R j tc).1.2.2 0 0
  exact Reg.2 (by simp [denominator])

#print axioms actual_rank_one_nonempty_regular_unit_loop_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
