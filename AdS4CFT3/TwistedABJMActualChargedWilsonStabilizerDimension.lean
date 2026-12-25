import AdS4CFT3.TwistedABJMActualChargedWilsonDimension
import AdS4CFT3.TwistedABJMActualDeterminantCenterMultiplicity
/-! # Exact integer divisibility criterion and coprime Wilson charge dimensions

Because the actual center stabilizer is a subgroup of the finite
cyclic group, its charge-q character is trivial precisely when its
order divides q. This turns the true compatible center block count
into a direct integer test. In particular gcd(N,k)=1 gives all
blocks compatible for every charge, each dimension equal to the
true active orbit count divided by k. The actual determinant label
also constrains stabilizer order by the earlier physical
fixed-holonomy descent. These are finite-rank localization algebra
dimensions, not the complete physical CFT spectrum.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y:Flavors}

theorem actual_center_charge_compatible_iff_stabilizer_dvd(hk:0<k)(q:ℤ)
    (o:ActualTraceOrbit N k τ Y):
    actualCenterChargeCompatible q o↔(Nat.card (ActualCenterStabilizer o):ℤ)∣q:=by
  letI:NeZero k:=⟨hk.ne'⟩
  let S:=ActualCenterStabilizer o
  letI:Finite (rootsOfUnity k ℂ):=inferInstance
  letI:Finite S:=inferInstance
  constructor
  · intro C
    obtain ⟨g,E⟩:=IsCyclic.exists_ofOrder_eq_natCard (α:=S)
    have F:(g:S)^q=1:=by
      apply Subtype.ext
      apply Subtype.ext
      apply Units.ext
      simp only [Subgroup.coe_zpow,Units.val_zpow_eq_zpow_val,Subgroup.coe_one,Units.val_one]
      exact C g.val g.property
    change (Nat.card S:ℤ)∣q
    rw [←E]
    exact orderOf_dvd_iff_zpow_eq_one.mpr F
  · intro D b hb
    let c:S:=⟨b,hb⟩
    have C:(orderOf c:ℤ)∣q:=
      (Int.natCast_dvd_natCast.mpr (orderOf_dvd_natCard c)).trans D
    have F:c^q=1:=orderOf_dvd_iff_zpow_eq_one.mp C
    have E:=congrArg (fun u:S=>(u.val.val:ℂ)) F
    simpa only [Subgroup.coe_zpow,Units.val_zpow_eq_zpow_val,Subgroup.coe_one,Units.val_one,c] using E

theorem actual_center_charge_compatible_of_gcd_dvd(hk:0<k)(q:ℤ)(D:(N.gcd k:ℤ)∣q)
    (o:ActualTraceOrbit N k τ Y):actualCenterChargeCompatible q o:=
  (actual_center_charge_compatible_iff_stabilizer_dvd hk q o).mpr
    ((Int.natCast_dvd_natCast.mpr (actual_center_stabilizer_order_dvd_gcd hk o)).trans D)

theorem actual_center_charge_compatible_of_det_reduced_level_dvd(hk:0<k)(A:a^k=τ)(q:ℤ)
    (o:ActualTraceOrbit N k τ Y)(D:((k/orderOf (actualNormalizedRelativeDet a o):ℕ):ℤ)∣q):
    actualCenterChargeCompatible q o:=
  (actual_center_charge_compatible_iff_stabilizer_dvd hk q o).mpr
    ((Int.natCast_dvd_natCast.mpr (actual_center_stabilizer_card_dvd_det_reduced_level hk A o)).trans D)

theorem actual_charged_wilson_dimension_eq_full_blocks_of_gcd_dvd(hk:0<k)
    (ny:∀b,Y b≠0)(B:balanced Y)(q:ℤ)(D:(N.gcd k:ℤ)∣q):
    Module.finrank ℂ (actualCenterChargedFunctions (N:=N) (k:=k) (τ:=τ) (Y:=Y) q)=
      Nat.card (ActualCenterReducedSpectrum N k τ Y):=by
  rw [actual_charged_wilson_dimension ny B q]
  let e:ActualCompatibleCenterBlocks N k τ Y q≃ActualCenterReducedSpectrum N k τ Y:=
    {toFun:=fun b=>b.val
     invFun:=fun b=>⟨b,actual_center_charge_compatible_of_gcd_dvd hk q D b.out⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  exact Nat.card_congr e

theorem actual_center_coprime_full_population_eq_blocks_times_level(hk:0<k)(Cop:Nat.Coprime N k)
    (ny:∀b,Y b≠0)(B:balanced Y):
    actualActiveOrbitCard N k τ Y=
      k*Nat.card (ActualCenterReducedSpectrum N k τ Y):=by
  let G:=rootsOfUnity k ℂ
  let X:=ActualTraceOrbit N k τ Y
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (b:Q):Fintype (MulAction.orbit G b.out):=Fintype.ofFinite _
  have E:=Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X)
  rw [Fintype.card_sigma] at E
  have block(b:Q):Fintype.card (MulAction.orbit G b.out)=k:=by
    rw [←Nat.card_eq_fintype_card]
    exact actual_center_coprime_block_count hk Cop b.out
  unfold actualActiveOrbitCard
  change Nat.card X=k*Nat.card Q
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,E]
  simp only [block,sum_const,card_univ,nsmul_eq_mul]
  exact Nat.mul_comm _ _

theorem actual_charged_wilson_dimension_coprime(hk:0<k)(Cop:Nat.Coprime N k)
    (ny:∀b,Y b≠0)(B:balanced Y)(q:ℤ):
    Module.finrank ℂ (actualCenterChargedFunctions (N:=N) (k:=k) (τ:=τ) (Y:=Y) q)=
      actualActiveOrbitCard N k τ Y/k:=by
  have D:(N.gcd k:ℤ)∣q:=by rw [Cop];simp
  rw [actual_charged_wilson_dimension_eq_full_blocks_of_gcd_dvd hk ny B q D,
    actual_center_coprime_full_population_eq_blocks_times_level hk Cop ny B]
  simp [hk.ne']

#print axioms actual_center_charge_compatible_iff_stabilizer_dvd
#print axioms actual_charged_wilson_dimension_coprime
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
