import AdS4CFT3.TwistedABJMActualAllGenusCenterBlocks
/-! # Exact center stabilizer multiplicities for arbitrary rank and level

At noncoprime N,k the true center group need not act
freely. The stabilizer embeds into the subgroup of
common N-th and k-th roots of unity, hence its order
divides gcd(N,k). Every actual center block contributes
its exact orbit size k/|Stab| times the common signed
orbital weight. The complete physical all-genus sum is
therefore a stabilizer-weighted center-reduced sum even
when N and k are not coprime. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

abbrev ActualCenterStabilizer(o:Quotient (activeWeylSetoid N k τ Y)):=
  MulAction.stabilizer (rootsOfUnity k ℂ) o

theorem actual_center_stabilizer_order_dvd_gcd(hk:0<k)(o:Quotient (activeWeylSetoid N k τ Y)):
    Nat.card (ActualCenterStabilizer o)∣N.gcd k:=by
  let G:=rootsOfUnity k ℂ
  let S:=ActualCenterStabilizer o
  have L:S.map G.subtype≤rootsOfUnity (N.gcd k) ℂ:=by
    rintro _ ⟨a,A,rfl⟩
    rw [←rootsOfUnity_inf_rootsOfUnity]
    have F:a•o=o:=A
    have P:=actual_center_fixed_has_rank_root (Units.ne_zero a.val) (actual_center_root_phase a) o F
    refine ⟨?_,a.property⟩
    exact Units.ext P
  let e:=S.equivMapOfInjective G.subtype G.subtype_injective
  have D:=Subgroup.card_dvd_of_le L
  change Nat.card (S.map G.subtype)∣Nat.card (rootsOfUnity (N.gcd k) ℂ) at D
  letI:NeZero (N.gcd k):=⟨(Nat.gcd_pos_of_pos_right N hk).ne'⟩
  rw [Complex.card_rootsOfUnity] at D
  rw [Nat.card_congr e.toEquiv]
  exact D

theorem actual_center_orbit_stabilizer_card(hk:0<k)(o:Quotient (activeWeylSetoid N k τ Y)):
    Nat.card (MulAction.orbit (rootsOfUnity k ℂ) o)*Nat.card (ActualCenterStabilizer o)=k:=by
  have E:=Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (rootsOfUnity k ℂ) o)
  letI:NeZero k:=⟨hk.ne'⟩
  rw [Nat.card_prod,Complex.card_rootsOfUnity] at E
  exact E

theorem actual_center_block_card_is_level_div_stabilizer(hk:0<k)(o:Quotient (activeWeylSetoid N k τ Y)):
    Nat.card (MulAction.orbit (rootsOfUnity k ℂ) o)=k/Nat.card (ActualCenterStabilizer o):=by
  let V:=Nat.card (MulAction.orbit (rootsOfUnity k ℂ) o)
  let d:=Nat.card (ActualCenterStabilizer o)
  have E:V*d=k:=actual_center_orbit_stabilizer_card hk o
  have dp:0<d:=by by_contra! H;rw [Nat.eq_zero_of_le_zero H,mul_zero] at E;omega
  change V=k/d
  calc
    _=V*d/d:=(Nat.mul_div_cancel _ dp).symm
    _=_:=congrArg (fun a:ℕ=>a/d) E

theorem actual_center_full_signed_index_weighted
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    let G:=rootsOfUnity k ℂ
    let X:=Quotient (activeWeylSetoid N k τ Y)
    let Q:=MulAction.orbitRel.Quotient G X
    letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype Q:=Fintype.ofFinite _
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      ∑q:Q,(Nat.card (MulAction.orbit G q.out):ℂ)*physicalWeylOrbitalWeight g n Bn ny B H q.out:=by
  let G:=rootsOfUnity k ℂ
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let Q:=MulAction.orbitRel.Quotient G X
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (b:Q):Fintype (MulAction.orbit G b.out):=Fintype.ofFinite _
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let e:=MulAction.selfEquivSigmaOrbits G X
  unfold originalActiveAllGenusIndex
  change (∑o:X,w o)=_
  calc
    _=(∑p:Σ b:Q,MulAction.orbit G b.out,w p.2.val):=(Equiv.sum_comp e.symm w).symm
    _=∑b:Q,∑p:MulAction.orbit G b.out,w p.val:=Fintype.sum_sigma _
    _=_:=by
      apply sum_congr rfl
      intro b _
      simp_rw [w,actual_center_block_weights g n Bn ny B H b.out]
      rw [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

theorem actual_center_full_signed_index_stabilizer_weighted(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    let G:=rootsOfUnity k ℂ
    let X:=Quotient (activeWeylSetoid N k τ Y)
    let Q:=MulAction.orbitRel.Quotient G X
    letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype Q:=Fintype.ofFinite _
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      ∑q:Q,((k/Nat.card (ActualCenterStabilizer q.out):ℕ):ℂ)*physicalWeylOrbitalWeight g n Bn ny B H q.out:=by
  rw [actual_center_full_signed_index_weighted]
  apply sum_congr rfl
  intro q _
  rw [actual_center_block_card_is_level_div_stabilizer hk]

#print axioms actual_center_stabilizer_order_dvd_gcd
#print axioms actual_center_full_signed_index_stabilizer_weighted
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
