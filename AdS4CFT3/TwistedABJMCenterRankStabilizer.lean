import AdS4CFT3.TwistedABJMCyclicPrimitiveSectorWeights
/-! # Which stabilizers actually occur in a two-node ABJM Bethe sum?
A power of the simultaneous center fixing both unordered nonzero spectra
must act freely on the eigenvalues themselves. The stabilizer order of
the whole Weyl class consequently divides each rank as well as the level.
For equal rank N coprime to k every center orbit is free: all k neutral
copies of a vacuum enter with the same phase, never with a Weyl sign.
This says nothing about interference between two *different* orbits. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Function
variable {k:ℕ}{u:ℂ}

theorem period_nonzero_at_level (h:IsPrimitiveRoot u k)(hk:0<k)(P:SpectralPair):
    0<primitivePeriod u P:=Nat.pos_of_dvd_of_pos (native_period_divides_level h P) hk

theorem actual_stabilizer_rank_divisors (h:IsPrimitiveRoot u k)(hk:0<k)(P:SpectralPair)
    (nu:noZero P.1)(nv:noZero P.2):
    k/primitivePeriod u P∣k ∧ k/primitivePeriod u P∣P.1.card ∧ k/primitivePeriod u P∣P.2.card:=by
  let p:=primitivePeriod u P
  have hp:p∣k:=native_period_divides_level h P
  have per:IsPeriodicPt (simultaneousTurn u) p P:=isPeriodicPt_minimalPeriod _ _
  obtain ⟨left,right⟩:=actual_subgroup_covers hk h hp P ⟨nu,nv⟩ per
  refine ⟨Nat.div_dvd_of_dvd hp,?_,?_⟩
  · exact ⟨(imageBelow (k/p) P.1).card,by rw [left,Nat.mul_comm]⟩
  · exact ⟨(imageBelow (k/p) P.2).card,by rw [right,Nat.mul_comm]⟩

theorem coprime_color_orbit_free (h:IsPrimitiveRoot u k)(hk:0<k)(P:SpectralPair)
    (nu:noZero P.1)(nv:noZero P.2)(cop:Nat.Coprime k P.1.card):primitivePeriod u P=k:=by
  have ⟨dk,dn,_⟩:=actual_stabilizer_rank_divisors h hk P nu nv
  have one:k/primitivePeriod u P∣1:=by
    simpa only [←cop.gcd_eq_one] using Nat.dvd_gcd dk dn
  have q:=Nat.eq_one_of_dvd_one one
  have eq:=Nat.div_mul_cancel (native_period_divides_level h P)
  rwa [q,one_mul] at eq

def centerOrbit (u:ℂ)(P:SpectralPair):Finset SpectralPair:=
  (univ:Finset (Fin (primitivePeriod u P))).image (fun t=>(simultaneousTurn u)^[t.val] P)

theorem ordered_center_orbit (u:ℂ)(P:SpectralPair):Function.Injective
    (fun t:Fin (primitivePeriod u P)=>(simultaneousTurn u)^[t.val] P):=by
  intro a b eq
  exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod a.isLt b.isLt).mp eq)

theorem exact_center_orbit_size (u:ℂ)(P:SpectralPair):(centerOrbit u P).card=primitivePeriod u P:=by
  rw [centerOrbit,card_image_of_injective _ (ordered_center_orbit u P),card_univ,Fintype.card_fin]

theorem all_level_rotations_counted_once (h:IsPrimitiveRoot u k)(hk:0<k)(P:SpectralPair)(Q:SpectralPair):
    Q∈centerOrbit u P↔∃t:Fin k,Q=simultaneousTurn (u^t.val) P:=by
  have pp:=period_nonzero_at_level h hk P
  have le:=Nat.le_of_dvd hk (native_period_divides_level h P)
  constructor
  · intro mem;obtain ⟨s,_,rfl⟩:=mem_image.mp mem
    exact ⟨⟨s.val,lt_of_lt_of_le s.isLt le⟩,iterated_center_turn _ _ _⟩
  · rintro ⟨t,rfl⟩
    let s:Fin (primitivePeriod u P):=⟨t.val%primitivePeriod u P,Nat.mod_lt _ pp⟩
    refine mem_image.mpr ⟨s,mem_univ _,?_⟩
    rw [←iterated_center_turn]
    exact iterate_mod_minimalPeriod_eq

theorem neutral_single_orbit_sum (u:ℂ)(P:SpectralPair)(w:SpectralPair→ℂ)
    (neutral:∀n:ℕ,w (simultaneousTurn (u^n) P)=w P):
    (∑Q∈centerOrbit u P,w Q)=(primitivePeriod u P:ℂ)*w P:=by
  rw [centerOrbit,sum_image (fun a _ b _ e=>ordered_center_orbit u P e)]
  simp only [iterated_center_turn,neutral,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem coprime_level_multiplicity (h:IsPrimitiveRoot u k)(hk:0<k)(P:SpectralPair)
    (nu:noZero P.1)(nv:noZero P.2)(cop:Nat.Coprime k P.1.card)(w:SpectralPair→ℂ)
    (neutral:∀n:ℕ,w (simultaneousTurn (u^n) P)=w P):
    (∑Q∈centerOrbit u P,w Q)=(k:ℂ)*w P:=by
  rw [neutral_single_orbit_sum _ _ _ neutral,coprime_color_orbit_free h hk P nu nv cop]

theorem forbidden_exact_charge_rank (h:IsPrimitiveRoot u k)(hk:0<k)(S:Finset SpectralPair)
    (w:SpectralPair→ℂ){N r:ℕ}(ranks:∀P∈S,noZero P.1∧noZero P.2∧P.1.card=N)
    (miss:¬(k/r∣Nat.gcd k N)):exactWeight S w u r=0:=by
  unfold exactWeight
  apply sum_eq_zero;intro P hp
  rw [if_neg];intro E
  obtain ⟨nu,nv,sz⟩:=ranks P hp
  obtain ⟨dk,dn,_⟩:=actual_stabilizer_rank_divisors h hk P nu nv
  rw [E,sz] at dn;rw [E] at dk;exact miss (Nat.dvd_gcd dk dn)

theorem reduced_full_complex_sum (h:IsPrimitiveRoot u k)(hk:0<k)(S:Finset SpectralPair)
    (w:SpectralPair→ℂ){N:ℕ}(ranks:∀P∈S,noZero P.1∧noZero P.2∧P.1.card=N):
    (∑P∈S,w P)=∑r∈k.divisors.filter (fun r=>k/r∣Nat.gcd k N),exactWeight S w u r:=by
  rw [all_regular_orbits_partition h hk S w]
  symm;apply Finset.sum_subset (filter_subset _ _);intro r hr out
  exact forbidden_exact_charge_rank h hk S w ranks (by simpa only [mem_filter,hr,true_and] using out)

#print axioms actual_stabilizer_rank_divisors
#print axioms coprime_level_multiplicity
#print axioms reduced_full_complex_sum
end AdS4CFT3.Twisted.CyclicSector

