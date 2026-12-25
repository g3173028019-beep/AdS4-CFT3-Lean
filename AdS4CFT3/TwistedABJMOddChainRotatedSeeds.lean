import AdS4CFT3.TwistedABJMOddChainSeed
/-! # Distinct center rotations of the two independent odd-chain amplitudes
The root c and detached upper z each have k choices. A nontrivial
relative rotation of c cannot be hidden by an independent Weyl
permutation: equality of some lower roots after taking kth powers
would force equality of their lattice exponents by non-torsion a/b.
The spectator is the sole detached upper root by the exact divisor
exclusions. Thus, before taking any limit of actual handle weights,
the k² boundary configurations are genuinely different Weyl orbits. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Complex Finset
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

def rotateSeed (ω:ℂ)(W:IsPrimitiveRoot ω k)(r s:Fin k):ChainSeed m k where
  a:=D.a
  b:=D.b
  τ:=D.τ
  c:=ω^r.val*D.c
  z:=ω^s.val*D.z
  positiveLevel:=D.positiveLevel
  na:=D.na
  nb:=D.nb
  nt:=D.nt
  nc:=mul_ne_zero (pow_ne_zero _ (W.ne_zero D.positiveLevel.ne')) D.nc
  nz:=mul_ne_zero (pow_ne_zero _ (W.ne_zero D.positiveLevel.ne')) D.nz
  nonTorsion:=D.nonTorsion
  resonance:=D.resonance
  rootPower:=by
    rw [mul_pow,←pow_mul,Nat.mul_comm r.val k,pow_mul,W.pow_eq_one,one_pow,one_mul,D.rootPower]
  spectatorPower:=by
    rw [mul_pow,←pow_mul,Nat.mul_comm s.val k,pow_mul,W.pow_eq_one,one_pow,one_mul,D.spectatorPower]

theorem rotate_seed_low_exact (ω:ℂ)(W:IsPrimitiveRoot ω k)(r s:Fin k)(i:ℕ):
    (D.rotateSeed ω W r s).seedLow i=ω^r.val*D.seedLow i:=by
  unfold seedLow rotateSeed ratio
  ring

theorem rotated_chain_lower_root_collision {ω:ℂ}(W:IsPrimitiveRoot ω k)
    (r u:Fin k)(i j:ℕ)
    (H:ω^r.val*D.seedLow i=ω^u.val*D.seedLow j):r=u∧i=j:=by
  have E:=congrArg (fun z:ℂ=>z^k) H
  rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm r.val k,pow_mul,W.pow_eq_one,one_pow,one_mul,
    ←pow_mul,Nat.mul_comm u.val k,pow_mul,W.pow_eq_one,one_pow,one_mul] at E
  have I:(D.ratio^k)^i=(D.ratio^k)^j:=by
    rw [D.seedLow_power,D.seedLow_power] at E
    exact mul_left_cancel₀ (pow_ne_zero _ D.Bpower_nz) E
  have P:D.ratio^(k*i)=D.ratio^(k*j):=by simpa only [pow_mul] using I
  have Q:D.ratio^((k*i:ℕ):ℤ)=D.ratio^((k*j:ℕ):ℤ):=by simpa only [zpow_natCast] using P
  have Z:k*i=k*j:=by exact_mod_cast D.ratio_power_injective Q
  have ij:i=j:=Nat.eq_of_mul_eq_mul_left D.positiveLevel Z
  subst j
  have Wpow:ω^r.val=ω^u.val:=mul_right_cancel₀ (D.seedLow_nz i) H
  exact ⟨Fin.ext (W.pow_inj r.isLt u.isLt Wpow),rfl⟩

theorem rotated_chain_lower_sets_distinct {ω:ℂ}(W:IsPrimitiveRoot ω k)
    (r u s v:Fin k)
    (E:Equiv.Perm (Fin (m+1)))
    (H:∀i:Fin (m+1),(D.rotateSeed ω W r s).seedLow i.val=
      (D.rotateSeed ω W u v).seedLow (E i).val):
    r=u ∧ ∀i,E i=i:=by
  have Q (i:Fin (m+1)):r=u∧i.val=(E i).val:=by
    have K:=H i
    rw [D.rotate_seed_low_exact,D.rotate_seed_low_exact] at K
    exact D.rotated_chain_lower_root_collision W r u i.val (E i).val K
  exact ⟨(Q 0).1,fun i=>Fin.ext (Q i).2.symm⟩

theorem rotated_spectators_distinct {ω:ℂ}(W:IsPrimitiveRoot ω k)(r s u v:Fin k)
    (H:(D.rotateSeed ω W r s).z=(D.rotateSeed ω W u v).z):s=v:=by
  change ω^s.val*D.z=ω^v.val*D.z at H
  exact Fin.ext (W.pow_inj s.isLt v.isLt (mul_right_cancel₀ D.nz H))

def upperSeed (j:Fin (m+1)):ℂ:=Fin.lastCases D.z (fun q=>D.seedHigh q.val) j
@[simp] theorem upperSeed_last:D.upperSeed (Fin.last m)=D.z:=by simp [upperSeed]
@[simp] theorem upperSeed_chain(j:Fin m):D.upperSeed j.castSucc=D.seedHigh j.val:=by simp [upperSeed]

theorem rotated_full_seed_orbit_distinct {ω:ℂ}(W:IsPrimitiveRoot ω k)(r s u v:Fin k)
    (L U:Equiv.Perm (Fin (m+1)))
    (HL:∀i:Fin (m+1),(D.rotateSeed ω W r s).seedLow i.val=
      (D.rotateSeed ω W u v).seedLow (L i).val)
    (HU:∀j,(D.rotateSeed ω W r s).upperSeed j=
      (D.rotateSeed ω W u v).upperSeed (U j)):
    r=u∧s=v:=by
  obtain ⟨H,IL⟩:=D.rotated_chain_lower_sets_distinct W r u s v L HL
  subst u
  have Z:U (Fin.last m)=Fin.last m:=by
    by_contra E
    have I:(U (Fin.last m)).val<m:=by
      have q: (U (Fin.last m)).val≠m:=fun h=>E (Fin.ext h)
      have h:=(U (Fin.last m)).isLt
      omega
    let j:Fin m:=⟨(U (Fin.last m)).val,I⟩
    have J:U (Fin.last m)=j.castSucc:=Fin.ext rfl
    have V:=HU (Fin.last m)
    rw [upperSeed_last,J,upperSeed_chain] at V
    have E':(D.rotateSeed ω W r s).seedLow j.val=(D.rotateSeed ω W r v).seedLow j.val:=by
      rw [D.rotate_seed_low_exact,D.rotate_seed_low_exact]
    have R:(D.rotateSeed ω W r s).z/(D.rotateSeed ω W r s).seedLow j.val=D.a:=by
      rw [V,E',(D.rotateSeed ω W r v).seed_edge_A]
      rfl
    exact (D.rotateSeed ω W r s).spectator_excludes_A j.isLt.le R
  have Q:=HU (Fin.last m)
  rw [Z,upperSeed_last,upperSeed_last] at Q
  exact ⟨rfl,D.rotated_spectators_distinct W r s r v Q⟩

#print axioms rotated_chain_lower_root_collision
#print axioms rotated_chain_lower_sets_distinct
#print axioms rotated_full_seed_orbit_distinct
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

