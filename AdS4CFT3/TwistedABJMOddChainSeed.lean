import AdS4CFT3.TwistedABJMStarRegularization
import AdS4CFT3.TwistedABJMCollisionPathImbalance
/-! # Exact boundary seeds for every odd left-excess collision path
At rank N=m+1 choose the alternating chain
 x_i=c(a/b)^i (i=0,...,m), y_j=a x_j (j=0,...,m−1),
 and one isolated upper spectator z. The original determinant fixes
 c^k=τ^m b^(km), while the spectator has τ z^k=1.
 Starting from the leftmost BAE, the required two matter link limits
 are L_j=(τ b^k)^(j−m) and U_j=(τ a^k)^(-j−1).
 Each is nonzero, avoids 1 under the same finite-rank resonances,
 and satisfies all genuine boundary row products. Non-torsion a/b
 excludes extra chain poles, and the finite-rank resonance excludes
 the spectator from all collision divisors. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex
structure ChainSeed (m k:ℕ) where
  a:ℂ
  b:ℂ
  τ:ℂ
  c:ℂ
  z:ℂ
  positiveLevel:0<k
  na:a≠0
  nb:b≠0
  nt:τ≠0
  nc:c≠0
  nz:z≠0
  nonTorsion:∀n:ℤ,(a/b)^n=1→n=0
  resonance:∀d:ℕ,0<d→d≤m+1→∀p:ℤ,τ^d*b^(k*d)*(a/b)^(p*(k:ℤ))≠1
  rootPower:c^k=(τ*b^k)^m
  spectatorPower:τ*z^k=1

namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)
def ratio:ℂ:=D.a/D.b
def Bpower:ℂ:=D.τ*D.b^k
def Apower:ℂ:=D.τ*D.a^k
def seedLow (i:ℕ):ℂ:=D.c*D.ratio^i
def seedHigh (j:ℕ):ℂ:=D.a*D.seedLow j
def leftBoundary (i:ℕ):ℂ:=D.Bpower^((i:ℤ)-(m:ℤ))
def rightBoundary (i:ℕ):ℂ:=D.Apower^(-(i:ℤ))

theorem ratio_nz:D.ratio≠0:=div_ne_zero D.na D.nb
theorem Bpower_nz:D.Bpower≠0:=mul_ne_zero D.nt (pow_ne_zero _ D.nb)
theorem Apower_nz:D.Apower≠0:=mul_ne_zero D.nt (pow_ne_zero _ D.na)
theorem seedLow_nz(i:ℕ):D.seedLow i≠0:=mul_ne_zero D.nc (pow_ne_zero _ D.ratio_nz)
theorem seedHigh_nz(j:ℕ):D.seedHigh j≠0:=mul_ne_zero D.na (D.seedLow_nz j)
theorem a_ne_b:D.a≠D.b:=by
  intro E
  have h:(D.a/D.b)^(1:ℤ)=1:=by rw [E,div_self D.nb,one_zpow]
  exact (by decide: (1:ℤ)≠0) (D.nonTorsion _ h)

theorem seed_edge_A(i:ℕ):D.seedHigh i/D.seedLow i=D.a:=by
  unfold seedHigh;field_simp [D.seedLow_nz i]
theorem seed_edge_B(i:ℕ):D.seedHigh i/D.seedLow (i+1)=D.b:=by
  unfold seedHigh seedLow ratio
  rw [pow_succ]
  field_simp [D.na,D.nb,D.nc] <;>ring

theorem ratio_power_injective:Function.Injective (fun i:ℤ=>D.ratio^i):=
  torsionfree_integer_power_injective D.ratio_nz D.nonTorsion

theorem seedLow_injective:Function.Injective D.seedLow:=by
  intro i j H
  have E:D.ratio^i=D.ratio^j:=mul_left_cancel₀ D.nc H
  have E':D.ratio^(i:ℤ)=D.ratio^(j:ℤ):=by simpa only [zpow_natCast] using E
  exact_mod_cast D.ratio_power_injective E'

theorem seedHigh_injective:Function.Injective D.seedHigh:=by
  intro i j H
  exact D.seedLow_injective (mul_left_cancel₀ D.na H)

theorem chain_A_edges_exact(i j:ℕ):D.seedHigh j/D.seedLow i=D.a↔j=i:=by
  constructor
  · intro E
    have eq:D.seedHigh j=D.a*D.seedLow i:=(div_eq_iff (D.seedLow_nz _)).mp E
    exact D.seedLow_injective (mul_left_cancel₀ D.na eq)
  · rintro rfl;exact D.seed_edge_A j

theorem chain_B_edges_exact(i j:ℕ):D.seedHigh j/D.seedLow i=D.b↔j+1=i:=by
  constructor
  · intro E
    have eq:D.b*D.seedLow i=D.seedHigh j:=((div_eq_iff (D.seedLow_nz _)).mp E).symm
    have ref:D.b*D.seedLow (j+1)=D.seedHigh j:=((div_eq_iff (D.seedLow_nz _)).mp (D.seed_edge_B j)).symm
    exact D.seedLow_injective (mul_left_cancel₀ D.nb (ref.trans eq.symm))
  · rintro rfl;exact D.seed_edge_B j

theorem power_bridge:D.Bpower*D.ratio^k=D.Apower:=by
  unfold Bpower Apower ratio
  rw [div_pow];field_simp [D.nb] <;>ring

theorem seedLow_power(i:ℕ): (D.seedLow i)^k=D.Bpower^m*(D.ratio^k)^i:=by
  unfold seedLow
  rw [mul_pow,D.rootPower,←pow_mul,Nat.mul_comm i k,pow_mul]
  rfl

theorem boundary_lower_row (i:ℕ):
    (D.seedLow i)^k*D.leftBoundary i*D.rightBoundary i=1:=by
  unfold leftBoundary rightBoundary
  rw [D.seedLow_power,zpow_sub₀ D.Bpower_nz,zpow_natCast,zpow_natCast,zpow_neg,zpow_natCast]
  have E:(D.Bpower*D.ratio^k)^i=D.Apower^i:=by rw [D.power_bridge]
  rw [mul_pow] at E
  calc
    _=D.Bpower^i*(D.ratio^k)^i/D.Apower^i:=by
      field_simp [pow_ne_zero _ D.Bpower_nz,pow_ne_zero _ D.Apower_nz] <;>ring
    _=1:=by rw [E,div_self (pow_ne_zero _ D.Apower_nz)]

theorem boundary_upper_row(j:ℕ):
    D.τ*(D.seedHigh j)^k*D.leftBoundary j*D.rightBoundary (j+1)=1:=by
  have E:=D.boundary_lower_row j
  unfold seedHigh
  rw [mul_pow]
  have R:D.rightBoundary (j+1)=D.rightBoundary j/D.Apower:=by
    unfold rightBoundary
    rw [show -((j+1:ℕ):ℤ)= -(j:ℤ)-1 by push_cast;ring,zpow_sub₀ D.Apower_nz,zpow_one]
  rw [R]
  calc
    _=D.Apower*((D.seedLow j)^k*D.leftBoundary j*D.rightBoundary j)/D.Apower:=by unfold Apower;ring
    _=1:=by rw [E,mul_one,div_self D.Apower_nz]

theorem left_boundary_end:D.leftBoundary m=1:=by simp [leftBoundary]
theorem right_boundary_start:D.rightBoundary 0=1:=by simp [rightBoundary]
theorem left_boundary_nonzero(i:ℕ):D.leftBoundary i≠0:=zpow_ne_zero _ D.Bpower_nz
theorem right_boundary_nonzero(i:ℕ):D.rightBoundary i≠0:=zpow_ne_zero _ D.Apower_nz

theorem left_boundary_not_one {i:ℕ}(I:i<m):D.leftBoundary i≠1:=by
  intro E
  have H: D.Bpower^(m-i)=1:=by
    unfold leftBoundary at E
    rw [show (i:ℤ)-(m:ℤ)= -((m-i:ℕ):ℤ) by omega,zpow_neg,zpow_natCast] at E
    exact inv_inj.mp (by simpa only [inv_one] using E)
  apply D.resonance (m-i) (by omega) (by omega) 0
  rw [zero_mul,zpow_zero,mul_one]
  simpa only [Bpower,mul_pow,←pow_mul] using H

theorem right_boundary_not_one {i:ℕ} (hi : 0 < i) (hm : i ≤ m):D.rightBoundary i≠1:=by
  intro E
  have H:D.Apower^i=1:=by
    unfold rightBoundary at E;rw [zpow_neg,zpow_natCast] at E
    exact inv_inj.mp (by simpa only [inv_one] using E)
  apply D.resonance i hi (by omega) (i:ℤ)
  have R: D.ratio^(i*k)=((D.ratio^k)^i):=by rw [Nat.mul_comm i k,pow_mul]
  rw [show (D.a/D.b)=D.ratio from rfl,←Int.natCast_mul,zpow_natCast,R]
  have z:=congrArg (fun x:ℂ=>x^i) D.power_bridge
  rw [mul_pow] at z
  calc
    _=(D.Bpower^i)*(D.ratio^k)^i:=by unfold Bpower;rw [mul_pow,←pow_mul,Nat.mul_comm];ring
    _=1:=z.trans H

theorem spectator_excludes_B {i:ℕ}(I:i≤m):D.z/D.seedLow i≠D.b:=by
  intro E
  have P:D.z=D.b*D.seedLow i:=(div_eq_iff (D.seedLow_nz i)).mp E
  have Q:=D.spectatorPower
  rw [P,mul_pow,D.seedLow_power] at Q
  apply D.resonance (m+1) (by omega) le_rfl (i:ℤ)
  rw [←Int.natCast_mul,zpow_natCast]
  have r:(D.a/D.b)^(i*k)=(D.ratio^k)^i:=by unfold ratio;rw [Nat.mul_comm,pow_mul]
  unfold Bpower at Q
  rw [mul_pow,←pow_mul] at Q
  rw [r,pow_succ D.τ,show k*(m+1)=k*m+k by ring,pow_add]
  linear_combination Q

theorem spectator_excludes_A {i:ℕ}(I:i≤m):D.z/D.seedLow i≠D.a:=by
  intro E
  have P:D.z=D.a*D.seedLow i:=(div_eq_iff (D.seedLow_nz i)).mp E
  have Q:=D.spectatorPower
  rw [P,mul_pow,D.seedLow_power] at Q
  apply D.resonance (m+1) (by omega) le_rfl ((i:ℤ)+1)
  have r:(D.a/D.b)^(((i:ℤ)+1)*(k:ℤ))=(D.ratio^k)^i*D.ratio^k:=by
    change D.ratio^(((i:ℤ)+1)*(k:ℤ))=_
    rw [add_mul,zpow_add₀ D.ratio_nz,←Int.natCast_mul,zpow_natCast,one_mul,zpow_natCast,Nat.mul_comm i k,pow_mul]
  have E':D.b^k*D.ratio^k=D.a^k:=by unfold ratio;rw [div_pow];field_simp [D.nb]
  calc
    _=D.τ*D.Bpower^m*(D.ratio^k)^i*(D.b^k*D.ratio^k):=by
      rw [r,pow_succ D.τ,show k*(m+1)=k*m+k by ring,pow_add]
      unfold Bpower;rw [mul_pow,←pow_mul];ring
    _=1:=by rw [E'];linear_combination Q

#print axioms boundary_lower_row
#print axioms boundary_upper_row
#print axioms spectator_excludes_A
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

