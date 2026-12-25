import AdS4CFT3.MellinOddKKNodeKinematics
/-!
# Crossed external legs of the bare general-spin Mack integrand

Before the Barnes integration, exchanging its two angular legs sends
v to -v. Swapping both pairs of ordered indices in the original CGP
sum produces the sign (-1)^J, independently of every radial trace.
This uses the actual four-index domain and generic Mellin parameters,
not a fit at selected spins or external charges.
-/
namespace AdS4CFT3.MellinOddKKMackFourLegParity
open Finset
open MellinOddKKNodeKinematics (Quad original external spinPart radialPart eta tau)

def swap {J:ℕ} (k:Quad J):Quad J:=![k 1,k 0,k 3,k 2]
@[simp] theorem swap0 {J:ℕ} (k:Quad J):(swap k) 0=k 1:=rfl
@[simp] theorem swap1 {J:ℕ} (k:Quad J):(swap k) 1=k 0:=rfl
@[simp] theorem swap2 {J:ℕ} (k:Quad J):(swap k) 2=k 3:=rfl
@[simp] theorem swap3 {J:ℕ} (k:Quad J):(swap k) 3=k 2:=rfl
@[simp] theorem swap_twice {J:ℕ} (k:Quad J):swap (swap k)=k:=by funext x;fin_cases x <;> rfl

abbrev admissible {J:ℕ} (r:ℕ) (k:Quad J):Prop:=
  (k 0).val+(k 1).val+(k 2).val+(k 3).val=J-2*r
theorem preserved {J r:ℕ} {k:Quad J}:admissible r (swap k)↔admissible r k:=by
  simp only [admissible,swap0,swap1,swap2,swap3];omega

theorem leg (τ v:ℚ) (a b c d:ℕ):external τ (-v) a b c d=external τ v b a d c:=by
  simp only [external,sub_neg_eq_add,←sub_eq_add_neg];ring

theorem sign {J r a b c d:ℕ} (hr:2*r≤J) (e:a+b+c+d=J-2*r):
    (-1:ℚ)^(a+d)=(-1)^J*(-1)^(b+c):=by
  rw [←pow_add,show J+(b+c)=(a+d)+2*(r+(b+c)) by omega,
    pow_add (-1:ℚ) (a+d) (2*(r+(b+c))),pow_mul];norm_num

theorem angular {J r a b c d:ℕ} (hr:2*r≤J) (idx:a+b+c+d=J-2*r) (H η:ℚ):
    spinPart H η J r a b c d=(-1)^J*spinPart H η J r b a d c:=by
  have r1:J-r-a-b=J-r-b-a:=by omega
  have r2:J-r-c-d=J-r-d-c:=by omega
  unfold spinPart
  rw [sign hr idx,r1,r2]
  ring
theorem wave_crossing (H η τ v:ℚ) (J r:ℕ) (hr:2*r≤J):
    (∑k:Quad J with (k 0).val+(k 1).val+(k 2).val+(k 3).val=J-2*r,
       spinPart H η J r (k 0) (k 1) (k 2) (k 3)*external τ (-v) (k 0) (k 1) (k 2) (k 3))=
    (-1)^J*(∑k:Quad J with (k 0).val+(k 1).val+(k 2).val+(k 3).val=J-2*r,
       spinPart H η J r (k 0) (k 1) (k 2) (k 3)*external τ v (k 0) (k 1) (k 2) (k 3)):=by
  classical
  rw [mul_sum]
  apply sum_nbij' swap swap
  · intro k hk;simp only [mem_filter] at hk ⊢;exact ⟨mem_univ _,preserved.mpr hk.2⟩
  · intro k hk;simp only [mem_filter] at hk ⊢;exact ⟨mem_univ _,preserved.mpr hk.2⟩
  · intro k _;exact swap_twice k
  · intro k _;exact swap_twice k
  · intro k hk
    have idx:= (mem_filter.mp hk).2
    rw [angular hr idx H η,leg];simp only [swap0,swap1,swap2,swap3];ring

theorem original_crossing (H η τ v:ℚ) (J:ℕ):
    original H η τ (-v) J=(-1)^J*original H η τ v J:=by
  classical
  unfold original;rw [mul_sum]
  apply sum_congr rfl;intro r hr
  have lim:2*r≤J:=by have:=mem_range.mp hr;omega
  have E:=wave_crossing H η τ v J r lim
  linear_combination radialPart H η τ J r*E
theorem exchanged (a v:ℚ) (d j:ℕ):original (3/2) (eta a (2*j)) (tau a d) (-v) (2*j)=
    original (3/2) (eta a (2*j)) (tau a d) v (2*j):=by rw [original_crossing,pow_mul];norm_num
#print axioms original_crossing
end AdS4CFT3.MellinOddKKMackFourLegParity
