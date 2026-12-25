import AdS4CFT3.MellinOddKKFourTiltRelativeProducts
/-!
# Every beta tilt ≤4 is a short factor of the same lowest product

At each live deficit h, parity fixes the decreased degree
k=ceil(h/2). The actual symmetric or tilted beta difference
is e0(u,a,D) times one of the five short even/odd factors.
This removes the long beta ladders from the physical
lowest-plus-four shell ratio.
-/
namespace AdS4CFT3.MellinOddKKFourTiltRelativeSmall
open MellinOddKKShiftedBetaLowTilt (e0)
open MellinOddKKFourTiltRelativeProducts (E0 E2 E4 O1 O3)
open MellinOddKKBetaShiftedDifference (shifted)
noncomputable section

def evenRel (u a:ℚ) (D k t:ℕ):ℚ:=
  let v:=a+((2*k:ℕ):ℚ)
  match t with
  | 0=>E0 u a D k
  | 1=>E0 u a D k
  | 2=>(2*v+1)/(2*(v+1))*(E0 u a D k+E2 u a D k)
  | 3=>(2*v+1)/(2*(v+2))*(E0 u a D k+3*E2 u a D k)
  | _=>(2*v+1)*(2*v+3)/(4*(v+2)*(v+3))*(E0 u a D k+6*E2 u a D k+E4 u a D k)

def oddRel (u a:ℚ) (D k t:ℕ):ℚ:=
  let v:=a+((2*k-1:ℕ):ℚ)
  match t with
  | 0=>0
  | 1=>O1 u a D k
  | 2=>(2*v+1)/(v+1)*O1 u a D k
  | 3=>(2*v+1)/(2*(v+2))*(3*O1 u a D k+O3 u a D k)
  | _=>(2*v+1)*(2*v+3)/((v+2)*(v+3))*(O1 u a D k+O3 u a D k)

theorem zero_even {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):shifted u v v (2*d)=e0 u v d:=by
  rw [MellinOddKKBetaShiftedDifference.even_exact hu hv]
  unfold e0 MellinOddKKWeightedBetaEvenShift.rec
  rw [show u+1/2+(v+1/2)+d-1=u+v+d by ring,show (1/4:ℚ)=(4:ℚ)⁻¹ by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem even_exact {u a:ℚ} (hu:0<u) (ha:0<a) (D k t:ℕ) (K:k≤D) (T:t≤4):
    shifted u (a+((2*k:ℕ):ℚ)+t) (a+((2*k:ℕ):ℚ)) (2*(D-k))=
      e0 u a D*evenRel u a D k t:=by
  have A:0<a+((2*k:ℕ):ℚ):=by positivity
  have H0:=MellinOddKKFourTiltRelativeProducts.e0_exact hu ha D k K
  have H2:=MellinOddKKFourTiltRelativeProducts.e2_exact hu ha D k K
  have H4:=MellinOddKKFourTiltRelativeProducts.e4_exact hu ha D k K
  interval_cases t
  · rw [Nat.cast_zero,add_zero,zero_even hu A,H0];rfl
  · rw [Nat.cast_one,MellinOddKKShiftedBetaLowTilt.one_even hu A,H0];rfl
  · rw [Nat.cast_ofNat,MellinOddKKShiftedBetaLowTilt.two_even hu A,H0,H2]
    simp only [evenRel]
    ring
  · rw [Nat.cast_ofNat,MellinOddKKShiftedBetaFourTilt.even3 hu A,H0,H2]
    simp only [evenRel]
    ring
  · rw [Nat.cast_ofNat,MellinOddKKShiftedBetaFourTilt.even4 hu A,H0,H2,H4]
    simp only [evenRel]
    ring

theorem odd_exact {u a:ℚ} (hu:0<u) (ha:0<a) (D k t:ℕ) (K:k≤D) (K1:1≤k) (T:t≤4):
    shifted u (a+((2*k-1:ℕ):ℚ)+t) (a+((2*k-1:ℕ):ℚ)) (2*(D-k)+1)=
      e0 u a D*oddRel u a D k t:=by
  have A:0<a+((2*k-1:ℕ):ℚ):=by positivity
  have H1:=MellinOddKKFourTiltRelativeProducts.o1_exact hu ha D k K K1
  have H3:=MellinOddKKFourTiltRelativeProducts.o3_exact hu ha D k K K1
  interval_cases t
  · rw [Nat.cast_zero,add_zero,MellinOddKKBetaDifferenceParity.odd hu A];simp [oddRel]
  · rw [Nat.cast_one,MellinOddKKShiftedBetaLowTilt.one_odd hu A,H1];rfl
  · rw [Nat.cast_ofNat,MellinOddKKShiftedBetaLowTilt.two_odd hu A,H1]
    simp only [oddRel]
    ring
  · rw [Nat.cast_ofNat,MellinOddKKShiftedBetaFourTilt.odd3 hu A,H1,H3]
    simp only [oddRel]
    ring
  · rw [Nat.cast_ofNat,MellinOddKKShiftedBetaFourTilt.odd4 hu A,H1,H3]
    simp only [oddRel]
    ring

def relative (u a:ℚ) (D h t:ℕ):ℚ:=
    let k:=(h+1)/2
    if h%2=0 then evenRel u a D k t else oddRel u a D k t

theorem exact {u a:ℚ} (hu:0<u) (ha:0<a) (D h t:ℕ) (D2:2≤D) (H:h≤4) (T:t≤4):
    shifted u (a+h+t) (a+h) (2*D-h)=e0 u a D*relative u a D h t:=by
  let k:=(h+1)/2
  have K:k≤D:=by unfold k;omega
  unfold relative
  by_cases E:h%2=0
  · rw [ite_eq_left E]
    have Q:h=2*k:=by unfold k;omega
    rw [Q,show 2*D-2*k=2*(D-k) by omega]
    have S:=even_exact hu ha D k t K T
    rw [show (2*k+1)/2=k by omega]
    exact S
  · rw [ite_eq_right E]
    have K1:1≤k:=by unfold k;omega
    have Q:h=2*k-1:=by unfold k;omega
    rw [Q,show 2*D-(2*k-1)=2*(D-k)+1 by omega]
    have S:=odd_exact hu ha D k t K K1 T
    rw [show (2*k-1+1)/2=k by omega]
    exact S

#print axioms exact
end
end AdS4CFT3.MellinOddKKFourTiltRelativeSmall
