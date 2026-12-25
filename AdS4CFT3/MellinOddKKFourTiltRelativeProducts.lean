import AdS4CFT3.MellinOddKKReciprocalVandermondeShift
import AdS4CFT3.MellinOddKKShiftedBetaFourTilt
/-!
# All short shifted beta products relative to the lowest shell

The five-mark lowest-plus-four computation uses symmetric
even and odd centered products at v=a+h and degree lowered
by h parity. The joint Vandermonde shift cancels all long
rising ladders relative to e0(u,a,D); only short products
at the shifts remain. These identities hold for arbitrary
admissible D,k, not just the first two interior bands.
-/
namespace AdS4CFT3.MellinOddKKFourTiltRelativeProducts
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKShiftedBetaLowTilt (e0 e2 o1)
open MellinOddKKShiftedBetaFourTilt (e4 o3)
noncomputable section

def ladder (D k:ℕ):ℚ:=4^k/poch (1/2+((D-k:ℕ):ℚ)) k

def R (u a:ℚ) (D s k:ℕ):ℚ:=
    MellinOddKKReciprocalVandermondeShift.ratio (u+1/2) (a+1/2) D s k

theorem pref {D k:ℕ} (K:k≤D):
    (1/4:ℚ)^(D-k)*poch (1/2) (D-k)=(1/4:ℚ)^D*poch (1/2) D*ladder D k:=by
  have E:(1/4:ℚ)^D=(1/4:ℚ)^(D-k)*(1/4:ℚ)^k:=by rw [←pow_add,show D-k+k=D by omega]
  have F:poch (1/2) D=poch (1/2) (D-k)*poch (1/2+((D-k:ℕ):ℚ)) k:=by
    rw [←append,show D-k+k=D by omega]
  have P:poch (1/2+((D-k:ℕ):ℚ)) k≠0:=(positive (by positivity) _).ne'
  unfold ladder
  rw [E,F]
  have G:(1/4:ℚ)^k*4^k=1:=by rw [←mul_pow];norm_num
  symm
  calc
    _=((1/4:ℚ)^(D-k)*poch (1/2) (D-k))*((1/4:ℚ)^k*4^k)*
        (poch (1/2+((D-k:ℕ):ℚ)) k/poch (1/2+((D-k:ℕ):ℚ)) k):=by
          simp only [div_eq_mul_inv,mul_inv_rev]
          ring
    _=_:=by rw [G,div_self P,mul_one,mul_one]

theorem rec_shift {u a:ℚ} (hu:0<u) (ha:0<a) (D s k:ℕ) (K:k≤D) (S:2*k≤s):
    MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (a+s+1/2) (D-k)=
      MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (a+1/2) D*R u a D s k:=by
  unfold R
  rw [show a+(s:ℚ)+1/2=(a+1/2)+s by ring,
    MellinOddKKReciprocalVandermondeShift.exact (by positivity:0<u+1/2) (by positivity:0<a+1/2)
      (by linarith:1<(u+1/2)+(a+1/2)) D s k K S]

def E0 (u a:ℚ) (D k:ℕ):ℚ:=ladder D k*R u a D (2*k) k
def E2 (u a:ℚ) (D k:ℕ):ℚ:=
    let v:=a+2*k
    ladder D k*(R u a D (2*k) k-v/(v+1/2)*R u a D (2*k+1) k)
def E4 (u a:ℚ) (D k:ℕ):ℚ:=
    let v:=a+2*k
    ladder D k*(R u a D (2*k) k-2*v/(v+1/2)*R u a D (2*k+1) k+
      v*(v+1)/((v+1/2)*(v+3/2))*R u a D (2*k+2) k)

def oddPref (a:ℚ) (D k:ℕ):ℚ:=
    let v:=a+((2*k-1:ℕ):ℚ)
    ladder D k*((2*(D-k)+1:ℕ):ℚ)/(4*(v+1/2))
def O1 (u a:ℚ) (D k:ℕ):ℚ:=oddPref a D k*R u a D (2*k) k
def O3 (u a:ℚ) (D k:ℕ):ℚ:=
    let v:=a+((2*k-1:ℕ):ℚ)
    oddPref a D k*(R u a D (2*k) k-v/(v+3/2)*R u a D (2*k+1) k)

theorem e0_exact {u a:ℚ} (hu:0<u) (ha:0<a) (D k:ℕ) (K:k≤D):
    e0 u (a+((2*k:ℕ):ℚ)) (D-k)=e0 u a D*E0 u a D k:=by
  unfold e0 E0
  rw [rec_shift hu ha D (2*k) k K (by omega),←mul_assoc,pref K]
  ring

theorem e2_exact {u a:ℚ} (hu:0<u) (ha:0<a) (D k:ℕ) (K:k≤D):
    e2 u (a+((2*k:ℕ):ℚ)) (D-k)=e0 u a D*E2 u a D k:=by
  unfold e2 e0 E2
  rw [rec_shift hu ha D (2*k) k K (by omega),
    show a+((2*k:ℕ):ℚ)+3/2=a+((2*k+1:ℕ):ℚ)+1/2 by push_cast;ring,
    rec_shift hu ha D (2*k+1) k K (by omega),pref K]
  push_cast
  ring

theorem e4_exact {u a:ℚ} (hu:0<u) (ha:0<a) (D k:ℕ) (K:k≤D):
    e4 u (a+((2*k:ℕ):ℚ)) (D-k)=e0 u a D*E4 u a D k:=by
  unfold e4 e0 E4
  rw [rec_shift hu ha D (2*k) k K (by omega),
    show a+((2*k:ℕ):ℚ)+3/2=a+((2*k+1:ℕ):ℚ)+1/2 by push_cast;ring,
    rec_shift hu ha D (2*k+1) k K (by omega),
    show a+((2*k:ℕ):ℚ)+5/2=a+((2*k+2:ℕ):ℚ)+1/2 by push_cast;ring,
    rec_shift hu ha D (2*k+2) k K (by omega),pref K]
  push_cast
  ring

theorem o1_exact {u a:ℚ} (hu:0<u) (ha:0<a) (D k:ℕ) (K:k≤D) (K1:1≤k):
    o1 u (a+((2*k-1:ℕ):ℚ)) (D-k)=e0 u a D*O1 u a D k:=by
  unfold o1 e0 O1 oddPref
  rw [show a+((2*k-1:ℕ):ℚ)+3/2=a+((2*k:ℕ):ℚ)+1/2 by
      rw [Nat.cast_sub (by omega:1≤2*k)];push_cast;ring,
    rec_shift hu ha D (2*k) k K (by omega),pow_succ,pow_mul,show (1/2:ℚ)^2=1/4 by norm_num]
  rw [show (1/4:ℚ)^(D-k)*(1/2)*(((2*(D-k)+1:ℕ):ℚ)/2)*poch (1/2) (D-k)=
    ((1/4:ℚ)^(D-k)*poch (1/2) (D-k))*((2*(D-k)+1:ℕ):ℚ)/4 by ring,pref K]
  simp only [div_eq_mul_inv,mul_inv_rev]
  rw [Nat.cast_sub (by omega:1≤2*k)]
  push_cast
  ring

theorem o3_exact {u a:ℚ} (hu:0<u) (ha:0<a) (D k:ℕ) (K:k≤D) (K1:1≤k):
    o3 u (a+((2*k-1:ℕ):ℚ)) (D-k)=e0 u a D*O3 u a D k:=by
  unfold o3 e0 O3 oddPref
  rw [show a+((2*k-1:ℕ):ℚ)+3/2=a+((2*k:ℕ):ℚ)+1/2 by
      rw [Nat.cast_sub (by omega:1≤2*k)];push_cast;ring,
    rec_shift hu ha D (2*k) k K (by omega),
    show a+((2*k-1:ℕ):ℚ)+5/2=a+((2*k+1:ℕ):ℚ)+1/2 by
      rw [Nat.cast_sub (by omega:1≤2*k)];push_cast;ring,
    rec_shift hu ha D (2*k+1) k K (by omega),pow_succ,pow_mul,show (1/2:ℚ)^2=1/4 by norm_num]
  rw [show (1/4:ℚ)^(D-k)*(1/2)*(((2*(D-k)+1:ℕ):ℚ)/2)*poch (1/2) (D-k)=
    ((1/4:ℚ)^(D-k)*poch (1/2) (D-k))*((2*(D-k)+1:ℕ):ℚ)/4 by ring,pref K]
  simp only [div_eq_mul_inv,mul_inv_rev]
  rw [Nat.cast_sub (by omega:1≤2*k)]
  push_cast
  ring

#print axioms e0_exact
#print axioms e4_exact
#print axioms o3_exact
end
end AdS4CFT3.MellinOddKKFourTiltRelativeProducts
