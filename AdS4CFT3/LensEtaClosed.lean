import AdS4CFT3.LensEtaQuartic
/-! Closed rational value of the analytic Dirac eta invariant for all
Hopf lens spaces and all integral flat character twists. The two
actual spin structures exist only for even k (odd k has just the
canonical one). Orientation is the one fixed for the geometric Dirac
ladders; there is no inference of an ABJM parity anomaly here. -/
noncomputable section
namespace AdS4CFT3.LensEtaClosed
open Gravity LensEtaImages LensEtaQuartic LensDiracCharacter LensReynolds HopfChargedHarmonics HopfWeightedDensity
open scoped BigOperators
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k

def rep (k:ℕ) (t:ℤ):ℕ:=(t%(k:ℤ)).toNat
theorem int_rep (k:ℕ) [NeZero k] (t:ℤ):(rep k t:ℤ)=t%(k:ℤ):=by
  unfold rep;apply Int.toNat_of_nonneg;exact Int.emod_nonneg _ (by exact_mod_cast NeZero.ne k)
theorem rep_lt (k:ℕ) [NeZero k] (t:ℤ):rep k t<k:=by
  have e:=int_rep k t;have h:=Int.emod_lt_of_pos t (show 0<(k:ℤ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k));omega
theorem rep_small (k r:ℕ) (h:r<k):rep k r=r:=by
  simp [rep,Int.emod_eq_of_lt (by positivity : 0 ≤ (r:ℤ)) (by exact_mod_cast h : (r:ℤ)<(k:ℤ))]

private theorem selects (k:ℕ) [NeZero k] (t:ℤ) {r:ℕ} (hr:r<k):((k:ℤ)∣(r:ℤ)-t)↔r=rep k t:=by
  rw [←Int.modEq_iff_dvd];change t%(k:ℤ)=(r:ℤ)%(k:ℤ)↔_
  rw [Int.emod_eq_of_lt (by positivity : 0 ≤ (r:ℤ)) (by exact_mod_cast hr : (r:ℤ)<(k:ℤ)),←int_rep k t];omega

/-- Inverse finite transform at the residue selected by the orbifold
character. Normalization is the k-element expectation, not a bare sum. -/
theorem fourier (k:ℕ) [NeZero k] (t:ℤ):image k t=coeff k (rep k t):=by
  classical
  calc
    image k t=𝔼 g:HopfGroup k,∑r∈Finset.range k,coeff k r * weight ((r:ℤ)-t) g:=by
      unfold image;apply Finset.expect_congr rfl;intro g _
      let z:ℂ:=g.val
      have hz:z^k=1:=by simpa [z] using congrArg (fun q:Circle=>(q:ℂ)) g.property
      have hn:z≠0:=Circle.coe_ne_zero _
      have hphase (r:ℕ):weight ((r:ℤ)-t) g=z^(r:ℕ)*z^(-t):=by
        change z^((r:ℤ)-t)=_;rw [sub_eq_add_neg,zpow_add₀ hn,zpow_natCast]
      simp_rw [hphase,←mul_assoc];rw [←Finset.sum_mul,transform k hz]
      change (if z=1 then 0 else z^((2:ℤ)-t)/(1-z)^4)=(if z=1 then 0 else z^2/(1-z)^4)*z^(-t)
      split_ifs with h
      · simp
      · rw [sub_eq_add_neg,zpow_add₀ hn,show z^(2:ℤ)=z^2 from rfl];ring
    _=∑r∈Finset.range k,coeff k r * charMean k ((r:ℤ)-t):=by
      rw [Finset.expect_sum_comm];apply Finset.sum_congr rfl;intro r _
      unfold charMean;rw [Finset.mul_expect]
    _=coeff k (rep k t):=by
      simp_rw [char_filter];rw [Finset.sum_eq_single (rep k t)]
      · rw [if_pos ((selects k t (rep_lt k t)).mpr rfl),mul_one]
      · intro j hj hn;rw [if_neg (mt (selects k t (Finset.mem_range.mp hj)).mp hn),mul_zero]
      · intro h;exact (h (Finset.mem_range.mpr (rep_lt k t))).elim

/-- q=r(k-r); the complete answer, including non-real flat characters,
is a real rational number independent of the positive physical radius. -/
theorem closed (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) : eta k t R 0=
    -((k:ℂ)^4+10*(k:ℂ)^2-11)/(360*(k:ℂ))+
    quart k (rep k t)/(12*(k:ℂ)):=by
  rw [at_zero,fourier];unfold coeff constantPart;ring

theorem canonical (k:ℕ) [NeZero k] (R:ℝ):eta k 0 R 0= -((k:ℂ)^4+10*(k:ℂ)^2-11)/(360*(k:ℂ)):=by
  rw [closed];simp [rep,quart]

theorem alternate (m:ℕ) [NeZero m] (R:ℝ):eta (2*m) (m:ℤ) R 0=
    (14*(m:ℂ)^4+20*(m:ℂ)^2+11)/(720*(m:ℂ)):=by
  have h:0<m:=Nat.pos_of_ne_zero (NeZero.ne m)
  rw [closed,rep_small _ _ (by omega)];unfold quart;push_cast;field_simp;ring

theorem difference (m:ℕ) [NeZero m] (R:ℝ):eta (2*m) (m:ℤ) R 0-eta (2*m) 0 R 0=
    (m:ℂ)*((m:ℂ)^2+2)/24:=by
  have hm:(m:ℂ)≠0:=by exact_mod_cast NeZero.ne m
  rw [alternate,canonical];push_cast;field_simp [hm] <;> ring

theorem reflected (k r:ℕ) [NeZero k] (h0:0<r) (hk:r<k) (R:ℝ):
    eta k (r:ℤ) R 0=eta k ((k-r:ℕ):ℤ) R 0:=by
  rw [closed,closed,rep_small k r hk,rep_small k (k-r) (by omega)];unfold quart
  rw [Nat.cast_sub hk.le];ring

end AdS4CFT3.LensEtaClosed
#print axioms AdS4CFT3.LensEtaClosed.closed
#print axioms AdS4CFT3.LensEtaClosed.difference
