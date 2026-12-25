import AdS4CFT3.MagneticMatching
import AdS4CFT3.MagneticDiscriminant
/-! # Existence in the general regular spherical magnetic chamber
Solving the STU charge equations for *arbitrary* three negative fluxes
(and the remaining one fixed by the twist) shows the entropy theorem is
nonvacuous throughout this chamber. The common sign is chosen on the
regular branch and positivity of every section is proved, not assumed. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Charges AdS4CFT3.Gravity
def RegularFlux (n:Charges):Prop:=n.a<0 ∧ n.b<0 ∧ n.c<0 ∧ n.sum=2
def twistPi (n:Charges):ℝ:=(1-n.a-n.b)*(1-n.a-n.c)*(1-n.b-n.c)
def numer (n:Charges)(q:ℝ):ℝ:=4*(q-1/2)^2+1-squares n
def betaOf (n:Charges):Charges:=
  ⟨-numer n n.a/(16*Real.sqrt (twistPi n)),-numer n n.b/(16*Real.sqrt (twistPi n)),
    -numer n n.c/(16*Real.sqrt (twistPi n)),-numer n n.d/(16*Real.sqrt (twistPi n))⟩
def rootOf (n:Charges):ℝ:=Real.sqrt (theta n)/(2*Real.sqrt (twistPi n))
theorem regular_signs {n:Charges}(h:RegularFlux n):
    0<n.d ∧ n.prod<0 ∧ 0<twistPi n ∧ 0<theta n := by
  obtain ⟨a,b,c,hs⟩:=h;unfold sum at hs
  have d:0<n.d:=by linarith
  have hp:n.prod<0:=mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a b) c) d
  have hπ:0<twistPi n:=by unfold twistPi;exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  exact ⟨d,hp,hπ,by unfold theta;nlinarith only [hp,sq_nonneg (F2 n)]⟩
theorem charge_inversion_id {n:Charges}(hs:n.sum=2):
    numer n n.a^2-4*theta n=16*twistPi n*n.a ∧ numer n n.b^2-4*theta n=16*twistPi n*n.b ∧
    numer n n.c^2-4*theta n=16*twistPi n*n.c ∧ numer n n.d^2-4*theta n=16*twistPi n*n.d := by
  have d:n.d=2-n.a-n.b-n.c:=by unfold sum at hs;linarith
  unfold numer theta F2 squares prod twistPi;rw [d];refine ⟨?_,?_,?_,?_⟩ <;>ring
theorem beta_zero {n:Charges}(hs:n.sum=2):(betaOf n).sum=0:=by
  have d:n.d=2-n.a-n.b-n.c:=by unfold sum at hs;linarith
  unfold betaOf sum numer squares;rw [d];ring
theorem roots_positive {n:Charges}(h:RegularFlux n):0<rootOf n:=
  div_pos (Real.sqrt_pos.mpr (regular_signs h).2.2.2) (mul_pos zero_lt_two (Real.sqrt_pos.mpr (regular_signs h).2.2.1))
private theorem scalar_inv {n:Charges}(h:RegularFlux n){q:ℝ}
    (hq:numer n q^2-4*theta n=16*twistPi n*q):
    16*(-numer n q/(16*Real.sqrt (twistPi n)))^2-(rootOf n)^2=q := by
  have hπ:0<twistPi n:=(regular_signs h).2.2.1
  have hθ:0<theta n:=(regular_signs h).2.2.2
  unfold rootOf;rw [div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt hπ.le,Real.sq_sqrt hθ.le]
  field_simp [hπ.ne'];nlinarith only [hq]
theorem reconstructed_fluxes {n:Charges}(h:RegularFlux n):
    rhSquared (betaOf n)=(rootOf n)^2 ∧ magnetic (betaOf n)=n := by
  obtain ⟨ha,hb,hc,hd⟩:=charge_inversion_id h.2.2.2
  have a:=scalar_inv h ha;have b:=scalar_inv h hb;have c:=scalar_inv h hc;have d:=scalar_inv h hd
  change 16*(betaOf n).a^2-(rootOf n)^2=n.a at a
  change 16*(betaOf n).b^2-(rootOf n)^2=n.b at b
  change 16*(betaOf n).c^2-(rootOf n)^2=n.c at c
  change 16*(betaOf n).d^2-(rootOf n)^2=n.d at d
  have hs:=h.2.2.2;unfold sum at hs
  have rr:rhSquared (betaOf n)=(rootOf n)^2:=by unfold rhSquared squares;linarith only [a,b,c,d,hs]
  refine ⟨rr,?_⟩;cases n with | mk A B C D=>
    unfold magnetic;rw [rr,a,b,c,d]
theorem regular_numer_pos {n:Charges}(h:RegularFlux n):0<numer n n.d:=by
  obtain ⟨a,b,c,hs⟩:=h;unfold sum at hs
  have hd:n.d=2-n.a-n.b-n.c:=by linarith
  unfold numer squares;rw [hd]
  nlinarith only [a,b,c,mul_pos_of_neg_of_neg a b,mul_pos_of_neg_of_neg a c,mul_pos_of_neg_of_neg b c,
    sq_nonneg n.a,sq_nonneg n.b,sq_nonneg n.c]
theorem regular_sections {n:Charges}(h:RegularFlux n):(sections (betaOf n) (rootOf n)).positive:=by
  have hr:=roots_positive h
  have hπ:0<Real.sqrt (twistPi n):=Real.sqrt_pos.mpr (regular_signs h).2.2.1
  obtain ⟨ha,hb,hc,hd⟩:=charge_inversion_id h.2.2.2
  have aux (β q:ℝ)(hq:q<0)(hm:16*β^2-(rootOf n)^2=q):
      0<1/4-β/rootOf n:=by
    have hl:4*β<rootOf n:=by
      by_contra! hx
      have HH:=sq_le_sq' (by linarith:-(4*β)≤rootOf n) hx
      nlinarith only [HH,hm,hq]
    apply sub_pos.mpr;rw [div_lt_iff₀ hr];linarith
  have h4:(betaOf n).d<0:=div_neg_of_neg_of_pos (neg_neg_of_pos (regular_numer_pos h)) (by positivity)
  exact ⟨aux _ _ h.1 (scalar_inv h ha),aux _ _ h.2.1 (scalar_inv h hb),aux _ _ h.2.2.1 (scalar_inv h hc),
    sub_pos.mpr (lt_trans (div_neg_of_neg_of_pos h4 hr) (by norm_num))⟩
/-- The microscopic and geometric leading entropies agree for all regular
magnetic fluxes, not just for a pre-supplied smooth horizon. -/
theorem all_regular_entropy {n:Charges}(h:RegularFlux n){R₇ ell:ℝ}(hR:0<R₇)(he:0<ell)(N:ℕ)
    (hflux:(6/R₇)*(R₇^7*unitLensVolume 1)=(2*Real.pi*ell)^6*N):
    leadingIndex (scale (sections (betaOf n) (rootOf n)) (2*Real.pi)) n N=
      Real.pi*(R₇/2)^2/(reducedNewton ell R₇ 1)/Real.sqrt 2*Real.sqrt (F2 n+Real.sqrt (theta n)):=by
  obtain ⟨hh,hm⟩:=reconstructed_fluxes h
  have hβ:=beta_zero h.2.2.2
  have hr:=roots_positive h
  have hp:=regular_sections h
  have m:=twisted_horizon_match hβ hr hh.symm hp hR he N hflux
  rw [hm] at m
  have Hatt:=magnetic_attractor (betaOf n) hr hh.symm;rw [hm] at Hatt
  exact m.trans (charge_only_entropy hr hp (section_one hβ hr.ne') Hatt (regular_signs h).2.1 _ _)
#print axioms reconstructed_fluxes
#print axioms regular_sections
#print axioms all_regular_entropy
end AdS4CFT3.Twisted
