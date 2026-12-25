import AdS4CFT3.TwistedExtremum
import AdS4CFT3.MagneticRegular
/-! # The microscopic critical point is unique in the regular magnetic chamber
A stationary boundary index determines its own STU attractor radius and
sections. The flux inversion has two algebraic signs; positivity of the
horizon sections eliminates the opposite sign. The argument is not an
optimization claim: the entropy extremum need not be a maximum. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Charges
def J (β:Charges):ℝ:=(β.a+β.b)*(β.a+β.c)*(β.b+β.c)
theorem forward_polynomials {β:Charges}(hs:β.sum=0):
    twistPi (magnetic β)=4096*(J β)^2 ∧
    numer (magnetic β) (magnetic β).a= -1024*J β*β.a ∧
    numer (magnetic β) (magnetic β).b= -1024*J β*β.b ∧
    numer (magnetic β) (magnetic β).c= -1024*J β*β.c ∧
    numer (magnetic β) (magnetic β).d= -1024*J β*β.d := by
  have d:β.d= -β.a-β.b-β.c:=by unfold sum at hs;linarith
  unfold twistPi numer magnetic rhSquared squares J;rw [d];refine ⟨?_,?_,?_,?_,?_⟩ <;>ring
theorem physical_inverse {β:Charges}(hβ:β.sum=0){r:ℝ}(hr:0<r)(hh:r^2=rhSquared β)
    (hp:(sections β r).positive)(hf:RegularFlux (magnetic β)):
    betaOf (magnetic β)=β ∧ rootOf (magnetic β)=r:=by
  obtain ⟨P,A,B,C,D⟩:=forward_polynomials hβ
  have hd:(magnetic β).d>0:=(regular_signs hf).1
  change 0<16*β.d^2-rhSquared β at hd;rw [←hh] at hd
  have hxd:=hp.2.2.2;change 0<1/4-β.d/r at hxd
  have hb4:4*β.d<r:=by
    have hlt:β.d/r<1/4:=by linarith
    rw [div_lt_iff₀ hr] at hlt;linarith
  have b4:β.d<0:=by
    by_contra! h
    have H:=sq_le_sq' (by linarith: -r≤4*β.d) hb4.le
    nlinarith only [hd,H]
  have Jpos:0<J β:=by
    have h4:=(show 0<numer (magnetic β) (magnetic β).d from regular_numer_pos hf)
    rw [D] at h4
    by_contra! H
    have Ha:=mul_nonneg_of_nonpos_of_nonpos H b4.le;nlinarith only [h4,Ha]
  have pSq:Real.sqrt (twistPi (magnetic β))=64*J β:=by
    rw [P,show (4096:ℝ)*(J β)^2=(64*J β)^2 by ring,Real.sqrt_sq (by positivity)]
  constructor
  · cases β with | mk a b c d=>
      unfold betaOf;rw [pSq,A,B,C,D];congr 1 <;>field_simp [Jpos.ne'] <;>ring
  · have h:=charge_inversion_id (magnetic_twist β) |>.1
    have hT:theta (magnetic β)=4*twistPi (magnetic β)*r^2:=by
      rw [A,P] at h;rw [P]
      change (-1024*J β*β.a)^2-4*theta (magnetic β)=16*(4096*J β^2)*(16*β.a^2-rhSquared β) at h
      rw [←hh] at h;nlinarith only [h]
    unfold rootOf;rw [hT,pSq,P,show 4*(4096*J β^2)*r^2=(128*J β*r)^2 by ring,Real.sqrt_sq (by positivity)]
    field_simp [Jpos.ne'] <;>ring
def retro (x:Charges)(r:ℝ):Charges:=⟨r*(1/4-x.a),r*(1/4-x.b),r*(1/4-x.c),r*(1/4-x.d)⟩
theorem retro_sections (x:Charges){r:ℝ}(hr:0<r):sections (retro x r) r=x:=by
  cases x;unfold sections retro;congr 1 <;>field_simp [hr.ne'] <;>ring
theorem retro_sum {x:Charges}(hs:x.sum=1)(r:ℝ):(retro x r).sum=0:=by
  unfold sum at hs;unfold retro sum;linear_combination -r*hs
theorem retro_data {x n:Charges}{r:ℝ}(hs:n.sum=2)(ha:Attractor r x n):
    r^2=rhSquared (retro x r) ∧ magnetic (retro x r)=n:=by
  obtain ⟨a,b,c,d⟩:=ha
  have hA:16*(retro x r).a^2-r^2=n.a:=by rw [a];unfold retro quadCharge;ring
  have hB:16*(retro x r).b^2-r^2=n.b:=by rw [b];unfold retro quadCharge;ring
  have hC:16*(retro x r).c^2-r^2=n.c:=by rw [c];unfold retro quadCharge;ring
  have hD:16*(retro x r).d^2-r^2=n.d:=by rw [d];unfold retro quadCharge;ring
  unfold sum at hs
  have hR:r^2=rhSquared (retro x r):=by unfold rhSquared squares;linarith only [hA,hB,hC,hD,hs]
  refine ⟨hR,?_⟩;unfold magnetic;rw [←hR,hA,hB,hC,hD]
theorem unique_boundary_critical {n:Charges}(h:RegularFlux n):
    ∃!x:Charges,x.positive ∧ x.sum=1 ∧ Stationary x n := by
  let x:=sections (betaOf n) (rootOf n)
  have hx:x.positive:=regular_sections h
  have Hr:=roots_positive h
  have Hβ:=beta_zero h.2.2.2
  have Hs:x.sum=1:=section_one Hβ Hr.ne'
  obtain ⟨Hrh,Hn⟩:=reconstructed_fluxes h
  have H0:=magnetic_attractor (betaOf n) Hr Hrh.symm;rw [Hn] at H0
  refine ⟨x,⟨hx,Hs,horizon_critical hx Hs H0⟩,?_⟩
  rintro y ⟨hy,hys,hycrit⟩
  obtain ⟨r,hr,hat⟩:=from_boundary_attractor hy hys hycrit h.1 h.2.1
  obtain ⟨hh,hm⟩:=retro_data h.2.2.2 hat
  have hβ:=retro_sum hys r
  have hp:(sections (retro y r) r).positive:=by rw [retro_sections y hr];exact hy
  have hf:RegularFlux (magnetic (retro y r)):=by rwa [hm]
  have HI:=physical_inverse hβ hr hh hp hf;rw [hm] at HI
  change y=sections (betaOf n) (rootOf n);rw [HI.1,HI.2,retro_sections y hr]
#print axioms physical_inverse
#print axioms unique_boundary_critical
end AdS4CFT3.Twisted
