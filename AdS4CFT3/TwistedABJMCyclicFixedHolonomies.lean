import AdS4CFT3.TwistedABJMAllCyclicSheets
/-! # Classification of center-stabilized Weyl holonomies at every common divisor
A physical Weyl orbit with distinct eigenvalues is a finite unordered
set at each node. Stability under a primitive dth-root rotation forces
the entire d-point fiber over every powered eigenvalue. Consequently
powering, which forgets all labels and choices of roots, is reversible.
The cardinal loss is exactly d, not a rough orbit-count bound. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Polynomial
variable {d:ℕ}{ω:ℂ}

def noZero (S:Finset ℂ):Prop:=∀z∈S,z≠0
def rotationClosed (ω:ℂ)(S:Finset ℂ):Prop:=∀z∈S,ω*z∈S
def imageBelow (d:ℕ)(S:Finset ℂ):Finset ℂ:=S.image (fun z=>z^d)

theorem equal_power_iff_sector (hω:IsPrimitiveRoot ω d)(hd:0<d){x y:ℂ}(nx:x≠0):
    y^d=x^d ↔ ∃s:Fin d,sheet ω s x=y:=by
  constructor
  · intro e
    letI:NeZero d:=⟨hd.ne'⟩
    obtain ⟨v,hv,p⟩:=hω.eq_pow_of_pow_eq_one (ξ:=y/x) (by rw [div_pow,e,div_self (pow_ne_zero _ nx)])
    refine ⟨⟨v,hv⟩,?_⟩;unfold sheet;dsimp only;rw [p,div_mul_cancel₀ _ nx]
  · rintro ⟨s,rfl⟩;exact forget_sheet hω _ _

theorem all_bits_distinct (hω:IsPrimitiveRoot ω d){x:ℂ}(nx:x≠0):
    Function.Injective (fun s:Fin d=>sheet ω s x):=by
  intro i j e;apply Fin.ext
  exact hω.pow_inj i.isLt j.isLt ((mul_left_inj' nx).mp e)

theorem rotate_arbitrary {S:Finset ℂ}(cls:rotationClosed ω S){x:ℂ}(hx:x∈S)(v:ℕ):ω^v*x∈S:=by
  induction v with
  | zero=>simpa using hx
  | succ v ih=>simpa only [pow_succ',mul_assoc] using cls _ ih

theorem recovered_by_pow (hω:IsPrimitiveRoot ω d)(hd:0<d){S:Finset ℂ}(nz:noZero S)
    (cls:rotationClosed ω S)(x:ℂ):x∈S↔x^d∈imageBelow d S:=by
  constructor
  · intro h;exact mem_image.mpr ⟨x,h,rfl⟩
  · intro h;obtain ⟨z,hz,eq⟩:=mem_image.mp h
    obtain ⟨s,es⟩:=(equal_power_iff_sector hω hd (nz z hz)).mp eq.symm
    rw [←es];exact rotate_arbitrary cls hz _

theorem noZero_down {S:Finset ℂ}(nz:noZero S):noZero (imageBelow d S):=by
  intro z hz;obtain ⟨x,hx,rfl⟩:=mem_image.mp hz;exact pow_ne_zero _ (nz x hx)

def nthChoice (d:ℕ)(hd:0<d)(v:ℂ):ℂ:=(IsAlgClosed.exists_pow_nat_eq v hd).choose
theorem nth_valid (hd:0<d)(v:ℂ):nthChoice d hd v^d=v:=(IsAlgClosed.exists_pow_nat_eq v hd).choose_spec

def allLifts (ω:ℂ)(d:ℕ)(hd:0<d)(U:Finset ℂ):Finset ℂ:=
  U.biUnion fun a=>Finset.univ.image (fun s:Fin d=>sheet ω s (nthChoice d hd a))

theorem upper_mem (hω:IsPrimitiveRoot ω d)(hd:0<d){U:Finset ℂ}(nz:noZero U)(x:ℂ):
    x∈allLifts ω d hd U ↔ x^d∈U:=by
  constructor
  · intro hx;obtain ⟨z,mem,hs⟩:=mem_biUnion.mp hx;obtain ⟨s,_,rfl⟩:=mem_image.mp hs
    rwa [forget_sheet hω,nth_valid]
  · intro hm
    have nonzero:nthChoice d hd (x^d)≠0:=by
      intro bad;have e:=nth_valid hd (x^d);rw [bad,zero_pow hd.ne'] at e;exact nz _ hm e.symm
    obtain ⟨s,e⟩:=(equal_power_iff_sector hω hd nonzero).mp (nth_valid hd _).symm
    exact mem_biUnion.mpr ⟨_,hm,mem_image.mpr ⟨s,mem_univ _,e⟩⟩

theorem exact_upper_lower (hω:IsPrimitiveRoot ω d)(hd:0<d){U:Finset ℂ}(nz:noZero U):
    imageBelow d (allLifts ω d hd U)=U:=by
  ext z;constructor
  · intro h;rcases mem_image.mp h with ⟨v,hv,rfl⟩;exact (upper_mem hω hd nz v).mp hv
  · intro h;refine mem_image.mpr ⟨nthChoice d hd z,?_,nth_valid hd _⟩
    rw [upper_mem hω hd nz,nth_valid];exact h

theorem exact_lower_upper (hω:IsPrimitiveRoot ω d)(hd:0<d){S:Finset ℂ}(nz:noZero S)(cls:rotationClosed ω S):
    allLifts ω d hd (imageBelow d S)=S:=by
  ext x;exact (upper_mem hω hd (noZero_down nz) x).trans (recovered_by_pow hω hd nz cls x).symm

theorem upper_nonzero (hω:IsPrimitiveRoot ω d)(hd:0<d){U:Finset ℂ}(nz:noZero U):noZero (allLifts ω d hd U):=by
  intro x mem zero;have a:=(upper_mem hω hd nz _).mp mem;rw [zero,zero_pow hd.ne'] at a;exact nz _ a rfl

theorem upper_closed (hω:IsPrimitiveRoot ω d)(hd:0<d){U:Finset ℂ}(nz:noZero U):
    rotationClosed ω (allLifts ω d hd U):=by
  intro x h;rw [upper_mem hω hd nz,mul_pow,hω.pow_eq_one,one_mul];exact (upper_mem hω hd nz _).mp h

/-- A bijection, not merely a construction of a selected family:
all μ_d-stable, nonzero simple Weyl spectra occur exactly once. -/
def classifiedSpectrum (hω:IsPrimitiveRoot ω d)(hd:0<d):
    {S:Finset ℂ//noZero S∧rotationClosed ω S}≃{U:Finset ℂ//noZero U} where
  toFun s:=⟨imageBelow d s.val,noZero_down s.property.1⟩
  invFun u:=⟨allLifts ω d hd u.val,upper_nonzero hω hd u.property,upper_closed hω hd u.property⟩
  left_inv s:=Subtype.ext (exact_lower_upper hω hd s.property.1 s.property.2)
  right_inv u:=Subtype.ext (exact_upper_lower hω hd u.property)

def labelledUpper (hω:IsPrimitiveRoot ω d)(hd:0<d){U:Finset ℂ}(nz:noZero U):
    U×Fin d→(allLifts ω d hd U):=fun p=>⟨sheet ω p.2 (nthChoice d hd p.1.val),
      (upper_mem hω hd nz _).mpr (by rw [forget_sheet hω,nth_valid];exact p.1.property)⟩

theorem labels_bijective (hω:IsPrimitiveRoot ω d)(hd:0<d){U:Finset ℂ}(nz:noZero U):
    Function.Bijective (labelledUpper hω hd nz):=by
  constructor
  · rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ eq
    have v:=congrArg Subtype.val eq
    change sheet ω i (nthChoice d hd a)=sheet ω j (nthChoice d hd b) at v
    have p:=congrArg (fun w:ℂ=>w^d) v
    simp only [forget_sheet hω,nth_valid] at p;subst b
    have nx:nthChoice d hd a≠0:=by
      intro bad;have z:=nth_valid hd a;rw [bad,zero_pow hd.ne'] at z;exact nz _ ha z.symm
    have e:=all_bits_distinct hω nx v;subst j;rfl
  · intro x;obtain ⟨a,ha,hs⟩:=mem_biUnion.mp x.property
    obtain ⟨i,_,e⟩:=mem_image.mp hs;exact ⟨(⟨a,ha⟩,i),Subtype.ext e⟩

theorem exact_spectrum_rank (hω:IsPrimitiveRoot ω d)(hd:0<d){S:Finset ℂ}(nz:noZero S)(cls:rotationClosed ω S):
    S.card=(imageBelow d S).card*d:=by
  have e:=Fintype.card_congr (Equiv.ofBijective _ (labels_bijective hω hd (noZero_down (d:=d) nz)))
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,exact_lower_upper hω hd nz cls] using e.symm

#print axioms classifiedSpectrum
#print axioms exact_spectrum_rank
end AdS4CFT3.Twisted.CyclicSector
