import AdS4CFT3.TwistedFlavorVacua
import AdS4CFT3.TwistedRankOneAllLevels
import AdS4CFT3.RankOneBFHaar
/-! # Complete flavor-dependent rank-one Bethe fibers at arbitrary level
This extends the equal-fugacity rank-one result rather than assuming it.
Four arbitrary nonzero fugacities can be taken in the balanced exponential
chart. Every pole or zero of the Bethe ratio is excluded before enumerating
the lifts, and its continued higher-genus residue vanishes. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian
open Complex Finset Polynomial
abbrev Four:=Fin 4→ℂ
def numer (Y:Four)(r:ℂ):ℂ:=(1-Y 2*r)*(1-Y 3*r)
def denom (Y:Four)(r:ℂ):ℂ:=(Y 0-r)*(Y 1-r)
def scattering (Y:Four)(r:ℂ):ℂ:=(Y 0*Y 1)*(numer Y r/denom Y r)
def reg (Y:Four)(r:ℂ):Prop:=numer Y r≠0 ∧ denom Y r≠0
theorem fug_nz (p:Mass)(a:Fin 4):fug p a≠0:=by fin_cases a <;>simp [fug,Complex.exp_ne_zero]
private theorem denominator_factor (b r:ℂ):1+I*Complex.exp (-b)*r=(I*Complex.exp b-r)/(I*Complex.exp b):=by
  rw [Complex.exp_neg];apply (eq_div_iff (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))).mpr
  field_simp [Complex.exp_ne_zero];linear_combination r*Complex.I_sq
theorem physical_scattering (p:Mass)(r:ℂ):kernel p r=scattering (fug p) r:=by
  unfold kernel scattering numer denom
  change (1-I*Complex.exp (p 2)*r)*(1-I*Complex.exp (fourth p)*r)/_= (I*Complex.exp (p 0)*(I*Complex.exp (p 1)))*(((1-I*Complex.exp (p 2)*r)*(1-I*Complex.exp (fourth p)*r))/((I*Complex.exp (p 0)-r)*(I*Complex.exp (p 1)-r)))
  rw [denominator_factor,denominator_factor,div_mul_div_comm,div_div_eq_mul_div];ring
theorem scattering_nz {Y:Four}(nz:∀a,Y a≠0){r:ℂ}:scattering Y r≠0 ↔ reg Y r:=by simp [scattering,reg,nz]
def flavourPoly (Y:Four):Polynomial ℂ:=(X-C (Y 0))*(X-C (Y 1))*(1-C (Y 2)*X)*(1-C (Y 3)*X)
theorem eval_poly (Y:Four)(r:ℂ):(flavourPoly Y).eval r=denom Y r*numer Y r:=by simp [flavourPoly,denom,numer];ring
def residue (k:ℕ)(Y:Four)(x y:ℂ):ℂ:= -((k:ℂ)^2)^2*((y-Y 0*x)*(y-Y 1*x)*(x-Y 2*y)*(x-Y 3*y))/(x*y)^2
theorem residue_ratio {x r:ℂ}(xn:x≠0)(rn:r≠0)(k:ℕ)(Y:Four):
    residue k Y x (x*r)= -(k:ℂ)^4*((flavourPoly Y).eval r/r^2):=by unfold residue;rw [eval_poly];unfold numer denom;field_simp [xn,rn];ring
/-- The original four independent square roots and unexpanded ordinary Jacobian.
The contact/fugacity prefactor along a balanced lift is -1. -/
theorem four_chiral_residue {Y:Four}{x y a b c d:ℂ}{k:ℕ}
    (A:a^2=y-Y 0*x)(B:b^2=y-Y 1*x)(C:c^2=x-Y 2*y)(D:d^2=x-Y 3*y):
    -(((k:ℂ)^2)*(a*b*c*d)/(x*y))^2=residue k Y x y:=by
  unfold residue;rw [div_pow,mul_pow,show (a*b*c*d)^2=a^2*b^2*c^2*d^2 by ring,A,B,C,D];ring
theorem jacobian_entry (Y:Four)(k:ℕ){x y:ℂ}(nz:x≠0)(reg':reg Y (y/x))(h:FiniteBethe.IsRoot (scattering Y) k x y)(v w:ℂ):
    let G:=deriv (scattering Y) (y/x)*(y/x)/scattering Y (y/x)
    HasDerivAt (fun s:ℂ=>FiniteBethe.F (scattering Y) k (FiniteBethe.wiggle x v s) (FiniteBethe.wiggle y w s)) ((k-G)*v+G*w) 0 ∧
    HasDerivAt (fun s:ℂ=>FiniteBethe.H (scattering Y) k (FiniteBethe.wiggle x v s) (FiniteBethe.wiggle y w s)) (-G*v+(k+G)*w) 0:=by
  have den:denom Y (y/x)≠0:=reg'.2
  have un:DifferentiableAt ℂ (numer Y) (y/x):=by unfold numer;fun_prop
  have dn:DifferentiableAt ℂ (denom Y) (y/x):=by unfold denom;fun_prop
  have d:DifferentiableAt ℂ (scattering Y) (y/x):=(un.div dn den).const_mul _
  exact FiniteBethe.bethe_jacobian nz d.hasDerivAt h v w
def lifts (k:ℕ)(Y:Four)(r:ℂ):Finset ℂ:=nthRootsFinset k (1/scattering Y r)
theorem lifts_number {k:ℕ}(hk:0<k){Y:Four}(nz:∀a,Y a≠0){r:ℂ}(R:reg Y r):(lifts k Y r).card=k:=by
  classical
  have hw:=Complex.isPrimitiveRoot_exp k hk.ne'
  have dn:1/scattering Y r≠0:=one_div_ne_zero ((scattering_nz nz).2 R)
  rw [lifts,nthRootsFinset_def,Multiset.toFinset_card_of_nodup (hw.nthRoots_nodup dn),hw.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]
theorem lift_equation {k:ℕ}(hk:0<k){Y:Four}(nz:∀a,Y a≠0){r x:ℂ}(R:reg Y r)(unit:r^k=1):
    x∈lifts k Y r ↔ x≠0 ∧ FiniteBethe.IsRoot (scattering Y) k x (x*r):=by
  rw [lifts,mem_nthRootsFinset hk]
  have sn:scattering Y r≠0:=(scattering_nz nz).2 R
  constructor
  · intro eq;have xn:x≠0:=by intro e;rw [e,zero_pow hk.ne'] at eq;exact (one_div_ne_zero sn) eq.symm
    refine ⟨xn,(FiniteBethe.diagonal_factorization _ _ xn).2 ?_⟩
    have ratio:x*r/x=r:=by field_simp
    rw [ratio];refine ⟨?_,unit⟩;unfold FiniteBethe.F;rw [ratio,eq,one_div_mul_cancel sn]
  · rintro ⟨xn,eq⟩;have a:=eq.1;unfold FiniteBethe.F at a
    rw [show x*r/x=r by field_simp] at a;exact (eq_div_iff sn).2 (by simpa using a)
theorem enumerate {k:ℕ}(hk:0<k){Y:Four}(nz:∀a,Y a≠0){x y:ℂ}(h:FiniteBethe.IsRoot (scattering Y) k x y):
    ∃!j:Fin k,let r:=AdS4CFT3.RankOneBF.unitRoot k^j.val
      y=x*r ∧ reg Y r ∧ x∈lifts k Y r:=by
  have xn:x≠0:=by intro e;have q:=h.1;unfold FiniteBethe.F at q;rw [e,zero_pow hk.ne',zero_mul] at q;exact zero_ne_one q
  have a:scattering Y (y/x)≠0:=by intro e;have q:=h.1;unfold FiniteBethe.F at q;rw [e,mul_zero] at q;exact zero_ne_one q
  have rr:=((FiniteBethe.diagonal_factorization _ _ xn).1 h).2
  letI:NeZero k:=⟨hk.ne'⟩
  have hw:IsPrimitiveRoot (AdS4CFT3.RankOneBF.unitRoot k) k:=Complex.isPrimitiveRoot_exp k hk.ne'
  obtain ⟨j,jk,eq⟩:=hw.eq_pow_of_pow_eq_one rr
  have yx:y=x*(AdS4CFT3.RankOneBF.unitRoot k)^j:=by rw [eq];field_simp
  have reg':reg Y (AdS4CFT3.RankOneBF.unitRoot k^j):=eq.symm ▸ (scattering_nz nz).1 a
  refine ⟨⟨j,jk⟩,⟨yx,reg',?_⟩,?_⟩
  · apply (lift_equation hk nz reg' (eq.symm ▸ rr)).2;exact ⟨xn,yx ▸ h⟩
  · intro j' e;apply Fin.ext;apply hw.pow_inj j'.isLt jk;exact mul_left_cancel₀ xn (e.1.symm.trans yx)
open scoped Classical in
def fibre (k m:ℕ)(Y:Four)(r:ℂ):ℂ:=if reg Y r then ∑x∈lifts k Y r,(residue k Y x (x*r))^m else 0
theorem fibre_power {k m:ℕ}(hk:0<k)(hm:0<m){Y:Four}(nz:∀a,Y a≠0){r:ℂ}(rn:r≠0):
    fibre k m Y r=(k:ℂ)*(-(k:ℂ)^4*((flavourPoly Y).eval r/r^2))^m:=by
  classical
  by_cases R:reg Y r
  · rw [fibre,if_pos R]
    have g(x:ℂ)(h:x∈lifts k Y r):residue k Y x (x*r)= -(k:ℂ)^4*((flavourPoly Y).eval r/r^2):=
      residue_ratio (ne_zero_of_mem_nthRootsFinset (one_div_ne_zero ((scattering_nz nz).2 R)) h) rn _ _
    calc
      _=∑_x∈lifts k Y r,(-(k:ℂ)^4*((flavourPoly Y).eval r/r^2))^m:=sum_congr rfl fun x h=>congrArg (fun c:ℂ=>c^m) (g x h)
      _=_:=by simp only [sum_const,lifts_number hk nz R,nsmul_eq_mul]
  · rw [fibre,if_neg R,eval_poly];have e:denom Y r*numer Y r=0:=by by_contra h;exact R ⟨right_ne_zero_of_mul h,left_ne_zero_of_mul h⟩
    simp [e,zero_pow hm.ne']
def fullOdd (k m:ℕ)(Y:Four):ℂ:=∑j∈Finset.range k,fibre k m Y (AdS4CFT3.RankOneBF.unitRoot k^j)
#print axioms enumerate
#print axioms fibre_power
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian
