import AdS4CFT3.TwistedFlavorFullWeylSpectrum
import Mathlib.RingTheory.RootsOfUnity.Complex
/-! # The level-k center acts on the *complete* twisted Bethe spectrum
No choice of physical log sheet is made. The actual rational four rows
and their ordinary determinant transform exactly, also for nontrivial
relative topological fugacity. The resulting action on Weyl classes
need not be free: a fixed point forces the center phase to have order
dividing the rank as well as the level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Finset Set Filter Abelian Physical
open scoped Topology

def dilate {N:ℕ}(c:ℂ)(z:Point N):Point N:=fun u=>c*z u
theorem ratio_dilate {N:ℕ}{c:ℂ}(cn:c≠0)(z:Point N)(u v:Cartan N):
    dilate c z u/dilate c z v=z u/z v:=mul_div_mul_left _ _ cn
theorem rows_dilate {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four){c:ℂ}(cn:c≠0)(z:Point N)(u:Cartan N):
    fourRows k τ Y (dilate c z) u=c^k*fourRows k τ Y z u:=by
  cases u with
  | inl i=>
    change (c*z (low i))^k*(∏j,scattering Y (dilate c z (high j)/dilate c z (low i)))=_
    simp_rw [ratio_dilate cn];rw [mul_pow,mul_assoc];rfl
  | inr j=>
    change τ*((c*z (high j))^k*(∏i,scattering Y (dilate c z (high j)/dilate c z (low i))))=_
    simp_rw [ratio_dilate cn];rw [mul_pow];unfold fourRows;ring

theorem handle_dilate {N k:ℕ}(τ:ℂ)(Y:Four){c:ℂ}(cn:c≠0)(ck:c^k=1)(z:Point N):
    fourHandle k τ Y (dilate c z)=fourHandle k τ Y z:=by
  have R:fourRows k τ Y (dilate c z)=fourRows k τ Y z:=by funext u;rw [rows_dilate k τ Y cn,ck,one_mul]
  have G:pairScore Y (dilate c z)=pairScore Y z:=by funext i j;unfold pairScore;rw [ratio_dilate cn]
  have J:ordinaryFour k τ Y (dilate c z)=ordinaryFour k τ Y z:=by rw [ordinaryFour,ordinaryFour,R,G]
  have m(i j:Fin N):fourMatter Y (dilate c z) i j=c^4*fourMatter Y z i j:=by unfold fourMatter dilate;ring
  have cpow (i:Fin N):(dilate c z (low i)*dilate c z (high i))^N=(c^2)^N*(z (low i)*z (high i))^N:=by
    rw [←mul_pow];congr 1;unfold dilate;ring
  have v(i j:Fin N):vectorAt (dilate c z) i j=vectorAt z i j:=by by_cases h:i=j <;>simp [vectorAt,h,ratio_dilate cn]
  have d:denominator (dilate c z)=c^(2*N*N)*denominator z:=by
    unfold denominator cartanAt;simp_rw [cpow,v,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul];ring
  have M:(∏i,∏j,fourMatter Y (dilate c z) i j)=(c^(2*N*N))^2*(∏i,∏j,fourMatter Y z i j):=by
    simp_rw [m,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul];rw [show 4*N*N=2*N*N*2 by ring]
  unfold fourHandle;rw [J,d,M,mul_pow,mul_left_comm _ ((c^(2*N*N))^2),mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ cn))]

theorem root_phase {k:ℕ}(c:rootsOfUnity k ℂ):((c.val:ℂˣ):ℂ)^k=1:=
  congrArg (fun t:ℂˣ=>(t:ℂ)) c.property

def centerAt {N k:ℕ}{τ:ℂ}{Y:Four}(c:rootsOfUnity k ℂ)(q:Orbit N k τ Y):Orbit N k τ Y:=
  mk (dilate (c.val:ℂ) (rep q)) (by
    intro u;rw [rows_dilate k τ Y (Units.ne_zero c.val),root_phase,one_mul];exact (rep_spec q).1 u)
    (by rw [handle_dilate τ Y (Units.ne_zero c.val) (root_phase c)];exact (rep_spec q).2.1)

theorem center_rep {N k:ℕ}{τ:ℂ}{Y:Four}(c:rootsOfUnity k ℂ)(q:Orbit N k τ Y):
    ∃g:Weyl N,act g (dilate (c.val:ℂ) (rep q))=rep (centerAt c q):=by
  have h:(centerAt c q).val=supportOrbit (rep (centerAt c q)) :=(rep_spec _).2.2
  have o:=support_self (rep (centerAt c q));rw [←h] at o;exact o

theorem center_weight {N k:ℕ}{τ:ℂ}{Y:Four}(c:rootsOfUnity k ℂ)(q:Orbit N k τ Y):
    weight (centerAt c q)=weight q:=by
  obtain ⟨g,e⟩:=center_rep c q
  change fourHandle k τ Y (rep (centerAt c q))=fourHandle k τ Y (rep q)
  rw [←e,full_handle_weyl,handle_dilate τ Y (Units.ne_zero c.val) (root_phase c)]

theorem center_one {N k:ℕ}{τ:ℂ}{Y:Four}(q:Orbit N k τ Y):centerAt 1 q=q:=by
  apply Subtype.ext
  change supportOrbit (dilate 1 (rep q))=_
  have h:dilate 1 (rep q)=rep q:=by funext u;simp [dilate]
  rw [h,←(rep_spec q).2.2]

theorem center_comp {N k:ℕ}{τ:ℂ}{Y:Four}(a b:rootsOfUnity k ℂ)(q:Orbit N k τ Y):
    centerAt a (centerAt b q)=centerAt (a*b) q:=by
  obtain ⟨g,h⟩:=center_rep b q
  apply Subtype.ext
  change supportOrbit (dilate (a.val:ℂ) (rep (centerAt b q)))=supportOrbit (dilate _ (rep q))
  rw [←h]
  have eq:dilate (a.val:ℂ) (act g (dilate (b.val:ℂ) (rep q)))=act g (dilate ((a*b).val:ℂ) (rep q)):=by
    funext u;change (a.val:ℂ)*((b.val:ℂ)*_)=((a.val:ℂ)*(b.val:ℂ))*_;ring
  rw [eq,support_act]

def centerPerm {N k:ℕ}{τ:ℂ}{Y:Four}(a:rootsOfUnity k ℂ):Equiv.Perm (Orbit N k τ Y) where
  toFun:=centerAt a
  invFun:=centerAt a⁻¹
  left_inv:=fun q=>by rw [center_comp,inv_mul_cancel,center_one]
  right_inv:=fun q=>by rw [center_comp,mul_inv_cancel,center_one]

/-- Product of the lower-node eigenvalues, a genuine invertible line. -/
def lowerDet {N:ℕ}(z:Point N):ℂ:=∏i:Fin N,z (low i)
theorem det_weyl {N:ℕ}(z:Point N)(g:Weyl N):lowerDet (act g z)=lowerDet z:=
  Equiv.prod_comp g.1 (fun i=>z (low i))
theorem det_dilate {N:ℕ}(z:Point N)(c:ℂ):lowerDet (dilate c z)=c^N*lowerDet z:=by
  simp [lowerDet,dilate,prod_mul_distrib]

theorem true_stabilizer_rank {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)
    (q:Orbit N k τ Y)(a:rootsOfUnity k ℂ)(fix:centerAt a q=q):
    ((a.val:ℂ)^N=1) ∧ (a.val:ℂ)^k=1:=by
  have dom:=true_domain hk yn (rep_spec q).1 (rep_spec q).2.1
  have nz:lowerDet (rep q)≠0:=prod_ne_zero_iff.mpr (fun i _=>dom.1 (low i))
  obtain ⟨g,h⟩:=center_rep a q
  have hh:=congrArg lowerDet h;rw [fix,det_weyl,det_dilate] at hh
  exact ⟨mul_right_cancel₀ nz (hh.trans (one_mul _).symm),root_phase a⟩

theorem coprime_no_fixed {N k:ℕ}(hk:0<k)(cop:Nat.Coprime N k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)
    (q:Orbit N k τ Y)(a:rootsOfUnity k ℂ)(fix:centerAt a q=q):a=1:=by
  obtain ⟨n,k'⟩:=true_stabilizer_rank hk yn q a fix
  have dn:orderOf a.val∣N:=orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using n))
  have dk:orderOf a.val∣k:=orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using k'))
  have h:orderOf a.val=1:=Nat.eq_one_of_dvd_one (cop ▸ Nat.dvd_gcd dn dk)
  apply Subtype.ext
  exact orderOf_eq_one_iff.mp h

#print axioms true_stabilizer_rank
#print axioms coprime_no_fixed
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
