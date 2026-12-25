import AdS4CFT3.D4KillingBivectors
import AdS4CFT3.D4GoldstinoMatch
/-! Restrict the actual constant degree-two ambient Fock spinor to the
moving frame (z,u,v,n) of CP²⊂CP³. These are the exterior-square frame
change coefficients: the tangential and normal ambient bivectors yield
the two explicitly matched Goldstino profiles. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoRestriction
open D4GoldstinoProfiles D4GoldstinoAdapted D4KillingBivectors
open D4GoldstinoFrame D4GoldstinoCliffordMatch D4GoldstinoMatch
local notation "Sp" => D4FermionClifford.Spin
/-- A(r,s) with both vectors in ℂ³, in a unitary moving frame. -/
def tt (v:HopfClifford.Spinor) (r s:Z):ℂ:=
 star (r 0*s 1-r 1*s 0)*v (pair 0)+star (r 0*s 2-r 2*s 0)*v (pair 1)+star (r 1*s 2-r 2*s 1)*v (pair 2)
/-- A(r,n) with n the fixed fourth complex coordinate (normal). -/
def tn (v:HopfClifford.Spinor) (r:Z):ℂ:=
 star (r 0)*v (pair 3)+star (r 1)*v (pair 4)+star (r 2)*v (pair 5)
theorem tangential (a b r s:Z):tt (biv a b) r s=dot (bar (cross r s)) (bar a):=by
 simp [tt,at_pair,coeff,dot,cross,bar,Fin.sum_univ_three,star_sub,star_mul];ring
theorem normal (a b r:Z):tn (biv a b) r=dot (bar r) (bar b):=by
 simp [tn,at_pair,coeff,dot,bar,Fin.sum_univ_three]
theorem next_pair (f:Frame):cross f.u f.v=bar f.z:=by
 have e:f.v=bar (cross f.z f.u):=by rw [f.orient,barbar]
 rw [e,bar_cross,double,dot_comm f.u (bar f.u),f.normU,dot_comm f.u (bar f.z),f.zu,one_smul,zero_smul,sub_zero]
def pullHigh (k:ℂ) (e:Bool) (f:Frame) (ψ:HopfClifford.Spinor):Sp:=
 (-(k*tt ψ f.z f.u)) • basis k false e 1+ (-(k*tt ψ f.z f.v)) • basis k false e 2-tt ψ f.u f.v • basis k false e 3
def pullLow (k:ℂ) (e:Bool) (f:Frame) (ψ:HopfClifford.Spinor):Sp:=
 (-tn ψ f.z) • basis k true e 0+(k*tn ψ f.u) • basis k true e 1+(k*tn ψ f.v) • basis k true e 2
theorem match_high (k:ℂ) (e:Bool) (f:Frame) (a b:Z):
 pullHigh k e f (biv a b)=high k e (P f (plus f.z a).1 (plus f.z a).2):=by
 have g1:dot f.u (cross f.z a)= -dot (bar f.v) a:=by rw [cyclic,anti f.u f.z,f.orient,negL]
 have g2:dot f.v (cross f.z a)= dot (bar f.u) a:=by rw [cyclic,anti f.v f.z,other,neg_neg]
 simp only [pullHigh,tangential,f.orient,other,next_pair,barbar,bar_neg,negL,high,P,plus,g1,g2,
  star_neg,←dot_bar,barbar,mul_neg,neg_neg]
theorem match_low (k:ℂ) (e:Bool) (f:Frame) (a b:Z):
 pullLow k e f (biv a b)=low k e (N f (minus f.z b).1 (minus f.z b).2):=by
 have g1:dot f.u (proj f.z b)=dot f.u b:=by unfold proj;rw [dot_sub,dot_smul,dot_comm f.u (bar f.z),f.zu,mul_zero,sub_zero]
 have g2:dot f.v (proj f.z b)=dot f.v b:=by unfold proj;rw [dot_sub,dot_smul,dot_comm f.v (bar f.z),f.zv,mul_zero,sub_zero]
 simp only [pullLow,normal,low,N,minus,g1,g2,star_neg,←dot_bar]
/-- Every genuine eleven-dimensional standard-lift bulk Killing spinor at
k>2 feeds the two conjugate brane profile families through its ambient
bivector components on restriction. kappa and external row selection are
kept explicit rather than conflating the two triplets. -/
theorem restrict_bulk (L:ℝ) (k:ℕ) [NeZero k] (hk:2<k) (ψ:GlobalKillingSpinors.Field)
 (h:GlobalKillingSpinors.ProductKilling L k 0 ψ):
 ∃a:GravitinoClifford.Fiber→Z,∀p s i f ksign e,
  pullHigh ksign e f (ψ p s i)=high ksign e (P f (plus f.z (a i)).1 (plus f.z (a i)).2) ∧
  pullLow ksign e f (ψ p s i)=low ksign e (N f (minus f.z (-bar (a i))).1 (minus f.z (-bar (a i))).2):=by
 obtain ⟨a,ha⟩:=(bulk_sources L k hk ψ).1 h
 refine ⟨a,fun p s i f ksign e=>?_⟩;rw [ha];exact ⟨match_high _ _ _ _ _,match_low _ _ _ _ _⟩
end AdS4CFT3.D4GoldstinoRestriction
#print axioms AdS4CFT3.D4GoldstinoRestriction.restrict_bulk
