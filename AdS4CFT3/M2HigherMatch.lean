import AdS4CFT3.M2LocalizedThree
import AdS4CFT3.RoundNullThree

/-! # All-spin M2 planar localization versus the ordinary AdS₄ tree
Strict triangle, j≥2, k=1. Each local 11D coupling is the independent
Bastianelli–Zucchini physical input; the boundary spectral input is the independent
Mezei–Pufu–Wang localized planar single-trace law, not a postulated duality. -/
namespace AdS4CFT3.M2HigherMatch
noncomputable section
open Gravity CFT Scalar MeasureTheory Set Real HarmonicNorm MesonRacah KKChiralThree M2LocalizedThree
open scoped BigOperators ComplexConjugate Topology
def ell (u p : Spinor) (i : Fin 4) : ℂ := u.1 * hol p i
def bar (u p : Spinor) (i : Fin 4) : ℂ := conj u.2 * anti p i
def determinant (u v : Spinor) := u.1*v.2-u.2*v.1

lemma actual_field (u p : Spinor) (s : SevenSphere) :
    linear u p (Quotient.mk'' s)=RoundNullThree.mixedField (ell u p) (bar u p) s := by
  simp [linear,coord_mk,RoundNullThree.mixedField,RoundNullThree.holField,MesonGaussian.field,ell,bar,
    hol,anti,Fin.sum_univ_four];ring
lemma covariance (u v p q : Spinor) :
    MesonGaussian.covariance (ell u p) (bar v q)= -u.1*v.2*determinant p q := by
  simp [MesonGaussian.covariance,ell,bar,hol,anti,Fin.sum_univ_four,determinant];ring
lemma null_wave (u p : Spinor) : MesonGaussian.covariance (ell u p) (bar u p)=0 := by rw [covariance];unfold determinant;ring
def edge (u v p q : Spinor) := -determinant u v*determinant p q
lemma edge_value (u v p q : Spinor) :
    MesonGaussian.covariance (ell u p) (bar v q)+MesonGaussian.covariance (ell v q) (bar u p)=edge u v p q := by
  rw [covariance,covariance];unfold edge determinant;ring
def α (a b c : ℕ) := a+b-c
def β (a b c : ℕ) := b+c-a
def γ (a b c : ℕ) := c+a-b
lemma degrees {a b c : ℕ} (h : Admissible a b c) :
    α a b c+γ a b c=2*a ∧ α a b c+β a b c=2*b ∧ β a b c+γ a b c=2*c ∧
    α a b c+β a b c+γ a b c=a+b+c := by
  obtain ⟨_,_,_,_,_,_⟩:=h;unfold α β γ;omega
def angularSize (a b c : ℕ) := RoundNullThree.magnitude (α a b c) (β a b c) (γ a b c)
theorem full_angular {a b c : ℕ} (h : Admissible a b c)
    (u v w p q t : Spinor) :
    rAngular a b c u v w p q t=(angularSize a b c:ℂ)*
      (edge u v p q^(α a b c)*edge v w q t^(β a b c)*edge u w p t^(γ a b c)) := by
  let A : Fin 3→Flavor := ![ell u p,ell v q,ell w t]
  let B : Fin 3→Flavor := ![bar u p,bar v q,bar w t]
  have nul : ∀ i,MesonGaussian.covariance (A i) (B i)=0 :=by intro i;fin_cases i <;> apply null_wave
  have hn:=RoundNullThree.three_null A B (α a b c) (β a b c) (γ a b c) nul
  obtain ⟨d0,d1,d2,_⟩:=degrees h
  rw [d0,d1,d2] at hn
  have hm : Measurable (fun x=>linear u p x^(2*a)*(linear v q x^(2*b)*linear w t x^(2*c))) :=
    ((linear_meas ..).pow_const _).mul (((linear_meas ..).pow_const _).mul ((linear_meas ..).pow_const _))
  rw [rAngular,probability_pullback 1 _ hm]
  change sphereMean _=_
  simp_rw [actual_field]
  simpa [angularSize,RoundNullThree.covEdges,A,B,edge_value,mul_assoc] using hn

abbrev rt := Real.sqrt π
lemma rtPos : 0<rt := sqrt_pos.mpr pi_pos
lemma rtSquared : rt^2=π := sq_sqrt pi_pos.le
lemma pi32 : π^(3/2:ℝ)=rt^3 := by rw [piThreeHalves];change π*rt=rt^3;linear_combination -rt*rtSquared
lemma gpos {x : ℝ} (h : 0<x) : Gamma x≠0 := (Gamma_pos_of_pos h).ne'
lemma facNone (n : ℕ) : (n.factorial:ℝ)≠0 := by positivity

/-- Duplication with positive integer total degree, in natural (not real-power) normalization. -/
lemma dup (n : ℕ) :
    Gamma ((n:ℝ)/2)*Gamma (((n:ℝ)+1)/2)*(2:ℝ)^n=2*rt*Gamma (n:ℝ) := by
  have H:=Gamma_mul_Gamma_add_half ((n:ℝ)/2)
  rw [show (n:ℝ)/2+1/2=((n:ℝ)+1)/2 by ring,show 2*((n:ℝ)/2)=(n:ℝ) by ring,
    Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one,Real.rpow_natCast] at H
  rw [H];unfold rt;field_simp <;> ring
lemma double_fact (j : ℕ) :
    ((2*j).factorial:ℝ)=Gamma ((j:ℝ)+1/2)*Gamma ((j:ℝ)+1)*(2:ℝ)^(2*j)/rt := by
  have h:=Gamma_mul_Gamma_add_half ((j:ℝ)+1/2)
  rw [show (j:ℝ)+1/2+1/2=(j:ℝ)+1 by ring,show 2*((j:ℝ)+1/2)=(2*j:ℕ)+1 by push_cast;ring,
    Gamma_nat_eq_factorial (2*j),show (1:ℝ)-((2*j:ℕ)+1)= -((2*j:ℕ):ℝ) by ring,Real.rpow_neg (by norm_num),
    Real.rpow_natCast] at h
  rw [h];field_simp [rtPos.ne'] <;> ring
lemma rNorm_explicit (j : ℕ) :
    rNorm j=6/((2*(j:ℝ)+1)*(2*j+2)*(2*j+3)) := by
  simp only [rNorm,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  field_simp [facNone] <;> ring

def legPack (j : ℕ) : ℝ := ((2*j).factorial:ℝ)^2*legC j/
  ((2*(j:ℝ)+2)^2*Gamma j^2*kinetic j*rNorm j*(2*j-3))
lemma legPack_eq {j : ℕ} (hj : 2≤j) :
    legPack j=((2:ℝ)^(2*j))^2/(16*rt^5)*Gamma ((j:ℝ)+1)*Gamma ((j:ℝ)+3/2) := by
  have hj' : (2:ℝ)≤j:=by exact_mod_cast hj
  have jp : (0:ℝ)<j:=by linarith
  have gd:=gpos (by linarith : 0<(j:ℝ)-3/2)
  have gu:=gpos (by linarith : 0<(j:ℝ)+1/2)
  have g0:=gpos jp;have g1:=gpos (by positivity : 0<(j:ℝ)+1)
  have h1:=Gamma_add_one jp.ne'
  have h32 : Gamma ((j:ℝ)+1/2)=((j:ℝ)-1/2)*((j:ℝ)-3/2)*Gamma ((j:ℝ)-3/2) := by
    rw [show (j:ℝ)+1/2=((j:ℝ)-1/2)+1 by ring,Gamma_add_one (by linarith),
      show (j:ℝ)-1/2=((j:ℝ)-3/2)+1 by ring,Gamma_add_one (by linarith)];ring
  have hu : Gamma ((j:ℝ)+3/2)=((j:ℝ)+1/2)*Gamma ((j:ℝ)+1/2) := by
    rw [show (j:ℝ)+3/2=((j:ℝ)+1/2)+1 by ring,Gamma_add_one (by linarith)]
  calc legPack j=(2*(j:ℝ)+1)*((2*j).factorial:ℝ)^2/
          (32*rt^3*Gamma ((j:ℝ)+1)*Gamma ((j:ℝ)+1/2)) := by
            rw [legPack,leg_formula hj,rNorm_explicit,kinetic,pi32,h1,h32]
            have ha : 2*(j:ℝ)-1≠0:=by linarith
            have hb : 2*(j:ℝ)-3≠0:=by linarith
            have hc : (j:ℝ)-3/2≠0:=by linarith
            have hd : (j:ℝ)-1/2≠0:=by linarith
            field_simp [rtPos.ne',gd,g0,jp.ne',ha,hb,hc,hd] <;> ring
       _=_ := by
         rw [double_fact,hu];field_simp [rtPos.ne',g1,gu] <;> ring

def edgePack (d : ℕ) : ℝ := ((d:ℝ)*Gamma ((d:ℝ)/2)/d.factorial)^2
lemma edgePack_eq {d : ℕ} (hd : 0<d) :
    edgePack d=(2*rt/((2:ℝ)^d*Gamma (((d:ℝ)+1)/2)))^2 := by
  have hp : (0:ℝ)<d:=by exact_mod_cast hd
  have gs:=gpos hp;have gu:=gpos (by positivity : 0<((d:ℝ)+1)/2)
  unfold edgePack;congr 1
  rw [←Gamma_nat_eq_factorial,Gamma_add_one hp.ne']
  field_simp [hp.ne',gs,gu]
  linear_combination dup d

def sumPack (s : ℕ) : ℝ :=
  (((s:ℝ)+2)*((s:ℝ)^2-1)*((s:ℝ)^2-9)*Gamma (((s:ℝ)-3)/2)/(s+3).factorial)^2
lemma sumPack_eq {s : ℕ} (hs : 3<s) :
    sumPack s=(8*rt/((2:ℝ)^s*(s:ℝ)*Gamma ((s:ℝ)/2)))^2 := by
  have hp : (3:ℝ)<s:=by exact_mod_cast hs
  have ps : (0:ℝ)<s:=by linarith
  have gu:=gpos (by linarith : 0<(s:ℝ)/2)
  have gs:=gpos ps
  have HG : Gamma (((s:ℝ)+1)/2)=(((s:ℝ)-1)/2)*(((s:ℝ)-3)/2)*Gamma (((s:ℝ)-3)/2) := by
    rw [show ((s:ℝ)+1)/2=((s:ℝ)-1)/2+1 by ring,Gamma_add_one (by linarith),
      show ((s:ℝ)-1)/2=((s:ℝ)-3)/2+1 by ring,Gamma_add_one (by linarith)];ring
  unfold sumPack;congr 1
  calc _=4*Gamma (((s:ℝ)+1)/2)/((s:ℝ)*Gamma (s:ℝ)) := by
            rw [HG];simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
            rw [←Gamma_nat_eq_factorial s,Gamma_add_one ps.ne']
            field_simp [ps.ne',gs] <;> ring
       _=_ := by
         field_simp [ps.ne',gs,gu]
         linear_combination 4*dup s

lemma edge_pos {a b c : ℕ} (h : Admissible a b c) :
    0<α a b c ∧ 0<β a b c ∧ 0<γ a b c ∧ 3<a+b+c := by
  obtain ⟨_,_,_,_,_,_⟩:=h;unfold α β γ;omega
lemma cast_edges {a b c : ℕ} (h : Admissible a b c) :
    (α a b c:ℝ)=(a:ℝ)+b-c ∧ (β a b c:ℝ)=(b:ℝ)+c-a ∧ (γ a b c:ℝ)=(c:ℝ)+a-b := by
  simp [α,β,γ,Nat.cast_sub h.hab.le,Nat.cast_sub h.hbc.le,Nat.cast_sub h.hca.le]
def sing (s : ℕ) : ℝ := ((s:ℝ)+2)*((s:ℝ)^2-1)*((s:ℝ)^2-9)
lemma gform {a b c : ℕ} (h : Admissible a b c) :
    gbar a b c=6*sing (a+b+c)*((β a b c:ℝ)/(2*a+2))*((γ a b c:ℝ)/(2*b+2))*
      ((α a b c:ℝ)/(2*c+2)) := by
  obtain ⟨h1,h2,h3⟩:=cast_edges h;rw [h1,h2,h3,gbar,sing];push_cast;ring
lemma Dform {a b c : ℕ} (h : Admissible a b c) :
    AdSContactThree.contactCoefficient (data h)=rt^3/2*
      (Gamma (((a+b+c:ℕ):ℝ)/2-3/2)*Gamma ((α a b c:ℝ)/2)*Gamma ((β a b c:ℝ)/2)*Gamma ((γ a b c:ℝ)/2))/
      (Gamma (a:ℝ)*Gamma (b:ℝ)*Gamma (c:ℝ)) := by
  obtain ⟨h1,h2,h3⟩:=cast_edges h;obtain ⟨ha,hb,hc⟩:=dims h
  have hu : (data h).u=((a+b+c:ℕ):ℝ)/2-3/2 := by dsimp [AdSContactThree.Data.u,data];push_cast;ring
  rw [AdSContactThree.contactCoefficient,hu,ha,hb,hc,h1,h2,h3,pi32];rfl
lemma aform {a b c : ℕ} (h : Admissible a b c) :
    angularSize a b c=6*((2*a).factorial:ℝ)*(2*b).factorial*(2*c).factorial/
      (((a+b+c+3).factorial:ℝ)*(α a b c).factorial*(β a b c).factorial*(γ a b c).factorial) := by
  obtain ⟨e0,e1,e2,es⟩:=degrees h
  rw [angularSize,RoundNullThree.magnitude,es,e0,e1,e2]

def legAmp (P : ℝ) (j : ℕ) : ℝ :=
  rSource P j*legC j*(2*j).factorial/((2*(j:ℝ)+2)*Gamma (j:ℝ))
def edgeAmp (d : ℕ) : ℝ := (d:ℝ)*Gamma ((d:ℝ)/2)/d.factorial
def sumAmp (s : ℕ) : ℝ := sing s*Gamma (((s:ℝ)-3)/2)/(s+3).factorial
def amplitude (P : ℝ) {a b c : ℕ} (h : Admissible a b c) : ℝ :=
  rFactor P a b c*AdSContactThree.contactCoefficient (data h)*angularSize a b c

lemma split_amplitude (P : ℝ) {a b c : ℕ} (h : Admissible a b c) :
    amplitude P h=36*P*rt^3*
      (legAmp P a*legAmp P b*legAmp P c)*(edgeAmp (α a b c)*edgeAmp (β a b c)*edgeAmp (γ a b c))*
      sumAmp (a+b+c) := by
  rw [amplitude,rFactor,gform h,Dform h,aform h]
  unfold legAmp edgeAmp sumAmp
  rw [show ((a+b+c:ℕ):ℝ)/2-3/2=(((a+b+c:ℕ):ℝ)-3)/2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem full_endpoint (P : ℝ) {a b c : ℕ} (h : Admissible a b c) (u v w p q t : Spinor)
    {x y z : E3} (hxy:x≠y) (hyz:y≠z) (hxz:x≠z) :
    rTree P a b c u v w p q t x y z=
      (amplitude P h:ℂ)*(position (data h) x y z:ℂ)*
      (edge u v p q^(α a b c)*edge v w q t^(β a b c)*edge u w p t^(γ a b c)) := by
  rw [full_tree P h _ _ _ _ _ _ hxy hyz hxz,full_angular h];push_cast [amplitude];ring

lemma leg_square {P : ℝ} (hP : 0<P) {j : ℕ} (hj : 2≤j) :
    legAmp P j^2=legPack j/P := by
  have hj' : (2:ℝ)≤j:=by exact_mod_cast hj
  have hp : 0<rTwo P j := by
    unfold rTwo;exact mul_pos (mul_pos (mul_pos (mul_pos hP (kinetic_pos hj)) (normPositive _))
        (by linarith)) (legC_pos hj)
  have h : (rSource P j)^2=(rTwo P j)⁻¹ := by rw [rSource,inv_pow,sq_sqrt hp.le]
  have hpJ:=gpos (by linarith : 0<(j:ℝ));have hk:=(kinetic_pos hj).ne'
  have hg:=(legC_pos hj).ne';have hn:=(normPositive j).ne';have hh : 2*(j:ℝ)-3≠0:=by linarith
  rw [legAmp,div_pow,mul_pow,mul_pow,h,legPack,rTwo]
  field_simp [hP.ne',hpJ,hk,hg,hn,hh] <;> ring

lemma squared_packs {P : ℝ} (hP : 0<P) {a b c : ℕ} (h : Admissible a b c) :
    amplitude P h^2=1296*rt^6/P*
      (legPack a*legPack b*legPack c)*(edgePack (α a b c)*edgePack (β a b c)*edgePack (γ a b c))*
      sumPack (a+b+c) := by
  rw [split_amplitude];simp only [mul_pow]
  rw [leg_square hP h.ha,leg_square hP h.hb,leg_square hP h.hc]
  change _=1296*rt^6/P*(legPack a*legPack b*legPack c)*
      ((edgeAmp (α a b c))^2*(edgeAmp (β a b c))^2*(edgeAmp (γ a b c))^2)*(sumAmp (a+b+c))^2
  field_simp [hP.ne'] <;> ring

def up (j : ℕ) := Gamma ((j:ℝ)+1)
def hi (j : ℕ) := Gamma ((j:ℝ)+3/2)
def pairG (d : ℕ) := Gamma (((d:ℝ)+1)/2)
def sumG (s : ℕ) := (s:ℝ)*Gamma ((s:ℝ)/2)
def product3 (f : ℕ→ℝ) (a b c : ℕ) := f a*f b*f c
def edgeG (a b c : ℕ) := product3 pairG (α a b c) (β a b c) (γ a b c)
def ratio (a b c : ℕ) : ℝ :=
  product3 up a b c*product3 hi a b c/((sumG (a+b+c))^2*(edgeG a b c)^2)

lemma up_pos (j : ℕ) : 0<up j := Gamma_pos_of_pos (by positivity)
lemma hi_pos (j : ℕ) : 0<hi j := Gamma_pos_of_pos (by positivity)
lemma edgeG_pos (a b c : ℕ) : 0<edgeG a b c := by
  have gp (d : ℕ) : 0<pairG d:=Gamma_pos_of_pos (by positivity)
  exact mul_pos (mul_pos (gp _) (gp _)) (gp _)
lemma sumG_pos {s : ℕ} (hs : 0<s) : 0<sumG s := mul_pos (by exact_mod_cast hs) (Gamma_pos_of_pos (by positivity))

lemma pow2double (x : ℝ) (i : ℕ) : x^(2*i)=(x^i)^2 := by rw [Nat.mul_comm,pow_mul]

lemma three_legs {a b c : ℕ} (h : Admissible a b c) :
    legPack a*legPack b*legPack c=((2:ℝ)^(a+b+c))^4*
      product3 up a b c*product3 hi a b c/(4096*rt^15) := by
  rw [legPack_eq h.ha,legPack_eq h.hb,legPack_eq h.hc]
  simp only [pow2double,pow_add,product3,up,hi]
  field_simp [rtPos.ne'] <;> ring
lemma three_edges {a b c : ℕ} (h : Admissible a b c) :
    edgePack (α a b c)*edgePack (β a b c)*edgePack (γ a b c)=64*rt^6/
      (((2:ℝ)^(a+b+c))^2*(edgeG a b c)^2) := by
  obtain ⟨hp,hq,hr,_⟩:=edge_pos h; obtain ⟨_,_,_,he⟩:=degrees h
  rw [edgePack_eq hp,edgePack_eq hq,edgePack_eq hr]
  rw [show (2:ℝ)^(a+b+c)=2^(α a b c)*2^(β a b c)*2^(γ a b c) by rw [←pow_add,←pow_add,he]]
  unfold edgeG product3 pairG;simp only [div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev];ring
lemma all_sum {s : ℕ} (hs : 3<s) :
    sumPack s=64*rt^2/(((2:ℝ)^s)^2*(sumG s)^2) := by
  rw [sumPack_eq hs];unfold sumG;simp only [div_pow,mul_pow];ring

theorem reduced_bulk {P : ℝ} (hP : 0<P) {a b c : ℕ} (h : Admissible a b c) :
    amplitude P h^2=1296/(P*rt)*ratio a b c := by
  rw [squared_packs hP h,three_legs h,three_edges h,all_sum (edge_pos h).2.2.2]
  unfold ratio
  have hs : 0<a+b+c:=by have h0:3<a+b+c:=(edge_pos h).2.2.2;omega
  have hS:=(sumG_pos hs).ne';have hE:=(edgeG_pos a b c).ne'
  field_simp [hP.ne',rtPos.ne',hS,hE] <;> ring

lemma B_three (N a b c : ℕ) :
    twoPlanar N a*twoPlanar N b*twoPlanar N c=
      (sqrt 2)^(2*(a+b+c)+3)*product3 up a b c*(scale N)^3/
      (rt^3*product3 hi a b c*(8*π)^(2*(a+b+c))) := by
  rw [show 2*(a+b+c)+3=(2*a+1)+(2*b+1)+(2*c+1) by omega,
    show 2*(a+b+c)=2*a+2*b+2*c by omega]
  simp only [twoPlanar,product3,up,hi,rt,pow_add,div_eq_mul_inv,mul_inv_rev]
  ring
lemma C_three (N : ℕ) {a b c : ℕ} (h : Admissible a b c) :
    threePlanar N a b c=(sqrt 2)^(a+b+c+6)*scale N*product3 up a b c/
      ((8*π)^(a+b+c)*rt*edgeG a b c*sumG (a+b+c)) := by
  obtain ⟨p,q,r⟩:=cast_edges h
  unfold threePlanar I3 rt product3 up edgeG sumG pairG
  simp only [product3,pairG,p,q,r,Nat.cast_add,div_eq_mul_inv,mul_inv_rev];ring
lemma sqrtTwo9 : sqrt 2^9=16*sqrt 2 := by rw [show 9=2*4+1 by decide,pow_succ,sqrtTwoEven];ring

theorem reduced_cft {N : ℕ} (hN : 0<N) {a b c : ℕ} (h : Admissible a b c) :
    cftSquare N a b c=16*sqrt 2*rt/scale N*ratio a b c := by
  have ps : 0<a+b+c:=by have hv : 3<a+b+c:=(edge_pos h).2.2.2;omega
  have hg:=(sumG_pos ps).ne'
  have hU : product3 up a b c≠0:=by unfold product3;positivity [up_pos a,up_pos b,up_pos c]
  have hT : product3 hi a b c≠0:=by unfold product3;positivity [hi_pos a,hi_pos b,hi_pos c]
  have hE:=(edgeG_pos a b c).ne'
  have hN' : scale N≠0:=by unfold scale;positivity
  let s:=a+b+c
  have hX : (sqrt 2^(s+6))^2=sqrt 2^(2*s+3)*(16*sqrt 2) := by
    rw [←sqrtTwo9,←pow_mul,←pow_add,show (s+6)*2=2*s+3+9 by omega]
  have p1 : (sqrt 2)^(2*s+3)≠0:=by positivity
  have p2 : (8*π)^s≠0:=by positivity
  rw [cftSquare,C_three N h,B_three];unfold ratio
  change (sqrt 2^(s+6)*scale N*product3 up a b c/((8*π)^s*rt*edgeG a b c*sumG s))^2/
    (sqrt 2^(2*s+3)*product3 up a b c*scale N^3/(rt^3*product3 hi a b c*(8*π)^(2*s)))=
      16*sqrt 2*rt/scale N*(product3 up a b c*product3 hi a b c/(sumG s^2*edgeG a b c^2))
  rw [pow2double (8*π) s];simp only [div_pow,mul_pow];rw [hX]
  have hgs : sumG s≠0:=hg
  field_simp [hgs,hU,hT,hE,hN',p1,p2,rtPos.ne',Real.pi_ne_zero] <;> ring

/-- Equality of the entire normalized ordinary-quantization tower. No fitted normalization
or unknown per-triple cubic constants occur on either side. -/
theorem all_spin_match {N a b c : ℕ} {R ell : ℝ} (h : Admissible a b c) (hN : 0<N)
    (hR : 0<R) (he : 0<ell) (flux : (6/R)*(R^7*unitLensVolume 1)=(2*π*ell)^6*N) :
    amplitude (prefactor (R/2) (reducedNewton ell R 1)) h^2 = cftSquare N a b c := by
  have hn : (0:ℝ)<N:=by exact_mod_cast hN
  have hs : sqrt (2*(1:ℝ)*(N:ℝ)^3)=sqrt 2*scale N := by
    rw [mul_one,Real.sqrt_mul (by norm_num),pow_succ (N:ℝ) 2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn.le];rfl
  rw [flux_prefactor (by decide) hR he flux,Nat.cast_one,hs,reduced_bulk (by unfold scale;positivity) h,reduced_cft hN h]
  have hS : scale N≠0:=by unfold scale;positivity
  have h2 : sqrt 2≠0:=by positivity
  congr 1;field_simp [rtPos.ne',hS,h2,Real.pi_ne_zero]
  nlinarith [rtSquared,sq_sqrt (by norm_num : (0:ℝ)≤2)]

def line (x : ℝ) : E3 := EuclideanSpace.single 0 x
def rSpin (x : ℝ) : Spinor := (1,(x:ℂ))
lemma line_dist {x y : ℝ} (h : x<y) : dist (line x) (line y)=y-x := by
  rw [line,line,EuclideanSpace.single,EuclideanSpace.single,PiLp.dist_single_same,Real.dist_eq,abs_of_nonpos (by linarith)];ring
lemma line_ne {x y : ℝ} (h : x<y) : line x≠line y := dist_pos.mp ((line_dist h).symm ▸ sub_pos.mpr h)
lemma Rpair {x y : ℝ} (h : x<y) (p q : Spinor) (d : ℕ) :
    ((dist (line x) (line y)^(-(d:ℝ)):ℝ):ℂ)*edge (rSpin x) (rSpin y) p q^d=
    (-1:ℂ)^d*determinant p q^d := by
  have HE : edge (rSpin x) (rSpin y) p q=(-1:ℂ)*((y-x:ℝ):ℂ)*determinant p q := by
    simp [edge,rSpin,determinant] <;> ring
  have hn : ((y-x:ℝ):ℂ)≠0:=by exact_mod_cast (sub_pos.mpr h).ne'
  rw [line_dist h,Real.rpow_neg (sub_pos.mpr h).le,Real.rpow_natCast,HE,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow,mul_pow]
  field_simp [hn] <;> ring

def flavor (a b c : ℕ) (p q t : Spinor) :=
  determinant p q^(α a b c)*determinant q t^(β a b c)*determinant p t^(γ a b c)
def twisted (P : ℝ) (a b c : ℕ) (p q t : Spinor) (x y z : ℝ) :=
  (-1:ℂ)^(a+b+c)*rTree P a b c (rSpin x) (rSpin y) (rSpin z) p q t (line x) (line y) (line z)

/-- The position-dependent real R-polarization cancels each *actual* distance along an
ordered line. The product of conventional operator phases (-1)^j fixes the sign. -/
theorem cohomological_twist (P : ℝ) {a b c : ℕ} (h : Admissible a b c) (p q t : Spinor)
    {x y z : ℝ} (hxy : x<y) (hyz : y<z) :
    twisted P a b c p q t x y z=(amplitude P h:ℂ)*flavor a b c p q t := by
  have hxz:=lt_trans hxy hyz
  obtain ⟨e0,e1,e2⟩:=cast_edges h
  have ep : -2*(data h).p= -(α a b c:ℝ):=by rw [e0];dsimp [data];ring
  have eq : -2*(data h).q= -(β a b c:ℝ):=by rw [e1];dsimp [data];ring
  have er : -2*(data h).r= -(γ a b c:ℝ):=by rw [e2];dsimp [data];ring
  rw [twisted,full_endpoint P h _ _ _ _ _ _ (line_ne hxy) (line_ne hyz) (line_ne hxz),position,ep,eq,er]
  push_cast
  let D (u v : ℝ) (d : ℕ) : ℂ := ((dist (line u) (line v)^(-(d:ℝ)):ℝ):ℂ)
  let E (u v : ℝ) (r s : Spinor) := edge (rSpin u) (rSpin v) r s
  calc _=(-1:ℂ)^(a+b+c)*(amplitude P h:ℂ)*
           ((D x y (α a b c)*E x y p q^α a b c)*(D y z (β a b c)*E y z q t^β a b c)*
              (D x z (γ a b c)*E x z p t^γ a b c)) := by dsimp [D,E];ring
       _=_ := by
         dsimp only [D,E];rw [Rpair hxy,Rpair hyz,Rpair hxz]
         have hs : (-1:ℂ)^(α a b c)*(-1:ℂ)^(β a b c)*(-1:ℂ)^(γ a b c)=(-1:ℂ)^(a+b+c) := by
           rw [←pow_add,←pow_add,(degrees h).2.2.2]
         have hs2 : (-1:ℂ)^(a+b+c)*(-1:ℂ)^(a+b+c)=1 := by rw [←mul_pow];simp
         unfold flavor;linear_combination (norm:=ring_nf)
           (amplitude P h:ℂ)*(determinant p q^α a b c*determinant q t^β a b c*determinant p t^γ a b c)*
             ((-1:ℂ)^(a+b+c)*hs+hs2)

lemma amplitude_pos {P : ℝ} (hp : 0<P) {a b c : ℕ} (h : Admissible a b c) : 0<amplitude P h := by
  have leg {j : ℕ} (hj : 2≤j) : 0<legAmp P j := by
    have j0 : (2:ℝ)≤j:=by exact_mod_cast hj
    have k0:=kinetic_pos hj;have n0:=normPositive j;have k1:=legC_pos hj
    have l0 : 0<2*(j:ℝ)-3:=by linarith
    have g0:=Gamma_pos_of_pos (by linarith : (0:ℝ)<j)
    unfold legAmp rSource rTwo;positivity
  have edgeP {d : ℕ} (hd : 0<d) : 0<edgeAmp d := by
    have g0:=Gamma_pos_of_pos (by positivity : 0<(d:ℝ)/2);unfold edgeAmp;positivity
  obtain ⟨hp1,hp2,hp3,hs⟩:=edge_pos h
  have H : (3:ℝ)<(a+b+c:ℕ):=by exact_mod_cast hs
  have sg : 0<sumAmp (a+b+c) := by
    have u:=Gamma_pos_of_pos (by linarith : 0<(((a+b+c:ℕ):ℝ)-3)/2)
    have v : 0<((a+b+c:ℕ):ℝ)^2-9 :=by nlinarith [sq_nonneg (((a+b+c:ℕ):ℝ)-3)]
    have w : 0<((a+b+c:ℕ):ℝ)^2-1 :=by linarith
    unfold sumAmp sing;positivity
  rw [split_amplitude];positivity [leg h.ha,leg h.hb,leg h.hc,edgeP hp1,edgeP hp2,edgeP hp3,rtPos]

/-- Equality of the ordered twisted tree correlator itself (not merely its scaling or
squared size) for all allowed spins, arbitrary complex SU(2) flavor directions,
and three arbitrary ordered distinct finite sites. -/
theorem all_spin_correlator {N a b c : ℕ} {R ell : ℝ} (h : Admissible a b c) (hN : 0<N)
    (hR : 0<R) (he : 0<ell) (flux : (6/R)*(R^7*unitLensVolume 1)=(2*π*ell)^6*N)
    (p q t : Spinor) {x y z : ℝ} (hxy : x<y) (hyz : y<z) :
    twisted (prefactor (R/2) (reducedNewton ell R 1)) a b c p q t x y z=
      (sqrt (cftSquare N a b c):ℂ)*flavor a b c p q t := by
  rw [cohomological_twist _ h _ _ _ hxy hyz,←all_spin_match h hN hR he flux]
  have hp : 0<prefactor (R/2) (reducedNewton ell R 1) :=by rw [flux_prefactor (by decide) hR he flux];positivity
  rw [Real.sqrt_sq (amplitude_pos hp h).le]

#print axioms full_angular
#print axioms all_spin_match
#print axioms all_spin_correlator
end
end AdS4CFT3.M2HigherMatch

