import AdS4CFT3.KKChiralThree

/-! # k=1 protected single-trace three-point functions in the actual R-symmetry twist
The two SU(2) spinors are independent.  The M2 single-trace external is a full power
of a null quaternionic linear form; its neutral Hopf-weight component alone is not
the twisted external of Mezei–Pufu–Wang, arXiv:1703.08749, section 6.2.
The continuum planar single-trace localization law is physical input, not a
postulated equality with supergravity. -/
namespace AdS4CFT3.M2LocalizedThree
noncomputable section
open CFT Scalar Gravity MeasureTheory Set Real HarmonicNorm MesonRacah KKChiralThree
open scoped BigOperators ComplexConjugate Topology
abbrev Spinor := ℂ × ℂ
def e : Spinor := (1,0)
def m : Spinor := (1,1)
def f : Spinor := (0,1)

/-- Every individual charge-one coordinate descends precisely at this level. -/
def coord (i : Fin 4) : Lens 1 → ℂ := lensMon (atom i) (one_dvd _)
lemma coord_mk (i : Fin 4) (s : SevenSphere) : coord i (Quotient.mk'' s)=s.val i :=
  (lensMon_mk _ _ _).trans (mon_atom _ _)
lemma coord_meas (i : Fin 4) : Measurable (coord i) := lensMon_measurable _ _

/-- Quaternionic null plane: u is SU(2)ₕ R-polarization, p is the independent SU(2)f
flavor polarization. Taking (j,j) Hopf weights instead of the full 2j-th power is
a different observable with a different norm. -/
def linear (u p : Spinor) (x : Lens 1) : ℂ :=
  u.1*(p.1*coord 0 x+p.2*coord 1 x)+u.2*(-p.2*conj (coord 0 x)+p.1*conj (coord 1 x))
lemma linear_meas (u p : Spinor) : Measurable (linear u p) := by
  exact ((measurable_const.mul ((measurable_const.mul (coord_meas 0)).add (measurable_const.mul (coord_meas 1)))).add
    (measurable_const.mul ((measurable_const.mul (Complex.continuous_conj.measurable.comp (coord_meas 0))).add
      (measurable_const.mul (Complex.continuous_conj.measurable.comp (coord_meas 1))))))
lemma axisE (x : Lens 1) : linear e e x=coord 0 x := by simp [linear,e]
lemma axisF (x : Lens 1) : linear f f x= -conj (coord 0 x) := by simp [linear,f]
lemma axisM (x : Lens 1) : linear m m x=coord 0 x+coord 1 x+conj (-coord 0 x+coord 1 x) := by
  simp [linear,m]

def rAngular (a b c : ℕ) (u v w p q t : Spinor) : ℂ :=
  ∫ x,linear u p x^(2*a)*(linear v q x^(2*b)*linear w t x^(2*c)) ∂lensProbability 1
def rNorm (j : ℕ) : ℝ := 6*((2*j).factorial:ℝ)/(2*j+3).factorial

lemma normPositive (j : ℕ) : 0<rNorm j := by unfold rNorm;positivity
theorem rPair (j : ℕ) :
    (∫ x,linear e e x^(2*j)*linear f f x^(2*j) ∂lensProbability 1)=(rNorm j:ℂ) := by
  have hm : Measurable (fun x=>linear e e x^(2*j)*linear f f x^(2*j)) := ((linear_meas e e).pow_const _).mul ((linear_meas f f).pow_const _)
  rw [probability_pullback 1 _ hm]
  change sphereMean _=_
  have hz (s : SevenSphere) : linear e e (Quotient.mk'' s)^(2*j)*linear f f (Quotient.mk'' s)^(2*j)=
      d0 0 s ^(2*j)*d0 1 s^0 := by
    have h : Even (2*j) := ⟨j,by omega⟩
    rw [axisE,axisF,coord_mk,h.neg_pow];simp only [d0,pow_zero,mul_one,mul_pow]
  simp_rw [hz];rw [diagonal_angular];push_cast [rNorm];simp

def csum (a c d v : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (v+1),
    (d.choose i:ℂ)*signWeight v (2*c) j*
      gramEntry (leftRow (2*a) d 0 i) 0 (rightRow 0 v (2*c) j) 0

lemma angular_slot (a c d v : ℕ) :
    sphereMean (fun s:SevenSphere=>s.val 0^(2*a)*(s.val 0+s.val 1)^d*
      (conj (-s.val 0+s.val 1)^v*(-conj (s.val 0))^(2*c)))=csum a c d v := by
  have he (s : SevenSphere) : s.val 0^(2*a)*(s.val 0+s.val 1)^d*
      (conj (-s.val 0+s.val 1)^v*(-conj (s.val 0))^(2*c))=
      (∑ i ∈ Finset.range (d+1),(d.choose i:ℂ)*overlap (leftRow (2*a) d 0 i) 0 s)*
      conj (∑ j ∈ Finset.range (v+1),signWeight v (2*c) j*overlap (rightRow 0 v (2*c) j) 0 s) := by
    rw [slot_left,slot_right];simp only [pow_zero,mul_one,map_mul,map_pow,map_neg,map_add];ring
  simp_rw [he];rw [finite_gram];simp only [csum,signWeight,map_mul,map_pow,map_one,map_neg,map_natCast]

theorem rAngular_canonical (a b c : ℕ) :
    rAngular a b c e m f e m f=∑ i ∈ Finset.range (2*b+1),((2*b).choose i:ℂ)*csum a c i (2*b-i) := by
  have hm : Measurable (fun x=>linear e e x^(2*a)*(linear m m x^(2*b)*linear f f x^(2*c))) :=
    ((linear_meas e e).pow_const _).mul (((linear_meas m m).pow_const _).mul ((linear_meas f f).pow_const _))
  rw [rAngular,probability_pullback 1 _ hm]
  change sphereMean _=_
  let G (i : ℕ) (s : SevenSphere) := s.val 0^(2*a)*(s.val 0+s.val 1)^i*
      (conj (-s.val 0+s.val 1)^(2*b-i)*(-conj (s.val 0))^(2*c))
  let q (i : ℕ) : ℂ := (2*b).choose i
  have he (s : SevenSphere) : linear e e (Quotient.mk'' s)^(2*a)*
      (linear m m (Quotient.mk'' s)^(2*b)*linear f f (Quotient.mk'' s)^(2*c))=
      ∑ i ∈ Finset.range (2*b+1),q i*G i s := by
    rw [axisE,axisM,axisF];simp only [coord_mk]
    rw [add_pow,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;unfold q G;ring
  have cg (i : ℕ) : Continuous (G i) := by
    have cc (j : Fin 4) : Continuous (fun s : SevenSphere=>s.val j) := (PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal
    unfold G;fun_prop
  simp_rw [he];rw [sphereMean_sum _ (fun i s=>q i*G i s) (fun i _=>continuous_const.mul (cg i))]
  apply Finset.sum_congr rfl;intro i _;rw [sphereMean_smul,show sphereMean (G i)=_ from angular_slot a c i (2*b-i)]

theorem canonical222 : rAngular 2 2 2 e m f e m f=1/35 := by
  rw [rAngular_canonical]
  norm_num [csum,Finset.sum_range_succ,signWeight,leftRow,rightRow,rows_gram,Nat.choose,Nat.factorial]

lemma norm222 : rNorm 2=1/35 := by norm_num [rNorm,Nat.factorial]

section Modes
open ABJM MvPolynomial

def twistPoly (u p : Spinor) : MixedPolynomial := C u.1*linZ p+C u.2*linW p
lemma twHom (u p : Spinor) : (twistPoly u p).IsHomogeneous 1 :=
  (((isHomogeneous_X _ _).C_mul p.1).add ((isHomogeneous_X _ _).C_mul p.2) |>.C_mul u.1).add
  (((isHomogeneous_X _ _).C_mul (-p.2)).add ((isHomogeneous_X _ _).C_mul p.1) |>.C_mul u.2)

lemma twHarm (u p : Spinor) (n : ℕ) : mixedTrace (twistPoly u p^n)=0 := by
  have lh (i : Fin 4) : pderiv (.inl i) (twistPoly u p)=C (u.1*hol p i) ∧
      pderiv (.inr i) (twistPoly u p)=C (u.2*conj (anti p i)) := by
    obtain ⟨hz,hz',hw,hw'⟩:=linear_derivatives p i
    simp [twistPoly,pderiv_mul,hz,hz',hw,hw',MvPolynomial.C_mul]
  have h (i : Fin 4) : pderiv (.inl i) (pderiv (.inr i) (twistPoly u p^n))=
      ((n:MixedPolynomial)*((n-1:ℕ):MixedPolynomial)*(twistPoly u p)^((n-1)-1))*
      (C (u.1*hol p i)*C (u.2*conj (anti p i))) := by
    obtain ⟨hz,hw⟩:=lh i;simp only [pderiv_pow,hw,hz,pderiv_mul,pderiv_C,Derivation.map_natCast,mul_zero,zero_mul,add_zero,zero_add];ring
  rw [mixedTrace_apply];simp_rw [h];rw [←Finset.mul_sum]
  have z : (∑ i,C (u.1*hol p i)*C (u.2*conj (anti p i)):MixedPolynomial)=0 := by
    simp [Fin.sum_univ_four,hol,anti];ring
  rw [z,mul_zero]

def fullMode (u p : Spinor) (j : ℕ) : totalModes 1 (2*j) :=
  ⟨twistPoly u p^(2*j),(mem_totalModes _).mpr ⟨by simpa using (twHom u p).pow (2*j),twHarm ..,by
    intro g;have hg : (g:Circle)=1:=by simpa using (mem_residual_iff.mp g.property)
    apply mixedEval_injective;funext x;change mixedEval x (mixedPhase g _) = mixedEval x _;rw [hg,mixedPhase_eval,one_smul]⟩⟩

theorem angular_is_physical_mode (u p : Spinor) (j : ℕ) (x : Lens 1) :
    ABJM.totalLensRestriction 1 (2*j) (fullMode u p j) x=linear u p x^(2*j) := by
  induction x using Quotient.inductionOn with | _ s =>
  change mixedEval (fun i:Fin 4=>s.val i) ((twistPoly u p)^(2*j))=_
  simp [mixedEval,twistPoly,linZ,linW,linear,coord_mk]

end Modes

def rTwo (P : ℝ) (j : ℕ) := P*kinetic j*rNorm j*(2*(j:ℝ)-3)*legC j
def rSource (P : ℝ) (j : ℕ) := (sqrt (rTwo P j))⁻¹
def rFactor (P : ℝ) (a b c : ℕ) :=
  2*P*gbar a b c*(rSource P a*legC a)*(rSource P b*legC b)*(rSource P c*legC c)
def wave (P : ℝ) (j : ℕ) (u p : Spinor) (y : E3) (Z : AdSContactThree.Point) (x : Lens 1) :=
  ((rSource P j*legC j*scalarBulkKernel j Z.1 Z.2 y:ℝ):ℂ)*linear u p x^(2*j)
def rTree (P : ℝ) (a b c : ℕ) (u v w p q t : Spinor) (x y z : E3) :=
  ∫ Z : AdSContactThree.Point,((Z.1^(-(4:ℝ)):ℝ):ℂ)*
    (∫ s,cubicMixed (P*gbar a b c) (wave P a u p x Z s) (wave P b v q y Z s)
      (wave P c w t z Z s) ∂lensProbability 1) ∂AdSContactThree.halfSpace

/-- Full SU(2)ₕ×SU(2)f polarizations and unprojected k=1 harmonics, at finite points. -/
theorem full_tree (P : ℝ) {a b c : ℕ} (h : Admissible a b c) (u v w p q t : Spinor)
    {x y z : E3} (hxy : x≠y) (hyz : y≠z) (hxz : x≠z) :
    rTree P a b c u v w p q t x y z=
      ((rFactor P a b c*AdSContactThree.contactCoefficient (data h)*position (data h) x y z:ℝ):ℂ)*
      rAngular a b c u v w p q t := by
  obtain ⟨ha,hb,hc⟩:=dims h
  let g (Z : AdSContactThree.Point) : ℝ := rFactor P a b c*scalarBulkKernel a Z.1 Z.2 x*
    scalarBulkKernel b Z.1 Z.2 y*scalarBulkKernel c Z.1 Z.2 z
  have inner (Z : AdSContactThree.Point) :
      (∫ s,cubicMixed (P*gbar a b c) (wave P a u p x Z s) (wave P b v q y Z s)
        (wave P c w t z Z s) ∂lensProbability 1)=(g Z:ℂ)*rAngular a b c u v w p q t := by
    rw [rAngular,←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro s
    simp only [cubic_multiplicity,wave,g,rFactor,Complex.ofReal_mul,Complex.ofReal_ofNat];ring
  unfold rTree;simp_rw [inner]
  have pt (Z : AdSContactThree.Point) :
      ((Z.1^(-(4:ℝ)):ℝ):ℂ)*((g Z:ℂ)*rAngular a b c u v w p q t)=
      ((rFactor P a b c:ℂ)*rAngular a b c u v w p q t)*(AdSContactThree.fullDensity (data h) x y z Z:ℂ) := by
    simp only [g,AdSContactThree.fullDensity,ha,hb,hc,Complex.ofReal_mul];ring
  simp_rw [pt];rw [integral_const_mul,integral_complex_ofReal,←AdSContactThree.fullIntegral,
    AdSContactThree.contact_three _ hxy hyz hxz,position];push_cast;ring

def full222 (P : ℝ) := rFactor P 2 2 2*AdSContactThree.contactCoefficient (data equalTwo)/35

theorem actual222 (P : ℝ) {x y z : E3} (hxy : x≠y) (hyz : y≠z) (hxz : x≠z) :
    rTree P 2 2 2 e m f e m f x y z=(full222 P:ℂ)*(position (data equalTwo) x y z:ℂ) := by
  rw [full_tree P equalTwo _ _ _ _ _ _ hxy hyz hxz,canonical222];push_cast [full222];ring

lemma source_two (P : ℝ) : rSource P 2=(sqrt 6)⁻¹*source P 2 := by
  have h : rTwo P 2=6*twoCoefficient P 2 := by rw [rTwo,twoCoefficient,norm222,KKChiralThree.norm_two];ring
  rw [rSource,h,sqrt_mul (by norm_num : (0:ℝ)≤6),source];ring
theorem projected_comparison (P : ℝ) : full222 P^2=6*stripped222 P^2 := by
  rw [full222,rFactor,stripped222,factor,source_two]
  have hs : (sqrt 6)^2=6 := sq_sqrt (by norm_num); have h : (sqrt 6)≠0:=by positivity
  have h6 : sqrt 6^6=216 := by rw [show 6=2*3 by decide,pow_mul,hs];norm_num
  field_simp [h];ring_nf;rw [h6];ring

/-- Planar CFT inputs, Mezei–Pufu–Wang (6.23), (6.27)–(6.29), revised formula including 1/√π. The scale here is
N^(3/2); choosing sqrt(2) powers avoids unnecessary continuation in the integer spins. -/
def scale (N : ℕ) := (N:ℝ)*sqrt (N:ℝ)
def twoPlanar (N j : ℕ) : ℝ :=
  sqrt 2^(2*j+1)*Gamma ((j:ℝ)+1)/(sqrt π*Gamma ((j:ℝ)+3/2))*
    scale N/(8*π)^(2*j)
def I3 (a b c : ℕ) : ℝ :=
  Gamma ((a:ℝ)+1)*Gamma ((b:ℝ)+1)*Gamma ((c:ℝ)+1)/
    (sqrt π*Gamma (((a:ℝ)+b-c+1)/2)*Gamma (((b:ℝ)+c-a+1)/2)*
     Gamma (((c:ℝ)+a-b+1)/2)*Gamma (((a:ℝ)+b+c)/2))
def threePlanar (N a b c : ℕ) : ℝ :=
  sqrt 2^(a+b+c+6)/((a:ℝ)+b+c)*scale N/(8*π)^(a+b+c)*I3 a b c
def cftSquare (N a b c : ℕ) := (threePlanar N a b c)^2/
  (twoPlanar N a*twoPlanar N b*twoPlanar N c)

lemma gamma72 : Gamma (7/2:ℝ)=15*sqrt π/8 := by
  rw [show (7/2:ℝ)=5/2+1 by norm_num,Gamma_add_one (by norm_num),
    show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),halfGamma];ring
lemma I222 : I3 2 2 2=32/π^2 := by
  norm_num [I3,halfGamma,Real.Gamma_nat_eq_factorial]
  have hs:=(sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs,Real.pi_ne_zero]
  have hs4 : sqrt π^4=π^2 := by rw [show 4=2*2 by decide,pow_mul,sq_sqrt Real.pi_pos.le]
  ring_nf;rw [hs4] <;> ring
lemma sqrtTwoEven (m : ℕ) : sqrt 2^(2*m)=(2:ℝ)^m := by rw [pow_mul,sq_sqrt (by norm_num : (0:ℝ)≤2)]
lemma sqrtTwo5 : sqrt 2^5=4*sqrt 2 := by rw [show 5=2*2+1 by decide,pow_succ,sqrtTwoEven];ring
lemma sqrtTwo12 : sqrt 2^12=64 := by rw [show 12=2*6 by decide,sqrtTwoEven];norm_num
lemma b222 (N : ℕ) :
    twoPlanar N 2=64*sqrt 2/(15*π)*scale N/(8*π)^4 := by
  norm_num [twoPlanar,gamma72,Real.Gamma_nat_eq_factorial,sqrtTwo5]
  have hs:=(sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs,Real.pi_ne_zero];ring_nf;rw [sq_sqrt Real.pi_pos.le] <;> simp
lemma c222 (N : ℕ) :
    threePlanar N 2 2 2=1024/(3*π^2)*scale N/(8*π)^6 := by
  rw [threePlanar,I222];norm_num [sqrtTwo12];ring

theorem cft_222 {N : ℕ} (hN : 0<N) :
    cftSquare N 2 2 2=750/(π*sqrt (2*(N:ℝ)^3)) := by
  have hn : 0<(N:ℝ):=by exact_mod_cast hN
  have hs : sqrt (2*(N:ℝ)^3)=sqrt 2*scale N := by
    rw [Real.sqrt_mul (by norm_num),pow_succ (N:ℝ) 2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn.le];rfl
  have sqP:=(sqrt_pos.mpr Real.pi_pos).ne';have sq2 : sqrt 2≠0:=by positivity
  have hS : scale N≠0:=by unfold scale;positivity
  rw [cftSquare,b222,c222,hs]
  field_simp [Real.pi_ne_zero,sqP,sq2,hS];ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ)≤2)] <;> ring

/-- Independent source of the RHS: the k=1 localized single-trace paired planar laws.
This is not a claim that the finite-N path integral has been evaluated by these formulas. -/
theorem localized_bulk_222 {N : ℕ} {R ell : ℝ} (hN : 0<N) (hR : 0<R) (he : 0<ell)
    (flux : (6/R)*(R^7*unitLensVolume 1)=(2*π*ell)^6*N) :
    full222 (prefactor (R/2) (reducedNewton ell R 1))^2=cftSquare N 2 2 2 := by
  rw [projected_comparison,flux_squared_222 (by decide) hN hR he flux,cft_222 hN]
  norm_num;ring

#print axioms angular_is_physical_mode
#print axioms full_tree
#print axioms localized_bulk_222
end
end AdS4CFT3.M2LocalizedThree

