import AdS4CFT3.AdSContactThree
import AdS4CFT3.MesonRacah

/-! # Higher neutral chiral cubic data in AdS₄×S⁷/μₖ
The 11D KK quadratic and cubic vertex is the explicit Bastianelli–Zucchini input
(hep-th/9907047, equations 13,14,20), in units L=1. Internal angular integrations,
the three-propagator bulk integral, Witten normalization, and flux scaling are checked.
The ordinary quantization here excludes j=1, extremal channels and endpoints. -/
namespace AdS4CFT3.KKChiralThree
noncomputable section
open Filter CFT Scalar Gravity MeasureTheory Set Real HarmonicNorm MesonRacah
open scoped BigOperators ComplexConjugate Topology

/-- The bulk angular factor comes from actual round harmonics, not an unspecified invariant. -/
def angular (k : ℕ) [NeZero k] (a b c : ℕ) (p q t : ℂ × ℂ) :=
  ∫ x : Lens k,coherent k p x^a*(coherent k q x^b*coherent k t x^c) ∂lensProbability k

lemma angular_perm (k : ℕ) [NeZero k] (a b c : ℕ) (p q t : ℂ × ℂ) :
    angular k a b c p q t=(6:ℂ)/(a+(b+c)+3).factorial *
      ∑ σ:Equiv.Perm (Fin (a+(b+c))),edgeTerm (triRows a b c p q t) σ := by
  have h:=angular_permanent k (triRows a b c p q t)
  have he (x : Lens k) : (∏ r,coherent k (triRows a b c p q t r) x)=_ :=
    rows_product a b c p q t (fun u=>coherent k u x)
  simp_rw [he] at h;exact h

lemma expand_hol (a b c : ℕ) (u v : ℂ) :
    u^a*(u+v)^b*v^c=∑ i ∈ Finset.range (b+1),(b.choose i:ℂ)*(u^(a+i)*v^(c+(b-i))) := by
  rw [add_pow,Finset.mul_sum,Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;rw [pow_add,pow_add];ring

def leftRow (a b c i : ℕ) := row (a+i) (c+(b-i))
def rightRow (a b c i : ℕ) := row (c+i) (a+(b-i))
def signWeight (b c i : ℕ) := (-1:ℂ)^(c+i)*(b.choose i:ℂ)

lemma noAnti (a : Row) (s : SevenSphere) : overlap a 0 s=mon a s.val := by simp [overlap,mon]
lemma slot_left (a b c : ℕ) (s : SevenSphere) :
    (∑ i ∈ Finset.range (b+1),(b.choose i:ℂ)*overlap (leftRow a b c i) 0 s)=
      s.val 0^a*(s.val 0+s.val 1)^b*s.val 1^c := by
  simp only [noAnti,leftRow,row_mon];exact (expand_hol a b c _ _).symm

lemma slot_right (a b c : ℕ) (s : SevenSphere) :
    (∑ i ∈ Finset.range (b+1),signWeight b c i*overlap (rightRow a b c i) 0 s)=
      (-s.val 0)^c*((-s.val 0)+s.val 1)^b*s.val 1^a := by
  rw [expand_hol];apply Finset.sum_congr rfl;intro i hi
  rw [rightRow,noAnti,row_mon,signWeight,show -s.val 0=(-1:ℂ)*s.val 0 by ring,mul_pow];ring

def coeffSum (a b c : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (b+1),∑ j ∈ Finset.range (b+1),
    (b.choose i:ℂ)*signWeight b c j*gramEntry (leftRow a b c i) 0 (rightRow a b c j) 0

theorem angular_canonical (k : ℕ) [NeZero k] (a b c : ℕ) :
    angular k a b c (1,0) (1,1) (0,1)=coeffSum a b c := by
  have hm (p : ℂ × ℂ) := onLens_measurable (k:=k) (hol p) (anti p)
  have hmeas : Measurable (fun x:Lens k=>coherent k (1,0) x^a*(coherent k (1,1) x^b*coherent k (0,1) x^c)) :=
    ((hm (1,0)).pow_const a).mul (((hm (1,1)).pow_const b).mul ((hm (0,1)).pow_const c))
  rw [angular,probability_pullback k _ hmeas]
  change sphereMean _=_
  have he (s : SevenSphere) :
      coherent k (1,0) (Quotient.mk'' s)^a*
        (coherent k (1,1) (Quotient.mk'' s)^b*coherent k (0,1) (Quotient.mk'' s)^c)=
        (∑ i ∈ Finset.range (b+1),(b.choose i:ℂ)*overlap (leftRow a b c i) 0 s)*
          conj (∑ i ∈ Finset.range (b+1),signWeight b c i*overlap (rightRow a b c i) 0 s) := by
    rw [slot_left,slot_right]
    have hm : coherent k (1,1) (Quotient.mk'' s)=(s.val 0+s.val 1)*(-conj (s.val 0)+conj (s.val 1)) := by
      simp [coherent,onLens_mk,MesonGaussian.field,hol,anti,Fin.sum_univ_four]
    obtain ⟨hz,hw⟩:=axis_sphere k s
    rw [hz,hw,hm];simp only [map_mul,map_pow,map_add,map_neg,mul_pow]
    rw [show -(s.val 1*conj (s.val 0))=s.val 1*(-conj (s.val 0)) by ring,mul_pow];ring
  simp_rw [he]
  rw [finite_gram];simp only [coeffSum,signWeight,map_mul,map_pow,map_neg,map_one,map_natCast]

lemma row_eq_iff {a b c d : ℕ} : row a b=row c d ↔ a=c ∧ b=d := by
  constructor
  · intro h;exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨rfl,rfl⟩;rfl
lemma rows_gram (a b c d : ℕ) :
    gramEntry (row a b) 0 (row c d) 0 =
      if a=c ∧ b=d then 6*(a.factorial:ℂ)*(b.factorial:ℂ)/(a+b+3).factorial else 0 := by
  simp only [gramEntry,add_zero,zero_add,row_eq_iff,row_moment]

/-- First higher equal-spin primary (internal degree four, boundary dimension two).
This number is an actual neutral-harmonic angular integral at the canonical polarization. -/
theorem angular_222 (k : ℕ) [NeZero k] : angular k 2 2 2 (1,0) (1,1) (0,1)= -1/1260 := by
  rw [angular_canonical]
  norm_num [coeffSum,Finset.sum_range_succ,signWeight,leftRow,rightRow,rows_gram,Nat.choose,Nat.factorial]

def harmonicNorm (j : ℕ) : ℝ := 6*(j.factorial:ℝ)^2/(2*j+3).factorial
lemma harmonicNorm_pos (j : ℕ) : 0<harmonicNorm j := by unfold harmonicNorm;positivity
theorem harmonic_pair (k : ℕ) [NeZero k] (j : ℕ) :
    (∫ x : Lens k,coherent k (1,0) x^j*coherent k (0,1) x^j ∂lensProbability k)=
      (-1:ℂ)^j*(harmonicNorm j:ℂ) := by
  rw [round_pair];push_cast [harmonicNorm];rfl


/-- Strict interior and ordinary quantization. In particular the alternate j=1 stress
primary and extremal diagrams are deliberately outside this vertex formula's domain. -/
structure Admissible (a b c : ℕ) : Prop where
  ha : 2≤a
  hb : 2≤b
  hc : 2≤c
  hab : c<a+b
  hbc : a<b+c
  hca : b<c+a

def data {a b c : ℕ} (h : Admissible a b c) : AdSContactThree.Data where
  p:=((a:ℝ)+b-c)/2
  q:=((b:ℝ)+c-a)/2
  r:=((c:ℝ)+a-b)/2
  hp:=by
    have h0 : (c:ℝ)<a+b:=by exact_mod_cast h.hab
    linarith
  hq:=by
    have h0 : (a:ℝ)<b+c:=by exact_mod_cast h.hbc
    linarith
  hr:=by
    have h0 : (b:ℝ)<c+a:=by exact_mod_cast h.hca
    linarith
  total:=by have ha : 2≤(a:ℝ):=by exact_mod_cast h.ha
            have hb : 2≤(b:ℝ):=by exact_mod_cast h.hb
            have hc : 2≤(c:ℝ):=by exact_mod_cast h.hc
            linarith

lemma dims {a b c : ℕ} (h : Admissible a b c) :
    (data h).a=a ∧ (data h).b=b ∧ (data h).c=c := by
  refine ⟨?_,?_,?_⟩ <;> dsimp [data,AdSContactThree.Data.a,AdSContactThree.Data.b,AdSContactThree.Data.c] <;> ring

/-- 11-dimensional physical input: BZ eq. (14), D=11, p=5, k_internal=2j,
with the sphere norm kept separate, and global factor n=(D−2)(p+1)(D−p−3)²=486. -/
def kinetic (j : ℕ) : ℝ := (2*j:ℝ)*(2*j-1)*(4*j+6)/(6*j+6)
def prefactor (L G : ℝ) := 486 * L^2/(8*π*G)

/-- BZ eq. (20) in unit AdS radius: ē=1/2, 24ē²=6. The cubic angular
integral of the actual wave functions is kept separate from this universal factor. -/
def gbar (a b c : ℕ) : ℝ :=
  let t : ℝ:=(a:ℝ)+b+c
  6*(((b:ℝ)+c-a)/(2*a+2))*(((a:ℝ)+c-b)/(2*b+2))*(((a:ℝ)+b-c)/(2*c+2))*
    (t+2)*(t^2-1)*(t^2-9)

def legC (j : ℕ) := (kernelMass (j:ℝ))⁻¹
def twoCoefficient (P : ℝ) (j : ℕ) :=
  P*kinetic j*harmonicNorm j*(2*(j:ℝ)-3)*legC j
def source (P : ℝ) (j : ℕ) := (sqrt (twoCoefficient P j))⁻¹

lemma kinetic_pos {j : ℕ} (hj : 2≤j) : 0<kinetic j := by
  have h : 2≤(j:ℝ):=by exact_mod_cast hj
  have hpos : 0<2*(j:ℝ)-1:=by linarith
  unfold kinetic;positivity
lemma legC_pos {j : ℕ} (hj : 2≤j) : 0<legC j := by
  have h : 2≤(j:ℝ):=by exact_mod_cast hj
  exact inv_pos.mpr (kernelMass_pos (by linarith))
lemma two_pos {P : ℝ} (hP : 0<P) {j : ℕ} (hj : 2≤j) : 0<twoCoefficient P j := by
  have h : 2≤(j:ℝ):=by exact_mod_cast hj
  unfold twoCoefficient
  exact mul_pos (mul_pos (mul_pos (mul_pos hP (kinetic_pos hj)) (harmonicNorm_pos _)) (by linarith)) (legC_pos hj)
lemma source_unit {P : ℝ} (hP : 0<P) {j : ℕ} (hj : 2≤j) :
    source P j ^2*twoCoefficient P j=1 := by
  unfold source;rw [inv_pow,Real.sq_sqrt (two_pos hP hj).le,inv_mul_cancel₀ (two_pos hP hj).ne']

lemma leg_formula {j : ℕ} (hj : 2≤j) : legC j =
    Gamma (j:ℝ)/(π^(3/2:ℝ)*Gamma ((j:ℝ)-3/2)) := by
  have h : 2≤(j:ℝ):=by exact_mod_cast hj
  rw [legC,kernelMass_gamma (by linarith : (3/2:ℝ)<j),inv_div]

/-- Renormalized separated normal response of an actual normalized scalar boundary leg.
The operator z∂z−(3−j) removes the source scaling. Local coincidence distributions are
irrelevant at the distinct points considered here. -/
def separatedLeg (j : ℕ) (D z : ℝ) := legC j*(z/(D+z^2))^j
def response (j : ℕ) (D z : ℝ) :=
  (z*deriv (separatedLeg j D) z - (3-(j:ℝ))*separatedLeg j D z)/z^j

lemma derivative_leg (j : ℕ) {D z : ℝ} (hD : 0<D) :
    deriv (separatedLeg j D) z=legC j*((j:ℝ)*(z/(D+z^2))^(j-1)*
      ((D-z^2)/(D+z^2)^2)) := by
  have hd : D+z^2≠0 := by positivity
  have h:=((hasDerivAt_id z).div ((hasDerivAt_const z D).add ((hasDerivAt_id z).pow 2)) hd)
  have h' : HasDerivAt (fun t:ℝ=>t/(D+t^2)) ((D-z^2)/(D+z^2)^2) z := by
    convert h using 1 <;> first | rfl | (simp only [Pi.add_apply,Pi.pow_apply,id_eq];norm_num;ring)
  exact ((h'.pow j).const_mul (legC j)).deriv

theorem separated_response {j : ℕ} (hj : 2≤j) {D : ℝ} (hD : 0<D) :
    Tendsto (response j D) (𝓝[>] 0) (𝓝 ((2*(j:ℝ)-3)*legC j / D^j)) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have he (z : ℝ) (hz : 0<z) : response (n+1) D z=
      legC (n+1)*(((n:ℝ)+1)*(D-z^2)/(D+z^2)^(n+2) - (3-((n:ℝ)+1))/(D+z^2)^(n+1)) := by
    rw [response,derivative_leg _ hD];simp only [separatedLeg,Nat.add_sub_cancel,Nat.cast_succ,div_pow]
    have hDz : D+z^2≠0:=by positivity
    simp only [pow_succ];field_simp [hz.ne',hDz] <;> ring
  apply Filter.Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz=>(he z hz).symm)
  have hc : ContinuousAt (fun z:ℝ=>legC (n+1)*
    (((n:ℝ)+1)*(D-z^2)/(D+z^2)^(n+2) - (3-((n:ℝ)+1))/(D+z^2)^(n+1))) 0 := by fun_prop (disch:=positivity)
  convert hc.continuousWithinAt.tendsto (s:=Ioi 0) using 1
  simp only [zero_pow (by decide : 2≠0),add_zero,sub_zero,Nat.cast_succ,pow_succ];field_simp [hD.ne'];ring

theorem source_is_bulk_leg (j : ℕ) {z : ℝ} (hz : 0<z) (x y : E3) :
    separatedLeg j (dist x y^2) z=legC j*scalarBulkKernel j z x y := by
  rw [separatedLeg,scalarBulkKernel_formula _ hz,rpow_natCast]


def cubicMixed (g : ℝ) (A B C : ℂ) :=
  (g:ℂ)/3*((A+B+C)^3-(A+B)^3-(A+C)^3-(B+C)^3+A^3+B^3+C^3)
lemma cubic_multiplicity (g : ℝ) (A B C : ℂ) : cubicMixed g A B C=2*(g:ℂ)*A*B*C := by
  unfold cubicMixed;ring

def normalizedField (P : ℝ) (k : ℕ) [NeZero k] (j : ℕ) (p : ℂ × ℂ) (x : E3)
    (Z : AdSContactThree.Point) (s : Lens k) :=
  ((source P j*legC j*scalarBulkKernel j Z.1 Z.2 x:ℝ):ℂ)*
    ABJM.mixedLensRestriction k j j (harmonicMode k j p) s

/-- The actual polarized cubic from the specified reduced action: integral over the
physical internal space AND over all four upper-half-space variables. -/
def tree (P : ℝ) (k : ℕ) [NeZero k] (a b c : ℕ)
    (p q t : ℂ × ℂ) (x y w : E3) :=
  ∫ Z : AdSContactThree.Point, ((Z.1^(-(4:ℝ)):ℝ):ℂ)*
    (∫ s,cubicMixed (P*gbar a b c) (normalizedField P k a p x Z s)
      (normalizedField P k b q y Z s) (normalizedField P k c t w Z s) ∂lensProbability k)
    ∂AdSContactThree.halfSpace

def factor (P : ℝ) (a b c : ℕ) := 2*P*gbar a b c*(source P a*legC a)*
  (source P b*legC b)*(source P c*legC c)

def position (d : AdSContactThree.Data) (x y w : E3) :=
  dist x y^(-2*d.p)*dist y w^(-2*d.q)*dist x w^(-2*d.r)

theorem tree_factor (P : ℝ) (k : ℕ) [NeZero k] {a b c : ℕ} (h : Admissible a b c)
    (p q t : ℂ × ℂ) (x y w : E3) :
    tree P k a b c p q t x y w = ((factor P a b c*AdSContactThree.fullIntegral (data h) x y w:ℝ):ℂ)*
      angular k a b c p q t := by
  obtain ⟨ha,hb,hc⟩:=dims h
  let g (Z : AdSContactThree.Point) : ℝ := factor P a b c*scalarBulkKernel a Z.1 Z.2 x*
    scalarBulkKernel b Z.1 Z.2 y*scalarBulkKernel c Z.1 Z.2 w
  have inner (Z : AdSContactThree.Point) :
      (∫ s,cubicMixed (P*gbar a b c) (normalizedField P k a p x Z s)
        (normalizedField P k b q y Z s) (normalizedField P k c t w Z s) ∂lensProbability k)=
        (g Z:ℂ)*angular k a b c p q t := by
    rw [angular,←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro s
    simp only [cubic_multiplicity,normalizedField,geometric_function,g,factor,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  unfold tree;simp_rw [inner]
  have pt (Z : AdSContactThree.Point) :
      ((Z.1^(-(4:ℝ)):ℝ):ℂ)*((g Z:ℂ)*angular k a b c p q t)=
      ((factor P a b c:ℂ)*angular k a b c p q t)*(AdSContactThree.fullDensity (data h) x y w Z:ℂ) := by
    simp only [g,AdSContactThree.fullDensity,ha,hb,hc,Complex.ofReal_mul];ring
  simp_rw [pt];rw [integral_const_mul,integral_complex_ofReal,AdSContactThree.fullIntegral,Complex.ofReal_mul];ring

/-- Physical, normalized tree answer in the ordinary-quantization interior. This joins a
genuine round-harmonic integral to a genuine finite-position Witten diagram. -/
theorem normalized_three (P : ℝ) (k : ℕ) [NeZero k] {a b c : ℕ} (h : Admissible a b c)
    (p q t : ℂ × ℂ) {x y w : E3} (hxy : x≠y) (hyw : y≠w) (hxw : x≠w) :
    tree P k a b c p q t x y w =
      ((factor P a b c*AdSContactThree.contactCoefficient (data h)*position (data h) x y w:ℝ):ℂ)*
        angular k a b c p q t := by
  rw [tree_factor P k h,AdSContactThree.contact_three _ hxy hyw hxw,position]
  simp only [mul_assoc]

theorem flux_prefactor {k N : ℕ} {R ell : ℝ} (hk : 0<k) (hR : 0<R) (he : 0<ell)
    (flux : (6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N) :
    prefactor (R/2) (reducedNewton ell R k)=81/(2*π)*sqrt (2*(k:ℝ)*(N:ℝ)^3) := by
  have f:=m2_classical_coefficient hk hR he flux
  have hg:=(reducedNewton_pos he hR hk).ne'
  unfold prefactor;field_simp [hg,Real.pi_ne_zero] at f ⊢
  nlinarith [f]

/-- The angular probability measure already removes the lens volume; all residual N,k
dependence of unit two-point source normalization is P^(-1/2), where P is flux-determined. -/
theorem normalized_charge_scaling {P : ℝ} (hP : 0<P) (a b c : ℕ) :
    factor P a b c=(sqrt P)⁻¹*factor 1 a b c := by
  have sw (j : ℕ) : source P j=(sqrt P)⁻¹*source 1 j := by
    have eq : twoCoefficient P j=P*twoCoefficient 1 j := by unfold twoCoefficient;ring
    rw [source,eq,Real.sqrt_mul hP.le];unfold source;rw [mul_inv_rev,mul_comm]
  rw [factor,factor,sw a,sw b,sw c]
  have hs:=(sqrt_pos.mpr hP).ne'
  field_simp [hs];rw [sq_sqrt hP.le];ring


/-- Internal degree four, the first scalar entirely in the usual quantization. -/
def equalTwo : Admissible 2 2 2 := by constructor <;> decide

lemma norm_two : harmonicNorm 2 = 1/210 := by norm_num [harmonicNorm,Nat.factorial]
lemma kinetic_two : kinetic 2=28/3 := by norm_num [kinetic]
lemma vertex_two : gbar 2 2 2=1680 := by norm_num [gbar]
lemma leg_two : legC 2=(π^2)⁻¹ := by unfold legC;norm_num only [Nat.cast_ofNat];rw [kernelMass_two]

lemma halfGamma : Gamma (3/2:ℝ)=sqrt π/2 := by
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
lemma piThreeHalves : π^(3/2:ℝ)=π*sqrt π := by
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add Real.pi_pos,Real.rpow_one,←Real.sqrt_eq_rpow]

lemma D222 : AdSContactThree.contactCoefficient (data equalTwo)=π^2/4 := by
  have h : (data equalTwo).p=1 ∧ (data equalTwo).q=1 ∧ (data equalTwo).r=1 := by norm_num [data]
  obtain ⟨hp,hq,hr⟩:=h
  have hu : (data equalTwo).u=3/2 := by rw [AdSContactThree.Data.u,hp,hq,hr];norm_num
  obtain ⟨ha,hb,hc⟩:=dims equalTwo
  rw [AdSContactThree.contactCoefficient,hu,hp,hq,hr,ha,hb,hc,piThreeHalves,halfGamma]
  norm_num [Real.Gamma_nat_eq_factorial] <;> nlinarith [sq_sqrt Real.pi_pos.le]

lemma two_at_two (P : ℝ) : twoCoefficient P 2=2*P/(45*π^2) := by
  rw [twoCoefficient,kinetic_two,norm_two,leg_two];norm_num;ring

def stripped222 (P : ℝ) : ℝ :=
  factor P 2 2 2*AdSContactThree.contactCoefficient (data equalTwo)*(-1/1260)

lemma stripped222_value (P : ℝ) :
    stripped222 P= -(2*P*(source P 2)^3)/(3*π^4) := by
  rw [stripped222,factor,vertex_two,leg_two,D222];field_simp [Real.pi_ne_zero] <;> ring

theorem tree222 (P : ℝ) (k : ℕ) [NeZero k] {x y w : E3} (hxy : x≠y) (hyw : y≠w) (hxw : x≠w) :
    tree P k 2 2 2 (1,0) (1,1) (0,1) x y w=
      (stripped222 P:ℂ)*(position (data equalTwo) x y w:ℂ) := by
  rw [normalized_three P k equalTwo _ _ _ hxy hyw hxw,angular_222];push_cast [stripped222];ring

theorem unit_square_222 {P : ℝ} (hP : 0<P) : stripped222 P^2=10125/(2*π^2*P) := by
  have hw:=source_unit hP (j:=2) (by decide)
  rw [two_at_two] at hw
  have hw2 : (source P 2)^2=45*π^2/(2*P) := by
    apply (eq_div_iff (by positivity)).2
    field_simp [Real.pi_ne_zero] at hw; linarith
  rw [stripped222_value]
  rw [div_pow,neg_sq,mul_pow,mul_pow,←pow_mul,(by norm_num : 3*2=2*3),pow_mul,hw2]
  field_simp [Real.pi_ne_zero,hP.ne'] <;> ring

/-- Leading single-particle gravity prediction, with no CFT higher-OPE premise. -/
theorem flux_squared_222 {k N : ℕ} {R ell : ℝ} (hk : 0<k) (hN : 0<N) (hR : 0<R) (he : 0<ell)
    (flux : (6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N) :
    stripped222 (prefactor (R/2) (reducedNewton ell R k))^2=
      125/(π*sqrt (2*(k:ℝ)*(N:ℝ)^3)) := by
  rw [flux_prefactor hk hR he flux,unit_square_222 (by positivity)]
  have hS : 0<sqrt (2*(k:ℝ)*(N:ℝ)^3):=by positivity
  field_simp [Real.pi_ne_zero,hS.ne'] <;> ring

#print axioms normalized_three
#print axioms separated_response
#print axioms flux_squared_222
end
end AdS4CFT3.KKChiralThree

