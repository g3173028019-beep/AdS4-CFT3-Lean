import AdS4CFT3.GaussianWickQuadratic
import AdS4CFT3.M2RankTwoTower
import Mathlib.LinearAlgebra.Matrix.Block
/-! # Microscopic nonextremal rank-two, level-one three-source generator
All equal-time self contractions vanish. The six entries for three distinct sites
are retained with their actual ordered off-diagonal colors. -/
namespace AdS4CFT3.M2RankTwoNonextremal
noncomputable section
open GaussianWickQuadratic M2PlanarGraph M2RankTwoMoments M2RankTwoTower M2RankTwoWick
open Finset Real Matrix
open scoped BigOperators
abbrev Tri := Fin 3
abbrev Node := Tri×Tri
abbrev Mat := Matrix Tri Tri ℝ
structure Data where
  t₀:ℝ
  t₁:ℝ
  t₂:ℝ
  a:ℝ
  b:ℝ
  c:ℝ

def ts (d:Data) : Tri→ℝ := ![d.t₀,d.t₁,d.t₂]
def dual : Tri→Tri := ![0,2,1]
def charge : Tri→ℝ := ![0,1,-1]
/-- The three forward flavor brackets are d.a,d.b,d.c; reversed entries carry the
appropriately oriented factor 1−h, rather than 1+h. -/
def off (d:Data) (h:ℝ) : Mat := !![0,(1+h)*d.a,(1+h)*d.b;
  (1-h)*d.a,0,(1+h)*d.c;(1-h)*d.b,(1-h)*d.c,0]
def V (d:Data) (h:ℝ) : Matrix Node Node ℝ := fun x y=>
  if y.2=dual x.2 then off d (charge x.2*h) x.1 y.1 else 0
def M (d:Data) : Matrix Node Node ℝ := fun x y=>
  if x.1=y.1 ∧ y.2=dual x.2 then ts d x.1 else 0
lemma off_flip (d:Data) (h:ℝ) (i j:Tri) : off d (-h) j i=off d h i j := by
  fin_cases i <;> fin_cases j <;> norm_num [off] <;> ring <;> simp
lemma Vsym (d:Data) (h:ℝ) : (V d h).IsSymm := by
  apply Matrix.ext;rintro ⟨i,f⟩ ⟨j,g⟩;change V d h (j,g) (i,f)=V d h (i,f) (j,g)
  fin_cases f <;> fin_cases g <;> norm_num [V,dual,charge]
  · simpa using off_flip d 0 i j
  · simpa using off_flip d h i j
  · simpa using off_flip d (-h) i j
lemma Msym (d:Data) : (M d).IsSymm := by
  apply Matrix.ext;rintro ⟨i,f⟩ ⟨j,g⟩;change M d (j,g) (i,f)=M d (i,f) (j,g)
  by_cases eq:i=j
  · subst j;fin_cases f <;> fin_cases g <;> simp [M,dual]
  · simp [M,eq,Ne.symm eq]
def Kmat (d:Data) (h:ℝ) : Mat := fun i j=>2*off d h i j*ts d j
theorem transfer_blocks (d:Data) (h:ℝ) :
    transfer (V d h) (M d)=Matrix.blockDiagonal (fun f=>Kmat d (charge f*h)) := by
  apply Matrix.ext;rintro ⟨i,f⟩ ⟨j,g⟩
  simp only [transfer,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal_apply',V,M,Kmat]
  have es (r:Tri) (q:Tri) : (if j=r ∧ g=dual q then ts d r else 0:ℝ)=(if r=j then (if g=dual q then ts d j else 0) else 0) := by split_ifs <;> grind
  fin_cases f <;> fin_cases g <;> simp [Fin.sum_univ_three,dual,charge,ite_and,mul_ite,ite_mul] <;> ring
def u (d:Data) := 4*(d.a^2*d.t₀*d.t₁+d.b^2*d.t₀*d.t₂+d.c^2*d.t₁*d.t₂)
def v (d:Data) := 16*d.a*d.b*d.c*d.t₀*d.t₁*d.t₂
def s (h:ℝ) := 1-h^2
lemma trace_K (d:Data) (h:ℝ) : (Kmat d h).trace=0 := by
  norm_num [Matrix.trace,Kmat,off,Fin.sum_univ_three]
lemma trace_K2 (d:Data) (h:ℝ) : (Kmat d h^2).trace=2*s h*u d := by
  norm_num [Matrix.trace,pow_two,Matrix.mul_apply,Kmat,off,ts,s,u,Fin.sum_univ_three];ring
lemma K_char (d:Data) (h:ℝ) : Kmat d h^3=(s h*u d) • Kmat d h+(s h*v d) • (1:Mat) := by
  apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ,Matrix.mul_apply,Matrix.smul_apply,Matrix.add_apply,Kmat,off,ts,s,u,v,Fin.sum_univ_three] <;> ring
lemma trace_K3 (d:Data) (h:ℝ) : (Kmat d h^3).trace=3*s h*v d := by
  rw [K_char,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,trace_K];simp;ring
lemma trace_step (d:Data) (h:ℝ) (n:ℕ) :
    (Kmat d h^(n+4)).trace=(s h*u d)*(Kmat d h^(n+2)).trace+(s h*v d)*(Kmat d h^(n+1)).trace := by
  rw [show n+4=(n+1)+3 by omega,pow_add,K_char,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,pow_succ (Kmat d h) (n+1),Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul];rfl
def physicalQ (d:Data) : P Node := ∑i:Tri,MvPolynomial.C (ts d i)*
  (MvPolynomial.X (i,(0:Tri))^2+2*MvPolynomial.X (i,(1:Tri))*MvPolynomial.X (i,(2:Tri)))
lemma physical_quad (d:Data) : quad (M d)=physicalQ d := by
  unfold quad M physicalQ
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp [dual,ts,pow_two] <;> ring


abbrev PS := PowerSeries ℝ
open PowerSeries
abbrev cx := PowerSeries.C (R:=ℝ)
abbrev xx : PS := PowerSeries.X
def invariant (d:Data) : PS := xx*(xx*(cx (u d)+xx*cx (v d)))
def invPrime (d:Data) : PS := xx*(cx (2*u d)+xx*cx (3*v d))
def resol (d:Data) (h:ℝ) : PS := PowerSeries.mk (fun n=>(Kmat d h^(n+1)).trace)
def F (d:Data) (h:ℝ) := gaussianSeries (V d h) (M d)
lemma invariant_prime (d:Data) : PowerSeries.derivative (invariant d)=invPrime d := by
  simp [invariant,invPrime,xx,cx,Derivation.leibniz,map_ofNat];ring
lemma Fzero (d:Data) (h:ℝ) : constantCoeff (F d h)=1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,F,gaussianSeries,coeff_mk,gen_zero]
lemma resol_coeff (d:Data) (h:ℝ) (n:ℕ) : PowerSeries.coeff n (resol d h)=(Kmat d h^(n+1)).trace := coeff_mk _ _
lemma trace_pieces (d:Data) (h:ℝ) : traceSeries (V d h) (M d)=resol d 0+resol d h+resol d (-h) := by
  ext n
  simp only [traceSeries,coeff_mk,map_add,resol_coeff,transfer_blocks,←Matrix.blockDiagonal_pow,Matrix.trace_blockDiagonal]
  simp [Fin.sum_univ_three,charge,Pi.pow_apply]
lemma resol_rec (d:Data) (h:ℝ) :
    resol d h=xx*(cx (2*s h*u d)+xx*(cx (3*s h*v d)+cx (s h*u d)*resol d h+xx*(cx (s h*v d)*resol d h))) := by
  ext n
  match n with
  | 0 => simp only [resol_coeff,Xzero,Nat.zero_add,pow_one,trace_K]
  | 1 =>
    rw [resol_coeff,Xsucc (n:=0),map_add,Xzero,add_zero];simp [cx,trace_K2]
  | 2 =>
    rw [resol_coeff,Xsucc (n:=1),map_add,Xsucc (n:=0),map_add,map_add,Xzero,coeff_C_mul,resol_coeff]
    simp [cx,coeff_C,trace_K3,trace_K]
  | n+3 =>
    rw [resol_coeff,Xsucc (n:=n+2),map_add,Xsucc (n:=n+1),map_add,map_add,
      coeff_C_mul,Xsucc (n:=n),coeff_C_mul,resol_coeff,resol_coeff]
    simp only [cx,coeff_C,ite_false,Nat.succ_ne_zero,zero_add]
    exact trace_step d h n
lemma block_resolvent (d:Data) (h:ℝ) :
    (1-cx (s h)*invariant d)*resol d h=cx (s h)*invPrime d := by
  have hh:=resol_rec d h
  simp only [cx,map_mul,map_ofNat] at hh ⊢
  unfold invariant invPrime; simp only [cx,map_mul,map_ofNat]
  linear_combination hh
lemma s_zero : s 0=1:=by norm_num [s]
lemma s_neg (h:ℝ) : s (-h)=s h:=by simp [s]
/-- Exact determinant identity for the actual nine-component quadratic Wick law.
The two directed complex off-diagonal blocks only agree after taking their traces. -/
theorem fixed_determinant (d:Data) (h:ℝ) :
    F d h^2*(1-invariant d)*(1-cx (s h)*invariant d)^2=1 := by
  have hw:=wick_quadratic_ode (V d h) (M d) (Vsym d h) (Msym d)
  rw [trace_pieces] at hw;change 2*PowerSeries.derivative (F d h)=(resol d 0+resol d h+resol d (-h))*F d h at hw
  have ha:=block_resolvent d 0;rw [s_zero,map_one,one_mul,one_mul] at ha
  have hb:=block_resolvent d h;have hc:=block_resolvent d (-h);rw [s_neg] at hc
  apply PowerSeries.derivative.ext
  · simp only [PowerSeries.derivative_one,map_sub,Derivation.leibniz,PowerSeries.derivative_pow,
      PowerSeries.derivative_C,smul_eq_mul,sub_zero,zero_mul,mul_zero,add_zero,zero_add,zero_sub,invariant_prime,
      Nat.reduceSub,pow_one,cx]
    linear_combination (F d h*(1-invariant d)*(1-cx (s h)*invariant d)^2)*hw+
      (F d h^2*(1-cx (s h)*invariant d)^2)*ha+
      (F d h^2*(1-invariant d)*(1-cx (s h)*invariant d))*hb+
      (F d h^2*(1-invariant d)*(1-cx (s h)*invariant d))*hc
  · simp [invariant,xx,Fzero]


def halfSeries : PS := PowerSeries.rescale (1/4:ℝ) seriesC
def geom (q:ℝ) : PS := PowerSeries.mk (fun i=>q^i)
def radial (q:ℝ) := halfSeries*geom q
lemma half_square : (1-xx)*halfSeries^2=1 := by
  have hh:=congrArg (PowerSeries.rescale (1/4:ℝ)) squaredC
  simp only [map_mul,map_sub,map_one,map_pow,map_ofNat,rescale_X] at hh
  have h4 : (4:PS)*cx (1/4)=1 := by rw [show (4:PS)=cx 4 from (map_ofNat cx 4).symm,←map_mul];norm_num
  simpa only [←mul_assoc,h4,one_mul,halfSeries] using hh
lemma geom_identity (q:ℝ) : (1-cx q*xx)*geom q=1 := by
  rw [sub_mul,one_mul,mul_assoc];ext n;cases n with
  | zero=>simp only [map_sub,coeff_C_mul,Xzero,geom,coeff_mk,coeff_zero_one,pow_zero,mul_zero,sub_zero]
  | succ n=>simp only [map_sub,coeff_C_mul,Xsucc,geom,coeff_mk,coeff_one,Nat.succ_ne_zero,ite_false,pow_succ];ring
lemma radial_square (q:ℝ) : radial q^2*(1-xx)*(1-cx q*xx)^2=1 := by
  calc
    _=((1-xx)*halfSeries^2)*((1-cx q*xx)*geom q)^2:=by unfold radial;ring
    _=_:=by rw [half_square,geom_identity];norm_num
lemma inv_const (d:Data) : constantCoeff (invariant d)=0 := by simp [invariant,xx]
def compose (d:Data) : PS→ₐ[ℝ]PS := PowerSeries.substAlgHom (R:=ℝ) (HasSubst.of_constantCoeff_zero' (inv_const d))
lemma comp_X (d:Data) : compose d xx=invariant d:=PowerSeries.substAlgHom_X _
lemma comp_C (d:Data) (x:ℝ) : compose d (cx x)=cx x := (compose d).commutes x
lemma comp_const (d:Data) (p:PS) : constantCoeff (compose d p)=constantCoeff p := by
  rw [compose,coe_substAlgHom,PowerSeries.constantCoeff_eq];simpa using PowerSeries.constantCoeff_subst_of_constantCoeff_zero (inv_const d) p
lemma rad_const (q:ℝ) : constantCoeff (radial q)=1 := by
  rw [radial,map_mul,←PowerSeries.coeff_zero_eq_constantCoeff_apply,←PowerSeries.coeff_zero_eq_constantCoeff_apply (geom q)]
  simp only [halfSeries,coeff_rescale,coeffC,cbin0,geom,coeff_mk,pow_zero,one_mul]
/-- The actual quadratic Wick function at each fixed spectral gap. -/
theorem fixed_generator (d:Data) (h:ℝ) : F d h=compose d (radial (s h)) := by
  have hr:=congrArg (compose d) (radial_square (s h))
  simp only [map_mul,map_pow,map_sub,map_one,comp_X,comp_C] at hr
  have hd : (1-invariant d)*(1-cx (s h)*invariant d)^2≠0 := by
    intro hh;apply_fun constantCoeff at hh;simp [inv_const] at hh
  have sq : F d h^2=compose d (radial (s h))^2 :=by
    apply mul_right_cancel₀ hd
    simpa only [←mul_assoc] using (fixed_determinant d h).trans hr.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with hh|hh
  · exact hh
  · apply_fun constantCoeff at hh;rw [Fzero,map_neg,comp_const,rad_const] at hh;norm_num at hh
lemma finite_comp (d:Data) (p:PS) (n:ℕ) :
    PowerSeries.coeff n (compose d p)=∑m∈range (n+1),PowerSeries.coeff m p * PowerSeries.coeff n (invariant d^m) := by
  rw [compose,coe_substAlgHom]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' (inv_const d))]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro m hm;by_contra hn;have hnm:n<m:=by simpa using hn
  have hd:xx∣invariant d:=⟨_,rfl⟩
  have hz:=PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hd m) n hnm
  exact hm (by simp [hz])
lemma radial_coeff (q:ℝ) (m:ℕ) : PowerSeries.coeff m (radial q)=
    ∑l∈range (m+1),cbin (m-l)/4^(m-l)*q^l := by
  rw [radial,mul_comm,PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>PowerSeries.coeff a (geom q)*PowerSeries.coeff b halfSeries)]
  apply sum_congr rfl;intro l _
  simp [geom,halfSeries,coeff_rescale,coeffC,div_pow];ring


open MeasureTheory
def integrably (f:ℝ→ℝ) := Integrable (fun z:ℝ×ℝ=>density z*f (H (z.1-z.2)))
lemma gap_eq (n:ℕ) (z:ℝ×ℝ) : density z*s (H (z.1-z.2))^n=integrand n z := by
  unfold integrand s;rw [show 1-H (z.1-z.2)^2=K (z.1-z.2)^2 by linarith [pit (z.1-z.2)],pow_mul]
lemma gap_int (n:ℕ) : integrably (fun h=>s h^n) := by unfold integrably;simp_rw [gap_eq];exact integrand_int n
lemma gap_avg (n:ℕ) : M2RankTwoWick.average (fun h=>s h^n)=cbin n/(4^n*(2*(n:ℝ)+1)) := by
  unfold M2RankTwoWick.average;simp_rw [gap_eq];exact normalized_moment n
lemma average_sum {α:Type*} (I:Finset α) (a:α→ℝ) (f:α→ℝ→ℝ) (hf:∀i∈I,integrably (f i)) :
    integrably (fun h=>∑i∈I,a i*f i h) ∧ M2RankTwoWick.average (fun h=>∑i∈I,a i*f i h)=
      ∑ i∈I,a i*M2RankTwoWick.average (f i) := by
  have eq (z:ℝ×ℝ):density z*(∑i∈I,a i*f i (H (z.1-z.2)))=∑i∈I,a i*(density z*f i (H (z.1-z.2))) := by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  constructor
  · unfold integrably;simp_rw [eq];exact integrable_finsetSum _ (fun i hi=>(hf i hi).const_mul _)
  · unfold M2RankTwoWick.average;simp_rw [eq]
    rw [integral_finsetSum _ (fun i hi=>(hf i hi).const_mul _),sum_div]
    simp_rw [integral_const_mul,mul_div_assoc]
def universal (m:ℕ) :ℝ:=4^m*(m.factorial:ℝ)^2/((2*m+1).factorial:ℝ)
theorem radial_averaged (m:ℕ) :
    integrably (fun h=>PowerSeries.coeff m (radial (s h))) ∧
    M2RankTwoWick.average (fun h=>PowerSeries.coeff m (radial (s h)))=universal m := by
  simp_rw [radial_coeff]
  have hh:=average_sum (range (m+1)) (fun l=>cbin (m-l)/4^(m-l)) (fun l h=>s h^l) (fun l _=>gap_int l)
  refine ⟨hh.1,hh.2.trans ?_⟩;simp_rw [gap_avg]
  calc
    _=1/(4:ℝ)^m*PowerSeries.coeff m seriesL := by
      rw [seriesL,mul_comm seriesC,PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b=>PowerSeries.coeff a seriesD*PowerSeries.coeff b seriesC),mul_sum]
      apply sum_congr rfl;intro l hl;rw [coeffD,coeffC]
      have le:l≤m:=by simpa using mem_range.mp hl
      have hp:(4:ℝ)^m=4^(m-l)*4^l:=by rw [←pow_add,Nat.sub_add_cancel le]
      rw [hp];field_simp <;> ring
    _=_:=by rw [conv_formula];unfold universal
            rw [show (16:ℝ)=(4:ℝ)*4 by norm_num,mul_pow];field_simp <;> ring
def theoretical : PS := PowerSeries.mk universal
def actual (d:Data) : PS := PowerSeries.mk (fun n=>M2RankTwoWick.average (fun h=>PowerSeries.coeff n (F d h)))
/-- All ordered, nonextremal and extremal correlators of arbitrary powers of the three
relative stress bottom insertions are encoded simultaneously. U retains the three independent
sources and true flavor brackets; no (2jᵢ)! or rank limits are hidden in the exponential source. -/
theorem exact_three_generator (d:Data) : actual d=compose d theoretical := by
  ext n;rw [actual,coeff_mk,finite_comp];simp only [theoretical,coeff_mk]
  have eq (h:ℝ):PowerSeries.coeff n (F d h)=∑ m∈range (n+1),
      PowerSeries.coeff n (invariant d^m)*PowerSeries.coeff m (radial (s h)) := by
    rw [fixed_generator,finite_comp];apply sum_congr rfl;intro m _;ring
  simp_rw [eq];rw [(average_sum _ _ _ (fun m _=>(radial_averaged m).1)).2]
  simp_rw [(radial_averaged _).2];apply sum_congr rfl;intro m _;ring
#print axioms fixed_generator
#print axioms exact_three_generator

end
end AdS4CFT3.M2RankTwoNonextremal
