import AdS4CFT3.CP2Hodge
import AdS4CFT3.D4GaugeEuler
import AdS4CFT3.DibaryonAdSModes
/-! Scalar-derived and primitive helicity branches of the D4 Maxwell–RR
system. A₀ and the longitudinal potential are retained when solving the
constraint. The residual longitudinal solution is precisely pure gauge.
This module proves each mode; completeness belongs to the form analysis. -/
noncomputable section
namespace AdS4CFT3.D4GaugeModes
open CP2OneForm D4GaugeEuler D4GaugeWZ ProjectiveBiform MvPolynomial Complex
def hodge (m:ℕ) (v:V):V:=(-4:ℂ) • (grad m (T v)+curl (S v))
theorem grad_smul (a:ℂ) (m:ℕ) (f:P):grad m (a • f)=a • grad m f:=by
 funext i;simp [grad,MvPolynomial.smul_eq_C_mul,pderiv_C_mul];ring
theorem curl_smul (a:ℂ) (f:P):curl (a • f)=a • curl f:=by
 funext i;fin_cases i <;> simp [curl,MvPolynomial.smul_eq_C_mul,pderiv_C_mul] <;> ring
theorem grad_zero (m:ℕ):grad m 0=0:=by funext i;simp [grad]
theorem curl_zero:curl 0=0:=by funext i;fin_cases i <;> simp [curl]
theorem neutral (m:ℕ) (f:harmonicBiforms 2 m m):
 hodge m (grad m f.val.val)=(4*(m:ℂ)*(m+2)) • grad m f.val.val:=by
 obtain ⟨T,S⟩:=scalar_singular m f
 have H: -((m:P)*(m+2))*f.val.val=(-(m:ℂ)*(m+2)) • f.val.val:=by simp only [MvPolynomial.smul_eq_C_mul,map_add,map_neg,map_mul,map_natCast,map_ofNat] <;> ring
 rw [hodge,T,S,H,grad_smul,curl_zero,add_zero,smul_smul];congr 1;ring
theorem primitive (j:ℕ) (g:harmonicBiforms 2 j (j+3)):
 hodge (j+1) (curl g.val.val)=(4*((j:ℂ)+2)*(j+3)) • curl g.val.val:=by
 obtain ⟨T,S⟩:=primitive_singular j g
 have H: -(((j:P)+2)*(j+3))*g.val.val=(-((j:ℂ)+2)*(j+3)) • g.val.val:=by simp only [MvPolynomial.smul_eq_C_mul,map_add,map_neg,map_mul,map_natCast,map_ofNat];ring
 rw [hodge,T,S,H,grad_zero,zero_add,curl_smul,smul_smul];congr 1;ring
/-- Λda=δ(Ja) in the real Kähler orthonormal frame.  This is a
first-jet identity for arbitrary spatial potentials, not an assumption
of transverse electric field. -/
theorem contraction_d (u:Fin 5→One):D4GaugeWZ.traceB (bField u)=
 -(∑i:Fin 4,D4GaugeWZ.rot (space (u i.succ)) i):=by
 simp [traceB,bField,d1,rot,space,Fin.sum_univ_succ];ring
def lScalar (m:ℕ):ℝ:=4*(m:ℝ)*(m+2)
def lPrimitive (j:ℕ):ℝ:=4*((j:ℝ)+2)*(j+3)
/-- Scalar-derived ansatz a=A df+B Jdf, a₀=φf, with exp(iωt).
Here δ df=λ f, δ Jdf=0 and J²=−1.  The first term is Gauss. -/
def scalarEqs (l ω:ℝ) (A B φ:ℂ):Prop:=
 let t:=I*(ω:ℂ)
 let X:=t*A-φ
 (l:ℂ)*(X+B)=0 ∧ 4*t*X+4*t*B=0 ∧ 4*t*(t*B)+(l:ℂ)*B-4*X=0
theorem gauss_reduced {l ω:ℝ} (hl:l≠0) (A B φ:ℂ):
 scalarEqs l ω A B φ ↔ φ=I*(ω:ℂ)*A+B ∧ ((l:ℂ)+4-4*(ω:ℂ)^2)*B=0:=by
 have c:(l:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hl
 have sq: I^2= -1:=Complex.I_sq
 constructor
 · rintro ⟨h,_,o⟩
   have x: I*(ω:ℂ)*A-φ+B=0:=(mul_eq_zero.mp h).resolve_left c
   refine ⟨by linear_combination -x,?_⟩
   change 4*(I*(ω:ℂ))*(I*ω*B)+(l:ℂ)*B-4*(I*ω*A-φ)=0 at o
   linear_combination o+4*x-4*(ω:ℂ)^2*B*sq
 · rintro ⟨rfl,h⟩;dsimp [scalarEqs]
   constructor
   · ring
   constructor
   · ring
   · linear_combination h+4*(ω:ℂ)^2*B*sq
theorem scalar_frequencies (m:ℕ) (hm:0<m) (ω:ℝ) (A B φ:ℂ) (hB:B≠0):
 scalarEqs (lScalar m) ω A B φ ↔ φ=I*(ω:ℂ)*A+B ∧ (ω=(m:ℝ)+1 ∨ ω= -((m:ℝ)+1)):=by
 have h:lScalar m≠0:=by unfold lScalar;positivity
 rw [gauss_reduced h,and_congr_right_iff];intro _
 rw [mul_eq_zero,or_iff_left hB]
 have Q: ((lScalar m:ℂ)+4-4*(ω:ℂ)^2)=((lScalar m+4-4*ω^2:ℝ):ℂ):=by push_cast;ring
 rw [Q,Complex.ofReal_eq_zero]
 have fac:lScalar m+4-4*ω^2=4*(((m:ℝ)+1)-ω)*(((m:ℝ)+1)+ω):=by unfold lScalar;ring
 rw [fac];constructor
 · intro e
   rcases mul_eq_zero.mp e with hs|hs
   · left;rcases mul_eq_zero.mp hs with hs|hs <;> linarith
   · right;linarith
 · rintro (rfl|rfl) <;> ring
theorem no_longitudinal_photon {l ω:ℝ} (h:l≠0) (A φ:ℂ):
 scalarEqs l ω A 0 φ ↔ φ=I*(ω:ℂ)*A:=by simp [gauss_reduced h]
/-- σ=−1 for (1,0) and +1 for (0,1), where J has eigenvalue σ i. -/
def helicityEq (j:ℕ) (σ ω:ℝ) (a:ℂ):Prop:=
 4*(I*(ω:ℂ))*(I*ω*a)+(lPrimitive j:ℂ)*a-4*((σ:ℂ)*I)*(I*ω*a)=0
theorem helicity_poly (j:ℕ) (σ ω:ℝ) {a:ℂ} (ha:a≠0):helicityEq j σ ω a ↔
 -ω^2+σ*ω+((j:ℝ)+2)*(j+3)=0:=by
 have E:4*(I*(ω:ℂ))*(I*ω*a)+(lPrimitive j:ℂ)*a-4*((σ:ℂ)*I)*(I*ω*a)=
   (4*((-ω^2+σ*ω+((j:ℝ)+2)*(j+3):ℝ):ℂ))*a:=by
  unfold lPrimitive;push_cast;linear_combination (4*(ω:ℂ)^2*a-4*(σ:ℂ)*ω*a)*Complex.I_sq
 rw [helicityEq,E];simp only [mul_eq_zero,show (4:ℂ)≠0 by norm_num,ha,or_false,false_or,Complex.ofReal_eq_zero]
theorem helicities (j:ℕ) (ω:ℝ) {a:ℂ} (ha:a≠0):
 (helicityEq j (-1) ω a ↔ ω=(j:ℝ)+2 ∨ ω= -((j:ℝ)+3)) ∧
 (helicityEq j 1 ω a ↔ ω=(j:ℝ)+3 ∨ ω= -((j:ℝ)+2)):=by
 rw [helicity_poly _ _ _ ha,helicity_poly _ _ _ ha]
 have fac (u v:ℝ): (u-ω)*(v+ω)=0↔ω=u ∨ ω= -v:=by
  rw [mul_eq_zero];constructor <;> rintro (e|e) <;> first | left;linarith | right;linarith
 constructor
 · rw [←fac ((j:ℝ)+2) (j+3)];congr 1;ring
 · rw [←fac ((j:ℝ)+3) (j+2)];congr 1;ring
end AdS4CFT3.D4GaugeModes
#print axioms AdS4CFT3.D4GaugeModes.neutral
#print axioms AdS4CFT3.D4GaugeModes.primitive
#print axioms AdS4CFT3.D4GaugeModes.scalar_frequencies
#print axioms AdS4CFT3.D4GaugeModes.helicities
