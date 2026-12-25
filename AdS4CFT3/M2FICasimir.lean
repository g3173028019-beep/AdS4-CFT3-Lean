import AdS4CFT3.M2RealFIWard
import AdS4CFT3.M2CasimirObservable
/-! # All-rank, real-FI-deformed color Casimirs in the actual mirror trace
No localization Ward relation or central character is assumed. -/
namespace AdS4CFT3.M2FICasimir
noncomputable section
open Finset MeasureTheory M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2FramingWick M2ColorTestAlgebra M2NonabelianWard M2GaugeCovariants M2GaugeReduction M2CasimirTower M2RealFIWard
open scoped BigOperators
variable {n:ℕ}
def lam (ζ:ℝ):ℂ:= -1-2*(ζ:ℂ)*Complex.I
def phi (ζ:ℝ)(n:ℕ):E n→ₗ[ℝ]ℂ where
  toFun:=normalized ζ
  map_add' a b:=by simp [normalized,map_add,canonical_eq,mul_add,add_div]
  map_smul' r a:=by simp [normalized,map_smul,canonical_eq,mul_smul_comm,Complex.real_smul];ring
lemma one_phi (ζ:ℝ)(n:ℕ):phi ζ n 1=1:=normalized_unit ζ n
lemma nat_phi (ζ:ℝ)(n k:ℕ):phi ζ n (k:E n)=(k:ℂ):=by
  rw [show (k:E n)=k • (1:E n) by simp,map_nsmul,one_phi];simp
lemma int_mul_phi (ζ:ℝ)(k:ℤ)(s:E n):phi ζ n ((k:E n)*s)=(k:ℂ)*phi ζ n s:=by
  rw [show (k:E n)*s=k • s by simp [zsmul_eq_mul],map_zsmul,zsmul_eq_mul]
lemma rep_phi (ζ:ℝ){s t:E n}(h:rep s=rep t):phi ζ n s=phi ζ n t:=by
  change canonical _ (readout (rep s))/_=canonical _ (readout (rep t))/_;rw [h]
lemma ward (ζ:ℝ){B:Test n}(b:Cov B):phi ζ n (constraint B)=(lam ζ+1)*phi ζ n (tr B):=by
  rw [constraint_parts,map_add];simp only [tr,map_sum]
  change (∑i:Fin n,∑j:Fin n,normalized ζ (mu i j*B j i))+(∑i:Fin n,normalized ζ (B i i))=_
  rw [actual_FI ζ b];change lam ζ*(∑i,normalized ζ (B i i))+(∑i,normalized ζ (B i i))=(lam ζ+1)*(∑i,normalized ζ (B i i));ring
theorem spectator (ζ:ℝ){B:Test n}(b:Cov B)(s t:gauge n):
    phi ζ n ((s:E n)*constraint B*(t:E n))=(lam ζ+1)*phi ζ n ((s:E n)*tr B*(t:E n)):=by
  rw [rep_phi ζ (surround_rep s t B),ward ζ (surround_cov s t b)]
  simp only [surround,tr,Finset.mul_sum,Finset.sum_mul]
theorem number (ζ:ℝ)(s t:gauge n):phi ζ n ((s:E n)*(num n:E n)*(t:E n))=(n:ℂ)*lam ζ*phi ζ n ((s:E n)*(t:E n)):=by
  have h:=spectator ζ (cov_unit (n:=n)) s t
  have b:constraint (sing (1:E n))=(num n:E n)+(n:E n):=congrArg Subtype.val (body_eq n)
  have e:tr (sing (1:E n))=(n:E n):=by simp [tr,sing]
  have f:(s:E n)*(n:E n)*(t:E n)=n • ((s:E n)*(t:E n)):=by rw [(Nat.cast_commute n (s:E n)).symm.eq,mul_assoc,nsmul_eq_mul]
  rw [b,e,mul_add,add_mul,map_add,f,map_nsmul,nsmul_eq_mul] at h
  linear_combination h
#print axioms spectator
#print axioms number
def sand (ζ:ℝ)(s t:gauge n):gauge n→ₗ[ℝ]ℂ where
  toFun a:=phi ζ n ((s:E n)*(a:E n)*(t:E n))
  map_add' a b:=by simp [mul_add,add_mul]
  map_smul' r a:=by simp [mul_smul_comm,smul_mul_assoc]
lemma sand_rel (ζ:ℝ)(s t:gauge n){B:Test n}(b:Cov B):sand ζ s t (rel b)=(lam ζ+1)*sand ζ s t (traceInv B b):=spectator ζ b s t
lemma sand_num (ζ:ℝ)(s t a:gauge n):sand ζ s t (a*num n)=(n:ℂ)*lam ζ*sand ζ s t a:=by
  simpa [sand,mul_assoc] using number ζ (s*a) t
lemma sand_int (ζ:ℝ)(s t:gauge n)(k:ℤ)(a:gauge n):sand ζ s t ((k:gauge n)*a)=(k:ℂ)*sand ζ s t a:=by
  rw [show (k:gauge n)*a=k • a by simp [zsmul_eq_mul],map_zsmul,zsmul_eq_mul]
lemma sand_scalar (ζ:ℝ)(s t:gauge n)(k:ℕ):sand ζ s t (k:gauge n)=(k:ℂ)*sand ζ s t 1:=by
  rw [show (k:gauge n)=k • (1:gauge n) by simp,map_nsmul,nsmul_eq_mul]
lemma sand_rep (ζ:ℝ)(s t:gauge n){a b:gauge n}(h:rep (a:E n)=rep (b:E n)):sand ζ s t a=sand ζ s t b:=by
  apply rep_phi;simp only [map_mul,h]
lemma rawT (n m:ℕ):rep ((rel (cu n m):gauge n):E n)=rep (((T n (m+1)+S n m+T n m):gauge n):E n):=by
  change rep (constraint (U n m))=rep (tr (U n (m+1))+tr (V n m)+tr (U n m))
  have eq:AM n*U n m=U n (m+1):=(pow_succ' (AM n) m).symm
  rw [parts,eq,map_add,map_add,first_cross];simp [map_add]
lemma rawS (n m:ℕ):rep ((rel (cv n m):gauge n):E n)=
    rep (((S n (m+1)+S n m*num n+(kap n:gauge n)*S n m+S n m):gauge n):E n):=by
  change rep (constraint (V n m))=rep (tr (V n (m+1))+tr (V n m)*(num n:E n)+(kap n:E n)*tr (V n m)+tr (V n m))
  have eq:AM n*V n m=V n (m+1):=by change AM n*(AM n^m*FM n)=(AM n^(m+1))*FM n;rw [←Matrix.mul_assoc,←pow_succ']
  rw [parts,eq];simp only [map_add,map_mul,map_intCast,second_cross,jnum];abel
def ratio (c:ℂ)(n:ℕ):ℂ:=-(n-1:ℂ)*(c+2)
theorem recurrences (ζ:ℝ)(s t:gauge n)(m:ℕ):
    sand ζ s t (T n (m+1))=lam ζ*sand ζ s t (T n m)-sand ζ s t (S n m)∧
    sand ζ s t (S n (m+1))=ratio (lam ζ) n*sand ζ s t (S n m):=by
  have ht:=(sand_rel ζ s t (cu n m)).symm.trans (sand_rep ζ s t (rawT n m))
  have hs:=(sand_rel ζ s t (cv n m)).symm.trans (sand_rep ζ s t (rawS n m))
  change (lam ζ+1)*sand ζ s t (T n m)=_ at ht
  change (lam ζ+1)*sand ζ s t (S n m)=_ at hs
  simp only [map_add] at ht hs
  rw [sand_num,sand_int] at hs
  simp only [kap,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_natCast,Int.cast_one] at hs
  constructor
  · linear_combination -ht
  · unfold ratio;linear_combination -hs
def mixed (c:ℂ)(n m:ℕ):ℂ:=(n:ℂ)*c*(ratio c n)^m
def moment (c:ℂ)(n:ℕ):ℕ→ℂ|0=>n|m+1=>c*moment c n m-mixed c n m
/-- Insertion with arbitrary invariant spectators, stronger than bare vacuum moments. -/
theorem inserted (ζ:ℝ)(s t:gauge n)(m:ℕ):
    sand ζ s t (T n m)=moment (lam ζ) n m*sand ζ s t 1∧
    sand ζ s t (S n m)=mixed (lam ζ) n m*sand ζ s t 1:=by
  induction m with
  | zero=>
    rw [Tzero,Szero];constructor
    · exact sand_scalar ζ s t n
    · have h:=sand_num ζ s t (1:gauge n)
      simpa [mixed] using h
  | succ m ih=>
    have h:=recurrences ζ s t m
    rw [h.1,h.2,ih.1,ih.2];simp only [moment,mixed,pow_succ];constructor <;>ring
theorem measured (ζ:ℝ)(n m:ℕ):normalized ζ ((T n m):E n)=moment (lam ζ) n m:=by
  have h:=(inserted ζ (1:gauge n) 1 m).1
  simpa [sand,phi,normalized_unit] using h
theorem closed (c:ℂ)(n m:ℕ):(c-ratio c n)*moment c n m=
    (n:ℂ)*(c*(ratio c n)^m-ratio c n*c^m):=by
  induction m with
  | zero=>simp [moment];ring
  | succ m ih=>rw [moment];simp only [mixed,pow_succ];linear_combination c*ih
theorem quadratic (ζ:ℝ)(n:ℕ):moment (lam ζ) n 2= -(n:ℂ)*((n:ℂ)-1)*(1+4*(ζ:ℂ)^2):=by
  norm_num [moment,mixed,ratio,lam];ring_nf;simp [Complex.I_sq];ring
theorem cubic (ζ:ℝ)(n:ℕ):moment (lam ζ) n 3=
    (n:ℂ)*((n:ℂ)-1)*(1+4*(ζ:ℂ)^2)*((n:ℂ)-2*(ζ:ℂ)*Complex.I*((n:ℂ)-2)):=by
  have h:(lam ζ)*(lam ζ+2)=-(1+4*(ζ:ℂ)^2):=by unfold lam;ring_nf;simp [Complex.I_sq];ring
  have g:moment (lam ζ) n 3=(n:ℂ)*((n:ℂ)-1)*((lam ζ)*(lam ζ+2))*(lam ζ-((n:ℂ)-1)*(lam ζ+2)):=by norm_num [moment,mixed,ratio];ring
  rw [g,h];unfold lam;ring
#print axioms inserted
#print axioms closed
#print axioms quadratic
#print axioms cubic
/-- Actual original adjoint-only Bopp matrix insertion, with the FI phase in the original x coordinates. -/
theorem physical_tower (ζ:ℝ)(n m:ℕ):
    (∫x:Cfg n,MassGas.twist (-ζ) x*((QuantumGas.minor 1 x*
      M2MatrixWard.vacuum ((M2AllRankColor.mu (M2MatrixWard.coord x)^m).trace):ℝ):ℂ))/
      ((n.factorial:ℂ)*MassGas.partition 1 n (2*ζ))=moment (lam ζ) n m:=by
  have h:=measured ζ n m
  rw [normalized,partition_eq] at h
  have p(x:Cfg n):atPoint (M2AllRankMomentMap.half x) (val ((T n m):E n))=
    M2MatrixWard.vacuum ((M2AllRankColor.mu (M2MatrixWard.coord x)^m).trace):=by
    rw [←M2AllRankMomentMap.scale_coord,M2CasimirObservable.conditional]
  simpa only [canonical,p,show -2*ζ/2= -ζ by ring,show -(-2*ζ)=2*ζ by ring] using h
theorem resonant (ζ:ℝ)(n:ℕ):lam ζ=ratio (lam ζ) n ↔ n=2∧ζ=0:=by
  have d:lam ζ-ratio (lam ζ) n=((n:ℂ)-2)-2*(n:ℂ)*(ζ:ℂ)*Complex.I:=by unfold lam ratio;ring
  constructor
  · intro h
    rw [sub_eq_zero.mpr h] at d
    have re:=congrArg Complex.re d
    simp at re
    have hn:n=2:=by exact_mod_cast (by linarith : (n:ℝ)=2)
    subst n
    have im:=congrArg Complex.im d
    simp at im
    exact ⟨rfl,by linarith⟩
  · rintro ⟨rfl,rfl⟩;norm_num [lam,ratio]
/-- The apparent singularity of the geometric formula is precisely the zero-FI two-brane point. -/
theorem resonant_two (m:ℕ):moment (lam 0) 2 m=2*(1-(m:ℂ))*(-1:ℂ)^m:=by
  induction m with
  | zero=>norm_num [moment]
  | succ m ih=>rw [moment,ih];simp [mixed,ratio,lam,pow_succ];ring
#print axioms physical_tower
#print axioms resonant

end
end AdS4CFT3.M2FICasimir
