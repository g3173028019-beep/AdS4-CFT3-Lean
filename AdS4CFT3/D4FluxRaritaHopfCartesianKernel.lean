import AdS4CFT3.D4FluxRaritaHopfBasisTransform
import AdS4CFT3.D4FluxRaritaHopfSectorKernel

/-! # Cartesian realization of the Hopf-eigenbasis Clifford kernel

The null-basis coordinate tensor transforms by U on both vector
indices. The exact Clifford trace intertwines this transform with
U on the surviving vector index. Since the tensor transform is
injective and preserves skewness, every charge-restricted null
kernel corresponds to genuine Cartesian gamma-traceless ambient
two-form coefficients. Both coordinate indices are transformed;
transforming the spinor coefficient alone would not be correct. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfCartesianKernel
open D4FluxChiralRaritaTwoFormRank (Axis Pair expand)
open D4FluxEightCliffordChiralRealization (S Ket G gamma)
open D4FluxRaritaHopfNullClifford
open D4FluxRaritaHopfBasisTransform
open D4FluxRaritaNullContraction (C)
open D4FluxRaritaHopfSectorKernel

theorem K_columns (c:Bool) (i:Axis) (v:S):
    K c i v=∑a,U a i • G c a v:=by
  rw [cartesian]
  simp only [U,add_smul,Finset.sum_add_distrib]
  have a:(∑j:Axis,(realEntry j i:ℂ) • G c j v)=G c (even i) v:=by
    simp [realEntry,apply_ite Int.cast,ite_smul,Finset.sum_ite_eq']
  have b:(∑j:Axis,((imagEntry j i:ℂ)*Complex.I) • G c j v)=
      ((vectorWeight i:ℂ)*Complex.I) • G c (odd i) v:=by
    rw [Finset.sum_eq_single (odd i)]
    · simp [imagEntry]
    · intro j _ h;simp [imagEntry,h]
    · simp
  rw [a,b]
theorem expand_skew (t:Pair→S) (a b:Axis):expand t a b= -expand t b a:=by
  rcases lt_trichotomy a b with H|rfl|H
  · simp [expand,H,not_lt_of_ge (le_of_lt H)]
  · simp [expand]
  · simp [expand,H,not_lt_of_ge (le_of_lt H)]
theorem tensor_trace (c:Bool) (t:Axis→Axis→S) (b:Axis):
    (∑a,G c a (tensor t a b))=∑j,U b j • (∑i,K c i (t i j)):=by
  calc
    _=∑a:Axis,∑i:Axis,∑j:Axis,(U a i*U b j) • G c a (t i j):=by
       simp only [tensor,map_sum,map_smul,Finset.smul_sum,smul_smul]
    _=∑i:Axis,∑a:Axis,∑j:Axis,(U a i*U b j) • G c a (t i j):=Finset.sum_comm
    _=∑i:Axis,∑j:Axis,∑a:Axis,(U a i*U b j) • G c a (t i j):=by
       apply Finset.sum_congr rfl;intro i _;exact Finset.sum_comm
    _=∑i:Axis,∑j:Axis,U b j • K c i (t i j):=by
       apply Finset.sum_congr rfl;intro i _
       apply Finset.sum_congr rfl;intro j _
       rw [K_columns,Finset.smul_sum]
       apply Finset.sum_congr rfl;intro a _
       rw [smul_smul,mul_comm]
    _=_:=by rw [Finset.sum_comm];simp only [Finset.smul_sum]

def pack (t:Pair→S):Pair→S:=fun ab=>tensor (expand t) ab.1.1 ab.1.2
theorem expand_pack (t:Pair→S) (a b:Axis):expand (pack t) a b=tensor (expand t) a b:=by
  have H:=tensor_skew (expand t) (expand_skew t)
  rcases lt_trichotomy a b with h|rfl|h
  · simp [expand,pack,h]
  · have E:(2:ℂ) • tensor (expand t) a a=0:=by
      rw [two_smul];exact eq_neg_iff_add_eq_zero.mp (H a a)
    have Z: tensor (expand t) a a=0:=(smul_eq_zero.mp E).resolve_left (by norm_num)
    simp [expand,Z]
  · simp [expand,pack,h,not_lt_of_ge (le_of_lt h),←H a b]
theorem pack_inj:Function.Injective pack:=by
  intro t u H
  have D:expand t=expand u:=by
    apply tensor_injective
    funext a b
    rw [←expand_pack,←expand_pack,H]
  funext ab
  have e:=congrFun (congrFun D ab.1.1) ab.1.2
  simpa [expand,ab.2] using e
theorem cartesian_trace (c:Bool) (t:Pair→S) (ht:C c t=0):
    D4FluxChiralRaritaTwoFormRank.contraction (gamma c) (pack t)=0:=by
  funext b
  change (∑a,G c a (expand (pack t) a b))=0
  simp only [expand_pack,tensor_trace]
  have H (j:Axis):(∑i,K c i (expand t i j))=0:=congrFun ht j
  simp only [H,smul_zero,Finset.sum_const_zero]

variable (P:ℤ→Prop) [DecidablePred P]
theorem extend_mask (c:Bool) (t:Input P c→ℂ):
    maskT P c (extendT P c t)=extendT P c t:=by
  funext ab b
  by_cases h:P (sourceWeight c (ab,b)) <;>simp [maskT,extendT,h]
theorem actual_restricted (c:Bool) (u:LinearMap.ker (reduced P c)):
    C c (extendT P c u.1)=0:=by
  have E:reduced P c u.1=0:=u.2
  have H:=C_mask P c (extendT P c u.1)
  rw [extend_mask] at H
  funext a b
  have h:=congrFun (congrFun H a) b
  change C c (extendT P c u.1) a b=
    if P (targetWeight c (a,b)) then C c (extendT P c u.1) a b else 0 at h
  by_cases J:P (targetWeight c (a,b))
  · exact congrFun E ⟨(a,b),J⟩
  · simpa [J] using h
theorem restricted_to_actual (c:Bool) (u:LinearMap.ker (reduced P c)):
    D4FluxChiralRaritaTwoFormRank.contraction (gamma c) (pack (extendT P c u.1))=0:=
  cartesian_trace c _ (actual_restricted P c u)
theorem restricted_injective (c:Bool):
    Function.Injective (fun u:LinearMap.ker (reduced P c)=>pack (extendT P c u.1)):=by
  intro u v H
  have E:=pack_inj H
  apply Subtype.ext
  funext ab
  have Q:=congrFun (congrFun E ab.1.1) ab.1.2
  simpa [extendT,ab.2] using Q
end AdS4CFT3.D4FluxRaritaHopfCartesianKernel
#print axioms AdS4CFT3.D4FluxRaritaHopfCartesianKernel.restricted_to_actual
#print axioms AdS4CFT3.D4FluxRaritaHopfCartesianKernel.restricted_injective
