import AdS4CFT3.D4FluxRaritaHopfNullClifford

/-! # Equivariant right inverse of the Clifford trace in the nonorthogonal
Hopf basis.

Unlike in Cartesian coordinates, the inverse metric for the null basis
pairs + with - (and contributes 1/2). The right inverse must use this
dual direction, rather than erroneously reusing γ_i in the wedge.
The same rational factors 1/6 and -1/84 are derived from the actual
Clifford anticommutator and dual-basis sum. This gives surjectivity
before taking any lens-space charge sector. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaNullContraction
open D4FluxChiralRaritaTwoFormRank (Axis Pair expand expand_add expand_smul)
open D4FluxEightCliffordChiralRealization (S Ket)
open D4FluxRaritaHopfNullClifford

def C (c:Bool):(Pair→S)→ₗ[ℂ] (Axis→S) where
  toFun t b:=∑i,K c i (expand t i b)
  map_add' t u:=by funext b;simp only [expand_add,map_add,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' r t:=by
    funext b
    simp only [RingHom.id_apply,expand_smul,map_smul,Pi.smul_apply,Finset.smul_sum]
def M (c:Bool) (i:Axis):S→ₗ[ℂ] S:=(1/2:ℂ) • K c (dual i)
theorem dual_anti (c:Bool) (a b:Axis) (v:S):
    K c a (M (!c) b v)+M c b (K (!c) a v)=if a=b then (2:ℂ) • v else 0:=by
  have H:=anticommutator c a (dual b) v
  have E:dual b=dual a ↔a=b:=by
    constructor
    · intro h
      have e:=congrArg dual h
      simpa [dual_involutive] using e.symm
    · intro h;simp [h]
  rw [show (if dual b=dual a then (4:ℂ) else 0)=if a=b then 4 else 0 by simp [E]] at H
  change K c a ((1/2:ℂ) • K (!c) (dual b) v)+(1/2:ℂ) • K c (dual b) (K (!c) a v)=_
  rw [map_smul,←smul_add,H]
  by_cases h:a=b <;>simp [h,smul_smul]
  norm_num
theorem sum_pair (c:Bool) (v:S):
    (∑i,K c i (M (!c) i v))=(8:ℂ) • v:=by
  change (∑i,K c i ((1/2:ℂ) • K (!c) (dual i) v))=_
  simp_rw [map_smul]
  exact dual_sum c v
def wedge (c:Bool) (v:Axis→S):Pair→S:=
  fun ab=>M (!c) ab.1.1 (v ab.1.2)-M (!c) ab.1.2 (v ab.1.1)
theorem expanded_wedge (c:Bool) (v:Axis→S) (a b:Axis):
    expand (wedge c v) a b=M (!c) a (v b)-M (!c) b (v a):=by
  rcases lt_trichotomy a b with H|rfl|H
  · simp [expand,wedge,H]
  · simp [expand]
  · simp [expand,wedge,H,not_lt_of_ge (le_of_lt H),neg_sub]
def trace (c:Bool) (v:Axis→S):S:=∑a,K (!c) a (v a)
theorem C_wedge (c:Bool) (v:Axis→S) (b:Axis):
    C c (wedge c v) b=(6:ℂ) • v b+M c b (trace c v):=by
  classical
  have H (a:Axis):K c a (M (!c) b (v a))=
      (if a=b then (2:ℂ) • v a else 0)-M c b (K (!c) a (v a)):=by
    rw [←dual_anti c a b (v a)];abel
  change (∑a,K c a (expand (wedge c v) a b))=_
  simp only [expanded_wedge,map_sub,Finset.sum_sub_distrib,H]
  have D:(∑a:Axis,if a=b then (2:ℂ) • v a else 0)=(2:ℂ) • v b:=by simp
  rw [D,←map_sum,sum_pair]
  unfold trace
  module
def adjust (c:Bool) (v:Axis→S):Axis→S:=
  fun b=>(1/6:ℂ) • v b-(1/84:ℂ) • M c b (trace c v)
theorem trace_adjust (c:Bool) (v:Axis→S):
    trace c (adjust c v)=(1/14:ℂ) • trace c v:=by
  change (∑a,K (!c) a (adjust c v a))=_
  simp only [adjust,map_sub,map_smul,Finset.sum_sub_distrib,←Finset.smul_sum]
  rw [show (∑a,K (!c) a (v a))=trace c v by rfl]
  have E:(∑a,K (!c) a (M c a (trace c v)))=(8:ℂ) • trace c v:=by
    simpa only [Bool.not_not] using sum_pair (!c) (trace c v)
  rw [E]
  module
theorem right_inverse (c:Bool) (v:Axis→S):C c (wedge c (adjust c v))=v:=by
  funext b
  rw [C_wedge,trace_adjust,map_smul,adjust]
  module
theorem surj (c:Bool):Function.Surjective (C c):=
  fun v=>⟨wedge c (adjust c v),right_inverse c v⟩
end AdS4CFT3.D4FluxRaritaNullContraction
#print axioms AdS4CFT3.D4FluxRaritaNullContraction.right_inverse
