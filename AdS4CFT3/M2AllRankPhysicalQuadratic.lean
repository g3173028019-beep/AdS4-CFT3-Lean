import AdS4CFT3.M2AllRankOrderedColorLoops
/-! # The all-rank quadratic protected insertion, before integrating
Tr(X²) is a two-slot matrix trace, not a square of Tr X. Its two
Wick sewings with Tr(Y²) give a sum over *all* ordered pairs of color
eigenvalues. The free trace and traceless combinations are distinguished
explicitly, at fixed Cartan and without a planar approximation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset
open M2FIRankTwo (sech hyperbolic_unit)
variable {N:ℕ}
def pairGap (x:Fin N→ℝ)(p:Fin N×Fin N):ℝ:=(x p.1-x p.2)/2

theorem reverse_gap (x:Fin N→ℝ)(p:Fin N×Fin N):pairGap x p.swap= -pairGap x p:=by unfold pairGap;simp;ring

theorem balanced_contact (x:Fin N→ℝ)(a b:Fin N):
    forward x a b*forward x b a=sech (pairGap x (a,b))^2:=by
  have e:=hyperbolic_unit ((x a-x b)/2)
  simp only [forward,show (x b-x a)/2= -((x a-x b)/2) by ring,Real.tanh_neg]
  dsimp only [pairGap];nlinarith only [e]

def adjointPair (x:Fin N→ℝ)(a b c d:Fin N):ℝ:=
  if c=b∧d=a then forward x a b/2 else 0

def quadraticWick (x:Fin N→ℝ):ℝ:=
  ∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,
    (adjointPair x a b c d*adjointPair x b a d c+
     adjointPair x a b d c*adjointPair x b a c d)

theorem direct_sewing (x:Fin N→ℝ)(a b c d:Fin N):
    adjointPair x a b c d*adjointPair x b a d c=
      if c=b then (if d=a then (sech (pairGap x (a,b)))^2/4 else 0) else 0:=by
  unfold adjointPair
  by_cases h:c=b <;>by_cases k:d=a <;>simp [h,k]
  rw [←balanced_contact];ring

theorem quadratic_integrand (x:Fin N→ℝ):
    quadraticWick x=(∑p:Fin N×Fin N,(sech (pairGap x p))^2)/2:=by
  rw [quadraticWick,Fintype.sum_prod_type,Finset.sum_div]
  apply sum_congr rfl;intro a _;rw [Finset.sum_div]
  apply sum_congr rfl;intro b _
  simp_rw [direct_sewing]
  simp [sum_add_distrib,sum_ite_irrel,ite_and] <;>ring

/-- Neither center packet uses off-diagonal holonomy links. Their
projected covariance with a literal matrix unit is the normalized
diagonal Kronecker delta. -/
def traceToEntry (x:Fin N→ℝ)(c d:Fin N):ℝ:=∑a:Fin N,adjointPair x a a c d

theorem trace_to_entry (x:Fin N→ℝ)(c d:Fin N):
    traceToEntry x c d=if c=d then 1/2 else 0:=by
  unfold traceToEntry
  rw [Finset.sum_eq_single c]
  · by_cases eq:c=d <;>simp [adjointPair,eq,Ne.symm,neutral_contact]
  · intro a _ ne;simp [adjointPair,Ne.symm ne]
  · simp

def centerMixed (x:Fin N→ℝ):ℝ:=∑c:Fin N,∑d:Fin N,2*traceToEntry x c d*traceToEntry x d c
def centerSquare (x:Fin N→ℝ):ℝ:=2*(∑c:Fin N,traceToEntry x c c)^2

theorem true_center_pairings (x:Fin N→ℝ):centerMixed x=(N:ℝ)/2 ∧ centerSquare x=(N:ℝ)^2/2:=by
  constructor
  · unfold centerMixed;simp_rw [trace_to_entry]
    have one (c:Fin N): (∑d:Fin N,2*(if c=d then (1/2:ℝ) else 0)*(if d=c then (1/2:ℝ) else 0))=1/2:=by
      rw [sum_eq_single c];norm_num
      · intro d _ ne;simp [ne]
      · simp
    simp_rw [one];simp [nsmul_eq_mul];ring
  · unfold centerSquare;simp [trace_to_entry,nsmul_eq_mul];ring

def tracelessQuadraticWick (x:Fin N→ℝ):ℝ:=
  quadraticWick x-2*centerMixed x/(N:ℝ)+centerSquare x/(N:ℝ)^2

theorem separate_relative_quadratic (h:0<N)(x:Fin N→ℝ):
    tracelessQuadraticWick x=((∑p:Fin N×Fin N,(sech (pairGap x p))^2)-1)/2:=by
  rw [tracelessQuadraticWick,quadratic_integrand,(true_center_pairings x).1,(true_center_pairings x).2]
  have nz:(N:ℝ)≠0:=by exact_mod_cast h.ne'
  field_simp [nz];ring

#print axioms quadratic_integrand
#print axioms separate_relative_quadratic
end AdS4CFT3.M2AllRankOrdered
