import AdS4CFT3.M2FIRankTwoOrderedAverage
/-! # Every ordered Wick graph of complex polarizations at finite rank two
Sites are linearly ordered along the topological circle; all slots of a
matrix trace lie at one site. A perfect matching contracts reversed
matrix indices with the ordered covariance (1±h)/2, multiplied by the
flavor bracket. Equal-site null self-contractions vanish. A Weyl
color reversal sends h to −h and hence all closed multitraces produce
even polynomials, including nonextremal, disconnected and nonplanar
sewings. No reality or positivity for arbitrary polarizations is used.
The standard localized Gaussian contraction rule is the QFT input. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo.Ordered
open Finset Polynomial M2FIRankTwoColorFlow

structure TraceNetwork (r n:ℕ) where
  site:Fin n→Fin r
  loop:Equiv.Perm (Fin n)
  localCycle:∀i,site (loop i)=site i

abbrev Spinor:=Prod ℂ ℂ
def flavor (u v:Spinor):ℂ:=u.1*v.2-u.2*v.1
def PairingCondition {n:ℕ}(m:Equiv.Perm (Fin n)):Prop:=(∀i,m (m i)=i)∧∀i,m i≠i
abbrev Sewing (n:ℕ):={m:Equiv.Perm (Fin n)//PairingCondition m}
def leaders {n:ℕ}(m:Sewing n):Finset (Fin n):=univ.filter (fun i=>i<m.val i)
def reflected {n:ℕ}:Word n≃Word n where
  toFun u:=fun i=>!(u i)
  invFun u:=fun i=>!(u i)
  left_inv u:=by funext i;simp
  right_inv u:=by funext i;simp

theorem exactly_one_end {n:ℕ}(m:Sewing n)(i:Fin n):
    (i∈leaders m ↔ m.val i∉leaders m) ∧ (i∈leaders m ∨ m.val i∈leaders m):=by
  have h:=m.property.2 i
  simp only [leaders,mem_filter,mem_univ,true_and,m.property.1]
  constructor <;>omega

def edgePolynomial (a b:Bool):Kernel:=if a=b then 1 else if a=false then 1+X else 1-X
theorem edge_at_gap (h:ℝ)(a b:Bool):(edgePolynomial a b).eval (h:ℂ)=(oriented h a b:ℂ):=by
  cases a <;>cases b <;>simp [edgePolynomial,oriented]

theorem edge_at_reflection (h:ℂ)(a b:Bool):
    (edgePolynomial a b).eval (-h)=(edgePolynomial (!a) (!b)).eval h:=by
  cases a <;>cases b <;>simp [edgePolynomial] <;>ring

def polarized {r:ℕ}(y:Fin r→Spinor)(i j:Fin r)(a b:Bool):Kernel:=
  if i < j then C (flavor (y i) (y j)/2)*edgePolynomial a b
  else if j < i then C (flavor (y j) (y i)/2)*edgePolynomial b a else 0

def covariance {r:ℕ}(y:Fin r→Spinor)(i j:Fin r)(a b:Bool)(h:ℝ):ℂ:=
  if i < j then flavor (y i) (y j)/2*(oriented h a b:ℂ)
  else if j < i then flavor (y j) (y i)/2*(oriented h b a:ℂ) else 0

theorem covariance_as_polynomial {r:ℕ}(y:Fin r→Spinor)(i j:Fin r)(a b:Bool)(h:ℝ):
    (polarized y i j a b).eval (h:ℂ)=covariance y i j a b h:=by
  unfold polarized covariance;split_ifs <;>simp [edge_at_gap]

theorem same_site_removed {r:ℕ}(y:Fin r→Spinor)(i:Fin r)(a b:Bool)(h:ℝ):
    covariance y i i a b h=0:=by simp [covariance]

theorem edge_order_does_not_matter {r:ℕ}(y:Fin r→Spinor)(i j:Fin r)(a b:Bool):
    polarized y i j a b=polarized y j i b a:=by
  unfold polarized;split_ifs <;>first|rfl|omega

theorem reflect_polarized {r:ℕ}(y:Fin r→Spinor)(i j:Fin r)(a b:Bool)(h:ℂ):
    (polarized y i j a b).eval (-h)=(polarized y i j (!a) (!b)).eval h:=by
  unfold polarized;split_ifs <;>simp [edge_at_reflection]

def compatible {r n:ℕ}(S:TraceNetwork r n)(u:Word n)(i j:Fin n):Prop:=
  u i=u (S.loop j)∧u (S.loop i)=u j

theorem complement_compatible {r n:ℕ}(S:TraceNetwork r n)(u:Word n)(i j:Fin n):
    compatible S (reflected u) i j ↔ compatible S u i j:=by simp [compatible,reflected]

def polynomialContact {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(u:Word n)(i j:Fin n):Kernel:=
  if compatible S u i j then polarized y (S.site i) (S.site j) (u i) (u (S.loop i)) else 0

def orderedContact {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(u:Word n)(i j:Fin n)(h:ℝ):ℂ:=
  if compatible S u i j then covariance y (S.site i) (S.site j) (u i) (u (S.loop i)) h else 0

theorem contact_is_covariance {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(u:Word n)(i j:Fin n)(h:ℝ):
    (polynomialContact S y u i j).eval (h:ℂ)=orderedContact S y u i j h:=by
  unfold polynomialContact orderedContact;split_ifs <;>simp [covariance_as_polynomial]

theorem reflect_color_contact {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(u:Word n)(i j:Fin n)(h:ℂ):
    (polynomialContact S y u i j).eval (-h)=(polynomialContact S y (reflected u) i j).eval h:=by
  unfold polynomialContact;rw [show compatible S (reflected u) i j=compatible S u i j from propext (complement_compatible _ _ _ _)]
  split_ifs;exact reflect_polarized _ _ _ _ _ _;simp

def graph {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(m:Sewing n)(u:Word n):Kernel:=
  ∏i∈leaders m,polynomialContact S y u i (m.val i)

def fullKernel {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor):Kernel:=
  ∑m:Sewing n,∑u:Word n,graph S y m u

def fixedWick {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(h:ℝ):ℂ:=
  ∑m:Sewing n,∑u:Word n,∏i∈leaders m,orderedContact S y u i (m.val i) h

theorem read_fixed_Wick {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(h:ℝ):
    (fullKernel S y).eval (h:ℂ)=fixedWick S y h:=by
  simp only [fullKernel,fixedWick,graph,Polynomial.eval_finsetSum,Polynomial.eval_prod,contact_is_covariance]

theorem reflect_closed_graph {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(m:Sewing n)(u:Word n)(h:ℂ):
    (graph S y m u).eval (-h)=(graph S y m (reflected u)).eval h:=by
  simp only [graph,Polynomial.eval_prod,reflect_color_contact]

theorem Weyl_even {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(h:ℂ):
    (fullKernel S y).eval (-h)=(fullKernel S y).eval h:=by
  simp only [fullKernel,Polynomial.eval_finsetSum,reflect_closed_graph]
  apply sum_congr rfl;intro m _
  exact Equiv.sum_comp reflected (fun u:Word n=>(graph S y m u).eval h)

/-- All sites and all finite slot counts, including odd-degree vanishing
by absence of perfect matchings; rank N=2, level k=1 only. -/
theorem all_ordered_closed_sources {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(ζ:ℝ):
    complexReadout ζ (fun t=>fixedWick S y (Real.tanh t))=gapReadout ζ (fullKernel S y):=by
  simp_rw [←read_fixed_Wick];exact integrate_ordered_kernel ζ _ (Weyl_even _ _)

#print axioms Weyl_even
#print axioms all_ordered_closed_sources
end AdS4CFT3.M2FIRankTwo.Ordered
