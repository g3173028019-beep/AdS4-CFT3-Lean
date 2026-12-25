import AdS4CFT3.M2AllRankGaussianQuadraticDeterminant
/-! # Every polarized connected quadratic-source cycle at arbitrary rank
The source derivative at a labeled site is the rank-one column K E_s
of the site's true Gaussian covariance. No planar limit or distinct
Cartan assumption is required. Multiplying any sequence of these source
insertions locks the *same* directed pair of matrix colors on its full
cycle. The exact word coefficient is the product of its ordered
symplectic propagators; contact repetitions are allowed and give zero
on a self-contracted null-polarized adjacent pair. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.M2AllRankOrdered
open Finset Matrix Oscillatory M2FIRankTwo.Ordered
variable {r N:ℕ}
abbrev AtSite:=Fin r
def pointSource (s:Fin r):Fin r→ℂ:=fun j=>if j=s then 1 else 0
def sourceColumn (K:Matrix (Fin r) (Fin r) ℂ)(s:Fin r):Matrix (Fin r) (Fin r) ℂ:=
  Matrix.of fun i j=>if j=s then K i s else 0

def sitePropagation (x:Vec N)(y:Fin r→Spinor)(p:Block N):Matrix (Fin r) (Fin r) ℂ:=
  Matrix.of fun i j=>kernel x y i j p.1 p.2

theorem source_really_a_column (x:Vec N)(y:Fin r→Spinor)(s:Fin r)(p:Block N):
    siteKernel x y (pointSource s) p=sourceColumn (sitePropagation x y p) s:=by
  ext i j;by_cases e:j=s <;>simp [siteKernel,sourceColumn,sitePropagation,pointSource,e]

def edgeWord (K:Matrix (Fin r) (Fin r) ℂ)(s:Fin r):List (Fin r)→ℂ
  | []=>1
  | t::ts=>K s t*edgeWord K t ts

def lastSite (s:Fin r):List (Fin r)→Fin r
  | []=>s
  | t::ts=>lastSite t ts

def columnWord (K:Matrix (Fin r) (Fin r) ℂ)(s:Fin r)(ts:List (Fin r)):Matrix (Fin r) (Fin r) ℂ:=
  ((s::ts).map (sourceColumn K)).prod

theorem actual_word_entry (K:Matrix (Fin r) (Fin r) ℂ)(s:Fin r)(ts:List (Fin r))(u v:Fin r):
    columnWord K s ts u v=if v=lastSite s ts then K u s*edgeWord K s ts else 0:=by
  induction ts generalizing s u v with
  | nil=>simp [columnWord,edgeWord,lastSite,sourceColumn]
  | cons t ts ih=>
    change (sourceColumn K s*columnWord K t ts) u v=_
    rw [Matrix.mul_apply,sum_eq_single s]
    · rw [ih];by_cases h:v=lastSite t ts <;>simp [sourceColumn,lastSite,edgeWord,h,mul_assoc]
    · intro k _ ne;simp [sourceColumn,ne]
    · simp

theorem actual_cyclic_word (K:Matrix (Fin r) (Fin r) ℂ)(s:Fin r)(ts:List (Fin r)):
    (columnWord K s ts).trace=K (lastSite s ts) s*edgeWord K s ts:=by
  rw [Matrix.trace,sum_eq_single (lastSite s ts)]
  · simp [Matrix.diag,actual_word_entry]
  · intro j _ ne;simp [Matrix.diag,actual_word_entry,ne]
  · simp

def markedQuadratic (x:Vec N)(y:Fin r→Spinor)(s:Fin r):Matrix (FieldColor N r) (FieldColor N r) ℂ:=
  coloredCovariance x y*sourceVertex N (pointSource s)

theorem marked_source_block (x:Vec N)(y:Fin r→Spinor)(s:Fin r):
    markedQuadratic x y s=Matrix.blockDiagonal (fun p:Block N=>sourceColumn (sitePropagation x y p) s):=by
  rw [markedQuadratic,actual_quadratic_source_matrix];congr 1;funext p;exact source_really_a_column _ _ _ _

theorem ordered_matrix_product (x:Vec N)(y:Fin r→Spinor)(ss:List (Fin r)):
    (ss.map (markedQuadratic x y)).prod=Matrix.blockDiagonal
      (fun p:Block N=>(ss.map (sourceColumn (sitePropagation x y p))).prod):=by
  induction ss with
  | nil=>simp only [List.map_nil,List.prod_nil];exact Matrix.blockDiagonal_one.symm
  | cons s ss ih=>
    simp only [List.map_cons,List.prod_cons,marked_source_block,ih,←Matrix.blockDiagonal_mul]

theorem full_gauge_polarized_cycle (x:Vec N)(y:Fin r→Spinor)(s:Fin r)(ts:List (Fin r)):
    (((s::ts).map (markedQuadratic x y)).prod).trace=
      ∑p:Block N,kernel x y (lastSite s ts) s p.1 p.2*edgeWord (sitePropagation x y p) s ts:=by
  rw [ordered_matrix_product,Matrix.trace_blockDiagonal];apply sum_congr rfl;intro p _
  exact actual_cyclic_word (sitePropagation x y p) s ts

theorem adjacent_equal_contact_zero (x:Vec N)(y:Fin r→Spinor)(s:Fin r)(ts:List (Fin r)):
    (((s::s::ts).map (markedQuadratic x y)).prod).trace=0:=by
  rw [full_gauge_polarized_cycle];simp [edgeWord,sitePropagation,kernel]

#print axioms actual_word_entry
#print axioms full_gauge_polarized_cycle
end AdS4CFT3.M2AllRankOrdered
