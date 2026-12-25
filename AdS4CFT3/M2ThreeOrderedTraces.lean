import AdS4CFT3.M2OrderedMomentField
/-! # Ordered single- and multitraces as literal operator-valued matrix products at N=3 -/
namespace AdS4CFT3.M2ThreeOrderedTraces
noncomputable section
open Real MeasureTheory GaussianWickQuadratic M2MatrixWard M2OrderedWickProgram M2OrderedMomentField
open scoped BigOperators
variable {R:Type*} [CommRing R] [Algebra ℚ R]
abbrev Spin (R:Type*):=R×R
abbrev ColWord (R:Type*):=List (ColorSpin R)
abbrev Sites (R:Type*):=List (List (Spin R))
def readSpin (φ:R→ₐ[ℚ]ℝ) (p:Spin R):MesonPolarization.Spinor:=(φ p.1,φ p.2)
def literal (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (l:ColWord R):Op 3:=wop z (l.map (fieldOf φ.toRingHom))
def colorSum (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (l:List (ColWord R)):Op 3:=(l.map (literal φ z)).sum
def addColor (i j:Fin 3) (p:Spin R) (l:List (ColWord R)):List (ColWord R):=l.map (fun w=>⟨i,j,p⟩::w)
lemma add_entry (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (i j:Fin 3) (p:Spin R) (l:List (ColWord R)):
    colorSum φ z (addColor i j p l)=mat z (readSpin φ p) i j*colorSum φ z l:=by
  induction l with
  | nil=>simp [colorSum,addColor]
  | cons t l ih=>
    change literal φ z (⟨i,j,p⟩::t)+colorSum φ z (addColor i j p l)=_*(_+_)
    rw [ih,mul_add];rfl
def paths (i j:Fin 3):List (Spin R)→List (ColWord R)
| []=>if i=j then [[]] else []
| s::ss=>addColor i 0 s (paths 0 j ss)++addColor i 1 s (paths 1 j ss)++addColor i 2 s (paths 2 j ss)
def frame (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (p:List (Spin R)):Mat 3:=matWord z (p.map (readSpin φ))
lemma sum_append (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (p q:List (ColWord R)):colorSum φ z (p++q)=colorSum φ z p+colorSum φ z q:=by simp [colorSum]
theorem path_matrix (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (i j:Fin 3) (p:List (Spin R)):
    colorSum φ z (paths i j p)=frame φ z p i j:=by
  induction p generalizing i with
  | nil=>by_cases h:i=j <;>simp [paths,frame,colorSum,literal,wop,matWord,Matrix.one_apply,h]
  | cons t l ih=>
    change colorSum φ z (_++_++_)=(mat z (readSpin φ t)*frame φ z l) i j
    rw [sum_append,sum_append,add_entry,add_entry,add_entry,ih,ih,ih,Matrix.mul_apply,Fin.sum_univ_three]
def close (p:List (Spin R)):List (ColWord R):=paths 0 0 p++paths 1 1 p++paths 2 2 p
lemma path_trace (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (p:List (Spin R)):
    colorSum φ z (close p)=trWord z (p.map (readSpin φ)):=by
  rw [close,sum_append,sum_append,path_matrix,path_matrix,path_matrix,trWord,Matrix.trace,Fin.sum_univ_three];rfl
def joined (l r:List (ColWord R)):List (ColWord R):=l.flatMap (fun pre=>r.map (fun post=>pre++post))
lemma catWords (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (a b:ColWord R):literal φ z (a++b)=literal φ z a*literal φ z b:=by
  simp only [literal,List.map_append,wop_append]
lemma joined_sum (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (l r:List (ColWord R)):colorSum φ z (joined l r)=colorSum φ z l*colorSum φ z r:=by
  have pfn (a:ColWord R):colorSum φ z (r.map (fun b=>a++b))=literal φ z a*colorSum φ z r:=by
    induction r with
    | nil=>simp [colorSum]
    | cons x xs ih=>change literal φ z (a++x)+colorSum φ z (xs.map (fun b=>a++b))=literal φ z a*(literal φ z x+colorSum φ z xs);rw [catWords,ih,mul_add]
  induction l with
  | nil=>simp [joined,colorSum]
  | cons x xs ih=>change colorSum φ z (_++joined xs r)=(literal φ z x+colorSum φ z xs)*colorSum φ z r;rw [sum_append,pfn,ih,add_mul]
def allColors :Sites R→List (ColWord R)
| []=>[[]]
| p::ps=>joined (close p) (allColors ps)
def traceOp (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (p:Sites R):Op 3:=(p.map fun l=>trWord z (l.map (readSpin φ))).prod
theorem literal_traces (φ:R→ₐ[ℚ]ℝ) (z:Config 3) (p:Sites R):colorSum φ z (allColors p)=traceOp φ z p:=by
  induction p with
  | nil=>simp [allColors,colorSum,literal,wop,traceOp]
  | cons x xs ih=>change colorSum φ z (joined _ _)=_*_;rw [joined_sum,path_trace,ih];rfl
def bounded (φ:R→ₐ[ℚ]ℝ) (p:Sites R):BC 3:=((allColors p).map (fun w=>wordBC (w.map (fieldOf φ.toRingHom)))).sum
lemma bounded_at (φ:R→ₐ[ℚ]ℝ) (p:Sites R) (z:Config 3):
    ev z (bounded φ p)=vacuum (traceOp φ z p):=by
  rw [←literal_traces,bounded,colorSum,map_list_sum,map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum;apply List.map_congr_left;intro r _
  change ev z (wordBC _)=vacuum (literal φ z r);rw [ev_word,literal,vac_word]
def traceObserved (φ:R→ₐ[ℚ]ℝ) (p:Sites R):ℝ:=
    (∫x:Config 3,QuantumGas.minor 1 x*vacuum (traceOp φ (coord x) p))/den 3
def formalP {ι:Type*} (i:ι):Spin (Polar ι):=(MvPolynomial.X (i,0),MvPolynomial.X (i,1))
def traceTensor (p:Sites R):Period R:=((allColors p).map orderedTensor).sum
lemma render_sum (φ:R→ₐ[ℚ]ℝ) {ι:Type*} (l:List ι) (f:ι→Period R):
    render φ (l.map f).sum=(l.map fun t=>render φ (f t)).sum:=by
  induction l with | nil=>simp | cons t l ih=>simp [render_add,ih]
theorem all_traces (φ:R→ₐ[ℚ]ℝ) (p:Sites R):
    traceObserved φ p=render φ (traceTensor p)/(12*π*(π-3)):=by
  have h:traceObserved φ p=avg (bounded φ p):=by
    change (∫x:Config 3,QuantumGas.minor 1 x*vacuum (traceOp φ (coord x) p))/_=(∫x:Config 3,QuantumGas.minor 1 x*ev (coord x) (bounded φ p))/_
    simp_rw [bounded_at]
  rw [h,bounded,map_list_sum,List.map_map,traceTensor,render_sum]
  have sum (l:List (ColWord R)):
    (l.map (fun w=>avg (wordBC (w.map (fieldOf φ.toRingHom))))).sum=
    (l.map (fun w=>render φ (orderedTensor w))).sum/(12*π*(π-3)):=by
    induction l with
    | nil=>simp
    | cons t l ih=>simp only [List.map_cons,List.sum_cons];rw [←observed,all_ordered,ih,add_div]
  exact sum _
/-- Finite-rank microscopic integrated multitrace correlators at all temporal orderings.
No irrational spinors or working with a matrix abstractly alters the universal tensors. -/
theorem multitrace_tensor {ι:Type*} (p:List (List ι)) (f:ι→MesonPolarization.Spinor):
  traceObserved (R:=ℝ) (AlgHom.id ℚ ℝ) (p.map (fun l=>l.map f))=
    render (specialize f) (traceTensor (p.map fun l=>l.map formalP))/(12*π*(π-3)):=by
  rw [←all_traces]
  have h (z:Config 3):traceOp (AlgHom.id ℚ ℝ) z (p.map (fun l=>l.map f))=traceOp (specialize f) z (p.map (fun l=>l.map formalP)):=by
    unfold traceOp;simp only [List.map_map,Function.comp_def]
    have hw (l:List ι):l.map (fun i=>readSpin (AlgHom.id ℚ ℝ) (f i))=l.map (fun i=>readSpin (specialize f) (formalP i)):=by
      apply List.map_congr_left;intro i _;simp [readSpin,specialize,formalP]
    simp_rw [hw]
  unfold traceObserved;simp_rw [h]
#print axioms literal_traces
#print axioms all_traces
#print axioms multitrace_tensor
end
end AdS4CFT3.M2ThreeOrderedTraces
