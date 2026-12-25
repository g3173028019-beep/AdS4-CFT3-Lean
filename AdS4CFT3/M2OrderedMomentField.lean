import AdS4CFT3.M2OrderedWickProgram
import AdS4CFT3.M2RankThreeMomentField
/-! # Exact interacting rank-three time-ordered correlation tensors at all orders -/
namespace AdS4CFT3.M2OrderedMomentField
noncomputable section
open Real MeasureTheory GaussianWickQuadratic M2MatrixWard M2RankThreeMeasure M2OrderedGapMoments
open M2OrderedWickProgram M2RationalJets M2RankThreeIntegral M2RankThreeMixed M2OddGapFourier
open scoped BigOperators
variable {R:Type*} [CommRing R] [Algebra ℚ R]
abbrev Period (R:Type*):=R×R×R
/-- Integrating every basis term *before* substituting a polarization yields three
elements of the polarization ring, not adjustable real coefficients. -/
def score (b:Basis):Triple:=oriented b.a b.b b.c
def place (s:R) (p:Triple):Period R:=(s*algebraMap ℚ R p.1,s*algebraMap ℚ R p.2.1,s*algebraMap ℚ R p.2.2)
def codes :W R→Period R
| []=>0 | t::ts=>place t.1 (score t.2)+codes ts
def render (φ:R→ₐ[ℚ]ℝ) (t:Period R):ℝ:=φ t.1*π^2+φ t.2.1*π+φ t.2.2
@[simp] lemma render_zero (φ:R→ₐ[ℚ]ℝ):render φ 0=0:=by simp [render]
lemma render_add (φ:R→ₐ[ℚ]ℝ) (a b:Period R):render φ (a+b)=render φ a+render φ b:=by
  simp only [render,Prod.fst_add,Prod.snd_add,map_add];ring
lemma render_place (φ:R→ₐ[ℚ]ℝ) (r:R) (a:Triple):render φ (place r a)=φ r*realize a:=by
  simp [render,place,realize];ring
def density (φ:R→ₐ[ℚ]ℝ):W R→(ℝ×ℝ)→ℝ
| [],_=>0 | t::ts,p=>φ t.1*tuple t.2.a t.2.b t.2.c p+density φ ts p
lemma up (m:Mode) (u:ℝ):legM m u=g u*sph m u:=by
  rcases m with ⟨b,n⟩;cases b <;>simp [legM,sph,oddLeg,leg] <;>ring
lemma chart_density (φ:R→ₐ[ℚ]ℝ) (w:W R) (u v:ℝ):
    g u*g v*g (u+v)*evalW φ.toRingHom w u v=density φ w (u,v):=by
  induction w with
  | nil=>simp [evalW,density]
  | cons t l ih=>rw [evalW,mul_add,ih,density];simp only [basis,tuple,up,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom];ring
lemma density_int (φ:R→ₐ[ℚ]ℝ) (w:W R):Integrable (density φ w):=by
  induction w with
  | nil=>exact integrable_zero _ _ _
  | cons t l ih=>exact ((tri_int (intM t.2.a) (intM t.2.b) (contM t.2.c) (boundM t.2.c)).const_mul _).add ih
theorem all_integrals (φ:R→ₐ[ℚ]ℝ) (w:W R):(∫p:ℝ×ℝ,density φ w p)=render φ (codes w):=by
  induction w with
  | nil=>simp [density,codes]
  | cons t l ih=>
    change (∫p:ℝ×ℝ,φ t.1*tuple t.2.a t.2.b t.2.c p+density φ l p)=_
    have hi:Integrable (tuple t.2.a t.2.b t.2.c):=tri_int (intM _) (intM _) (contM _) (boundM _)
    rw [integral_add (hi.const_mul _) (density_int _ _),integral_const_mul,ih,codes,render_add,render_place]
    change φ t.1*val t.2.a t.2.b t.2.c+_=_
    rw [all_triangles];rfl
def orderedTensor (w:List (ColorSpin R)):Period R:=codes (orderedW w)
/-- Physical finite-N matrix expectation of any ordered string of elementary color fields.
The same coefficients specialize naturally to real or symbolic rational polarizations. -/
theorem all_ordered (φ:R→ₐ[ℚ]ℝ) (w:List (ColorSpin R)):
    observed (w.map (fieldOf φ.toRingHom))=render φ (orderedTensor w)/(12*π*(π-3)):=by
  let v:=fun u t:ℝ=>evalW φ.toRingHom (orderedW w) u t
  let B:=wordBC (w.map (fieldOf φ.toRingHom))
  let V:=fun x:Config 3=>B (coord x)
  have hm (u t s:ℝ):V (xyz u t s)=v u t:=by
    change ev (coord (xyz u t s)) (wordBC _) = _
    rw [ev_word];exact (microscopic _ _ _ _ _).symm
  have hi:=general_average V v (B.continuous.comp cont_coord) (gap_integrable B) hm
  change (∫x:Config 3,QuantumGas.minor 1 x*V x)/den 3=_
  rw [hi];dsimp only [v];simp_rw [chart_density]
  rw [all_integrals,gas_mass,integral_ggg]
  have h:pref≠0:=by unfold pref;positivity
  have hπ:π-3≠0:=by linarith [pi_gt_three]
  unfold orderedTensor;field_simp [h,pi_ne_zero,hπ];ring
def qEval:ℚ→ₐ[ℚ]ℝ:=Algebra.ofId _ _
theorem rational_words (w:List (ColorSpin ℚ)):
    observed (w.map (fieldOf qEval.toRingHom))=realize (orderedTensor w)/(12*π*(π-3)):=by
  rw [all_ordered];rfl
theorem rational_field (w:List (ColorSpin ℚ)):
    observed (w.map (fieldOf qEval.toRingHom))∈M2RankThreeMomentField.PiField:=by
  let K:=M2RankThreeMomentField.PiField
  have hp:π∈K:=IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have rat(q:ℚ):(q:ℝ)∈K:=K.algebraMap_mem q
  have mem(p:Triple):realize p∈K:=K.add_mem (K.add_mem (K.mul_mem (rat _) (K.pow_mem hp 2)) (K.mul_mem (rat _) hp)) (rat _)
  rw [rational_words];exact K.div_mem (mem _) (K.mul_mem (K.mul_mem (K.natCast_mem _) hp) (K.sub_mem hp (K.natCast_mem _)))
abbrev Polar (ι:Type*):=MvPolynomial (ι×Fin 2) ℚ
def universal {ι:Type*} (c:ι→Fin 3×Fin 3) (i:ι):ColorSpin (Polar ι):=⟨(c i).1,(c i).2,(MvPolynomial.X (i,0),MvPolynomial.X (i,1))⟩
def specialize {ι:Type*} (p:ι→MesonPolarization.Spinor):Polar ι→ₐ[ℚ]ℝ:=MvPolynomial.aeval (fun j=>if j.2=0 then (p j.1).1 else (p j.1).2)
theorem universal_tensor {ι:Type*} (c:ι→Fin 3×Fin 3) (l:List ι) (p:ι→MesonPolarization.Spinor):
    observed (l.map fun i=>field (p i) (c i))=
      render (specialize p) (orderedTensor (l.map (universal c)))/(12*π*(π-3)):=by
  rw [←all_ordered,List.map_map];congr 1;apply List.map_congr_left;intro i _
  change field (p i) (c i)=⟨_,_,(specialize p (MvPolynomial.X (i,0)),specialize p (MvPolynomial.X (i,1)))⟩
  simp [field,specialize,universal]
#print axioms universal_tensor
#print axioms all_ordered
#print axioms rational_field
end
end AdS4CFT3.M2OrderedMomentField
