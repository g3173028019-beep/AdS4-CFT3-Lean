import AdS4CFT3.EdgeVirialGrand
/-! # Independence of a tagged collision from every test away from its endpoints
All bounds are for the product reference law of the original scaled
one-body occupation, not under an assumed Poisson gas. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Birthday
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter Edge.Virial
open scoped Topology
def E {n:ℕ}(T:ℝ)(F:Vec n→ℝ):=W T F/U T^n
def chance(k a T:ℝ):=lost k a T/U T^2
def bound(k a T:ℝ):=cutoff k a T/U T
lemma U_pos {T:ℝ}(hT:1≤T):0<U T:=by simpa only [one_shape] using (Grand.shape_pos (k:=1) (by decide) 1 hT 0)
lemma site_insert {n:ℕ}(i:Fin (n+1))(T v:ℝ)(y:Vec n):
    sites T (i.insertNth v y)=soft T v*sites T y:=by rw [sites,Fin.prod_univ_succAbove _ i];simp [sites]
lemma independent_one {n:ℕ}(i:Fin (n+1))(T:ℝ)(f:ℝ→ℝ)(G:Vec n→ℝ):
    W T (fun x:Vec (n+1)=>f (x i)*G (i.removeNth x))=(∫v:ℝ,soft T v*f v)*W T G:=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
  let H(x:Vec (n+1)):=sites T x*(f (x i)*G (i.removeNth x))
  have hp:=MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i)
  have he(p:ℝ×Vec n):H (e.symm p)=(soft T p.1*f p.1)*(sites T p.2*G p.2):=by
    change sites T (i.insertNth (α:=fun _=>ℝ) p.1 p.2)*(f ((i.insertNth (α:=fun _=>ℝ) p.1 p.2) i)*G (i.removeNth (i.insertNth (α:=fun _=>ℝ) p.1 p.2)))=_
    rw [site_insert,Fin.insertNth_apply_same,Fin.removeNth_insertNth];ring
  change (∫x:Vec (n+1),H x)=_
  rw [←hp.integral_comp' H,Measure.volume_eq_prod ℝ (Vec n)];simp only [he]
  exact integral_prod_mul (fun v=>soft T v*f v) (fun y=>sites T y*G y)
def Avoid {n:ℕ}(i j:Fin n)(F:Vec n→ℝ):Prop:=∀x y,(∀d,d≠i→d≠j→x d=y d)→F x=F y
lemma independent_pair {n:ℕ} {k T:ℝ}(hk:0<k)(hT:1≤T)(a:ℝ){i j:Fin (n+2)}(hij:i≠j)(F:Vec (n+2)→ℝ)
    (hF:Continuous F)(hb:∀x,|F x|≤1)(hfree:Avoid i j F):
    E T (fun x=>edgeF k a T i j x*F x)=chance k a T*E T F:=by
  obtain ⟨i',rfl⟩:=Fin.exists_succAbove_eq hij
  let G(y:Vec n):=F (j.insertNth 0 (i'.insertNth 0 y))
  have hFv(v:ℝ)(y:Vec (n+1)):F (j.insertNth v y)=G (i'.removeNth y):=by
    apply hfree;intro d hdi hdj;obtain ⟨d',rfl⟩:=Fin.exists_succAbove_eq hdj
    have hd':d'≠i':=fun he=>hdi (congrArg _ he)
    obtain ⟨d'',rfl⟩:=Fin.exists_succAbove_eq hd'
    simp only [Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
  have hG(x:Vec (n+2)):F x=G (i'.removeNth (j.removeNth x)):=by
    have he:=hFv (x j) (j.removeNth x);rwa [Fin.insertNth_self_removeNth] at he
  have hW:W T F=U T^2*W T G:=by
    have H:=independent_one j T (fun _=>1) (fun y=>G (i'.removeNth y))
    have H':=independent_one i' T (fun _=>1) G
    simp only [one_mul,mul_one] at H H'
    have hh:F=(fun x=>G (i'.removeNth (j.removeNth x))):=funext hG
    rw [hh,H,H'];unfold U;ring
  let g(y:ℝ):=∫v:ℝ,soft T v*L k a T y v
  have hg:(∫u:ℝ,soft T u*g u)=lost k a T:=by
    unfold lost;apply integral_congr_ae;apply Eventually.of_forall;intro u
    dsimp only [g];rw [←integral_const_mul];apply integral_congr_ae;exact .of_forall fun v=>by change soft T u*(soft T v*L k a T u v)=soft T u*soft T v*L k a T u v;ring
  have hLF(x:Vec (n+2)):|edgeF k a T (j.succAbove i') j x*F x|≤1:=by rw [abs_mul];exact mul_le_one₀ (edge_abs ..) (abs_nonneg _) (hb x)
  have hW':W T (fun x=>edgeF k a T (j.succAbove i') j x*F x)=lost k a T*W T G:=by
    rw [split j hT (fun x=>edgeF k a T (j.succAbove i') j x*F x) ((edge_cont ..).mul hF) hLF]
    simp only [edgeF,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,hFv]
    have eq(y:Vec (n+1)):(∫v:ℝ,soft T v*(L k a T (y i') v*G (i'.removeNth y)))=g (y i')*G (i'.removeNth y):=by simp only [g,←mul_assoc,integral_mul_const]
    simp only [eq];change W T (fun y=>g (y i')*G (i'.removeNth y))=_
    rw [independent_one,hg]
  unfold E chance;rw [hW,hW'];field_simp [(U_pos hT).ne'] <;> ring
end AdS4CFT3.MassGas.Edge.Birthday
