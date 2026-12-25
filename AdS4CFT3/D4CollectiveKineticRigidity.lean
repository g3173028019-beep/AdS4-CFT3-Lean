import AdS4CFT3.D4CollectiveKineticColor
import AdS4CFT3.D4CollectiveKineticFlavor

/-! # Rigidity of the rank-two kinetic quartet with arbitrary field couplings

Allow *two independent arbitrary bilinear tensors* on four flavored
two-color bifundamentals in the one-derivative spin-cubic ansatz. Do
not assume that color and flavor factorize. Covariance under the
physical left/right U(2) groups forces an epsilon contraction for
each flavor pair. Compact SU(4) singlet transformation of the
actual observables then forces a single flavor trace. Conservation
on free plane-wave momenta leaves exactly the improved current
line, including its zero member. This is rigidity within the
specified two-field kinetic ansatz; nonlinear, monopole, additional
derivative, and equation-of-motion improvements are not classified. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveKineticRigidity
open Matrix MvPolynomial
open D4CollectiveSupercurrentColor (F Fl Fields Color epsilon entries colors mix flavorPair candidate)
open D4CollectiveKineticColor (E)
open D4CollectiveKineticFlavor (IsSU pairing)
open D4CollectiveSupercurrentSymbol (S P conservation ansatz current)
abbrev Bil := Fields→ₗ[ℂ]Fields→ₗ[ℂ]ℂ

def insert (i : F) : Color→ₗ[ℂ]Fields := LinearMap.single ℂ (fun _ : F=>Color) i

theorem insert_entry (i j : F) (A : Color) : insert i A j=if j=i then A else 0 := by
  by_cases e:j=i
  · subst j;simp [insert]
  · simp [insert,e,Pi.single_eq_of_ne e]

theorem insert_colors (i : F) (l r A : Color) :
    colors l r (insert i A)=insert i (l*A*r) := by
  funext j;by_cases h:j=i <;> simp [colors,insert_entry,h]

def piece (b : Bil) (i j : F) : D4CollectiveKineticColor.Form :=
  b.compl₁₂ (insert i) (insert j)

def ColorCovariant (b : Bil) := ∀ l r : Color,
  l.conjTranspose*l=1 → r.conjTranspose*r=1 →
    ∀ Y Ψ,b (colors l r Y) (colors l r Ψ)=l.det*r.det*b Y Ψ

def FlavorSinglet (b : Bil) := ∀ g : Fl,IsSU g →
  ∀ Y Ψ,b (mix g Y) (mix g.conjTranspose.transpose Ψ)=b Y Ψ

theorem piece_response {b : Bil} (h : ColorCovariant b) (i j : F)
    (l r : Color) (L : l.conjTranspose*l=1) (R : r.conjTranspose*r=1) (A B : Color) :
    piece b i j (l*A*r) (l*B*r)=l.det*r.det*piece b i j A B := by
  simpa only [piece,LinearMap.compl₁₂_apply,← insert_colors] using
    h l r L R (insert i A) (insert j B)

theorem tested {b : Bil} (h : ColorCovariant b) (i j : F) :
    D4CollectiveKineticColor.Tests (piece b i j) := by
  obtain ⟨L,T⟩:=D4CollectiveKineticColor.unitary_generators
  have O:(1:Color).conjTranspose*1=1:=by simp
  refine ⟨?_,?_,?_,?_⟩
  · intro A B
    simpa [D4CollectiveKineticColor.reflect_det] using piece_response h i j _ _ L O A B
  · intro A B
    simpa [D4CollectiveKineticColor.reflect_det] using piece_response h i j _ _ O L A B
  · intro A B
    simpa [D4CollectiveKineticColor.swap_det] using piece_response h i j _ _ T O A B
  · intro A B
    simpa [D4CollectiveKineticColor.swap_det] using piece_response h i j _ _ O T A B

/-- M j i multiplies a scalar flavor i and a dual spinor flavor j. -/
def couplings (b : Bil) : Fl := fun j i=>piece b i j (E 0 0) (E 1 1)
def weighted (M : Fl) (Y Ψ : Fields) :=
  ∑ i,∑ j,M j i*epsilon (Y i) (Ψ j)

theorem factorization {b : Bil} (h : ColorCovariant b) (Y Ψ : Fields) :
    b Y Ψ=weighted (couplings b) Y Ψ := by
  have recover (Y : Fields) : (∑ i,insert i (Y i))=Y := by
    exact LinearMap.sum_single_apply (fun _ : F=>Color) Y
  calc
    b Y Ψ=b (∑ i,insert i (Y i)) (∑ j,insert j (Ψ j)):=by rw [recover,recover]
    _ = ∑ i,∑ j,piece b i j (Y i) (Ψ j):=by
      simp only [map_sum,LinearMap.sum_apply,piece,LinearMap.compl₁₂_apply]
      exact Finset.sum_comm
    _ = _:=by
      unfold weighted;apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      exact D4CollectiveKineticColor.unique (tested h i j) (Y i) (Ψ j)

def factor (x : F→ℂ) (A : Color) : Fields := fun i=>x i • A

theorem mix_factor (g : Fl) (x : F→ℂ) (A : Color) :
    mix g (factor x A)=factor (g*ᵥx) A := by
  funext i;simp [mix,factor,Matrix.mulVec,dotProduct,smul_smul,Finset.sum_smul]

theorem color_sample (u v : ℂ) :
    epsilon (u • E 0 0) (v • E 1 1)=u*v := by
  simp [entries,E,Matrix.single,smul_eq_mul]

/-- One rank-one separable probe per flavor pair can read out the
entire arbitrary flavor matrix after color covariance is enforced. -/
theorem extract {b : Bil} (h : ColorCovariant b) (x y : F→ℂ) :
    b (factor x (E 0 0)) (factor y (E 1 1))=pairing (couplings b) x y := by
  rw [factorization h]
  simp only [weighted,factor,color_sample,pairing,dotProduct,Matrix.mulVec,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _;ring

theorem coupling_scalar {b : Bil} (h : ColorCovariant b) (s : FlavorSinglet b) :
    ∃ c : ℂ,couplings b=c • (1:Fl) := by
  apply (D4CollectiveKineticFlavor.measured_iff _).mp
  intro g G x y
  rw [← extract h,← extract h,← mix_factor,← mix_factor]
  exact s g G _ _

theorem scalar_weight (c : ℂ) (Y Ψ : Fields) :
    weighted (c • (1:Fl)) Y Ψ=c*flavorPair Y Ψ := by
  simp [weighted,flavorPair,Matrix.one_apply,Finset.mul_sum,smul_eq_mul,ite_mul,mul_ite]

/-- No invariant flavor/color mixing remains undetected by the
rank-one probes: the conclusion is on completely arbitrary fields. -/
theorem all_fields {b : Bil} (h : ColorCovariant b) (s : FlavorSinglet b) :
    ∃! c : ℂ,∀ Y Ψ,b Y Ψ=c*flavorPair Y Ψ := by
  obtain ⟨c,q⟩:=coupling_scalar h s
  have W (Y Ψ : Fields) : b Y Ψ=c*flavorPair Y Ψ := by rw [factorization h,q,scalar_weight]
  refine ⟨c,W,?_⟩
  intro d H
  let Y:=D4CollectiveSupercurrentColor.scalarSample
  let Ψ:=D4CollectiveSupercurrentColor.fermionSample
  have e:flavorPair Y Ψ=1:=D4CollectiveSupercurrentColor.nonzero_color
  have L:=W Y Ψ;have R:=H Y Ψ;rw [e,mul_one] at L R
  exact R.symm.trans L

/-- Independent field tensors for DY⋅ψ and Y⋅Dψ. Their ratio has
not been assumed to be a constant over color/flavor experiments. -/
def kinetic (a b : Bil) (Y Ψ : Fields) (u v : S) : P :=
  ansatz (a Y Ψ) (b Y Ψ) u v

def Conserved (a b : Bil) := ∀ Y Ψ u v,conservation u v (kinetic a b Y Ψ u v)=0

theorem normalized_current_line {a b : Bil}
    (ca : ColorCovariant a) (cb : ColorCovariant b)
    (fa : FlavorSinglet a) (fb : FlavorSinglet b) (e : Conserved a b) :
    ∃ c : ℂ,∀ Y Ψ u v,kinetic a b Y Ψ u v=C c*candidate Y Ψ u v := by
  obtain ⟨A,W,_⟩:=all_fields ca fa
  obtain ⟨B,Z,_⟩:=all_fields cb fb
  let y:=D4CollectiveSupercurrentColor.scalarSample
  let ψ:=D4CollectiveSupercurrentColor.fermionSample
  have h:flavorPair y ψ=1:=D4CollectiveSupercurrentColor.nonzero_color
  have con u v:conservation u v (ansatz A B u v)=0 := by
    simpa only [kinetic,W,Z,h,mul_one] using e y ψ u v
  have ratio: A= -3*B:=(D4CollectiveSupercurrentSymbol.improved_iff A B).mp con
  refine ⟨-B,?_⟩;intro Y Ψ u v
  rw [kinetic,W,Z,candidate,current,ansatz,ansatz,ratio]
  simp only [map_mul,map_neg,map_ofNat,map_one];ring

end AdS4CFT3.D4CollectiveKineticRigidity
#print axioms AdS4CFT3.D4CollectiveKineticRigidity.factorization
#print axioms AdS4CFT3.D4CollectiveKineticRigidity.normalized_current_line
