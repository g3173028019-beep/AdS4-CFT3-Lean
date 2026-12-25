import AdS4CFT3.MellinOddKKDirichletNodeFunctional
/-!
# Four original angular legs reduce to one signed binomial convolution

The two columns have the parameters (A+m,−m). Their sums both equal
A on the primary radial edge d=0. The two rows have the same positive
sum 2u. After representing all three pairs by the proved finite
polynomial functional, the auxiliary row variable W cancels before
the J-th power is taken. This argument works at the actual integer
Newton nodes without a divergent Euler integral.
-/
namespace AdS4CFT3.MellinOddKKPrimaryColumnCollapse
open Finset
open MellinOddKKDirichletNodeFunctional (rule B node scalar mixed constant)
noncomputable section

abbrev Function3:=ℕ→ℕ→ℕ→ℚ
def castF (r:ℚ):Function3:=fun _ _ _=>r

def read (Rw Rx Ry:(ℕ→ℚ)→ₗ[ℚ]ℚ):Function3→ₗ[ℚ]ℚ where
  toFun f:=Rw (fun w=>Rx (fun x=>Ry (f w x)))
  map_add' f g:=by
    change Rw (fun w=>Rx (fun x=>Ry (f w x+g w x)))=_
    simp only [map_add]
    have X (w:ℕ):Rx (fun x=>Ry (f w x)+Ry (g w x))=Rx (fun x=>Ry (f w x))+Rx (fun x=>Ry (g w x)):=
      map_add Rx _ _
    simp_rw [X]
    exact map_add Rw (fun w=>Rx (fun x=>Ry (f w x))) (fun w=>Rx (fun x=>Ry (g w x)))
  map_smul' c f:=by
    change Rw (fun w=>Rx (fun x=>Ry (c • f w x)))=_
    simp only [map_smul]
    have X (w:ℕ):Rx (fun x=>c • Ry (f w x))=c • Rx (fun x=>Ry (f w x)):=map_smul Rx _ _
    simp_rw [X]
    exact map_smul Rw c (fun w=>Rx (fun x=>Ry (f w x)))

def Q (J:ℕ) (u a b:ℚ):Function3→ₗ[ℚ]ℚ:=
  read (rule J u u) (rule J a b) (rule J a b)

theorem separated (J:ℕ) (u a b c:ℚ) (A X Y:ℕ→ℚ):
    Q J u a b (fun w x y=>c*A w*X x*Y y)=
      c*rule J u u A*rule J a b X*rule J a b Y:=by
  change rule J u u (fun w=>rule J a b (fun x=>rule J a b (fun y=>c*A w*X x*Y y)))=_
  simp only [scalar]
  have F (w:ℕ):(fun x=>c*A w*X x*rule J a b Y)=
      fun x=>(c*rule J a b Y*A w)*X x:=by funext x;ring
  simp_rw [F,scalar]
  have G:(fun w=>c*rule J a b Y*A w*rule J a b X)=
      fun w=>(c*rule J a b Y*rule J a b X)*A w:=by funext w;ring
  rw [G,scalar];ring

def choose4 (J a b c:ℕ):ℕ:=J.choose a*(J-a).choose b*(J-a-b).choose c

theorem power4 {R:Type*} [CommRing R] (A B C D:R) (J:ℕ):
    (A+B+C+D)^J=
    ∑a∈range (J+1),∑b∈range (J-a+1),∑c∈range (J-a-b+1),
      (choose4 J a b c:R)*A^a*B^b*C^c*D^(J-a-b-c):=by
  rw [show A+B+C+D=A+(B+(C+D)) by ring,add_pow]
  apply sum_congr rfl;intro a ha
  rw [add_pow,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl;intro b hb
  rw [add_pow,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl;intro c hc
  unfold choose4;push_cast;ring

def legA:Function3:=fun w x _=>node w*node x
def legB:Function3:=fun w _ y=> -node w*(1-node y)
def legC:Function3:=fun w x _=> -(1-node w)*(1-node x)
def legD:Function3:=fun w _ y=>(1-node w)*node y

theorem cancels:legA+legB+legC+legD=(fun _ x y=>node x-(1-node y)):=by
  funext w x y;change node w*node x+ -node w*(1-node y)+ -(1-node w)*(1-node x)+
    (1-node w)*node y=node x-(1-node y);ring

def original (J:ℕ) (u A B':ℚ):ℚ:=
  ∑a∈range (J+1),∑b∈range (J-a+1),∑c∈range (J-a-b+1),
    let e:=J-a-b-c
    (choose4 J a b c:ℚ)*(-1:ℚ)^(b+c)*B u u (a+b) (c+e)*B A B' a c*B A B' e b

theorem four (J:ℕ) {u A B':ℚ} (U:0<u+u) (H:0<A+B'):
    Q J u A B' ((legA+legB+legC+legD)^J)=original J u A B':=by
  rw [power4];unfold original
  simp only [map_sum]
  apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb;apply sum_congr rfl;intro c hc
  simp only [mem_range] at ha hb hc
  let e:=J-a-b-c
  have V:a+b+c+e=J:=by dsimp [e];omega
  have term:((choose4 J a b c:Function3)*legA^a*legB^b*legC^c*legD^e)=
      (fun w x y=>(choose4 J a b c:ℚ)*(-1:ℚ)^(b+c)*
        (node w^(a+b)*(1-node w)^(c+e))*
        (node x^a*(1-node x)^c)*(node y^e*(1-node y)^b)):=by
    funext w x y
    change (choose4 J a b c:ℚ)*(node w*node x)^a*(-node w*(1-node y))^b*
      (-(1-node w)*(1-node x))^c*((1-node w)*node y)^e=_
    simp only [mul_pow,pow_add]
    rw [neg_pow (node w) b,neg_pow (1-node w) c];ring
  rw [term,separated,mixed U _ _ _ (by omega),mixed H _ _ _ (by omega),mixed H _ _ _ (by omega)]

def single (J:ℕ) (a b:ℚ):ℚ:=
  ∑j∈range (J+1),(J.choose j:ℚ)*(-1:ℚ)^j*B a b (J-j) 0*B a b 0 j

theorem collapsed (J:ℕ) {u a b:ℚ} (U:0<u+u) (H:0<a+b):
    original J u a b=single J a b:=by
  let X:Function3:=fun _ x _=>node x
  let Y:Function3:=fun _ _ y=> -(1-node y)
  have E:legA+legB+legC+legD=Y+X:=by rw [cancels];funext w x y;change _= -(1-node y)+node x;ring
  rw [←four J U H,E,add_pow];unfold single
  simp only [map_sum]
  apply sum_congr rfl;intro j hj
  have jb:=mem_range.mp hj
  have T:Y^j*X^(J-j)*(J.choose j:Function3)=
      (fun _ x y=>(J.choose j:ℚ)*(-1:ℚ)^j*(1:ℚ)*
        (node x^(J-j)*(1-node x)^0)*(node y^0*(1-node y)^j)):=by
    funext w x y;change (-(1-node y))^j*node x^(J-j)*(J.choose j:ℚ)=_
    rw [neg_pow (1-node y) j];simp only [mul_one,pow_zero,one_mul];ring
  rw [T,separated,MellinOddKKDirichletNodeFunctional.one,
    mixed H _ _ _ (by omega),mixed H _ _ _ (by omega),mul_one]

#print axioms collapsed
end
end AdS4CFT3.MellinOddKKPrimaryColumnCollapse
