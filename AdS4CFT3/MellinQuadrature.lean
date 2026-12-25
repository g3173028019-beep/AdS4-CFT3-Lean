import AdS4CFT3.MellinRCurrent
/-! # Exact finite polynomial integration in the physical Mack basis
Lists store rational coefficients of the rising-factorial basis (z)_k.
The quadrature formula is proved from genuine absolutely integrable
Gamma kernels, for every polynomial, not just the seven comparison spins. -/
namespace AdS4CFT3.MellinQuadrature
open Real MeasureTheory BarnesProfile BarnesFirst MellinExchangeMoment MellinMackMoments MellinScalarTower
noncomputable section
def evalAt (z:ℂ) (k:ℕ):List ℚ→ℂ
  | []=>0
  | a::p=>(a:ℂ)*rise z k+evalAt z (k+1) p
def moment (d k:ℕ):List ℚ→ℚ
  | []=>0
  | a::p=>a*((k.factorial:ℚ)/(d*k+1))+moment d (k+1) p
def add : List ℚ→List ℚ→List ℚ
  | [],q=>q
  | a::p,[]=>a::p
  | a::p,b::q=>(a+b)::add p q
def scale (a:ℚ) (p:List ℚ):=p.map (fun r=>a*r)
def mulZ (k:ℕ):List ℚ→List ℚ
  | []=>[]
  | a::p=>(-(k:ℚ)*a)::add [a] (mulZ (k+1) p)

theorem eval_add (z:ℂ) (k:ℕ) (p q:List ℚ):evalAt z k (add p q)=evalAt z k p+evalAt z k q:=by
  induction p generalizing k q with
  | nil=>simp [add,evalAt]
  | cons a p ih=>cases q with
    | nil=>simp [add,evalAt]
    | cons b q=>simp only [add,evalAt,ih,Rat.cast_add];ring
theorem eval_scale (a:ℚ)(z:ℂ)(k:ℕ)(p:List ℚ):evalAt z k (scale a p)=(a:ℂ)*evalAt z k p:=by
  induction p generalizing k with
  | nil=>simp [scale,evalAt]
  | cons b p ih=>change ((a*b:ℚ):ℂ)*rise z k+evalAt z (k+1) (scale a p)=_; rw [ih,evalAt,Rat.cast_mul];ring
theorem eval_z (z:ℂ)(k:ℕ)(p:List ℚ):evalAt z k (mulZ k p)=z*evalAt z k p:=by
  induction p generalizing k with
  | nil=>simp [mulZ,evalAt]
  | cons a p ih=>simp only [mulZ,evalAt,eval_add,ih];simp only [evalAt,rise];push_cast;ring

/-- Taylor coefficient of (1+w)^{a z+b}, computed polynomially. -/
def taylor (a b:ℚ):ℕ→List ℚ
  | 0=>[1]
  | n+1=>
    let p:=taylor a b n
    scale (1/(n+1)) (add (scale a (mulZ 0 p)) (scale (b-n) p))
def binomC (v:ℂ):ℕ→ℂ
  | 0=>1
  | n+1=>(v-n)/((n:ℂ)+1)*binomC v n

theorem eval_taylor (a b:ℚ)(z:ℂ)(n:ℕ):evalAt z 0 (taylor a b n)=binomC ((a:ℂ)*z+b) n:=by
  induction n with
  | zero=>simp [taylor,evalAt,binomC,rise]
  | succ n ih=>simp only [taylor,eval_scale,eval_add,eval_z,ih,binomC];push_cast;ring

def B₀ (y:ℝ):=K₀ y
def Bx (y:ℝ):=K₀ y*F (line y)
theorem ki (k:ℕ):Integrable (fun y:ℝ=>rise (z (1/4) y) k*B₀ y):=by
  have H:Integrable (kn k):=BarnesFirst.integrable (by positivity) (by norm_num) (by norm_num) (by norm_num)
  exact H.congr (.of_forall (fun y=>(weights k y).1))
theorem xi (k:ℕ):Integrable (fun y:ℝ=>rise (z (1/4) y) k*Bx y):=by
  have H:Integrable (xn k):=BarnesFirst.integrable (by positivity) (by norm_num) (by norm_num) (by norm_num)
  apply (H.const_mul (-(sqrt π:ℂ)/2)).congr;apply Filter.Eventually.of_forall;intro y
  change -(sqrt π:ℂ)/2*xn k y=rise (z (1/4) y) k*Bx y
  rw [Bx,master_product,(weights k y).2];ring

theorem integrand (K:ℝ→ℂ)(h:∀k,Integrable (fun y:ℝ=>rise (z (1/4) y) k*K y))
    (k:ℕ)(p:List ℚ):Integrable (fun y=>evalAt (z (1/4) y) k p*K y):=by
  induction p generalizing k with
  | nil=>simp [evalAt]
  | cons a p ih=>
    apply (((h k).const_mul (a:ℂ)).add (ih (k+1))).congr;apply Filter.Eventually.of_forall;intro y
    change (a:ℂ)*(rise (z (1/4) y) k*K y)+evalAt (z (1/4) y) (k+1) p*K y=evalAt (z (1/4) y) k (a::p)*K y
    rw [evalAt];ring
theorem quad (K:ℝ→ℂ)(d:ℕ)(c:ℂ)(hi:∀k,Integrable (fun y:ℝ=>rise (z (1/4) y) k*K y))
    (hm:∀k,B (fun y:ℝ=>rise (z (1/4) y) k*K y)=c*(k.factorial:ℂ)/((d:ℂ)*(k:ℂ)+1))
    (k:ℕ)(p:List ℚ):B (fun y=>evalAt (z (1/4) y) k p*K y)=c*(moment d k p:ℚ):=by
  induction p generalizing k with
  | nil=>simp [B,evalAt,moment]
  | cons a p ih=>
    let g (y:ℝ):=rise (z (1/4) y) k*K y
    let f (y:ℝ):=evalAt (z (1/4) y) (k+1) p*K y
    have e (y:ℝ):evalAt (z (1/4) y) k (a::p)*K y=(a:ℂ)*g y+f y:=by unfold g f;rw [evalAt];ring
    have A:B (fun y=>(a:ℂ)*g y+f y)=(a:ℂ)*B g+B f:=by
      unfold B;rw [integral_add ((hi k).const_mul _) (integrand K hi (k+1) p),integral_const_mul];ring
    simp_rw [e];rw [A];dsimp only [g,f];rw [hm,ih,moment];push_cast;ring

theorem exact_quadrature (p:List ℚ):
    B (fun y=>evalAt (z (1/4) y) 0 p*B₀ y)=(moment 1 0 p:ℚ) ∧
    B (fun y=>evalAt (z (1/4) y) 0 p*Bx y)= -(π:ℂ)*(moment 2 0 p:ℚ):=by
  constructor
  · simpa using quad B₀ 1 1 ki (fun k=>by simpa [B₀] using (moments k).1) 0 p
  · exact quad Bx 2 (-(π:ℂ)) xi (fun k=>by simpa [Bx] using (moments k).2) 0 p
#print axioms exact_quadrature
end
end AdS4CFT3.MellinQuadrature
