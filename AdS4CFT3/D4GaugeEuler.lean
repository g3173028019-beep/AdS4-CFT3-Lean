import AdS4CFT3.D4GaugeWZ
/-! The Maxwell–RR Euler equations with nonzero Gauss source. Jets are
in a positively oriented Kähler normal frame at one point. We retain a₀
as an independent variation, not a zero component chosen before varying. -/
noncomputable section
namespace AdS4CFT3.D4GaugeEuler
open D4GaugeDBI D4GaugeWZ
def space (a:One):E:=fun i=>a i.succ
def eField (ha:Fin 5→One):E:=fun i=>d1 ha 0 i.succ
def bField (ha:Fin 5→One):B:=![d1 ha 1 2,d1 ha 1 3,d1 ha 1 4,d1 ha 2 3,d1 ha 2 4,d1 ha 3 4]
theorem actual_field (ha:Fin 5→One):curv (eField ha) (bField ha)=d1 ha:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [curv,eField,bField,d1] <;> ring
theorem gauge (ha h:Fin 5→One) (hs:∀i j,h i j=h j i):d1 (ha+h)=d1 ha:=by
  funext i j;dsimp [d1];rw [hs i j];ring
set_option backward.isDefEq.respectTransparency.types false in
theorem maxwell_variation (e:E) (b:B) (x:E) (y:B):
 HasDerivAt (fun s:ℝ=>lag (e+s • x) (b+s • y)) (4*dot e x-dot b y) 0:=by
  have H:(fun s:ℝ=>lag (e+s • x) (b+s • y))=(fun s:ℝ=>lag e b+s*(4*dot e x-dot b y)+s^2*lag x y):=by
    funext s;simp [lag,e2,b2,dot,Fin.sum_univ_succ];ring
  rw [H];convert (((hasDerivAt_id (0:ℝ)).mul_const (4*dot e x-dot b y)).const_add (lag e b)).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (lag x y)) using 1
  · rfl
  · simp
def divE (de:Fin 5→E):ℝ:=∑i,de i.succ i
def deltaB (db:Fin 5→B):E:=fun j=> -∑i:Fin 4,curv 0 (db i.succ) i.succ j.succ
/-- EOM for a and a₀ in the sign convention F=dt∧E+B, dvol=J²/2. -/
def gauss (b:B) (de:Fin 5→E):ℝ:=divE de+traceB b
def ampere (e:E) (de:Fin 5→E) (db:Fin 5→B):E:=fun i=> -4*de 0 i-deltaB db i+4*rot e i
/-- Coordinate divergence of the actual canonical Maxwell boundary
current (4E·δa, -4Eᵢδa₀-Σⱼ Bᵢⱼδaⱼ), applying the Leibniz rule. -/
def divCurrent (a:One) (da:Fin 5→One) (e:E) (b:B) (de:Fin 5→E) (db:Fin 5→B):ℝ:=
 4*(dot (de 0) (space a)+dot e (space (da 0)))-
  (∑i:Fin 4,(4*(de i.succ i*a 0+e i*da i.succ 0)+(∑j:Fin 4,
    (curv 0 (db i.succ) i.succ j.succ*a j.succ+curv 0 b i.succ j.succ*da i.succ j.succ))))
theorem action_identity (a:One) (da:Fin 5→One) (e:E) (b:B) (de:Fin 5→E) (db:Fin 5→B):
  (4*dot e (eField da)-dot b (bField da))+4*top a J (curv e b)-divCurrent a da e b de db=
  4*a 0*gauss b de+dot (space a) (ampere e de db):=by
  rw [contraction];simp [dot,divCurrent,gauss,ampere,divE,deltaB,eField,bField,d1,space,curv,
   Fin.sum_univ_succ,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail] <;> ring
theorem fundamental (G:ℝ) (A:E):
 (∀v:One,4*v 0*G+dot (space v) A=0)↔G=0 ∧ A=0:=by
  constructor
  · intro h;have T:=h ![1,0,0,0,0]
    have hg:G=0:=by simpa [dot,space,Fin.sum_univ_succ] using T
    refine ⟨hg,?_⟩;funext i;fin_cases i
    all_goals first
     | simpa [hg,dot,space,Fin.sum_univ_succ] using h ![0,1,0,0,0]
     | simpa [hg,dot,space,Fin.sum_univ_succ] using h ![0,0,1,0,0]
     | simpa [hg,dot,space,Fin.sum_univ_succ] using h ![0,0,0,1,0]
     | simpa [hg,dot,space,Fin.sum_univ_succ] using h ![0,0,0,0,1]
  · rintro ⟨rfl,rfl⟩ v;simp [dot]
theorem stationarity (e:E) (b:B) (de:Fin 5→E) (db:Fin 5→B):
 (∀a:One,∀da:Fin 5→One,(4*dot e (eField da)-dot b (bField da))+
    4*top a J (curv e b)-divCurrent a da e b de db=0)↔gauss b de=0 ∧ ampere e de db=0:=by
  simp only [action_identity,forall_const];exact fundamental _ _
end AdS4CFT3.D4GaugeEuler
#print axioms AdS4CFT3.D4GaugeEuler.action_identity
#print axioms AdS4CFT3.D4GaugeEuler.stationarity
