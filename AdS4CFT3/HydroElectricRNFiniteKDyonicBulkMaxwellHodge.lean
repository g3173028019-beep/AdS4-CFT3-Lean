import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkHodgeTangent
/-!
# Actual radial Maxwell/Bianchi covariance and rotated potential

The Lorentzian density Hodge rotation maps both the true
divergence and the true exterior derivative into each other.
The radial derivatives are actual componentwise derivatives
of the two-forms. At every nonzero spatial Fourier momentum
even the magnetic representative has an actual local
potential in A_x=0 gauge. This reconstruction does not divide
by frequency and hence includes the separate static sector.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon

def divMode (s k:ℂ) (T D:Two) (i:Fin 4):ℂ:=
  s*entry T 0 i+entry D 1 i+k*entry T 2 i

structure BianchiMode (s k:ℂ) (T D:Two):Prop where
  vuz:s*T.ux-D.vx+k*T.vu=0
  vuy: -s*T.yu-D.vy=0
  vzy:s*T.xy-k*T.vy=0
  uzy:D.xy+k*T.yu=0

lemma bianchi_swap_iff (s k:ℂ) (T D:Two):
    BianchiMode s k T D↔∀i:Fin 4,divMode s k (swap T) (swap D) i=0:=by
  constructor
  · intro H i
    fin_cases i <;>simp [divMode,entry,swap]
    · linear_combination (norm:=ring) -H.uzy
    · exact H.vzy
    · linear_combination (norm:=ring) -H.vuy
    · exact H.vuz
  · intro H
    have a:=H 0
    have b:=H 1
    have c:=H 2
    have d:=H 3
    simp only [divMode,entry,swap] at a b c d
    norm_num at a b c d
    exact ⟨by linear_combination (norm:=ring) d,by linear_combination (norm:=ring) -c,
      by linear_combination (norm:=ring) b,by linear_combination (norm:=ring) -a⟩

lemma swap_lin (c b:ℂ) (T U:Two):
    swap (lin c b T U)=lin c b (swap T) (swap U):=rfl
lemma swap_twice (T:Two):swap (swap T)=T:=by cases T;rfl

lemma div_lin (s k c b:ℂ) (T U D E:Two) (i:Fin 4):
    divMode s k (lin c b T U) (lin c b D E) i=
      c*divMode s k T D i+b*divMode s k U E i:=by
  simp only [divMode,entry_lin]
  ring

theorem rotate_actual_maxwell_bianchi {s k:ℂ} {P D:Pair}
    (M:∀i:Fin 4,divMode s k P.J D.J i=0)
    (B:BianchiMode s k P.F D.F) (c b:ℂ):
    (∀i:Fin 4,divMode s k (rotate c b P).J (rotate c b D).J i=0)∧
    BianchiMode s k (rotate c b P).F (rotate c b D).F:=by
  have W:∀i:Fin 4,divMode s k (swap P.F) (swap D.F) i=0:=(bianchi_swap_iff s k P.F D.F).mp B
  constructor
  · intro i
    simp only [rotate,div_lin,M i,W i,mul_zero,add_zero]
  · apply (bianchi_swap_iff s k _ _).mpr
    intro i
    simp only [rotate,swap_lin,swap_twice,div_lin,M i,W i,mul_zero,add_zero]

structure ActualTwoDeriv (T D:ℝ→Two) (u:ℝ):Prop where
  vu:HasDerivAt (fun x=>(T x).vu) (D u).vu u
  vx:HasDerivAt (fun x=>(T x).vx) (D u).vx u
  vy:HasDerivAt (fun x=>(T x).vy) (D u).vy u
  xy:HasDerivAt (fun x=>(T x).xy) (D u).xy u
  yu:HasDerivAt (fun x=>(T x).yu) (D u).yu u
  ux:HasDerivAt (fun x=>(T x).ux) (D u).ux u

theorem ActualTwoDeriv.lin {T U D E:ℝ→Two} {u:ℝ} (A:ActualTwoDeriv T D u)
    (B:ActualTwoDeriv U E u) (c b:ℂ):
    ActualTwoDeriv (fun x=>lin c b (T x) (U x)) (fun x=>lin c b (D x) (E x)) u:=
  ⟨(A.vu.const_mul c).add (B.vu.const_mul b),(A.vx.const_mul c).add (B.vx.const_mul b),
    (A.vy.const_mul c).add (B.vy.const_mul b),(A.xy.const_mul c).add (B.xy.const_mul b),
    (A.yu.const_mul c).add (B.yu.const_mul b),(A.ux.const_mul c).add (B.ux.const_mul b)⟩

theorem ActualTwoDeriv.swap {T D:ℝ→Two} {u:ℝ} (A:ActualTwoDeriv T D u):
    ActualTwoDeriv (fun x=>swap (T x)) (fun x=>swap (D x)) u:=
  ⟨A.xy,A.yu,A.ux,A.vu,A.vx,A.vy⟩

structure ActualPairDeriv (T D:ℝ→Pair) (u:ℝ):Prop where
  F:ActualTwoDeriv (fun x=>(T x).F) (fun x=>(D x).F) u
  J:ActualTwoDeriv (fun x=>(T x).J) (fun x=>(D x).J) u

theorem actual_pair_rotate_deriv {T D:ℝ→Pair} {u:ℝ} (P:ActualPairDeriv T D u) (c b:ℂ):
    ActualPairDeriv (fun x=>rotate c b (T x)) (fun x=>rotate c b (D x)) u:=
  ⟨P.F.lin P.J.swap c (-b),P.J.lin P.F.swap c b⟩

structure ActualMaxwellBianchiOn (s k:ℂ) (T D:ℝ→Pair) : Prop where
  deriv:∀u∈Ioo (0:ℝ) 1,ActualPairDeriv T D u
  Maxwell:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,divMode s k (T u).J (D u).J i=0
  Bianchi:∀u∈Ioo (0:ℝ) 1,BianchiMode s k (T u).F (D u).F

theorem actual_bulk_Maxwell_rotate {s k:ℂ} {T D:ℝ→Pair}
    (A:ActualMaxwellBianchiOn s k T D) (c b:ℂ):
    ActualMaxwellBianchiOn s k (fun u=>rotate c b (T u)) (fun u=>rotate c b (D u)):=
  ⟨fun u U=>actual_pair_rotate_deriv (A.deriv u U) c b,
    fun u U=>(rotate_actual_maxwell_bianchi (A.Maxwell u U) (A.Bianchi u U) c b).1,
    fun u U=>(rotate_actual_maxwell_bianchi (A.Maxwell u U) (A.Bianchi u U) c b).2⟩

structure ModePotential where
  v:ℂ
  u:ℂ
  x:ℂ
  y:ℂ

def fieldOfModePotential (s k:ℂ) (A D:ModePotential):Two:=
  ⟨s*A.u-D.v,s*A.x-k*A.v,s*A.y,k*A.y,-D.y,D.x-k*A.u⟩

def potentialOfTwo (k:ℂ) (T:Two):ModePotential:=
  ⟨-T.vx/k,-T.ux/k,0,T.xy/k⟩

theorem potential_recovers_two {s k:ℂ} (k0:k≠0) {T D:Two} (B:BianchiMode s k T D):
    fieldOfModePotential s k (potentialOfTwo k T) (potentialOfTwo k D)=T:=by
  unfold fieldOfModePotential potentialOfTwo
  cases T;cases D
  congr 1
  · field_simp [k0]
    linear_combination (norm:=ring) -B.vuz
  · field_simp [k0];ring
  · field_simp [k0]
    linear_combination (norm:=ring) B.vzy
  · field_simp [k0]
  · field_simp [k0]
    linear_combination (norm:=ring) -B.uzy
  · field_simp [k0];ring

structure ActualPotentialDeriv (A D:ℝ→ModePotential) (u:ℝ):Prop where
  v:HasDerivAt (fun x=>(A x).v) (D u).v u
  r:HasDerivAt (fun x=>(A x).u) (D u).u u
  x:HasDerivAt (fun x=>(A x).x) (D u).x u
  y:HasDerivAt (fun x=>(A x).y) (D u).y u

theorem actual_potential_deriv {T D:ℝ→Two} {u:ℝ} (A:ActualTwoDeriv T D u) (k:ℂ):
    ActualPotentialDeriv (fun x=>potentialOfTwo k (T x)) (fun x=>potentialOfTwo k (D x)) u:=
  ⟨A.vx.neg.div_const k,A.ux.neg.div_const k,hasDerivAt_const u (0:ℂ),A.xy.div_const k⟩

theorem actual_rotated_local_potential {s k:ℂ} (k0:k≠0) {T D:ℝ→Pair}
    (A:ActualMaxwellBianchiOn s k T D) (c b:ℂ):
    let U:=fun u=>potentialOfTwo k (rotate c b (T u)).F
    let V:=fun u=>potentialOfTwo k (rotate c b (D u)).F
    ∀u∈Ioo (0:ℝ) 1,ActualPotentialDeriv U V u∧
      (U u).x=0∧fieldOfModePotential s k (U u) (V u)=(rotate c b (T u)).F:=by
  have R:=actual_bulk_Maxwell_rotate A c b
  exact fun u U=>⟨actual_potential_deriv (R.deriv u U).F k,rfl,potential_recovers_two k0 (R.Bianchi u U)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
