import AdS4CFT3.MellinKKCentral
import AdS4CFT3.MellinKKPhaseDictionary
/-! # Exact finite-radius angular-momentum sum rules

L=(p−2)(p+4) is the internal S⁷ scalar-harmonic Casimir. At τ=2m+2
put T=(τ−2)(τ+7). The r-th central-factorial moment of L in the
physical R⁴|R⁴ cut is exactly (7/2)_r/(5)_r times the corresponding
factorial polynomial in T. For r=1 this is the exact 7:3 partition,
at every twist. It is not an estimate from the continuum limit. -/
namespace AdS4CFT3.MellinKKCasimir
open Finset Real MellinKKCentral MellinKKPhaseFold
noncomputable section
def steps {R:Type*}[CommRing R](gap:ℕ)(v:R):ℕ→R
  | 0=>1
  | r+1=>steps gap v r*(v-(r:R)*(r+gap))
theorem steps_cast (r gap:ℕ)(v:ℚ):((steps gap v r:ℚ):ℝ)=steps gap (v:ℝ) r:=by
  induction r with
  | zero=>simp [steps]
  | succ r ih=>simp only [steps,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_natCast,ih]
def L (b:ℕ):ℚ:=(2*(b:ℚ))*(2*b+6)
def T (m:ℕ):ℚ:=(2*(m:ℚ))*(2*m+9)
def R : ℕ→ℚ
  | 0=>1
  | r+1=>R r*((2*(r:ℚ)+7)/(2*r+10))
theorem P3 (z:ℚ):MellinKKCentral.P 3 z=MellinEvenKKConvolution.P 3 z:=by
  norm_num [MellinKKCentral.P,MellinEvenKKConvolution.P] <;>ring
theorem bridge (r:ℕ)(z:ℚ):MellinKKCentral.P (3+r) z=MellinKKCentral.P 3 z*steps 6 (z^2-9) r:=by
  induction r with
  | zero=>simp [steps]
  | succ r ih=>rw [show 3+(r+1)=3+r+1 by omega,Ps,ih];simp only [steps,Nat.cast_add,Nat.cast_ofNat];ring
theorem value (m r:ℕ):MellinKKCentral.C (3+r) (N m)=
    MellinKKCentral.C 3 (N m)*R r*steps 9 (T m) r:=by
  induction r with
  | zero=>simp [steps,R]
  | succ r ih=>
    rw [show 3+(r+1)=3+r+1 by omega,Cs,ih];simp only [steps,R,T,MellinKKCentral.ratio,N,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [show 2*(3+(r:ℚ))+1=2*r+7 by ring,show 2*(3+(r:ℚ))+4=2*r+10 by ring];ring
theorem base (m:ℕ):MellinKKCentral.C 3 (N m)=2*MellinEvenKKConvolution.weight m:=by
  norm_num [MellinKKCentral.C,MellinKKCentral.ratio,N,MellinEvenKKConvolution.weight];ring
def test (r m:ℕ):C(ℝ,ℝ):=⟨fun y=>steps 6 (((N m:ℝ)*y)^2-9) r,by
  induction r with
  | zero=>simp only [steps];fun_prop
  | succ r ih=>simp only [steps];exact ih.mul (by fun_prop)⟩
theorem direct (m b r:ℕ):test r m (q m b)=((steps 6 (L b) r:ℚ):ℝ):=by
  change steps 6 (((N m:ℝ)*q m b)^2-9) r=_
  rw [steps_cast];apply congrArg (fun v:ℝ=>steps 6 v r)
  have s (a:ℝ):(N m:ℝ)*(a/N m)=a:=by field_simp [show (N m:ℝ)≠0 by unfold N;positivity]
  unfold q L;rw [s];push_cast;ring
theorem inverse (m r i:ℕ)(hi:i≤N m):row (N m) i (test r m)=
    (((MellinEvenKKConvolution.H i*MellinEvenKKConvolution.H (N m-i))*
      MellinKKCentral.P (3+r) ((i:ℚ)-(N m-i:ℕ)):ℚ):ℝ):=by
  let v:ℚ:=(i:ℚ)-(N m-i:ℕ)
  let y:ℝ:=(i:ℝ)-(N m-i:ℕ)
  have vy:(v:ℝ)=y:=by dsimp only [v,y];push_cast;rfl
  have pe:(MellinEvenKKConvolution.P 3 v:ℝ)=p y:=by
    unfold MellinEvenKKConvolution.P p;push_cast;rw [vy]
  have se:((steps 6 (v^2-9) r:ℚ):ℝ)=steps 6 (y^2-9) r:=by rw [steps_cast];push_cast;rw [vy]
  change _=((MellinEvenKKConvolution.H i*MellinEvenKKConvolution.H (N m-i)*MellinKKCentral.P (3+r) v:ℚ):ℝ)
  rw [bridge,P3];simp only [Rat.cast_mul,pe,se]
  change _*p y*steps 6 (((N m:ℝ)*(|y|/N m))^2-9) r=_
  have s (a:ℝ):(N m:ℝ)*(a/N m)=a:=by field_simp [show (N m:ℝ)≠0 by unfold N;positivity]
  rw [s,sq_abs];ring
theorem weighted (m r:ℕ):(∑b∈range (m+1),w m b*(test r m) (q m b))=
    (MellinEvenKKConvolution.weight m*R r*steps 9 (T m) r:ℚ):=by
  have h:=paired m (test r m)
  have a:(∑i∈range (N m+1),row (N m) i (test r m))=(MellinKKCentral.M (3+r) (N m):ℝ):=by
    unfold MellinKKCentral.M;rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Rat.cast_sum]
    apply sum_congr rfl;intro i hi;exact inverse m r i (by have :=mem_range.mp hi;omega)
  rw [a,MellinKKCentral.closed,value,base] at h;push_cast at h ⊢
  linear_combination -h/2
theorem physical (m r:ℕ):
    MellinKKPhasePhysical.cut 2 m (test r m)=(R r*steps 9 (T m) r:ℚ):=by
  rw [MellinKKPhasePhysical.reduction 2 (by norm_num),MellinKKPhaseFold.physical,weighted];push_cast
  have z:0<(MellinEvenKKConvolution.weight m:ℝ):=by unfold MellinEvenKKConvolution.weight;push_cast;positivity
  field_simp [z.ne']
theorem share (m:ℕ):MellinKKPhasePhysical.cut 2 m (test 1 m)=7/10*(T m:ℝ):=by
  rw [physical];norm_num [R,steps] <;>ring
#print axioms physical
#print axioms share
end
end AdS4CFT3.MellinKKCasimir
