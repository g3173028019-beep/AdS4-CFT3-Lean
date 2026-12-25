import AdS4CFT3.MellinD6MixedWard
/-! # The complete spin support of the 2244 tree and twist-four highest log

Apply the physical mixed Gamma-contour and lightcone projector, not just
power counting, to the Ward-constrained degree-seven contact. The constant
polynomial is invisible at *both* low spins. The two surviving measurements
recover exactly the quadratic and quartic Mellin coefficients. -/
namespace AdS4CFT3.MellinD6MixedSupport
open Real MeasureTheory Finset Polynomial MellinD6MixedWard BarnesProfile BarnesFirst
open MellinExchangeMoment MellinQuadrature MellinProjection MellinAllSpin MellinLegendre
open MellinRisingTransform MellinTwistFourTransform MellinTwistFourAll
noncomputable section
def powers:ℕ→List ℚ→List ℚ
  | 0,p=>p
  | k+1,p=>mulZ 0 (powers k p)
theorem eval_powers (k:ℕ)(p:List ℚ)(v:ℂ):evalAt v 0 (powers k p)=v^k*evalAt v 0 p:=by
  induction k with
  | zero=>simp [powers]
  | succ k ih=>rw [powers,eval_z,ih,pow_succ];ring
theorem transform_powers (k:ℕ)(p:List ℚ):φ 0 (powers k p)=(zL^k) (φ 0 p):=by
  induction k with
  | zero=>simp [powers]
  | succ k ih=>rw [powers,φ_z,ih,pow_succ'];rfl
def weight (k n:ℕ):=powers (k+2) (MellinProjection.lp n)
def row (k n:ℕ):=moment 1 0 (weight k n)
def basis (k n:ℕ)(r:ℝ):=evalAt (z (1/4) r) 0 (weight k n)*B₀ r
theorem integral_basis (k n:ℕ):Integrable (basis k n) ∧ B (basis k n)=(row k n:ℂ):=
  ⟨integrand B₀ ki 0 _,(exact_quadrature _).1⟩
def point (M:Amp)(n:ℕ)(r:ℝ):ℂ:=MellinMixedBarnes.outerMix (1+line r) 4*
  MellinRCurrent.R (on M (z (1/4) r))*binomC (z (1/4) r-1) n
theorem regular (r:ℝ):Good (z (1/4) r):=by
  constructor <;>intro h <;>have t:=congrArg Complex.re h <;>norm_num [z] at t
theorem row_integral {M:Amp}(D:Local M)(W:Ward M)(n:ℕ):
   B (point M n)=D.PY.coeff 0*(row 0 n:ℂ)+D.PY.coeff 2*(row 2 n:ℂ)+D.PY.coeff 4*(row 4 n:ℂ):=by
  have E:point M n=fun r=>D.PY.coeff 0*basis 0 n r+D.PY.coeff 2*basis 2 n r+D.PY.coeff 4*basis 4 n r:=by
    funext r;rw [point,MellinMixedBarnes.kout,selection D W (regular r)]
    simp only [basis,weight,eval_powers,MellinProjection.lp,eval_taylor,B₀];push_cast;ring
  have F (a b c:ℂ)(f g h:ℝ→ℂ)(hf:Integrable f)(hg:Integrable g)(hh:Integrable h):
      B (fun r=>a*f r+b*g r+c*h r)=a*B f+b*B g+c*B h:=by
    have hfg:Integrable (fun x=>a*f x+b*g x):=(hf.const_mul a).add (hg.const_mul b)
    unfold B
    rw [integral_add hfg (hh.const_mul c),integral_add (hf.const_mul a) (hg.const_mul b)]
    simp only [integral_const_mul];ring
  rw [E,F _ _ _ _ _ _ (integral_basis 0 n).1 (integral_basis 2 n).1 (integral_basis 4 n).1,
    (integral_basis 0 n).2,(integral_basis 2 n).2,(integral_basis 4 n).2]
def raw (k j:ℕ):ℚ:=∑i∈range (j+3),anti (j+3) i*row k (j+2-i)
def measure (M:Amp)(j:ℕ):ℂ:=∑i∈range (j+3),(anti (j+3) i:ℂ)*B (point M (j+2-i))
theorem rows {M:Amp}(D:Local M)(W:Ward M)(j:ℕ):
    measure M j=D.PY.coeff 0*(raw 0 j:ℂ)+D.PY.coeff 2*(raw 2 j:ℂ)+D.PY.coeff 4*(raw 4 j:ℂ):=by
  simp only [measure,raw,row_integral D W,Rat.cast_sum,Rat.cast_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring
theorem projected (k j:ℕ):N (j+3)*raw k j=Λ 1 (k+2) (Lp (j+3)):=by
  have H (n:ℕ):row k n=Λ 1 (k+2) ((Polynomial.X-1)^n):=by
    rw [row,weight,←(moments _ _).1,transform_powers,(towers n).1];rfl
  simpa only [raw,H,Nat.add_one_sub_one,MellinTwistFourTransform.Lp] using
    MellinTwistFourAll.project (j+3) (fun n=>(Polynomial.X-1)^n) (Λ 1 (k+2))
theorem vanish (k j:ℕ)(hk:k≤4)(hj:Even j)(h:4≤j):raw k j=0:=by
  have o:Odd (j+3):=by obtain ⟨n,hn⟩:=hj;exact ⟨n+1,by omega⟩
  have t:Λ 1 (k+2) (Lp (j+3))=0:=by
    convert! MellinD6TwistFourElastic.vanish k (j+3) 1 o (by decide) (by omega) using 1
  exact (mul_eq_zero.mp ((projected k j).trans t)).resolve_left (N_ne _)
theorem values:raw 0 0=0 ∧ raw 2 0=3/350 ∧ raw 4 0= -1/70 ∧
    raw 0 2=0 ∧ raw 2 2=0 ∧ raw 4 2=5/4851:=by decide +kernel
theorem low {M:Amp}(D:Local M)(W:Ward M):
    measure M 0=3/350*D.PY.coeff 2-D.PY.coeff 4/70 ∧ measure M 2=5/4851*D.PY.coeff 4:=by
  rw [rows D W 0,rows D W 2,values.1,values.2.1,values.2.2.1,values.2.2.2.1,values.2.2.2.2.1,values.2.2.2.2.2]
  push_cast;constructor <;>ring
theorem high {M:Amp}(D:Local M)(W:Ward M)(j:ℕ)(hj:Even j)(h:4≤j):measure M j=0:=by
  rw [rows D W j,vanish 0 j (by decide) hj h,vanish 2 j (by decide) hj h,vanish 4 j (by decide) hj h];simp
theorem recover {M:Amp}(D:Local M)(W:Ward M):
    D.PY.coeff 4=4851/5*measure M 2 ∧ D.PY.coeff 2=350/3*measure M 0+1617*measure M 2:=by
  rw [(low D W).1,(low D W).2];constructor <;>ring
open MellinD6TwistFourCut MellinMixedPair MellinTwistFourOPE MellinMatrixCut
/-- The physical superblock interface is the normalization of the common
mixed projection, not an unknown spin-support condition. The input Mellin
amplitude already includes its Wilson coefficient relative to the elastic
unit. No unknown mixed matrix entry remains at any even superprimary spin ≥4. -/
theorem full_high {M:Amp}(D:Local M)(W:Ward M)(j:ℕ)(hj:Even j)(h:4≤j)
    (x y:Vec)(A H:Mat)(F:Frame j x y A H)(sa:sym A)(sh:sym H)(L:ℝ)
    (OPE:measure M j=(w j:ℂ)*(dot y (H.mulVec x):ℝ)):
    (MellinD6TwistTwo.K:ℝ)*MellinR4Cut.quarticLog j*L^2+
      (2*(w j:ℝ)*dot x ((jet (A+H) L-jet A L-jet H L).mulVec x)+
       L^2/2*((d j:ℝ)*(long₂ j:ℝ)*(MellinD6Spectrum.shift j:ℝ)-
        (e j:ℝ)*(long₂ (j+2):ℝ)*(MellinD6Spectrum.shift (j+2):ℝ)))=0:=by
  have h₁:w j≠0:=(MellinTwistFourSpectrum.positive j).1.ne'
  have h₂:dot y (H.mulVec x)=0:=by
    have z:(w j:ℂ)*(dot y (H.mulVec x):ℝ)=0:=OPE.symm.trans (high D W j hj h)
    exact_mod_cast (mul_eq_zero.mp z).resolve_left (by exact_mod_cast h₁)
  rw [MellinD6TwistFourCut.physical j hj x y A H F sa sh L,
    MellinD6TwistFourCut.high h,h₂,(MellinR4Cut.higher_spins j (by omega)).2];ring
#print axioms low
#print axioms full_high
end
end AdS4CFT3.MellinD6MixedSupport
