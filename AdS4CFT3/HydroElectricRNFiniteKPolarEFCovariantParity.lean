import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantJet
import Mathlib.Tactic.LinearCombination
/-!
# Reflection parity of arbitrary full-matrix covariant variations

All contractions in the direct Einstein-Maxwell kernel
preserve the y-reflection sign. This proves the tensor
entries with exactly one reflected coordinate vanish without
recomputing six equivalent large component contractions.
-/
noncomputable section
set_option maxHeartbeats 400000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant

def sig (i:I):ℂ:=if i=3 then -1 else 1
lemma sig_sq (i:I):sig i^2=1:=by unfold sig;split_ifs <;>norm_num

def Par2 (z:ℂ) (X:Tensor):Prop:=∀i j,X i j=z*sig i*sig j*X i j
def Par3 (X:D1):Prop:=∀a,Par2 (sig a) (X a)
def Par4 (X:D2):Prop:=∀a b,Par2 (sig a*sig b) (X a b)

lemma reflect_sum (z:ℂ) (F:I→ℂ) (P:∀i,F i=z*F i):
    (∑i:I,F i)=z*(∑i:I,F i):=by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>P i)

lemma Par2.add {z:ℂ} {X Y:Tensor} (P:Par2 z X) (Q:Par2 z Y):
    Par2 z (fun i j=>X i j+Y i j):=by
  intro i j
  calc
    _ = z*sig i*sig j*X i j+z*sig i*sig j*Y i j:=congrArg₂ (·+·) (P i j) (Q i j)
    _ = _:=by ring

lemma Par2.neg {z:ℂ} {X:Tensor} (P:Par2 z X):Par2 z (fun i j=> -X i j):=by
  intro i j
  calc _= -(z*sig i*sig j*X i j):=congrArg Neg.neg (P i j)
       _=_:=by ring

lemma Par2.scale {z:ℂ} {X:Tensor} (P:Par2 z X) (c:ℂ):Par2 z (fun i j=>c*X i j):=by
  intro i j
  calc _=c*(z*sig i*sig j*X i j):=congrArg (c*·) (P i j)
       _=_:=by ring

lemma Par2.trans {z:ℂ} {X:Tensor} (P:Par2 z X):Par2 z (EFCovariant.trans X):=by
  intro i j
  unfold EFCovariant.trans
  exact (P j i).trans (by ring)

lemma Par2.mm {z v:ℂ} {X Y:Tensor} (P:Par2 z X) (Q:Par2 v Y):
    Par2 (z*v) (mm X Y):=by
  intro i j
  unfold EFCovariant.mm
  apply reflect_sum
  intro k
  calc
    _=(z*sig i*sig k*X i k)*(v*sig k*sig j*Y k j):=congrArg₂ (·*·) (P i k) (Q k j)
    _=(z*v*sig i*sig j)*(X i k*Y k j):=by
      calc _=(sig k)^2*((z*v*sig i*sig j)*(X i k*Y k j)):=by ring
           _=_:=by rw [sig_sq,one_mul]

structure ParMetric (g:MetricJet):Prop where
  val:Par2 1 g.g
  inv:Par2 1 g.W
  d:Par3 g.d
  dd:Par4 g.dd
structure ParVariation (h:VariationJet):Prop where
  val:Par2 1 h.h
  d:Par3 h.d
  dd:Par4 h.dd

lemma inverseVar_parity {g:MetricJet} {h:VariationJet} (G:ParMetric g) (H:ParVariation h):
    Par2 1 (inverseVar g h):=by
  intro i j
  unfold inverseVar
  simpa only [one_mul,mul_one] using (((G.inv.mm H.val).mm G.inv).neg i j)

lemma inverseD_parity {g:MetricJet} (G:ParMetric g) (a:I):
    Par2 (sig a) (inverseD g a):=by
  intro i j
  unfold inverseD
  simpa only [one_mul,mul_one] using (((G.inv.mm (G.d a)).mm G.inv).neg i j)

lemma inverseVarD_parity {g:MetricJet} {h:VariationJet}
    (G:ParMetric g) (H:ParVariation h) (a:I):Par2 (sig a) (inverseVarD g h a):=by
  have V:=inverseVar_parity G H
  have p:Par2 (sig a) (mm (mm (inverseVar g h) (g.d a)) g.W):=by
    simpa only [one_mul,mul_one] using (V.mm (G.d a)).mm G.inv
  have q:Par2 (sig a) (mm (mm g.W (h.d a)) g.W):=by
    simpa only [one_mul,mul_one] using (G.inv.mm (H.d a)).mm G.inv
  have r:Par2 (sig a) (mm (mm g.W (g.d a)) (inverseVar g h)):=
    by simpa only [one_mul,mul_one] using (G.inv.mm (G.d a)).mm V
  exact (p.add q |>.add r).neg

lemma lower_parity {D:D1} (P:Par3 D) (i j k:I):
    lower D i j k=sig i*sig j*sig k*lower D i j k:=by
  unfold lower
  calc
    _=((sig j*sig i*sig k)*D j i k+(sig k*sig i*sig j)*D k i j-
        (sig i*sig j*sig k)*D i j k)/2:=by
          rw [←P j i k,←P k i j,←P i j k]
    _=_:=by ring

lemma lowerD_parity {D:D2} (P:Par4 D) (a i j k:I):
    lowerD D a i j k=sig a*sig i*sig j*sig k*lowerD D a i j k:=by
  unfold lowerD
  calc
    _=((sig a*sig j*sig i*sig k)*D a j i k+(sig a*sig k*sig i*sig j)*D a k i j-
        (sig a*sig i*sig j*sig k)*D a i j k)/2:=by
          rw [←P a j i k,←P a k i j,←P a i j k]
    _=_:=by ring

/-- Contraction of a reflected matrix with a rank-three
lower connection, including optional derivative sign. -/
lemma contract3_parity {z q:ℂ} {W:Tensor} {L:I→I→I→ℂ}
    (P:Par2 z W) (Q:∀i j k,L i j k=q*sig i*sig j*sig k*L i j k)
    (i j k:I):
    (∑l:I,W i l*L l j k)=z*q*sig i*sig j*sig k*(∑l:I,W i l*L l j k):=by
  apply reflect_sum
  intro l
  calc
    _=(z*sig i*sig l*W i l)*(q*sig l*sig j*sig k*L l j k):=congrArg₂ (·*·) (P i l) (Q l j k)
    _=(sig l)^2*(z*q*sig i*sig j*sig k*(W i l*L l j k)):=by ring
    _=_:=by rw [sig_sq,one_mul]

lemma gamma_parity {g:MetricJet} (G:ParMetric g) (i j k:I):
    gamma g i j k=sig i*sig j*sig k*gamma g i j k:=by
  unfold gamma
  simpa only [one_mul] using contract3_parity (L:=lower g.d) (q:=1) G.inv
    (fun l j k=>by simpa only [one_mul] using lower_parity G.d l j k) i j k

lemma gammaVar_parity {g:MetricJet} {h:VariationJet} (G:ParMetric g) (H:ParVariation h)
    (i j k:I):
    gammaVar g h i j k=sig i*sig j*sig k*gammaVar g h i j k:=by
  unfold gammaVar
  rw [Finset.sum_add_distrib]
  have P:=contract3_parity (L:=lower g.d) (inverseVar_parity G H)
    (q:=1) (fun l j k=>by simpa only [one_mul] using lower_parity G.d l j k) i j k
  have Q:=contract3_parity (L:=lower h.d) G.inv (q:=1)
    (fun l j k=>by simpa only [one_mul] using lower_parity H.d l j k) i j k
  simp only [one_mul] at P Q
  linear_combination (norm:=ring) P+Q

lemma gammaVarD_parity {g:MetricJet} {h:VariationJet} (G:ParMetric g) (H:ParVariation h)
    (a i j k:I):
    gammaVarD g h a i j k=sig a*sig i*sig j*sig k*gammaVarD g h a i j k:=by
  unfold gammaVarD
  simp only [Finset.sum_add_distrib]
  have A:=contract3_parity (L:=lower g.d) (inverseVarD_parity G H a) (q:=1)
    (fun l j k=>by simpa only [one_mul] using lower_parity G.d l j k) i j k
  have B:=contract3_parity (L:=lowerD g.dd a) (inverseVar_parity G H) (q:=sig a)
    (fun l j k=>lowerD_parity G.dd a l j k) i j k
  have C:=contract3_parity (L:=lower h.d) (inverseD_parity G a) (q:=1)
    (fun l j k=>by simpa only [one_mul] using lower_parity H.d l j k) i j k
  have D:=contract3_parity (L:=lowerD h.dd a) G.inv (q:=sig a) (fun l j k=>lowerD_parity H.dd a l j k) i j k
  simp only [one_mul,mul_one] at A B C D
  linear_combination (norm:=ring) A+B+C+D

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant
