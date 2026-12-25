import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantResidualParity
/-!
# General reflected-sign curvature variation

The even background is fixed. A linear perturbation may have
either reflection sign, in particular the odd transverse
sector. The trace/inverse/connection identities preserve that
sign without expanding all ten vanishing even components.
-/
noncomputable section
set_option maxHeartbeats 400000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant

structure SignedVariation (z:ℂ) (h:VariationJet):Prop where
  val:Par2 z h.h
  d:∀a,Par2 (z*sig a) (h.d a)
  dd:∀a b,Par2 (z*sig a*sig b) (h.dd a b)

lemma signed_inverseVar {z:ℂ} {g:MetricJet} {h:VariationJet}
    (G:ParMetric g) (H:SignedVariation z h):Par2 z (inverseVar g h):=by
  intro i j
  unfold inverseVar
  simpa only [one_mul,mul_one] using (((G.inv.mm H.val).mm G.inv).neg i j)

lemma signed_inverseVarD {z:ℂ} {g:MetricJet} {h:VariationJet}
    (G:ParMetric g) (H:SignedVariation z h) (a:I):
    Par2 (z*sig a) (inverseVarD g h a):=by
  have V:=signed_inverseVar G H
  have P:Par2 (z*sig a) (mm (mm (inverseVar g h) (g.d a)) g.W):=by
    simpa only [mul_one] using (V.mm (G.d a)).mm G.inv
  have Q:Par2 (z*sig a) (mm (mm g.W (h.d a)) g.W):=by
    simpa only [one_mul,mul_one] using (G.inv.mm (H.d a)).mm G.inv
  have R:Par2 (z*sig a) (mm (mm g.W (g.d a)) (inverseVar g h)):=by
    simpa only [one_mul,mul_comm z (sig a)] using (G.inv.mm (G.d a)).mm V
  exact (P.add Q |>.add R).neg

lemma signed_lower {z:ℂ} {D:D1} (P:∀a,Par2 (z*sig a) (D a)) (i j k:I):
    lower D i j k=z*sig i*sig j*sig k*lower D i j k:=by
  unfold lower
  calc
    _=(z*sig j*sig i*sig k*D j i k+z*sig k*sig i*sig j*D k i j-
      z*sig i*sig j*sig k*D i j k)/2:=by rw [←P j i k,←P k i j,←P i j k]
    _=_:=by ring

lemma signed_lowerD {z:ℂ} {D:D2} (P:∀a b,Par2 (z*sig a*sig b) (D a b))
    (a i j k:I):
    lowerD D a i j k=z*sig a*sig i*sig j*sig k*lowerD D a i j k:=by
  unfold lowerD
  calc
    _=(z*sig a*sig j*sig i*sig k*D a j i k+z*sig a*sig k*sig i*sig j*D a k i j-
      z*sig a*sig i*sig j*sig k*D a i j k)/2:=by rw [←P a j i k,←P a k i j,←P a i j k]
    _=_:=by ring

lemma signed_gammaVar {z:ℂ} {g:MetricJet} {h:VariationJet}
    (G:ParMetric g) (H:SignedVariation z h) (i j k:I):
    gammaVar g h i j k=z*sig i*sig j*sig k*gammaVar g h i j k:=by
  unfold gammaVar
  rw [Finset.sum_add_distrib]
  have P:=contract3_parity (L:=lower g.d) (signed_inverseVar G H)
    (q:=1) (fun l j k=>by simpa only [one_mul] using lower_parity G.d l j k) i j k
  have Q:=contract3_parity (L:=lower h.d) G.inv (q:=z) (signed_lower H.d) i j k
  simp only [one_mul,mul_one] at P Q
  linear_combination (norm:=ring) P+Q

lemma signed_gammaVarD {z:ℂ} {g:MetricJet} {h:VariationJet}
    (G:ParMetric g) (H:SignedVariation z h) (a i j k:I):
    gammaVarD g h a i j k=z*sig a*sig i*sig j*sig k*gammaVarD g h a i j k:=by
  unfold gammaVarD
  simp only [Finset.sum_add_distrib]
  have A:=contract3_parity (L:=lower g.d) (signed_inverseVarD G H a) (q:=1)
    (fun l j k=>by simpa only [one_mul] using lower_parity G.d l j k) i j k
  have B:=contract3_parity (L:=lowerD g.dd a) (signed_inverseVar G H) (q:=sig a)
    (fun l j k=>lowerD_parity G.dd a l j k) i j k
  have C:=contract3_parity (L:=lower h.d) (inverseD_parity G a) (q:=z)
    (signed_lower H.d) i j k
  have D:=contract3_parity (L:=lowerD h.dd a) G.inv (q:=z*sig a)
    (fun l j k=>signed_lowerD H.dd a l j k) i j k
  simp only [mul_one,one_mul] at A B C D
  linear_combination (norm:=ring) A+B+C+D

lemma signed_conn_trace_pair {z w:ℂ} {X Y:I→I→I→ℂ}
    (P:∀i j k,X i j k=z*sig i*sig j*sig k*X i j k)
    (Q:∀i j k,Y i j k=w*sig i*sig j*sig k*Y i j k)
    (i j l m:I):
    X l l m*Y m i j=z*w*sig i*sig j*(X l l m*Y m i j):=by
  calc
    _=(z*sig l*sig l*sig m*X l l m)*(w*sig m*sig i*sig j*Y m i j):=
      congrArg₂ (·*·) (P l l m) (Q m i j)
    _=sig l^2*sig m^2*(z*w*sig i*sig j*(X l l m*Y m i j)):=by ring
    _=_:=by rw [sig_sq,sig_sq,one_mul,one_mul]

lemma signed_conn_cross_pair {z w:ℂ} {X Y:I→I→I→ℂ}
    (P:∀i j k,X i j k=z*sig i*sig j*sig k*X i j k)
    (Q:∀i j k,Y i j k=w*sig i*sig j*sig k*Y i j k)
    (i j l m:I):
    X l j m*Y m i l=z*w*sig i*sig j*(X l j m*Y m i l):=by
  calc
    _=(z*sig l*sig j*sig m*X l j m)*(w*sig m*sig i*sig l*Y m i l):=
      congrArg₂ (·*·) (P l j m) (Q m i l)
    _=sig l^2*sig m^2*(z*w*sig i*sig j*(X l j m*Y m i l)):=by ring
    _=_:=by rw [sig_sq,sig_sq,one_mul,one_mul]

theorem signed_RicVar {z:ℂ} {g:MetricJet} {h:VariationJet}
    (G:ParMetric g) (H:SignedVariation z h):Par2 z (RicVar g h):=by
  intro i j
  unfold RicVar
  apply reflect_sum
  intro l
  have A:gammaVarD g h l l i j=z*sig i*sig j*gammaVarD g h l l i j:=by
    calc _=z*sig l*sig l*sig i*sig j*gammaVarD g h l l i j:=signed_gammaVarD G H l l i j
         _=sig l^2*(z*sig i*sig j*gammaVarD g h l l i j):=by ring
         _=_:=by rw [sig_sq,one_mul]
  have B:gammaVarD g h j l i l=z*sig i*sig j*gammaVarD g h j l i l:=by
    calc _=z*sig j*sig l*sig i*sig l*gammaVarD g h j l i l:=signed_gammaVarD G H j l i l
         _=sig l^2*(z*sig i*sig j*gammaVarD g h j l i l):=by ring
         _=_:=by rw [sig_sq,one_mul]
  have C:∀i j k:I,gamma g i j k=1*sig i*sig j*sig k*gamma g i j k:=by
    intro i j k;simpa only [one_mul] using gamma_parity G i j k
  have Q:(∑m:I,((gammaVar g h l l m*gamma g m i j+gamma g l l m*gammaVar g h m i j)-
      (gammaVar g h l j m*gamma g m i l+gamma g l j m*gammaVar g h m i l)))=
      z*sig i*sig j*(∑m:I,((gammaVar g h l l m*gamma g m i j+gamma g l l m*gammaVar g h m i j)-
      (gammaVar g h l j m*gamma g m i l+gamma g l j m*gammaVar g h m i l))):=by
    apply reflect_sum
    intro m
    have p:=signed_conn_trace_pair (signed_gammaVar G H) C i j l m
    have q:=signed_conn_trace_pair C (signed_gammaVar G H) i j l m
    have r:=signed_conn_cross_pair (signed_gammaVar G H) C i j l m
    have t:=signed_conn_cross_pair C (signed_gammaVar G H) i j l m
    simp only [one_mul,mul_one] at p q r t
    linear_combination (norm:=ring) p+q-r-t
  linear_combination (norm:=ring) A-B+Q

lemma signed_trace {z:ℂ} {X:Tensor} (P:Par2 z X):
    trace X=z*trace X:=by
  unfold trace
  apply reflect_sum
  intro i
  calc
    _=z*sig i*sig i*X i i:=P i i
    _=sig i^2*(z*X i i):=by ring
    _=_:=by rw [sig_sq,one_mul]

lemma signed_squareFVar {z:ℂ} {g:MetricJet} {h:VariationJet} {F D:Tensor}
    (G:ParMetric g) (H:SignedVariation z h) (P:Par2 1 F) (Q:Par2 z D):
    squareFVar g h F D=z*squareFVar g h F D:=by
  have V:=signed_inverseVar G H
  have T1:=signed_trace (((Q.trans.mm G.inv).mm P).mm G.inv)
  have T2:=signed_trace (((P.trans.mm V).mm P).mm G.inv)
  have T3:=signed_trace (((P.trans.mm G.inv).mm Q).mm G.inv)
  have T4:=signed_trace (((P.trans.mm G.inv).mm P).mm V)
  simp only [mul_one,one_mul] at T1 T2 T3 T4
  unfold squareFVar
  linear_combination (norm:=ring) T1+T2+T3+T4

theorem signed_stressVar {z:ℂ} {g:MetricJet} {h:VariationJet} {F D:Tensor}
    (G:ParMetric g) (H:SignedVariation z h) (P:Par2 1 F) (Q:Par2 z D):
    Par2 z (stressVar g h F D):=by
  have V:=signed_inverseVar G H
  have A:Par2 z (mm (mm D g.W) (EFCovariant.trans F)):=by
    simpa only [mul_one] using (Q.mm G.inv).mm P.trans
  have B:Par2 z (mm (mm F (inverseVar g h)) (EFCovariant.trans F)):=by
    simpa only [one_mul,mul_one] using (P.mm V).mm P.trans
  have C:Par2 z (mm (mm F g.W) (EFCovariant.trans D)):=by
    simpa only [one_mul] using (P.mm G.inv).mm Q.trans
  have E:=signed_squareFVar G H P Q
  intro i j
  unfold stressVar
  have D1:=H.val i j
  have D2:=G.val i j
  simp only [one_mul] at D2
  have S:g.g i j*squareFVar g h F D=z*sig i*sig j*(g.g i j*squareFVar g h F D):=by
    calc _=(sig i*sig j*g.g i j)*(z*squareFVar g h F D):=congrArg₂ (·*·) D2 E
         _=_:=by ring
  linear_combination (norm:=ring) A i j+B i j+C i j-squareF g.W F/4*D1-S/4

theorem signed_EinsteinVar (a:ℂ) {z:ℂ} {g:MetricJet} {h:VariationJet} {F D:Tensor}
    (G:ParMetric g) (H:SignedVariation z h) (P:Par2 1 F) (Q:Par2 z D):
    Par2 z (EinsteinVar a g h F D):=by
  intro i j
  unfold EinsteinVar
  have A:=signed_RicVar G H i j
  have B:=H.val i j
  have C:=signed_stressVar G H P Q i j
  linear_combination (norm:=ring) A+3*B-2/a*C

lemma Par2.even_indices_zero {X:Tensor} (P:Par2 (-1) X) {i j:I}
    (H:(i=3∧j=3)∨(i≠3∧j≠3)):X i j=0:=by
  have E:=P i j
  rcases H with ⟨rfl,rfl⟩|⟨I,J⟩
  · simp [sig] at E
    linear_combination (norm:=ring) E/2
  · simp [sig,I,J] at E
    linear_combination (norm:=ring) E/2

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant
