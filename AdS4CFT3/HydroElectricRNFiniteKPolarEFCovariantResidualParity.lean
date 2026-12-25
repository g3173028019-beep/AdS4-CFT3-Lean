import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantParity
/-!
# Reflected full Einstein-Maxwell residual

Every internal reflected index in the connection and stress
contractions appears twice, and therefore cancels its sign.
The direct covariant Einstein variation consequently has
rank-two reflection parity, including the non-diagonal inverse.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant

lemma conn_trace_pair {X Y:I→I→I→ℂ}
    (P:∀i j k,X i j k=sig i*sig j*sig k*X i j k)
    (Q:∀i j k,Y i j k=sig i*sig j*sig k*Y i j k)
    (i j l m:I):
    X l l m*Y m i j=sig i*sig j*(X l l m*Y m i j):=by
  calc
    _=(sig l*sig l*sig m*X l l m)*(sig m*sig i*sig j*Y m i j):=
      congrArg₂ (·*·) (P l l m) (Q m i j)
    _=sig l^2*sig m^2*(sig i*sig j*(X l l m*Y m i j)):=by ring
    _=_:=by rw [sig_sq,sig_sq,one_mul,one_mul]

lemma conn_cross_pair {X Y:I→I→I→ℂ}
    (P:∀i j k,X i j k=sig i*sig j*sig k*X i j k)
    (Q:∀i j k,Y i j k=sig i*sig j*sig k*Y i j k)
    (i j l m:I):
    X l j m*Y m i l=sig i*sig j*(X l j m*Y m i l):=by
  calc
    _=(sig l*sig j*sig m*X l j m)*(sig m*sig i*sig l*Y m i l):=
      congrArg₂ (·*·) (P l j m) (Q m i l)
    _=sig l^2*sig m^2*(sig i*sig j*(X l j m*Y m i l)):=by ring
    _=_:=by rw [sig_sq,sig_sq,one_mul,one_mul]

theorem RicVar_parity {g:MetricJet} {h:VariationJet} (G:ParMetric g) (H:ParVariation h):
    Par2 1 (RicVar g h):=by
  intro i j
  simp only [one_mul]
  unfold RicVar
  apply reflect_sum
  intro l
  have A:gammaVarD g h l l i j=sig i*sig j*gammaVarD g h l l i j:=by
    calc _=sig l*sig l*sig i*sig j*gammaVarD g h l l i j:=gammaVarD_parity G H l l i j
         _=sig l^2*(sig i*sig j*gammaVarD g h l l i j):=by ring
         _=_:=by rw [sig_sq,one_mul]
  have B:gammaVarD g h j l i l=sig i*sig j*gammaVarD g h j l i l:=by
    calc _=sig j*sig l*sig i*sig l*gammaVarD g h j l i l:=gammaVarD_parity G H j l i l
         _=sig l^2*(sig i*sig j*gammaVarD g h j l i l):=by ring
         _=_:=by rw [sig_sq,one_mul]
  have Q:(∑m:I,((gammaVar g h l l m*gamma g m i j+gamma g l l m*gammaVar g h m i j)-
      (gammaVar g h l j m*gamma g m i l+gamma g l j m*gammaVar g h m i l)))=
      sig i*sig j*(∑m:I,((gammaVar g h l l m*gamma g m i j+gamma g l l m*gammaVar g h m i j)-
      (gammaVar g h l j m*gamma g m i l+gamma g l j m*gammaVar g h m i l))):=by
    apply reflect_sum
    intro m
    have p:=conn_trace_pair (gammaVar_parity G H) (gamma_parity G) i j l m
    have q:=conn_trace_pair (gamma_parity G) (gammaVar_parity G H) i j l m
    have r:=conn_cross_pair (gammaVar_parity G H) (gamma_parity G) i j l m
    have t:=conn_cross_pair (gamma_parity G) (gammaVar_parity G H) i j l m
    linear_combination (norm:=ring) p+q-r-t
  linear_combination (norm:=ring) A-B+Q

theorem stressVar_parity {g:MetricJet} {h:VariationJet} {F D:Tensor}
    (G:ParMetric g) (H:ParVariation h) (P:Par2 1 F) (Q:Par2 1 D):
    Par2 1 (stressVar g h F D):=by
  have V:=inverseVar_parity G H
  have A:Par2 1 (mm (mm D g.W) (EFCovariant.trans F)):=by
    simpa only [mul_one] using (Q.mm G.inv).mm P.trans
  have B:Par2 1 (mm (mm F (inverseVar g h)) (EFCovariant.trans F)):=by
    simpa only [mul_one] using (P.mm V).mm P.trans
  have C:Par2 1 (mm (mm F g.W) (EFCovariant.trans D)):=by
    simpa only [mul_one] using (P.mm G.inv).mm Q.trans
  intro i j
  unfold stressVar
  simp only [one_mul]
  have D₁:=H.val i j
  have D₂:=G.val i j
  simp only [one_mul] at D₁ D₂
  have A':=A i j
  have B':=B i j
  have C':=C i j
  simp only [one_mul] at A' B' C'
  linear_combination (norm:=ring) A'+B'+C'-squareF g.W F/4*D₁-squareFVar g h F D/4*D₂

theorem EinsteinVar_parity (a:ℂ) {g:MetricJet} {h:VariationJet} {F D:Tensor}
    (G:ParMetric g) (H:ParVariation h) (P:Par2 1 F) (Q:Par2 1 D):
    Par2 1 (EinsteinVar a g h F D):=by
  intro i j
  unfold EinsteinVar
  have A:=RicVar_parity G H i j
  have B:=H.val i j
  have C:=stressVar_parity G H P Q i j
  simp only [one_mul] at A B C ⊢
  linear_combination (norm:=ring) A+3*B-2/a*C

lemma Par2.cross_y_zero {X:Tensor} (P:Par2 1 X) {i j:I}
    (H:(i=3∧j≠3)∨(i≠3∧j=3)):X i j=0:=by
  have E:=P i j
  rcases H with ⟨rfl,J⟩|⟨I,rfl⟩
  · simp [sig,J] at E
    linear_combination (norm:=ring) E/2
  · simp [sig,I] at E
    linear_combination (norm:=ring) E/2

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant
