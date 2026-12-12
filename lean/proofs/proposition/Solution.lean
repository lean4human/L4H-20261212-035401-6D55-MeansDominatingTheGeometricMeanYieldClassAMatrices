-- trureturing-ref: 6249a973776f791ad37508d19405cdb8bb8b7b9a
import Target
import D5.S3.Quantum.Matrix.StolarskyMean.ThreePoint

open D5.S3.Quantum.Matrix.StolarskyMean

private noncomputable def binomialMean (a b : ℝ) : ℝ :=
  (Real.sqrt a + Real.sqrt b) ^ 2 / 4

private theorem binomialMean_diag {a : ℝ} (ha : 0 ≤ a) : binomialMean a a = a := by
  unfold binomialMean
  nlinarith only [Real.sq_sqrt ha]

private theorem binomialMean_le {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) :
    binomialMean a b ≤ binomialMean c d := by
  have hle := add_le_add (Real.sqrt_le_sqrt hac) (Real.sqrt_le_sqrt hbd)
  have hsum : 0 ≤ (Real.sqrt c + Real.sqrt d) + (Real.sqrt a + Real.sqrt b) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg d))
      (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
  have hprod := mul_nonneg (sub_nonneg.mpr hle) hsum
  unfold binomialMean
  nlinarith only [hprod]

private theorem stolarsky_half_eq_binomialMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Defs.stolarsky (1 / 2) a b = binomialMean a b := by
  by_cases hab : a = b
  · subst b
    calc
      Defs.stolarsky (1 / 2) a a = a := by simp [Defs.stolarsky]
      _ = binomialMean a a := (binomialMean_diag ha.le).symm
  have haSq := Real.sq_sqrt ha.le
  have hbSq := Real.sq_sqrt hb.le
  have hroots : Real.sqrt a ≠ Real.sqrt b := by
    intro heq
    apply hab
    rw [← haSq, ← hbSq, heq]
  have hsum : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  have hfactor : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    nlinarith only [haSq, hbSq]
  have hquotient : (Real.sqrt a - Real.sqrt b) / ((1 / 2 : ℝ) * (a - b)) =
      2 / (Real.sqrt a + Real.sqrt b) := by
    rw [hfactor]
    field_simp [sub_ne_zero.mpr hroots, hsum.ne'] <;> ring
  have hexponent : (1 : ℝ) / ((1 / 2 : ℝ) - 1) = -(2 : ℝ) := by norm_num
  have hhalf_ne_zero : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hhalf_ne_one : (1 / 2 : ℝ) ≠ 1 := by norm_num
  rw [Defs.stolarsky, if_neg hab, if_neg hhalf_ne_zero, if_neg hhalf_ne_one]
  simp only [← Real.sqrt_eq_rpow, hquotient, hexponent]
  have hbase : 0 < 2 / (Real.sqrt a + Real.sqrt b) := div_pos (by norm_num) hsum
  rw [Real.rpow_neg hbase.le, Real.rpow_two]
  unfold binomialMean
  field_simp [hbase.ne', hsum.ne'] <;> ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have hsym : ∀ a b : ℝ, 0 < a → 0 < b → binomialMean a b = binomialMean b a := by
    intro a b _ _
    unfold binomialMean
    rw [add_comm (Real.sqrt a) (Real.sqrt b)]
  have hbounds : ∀ a b : ℝ, 0 < a → 0 < b →
      min a b ≤ binomialMean a b ∧ binomialMean a b ≤ max a b := by
    intro a b ha hb
    constructor
    · calc
        min a b = binomialMean (min a b) (min a b) := (binomialMean_diag (le_min ha.le hb.le)).symm
        _ ≤ binomialMean a b := binomialMean_le (min_le_left _ _) (min_le_right _ _)
    · calc
        binomialMean a b ≤ binomialMean (max a b) (max a b) :=
          binomialMean_le (le_max_left _ _) (le_max_right _ _)
        _ = max a b := binomialMean_diag (ha.le.trans (le_max_left _ _))
  have hhom : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      binomialMean (c * a) (c * b) = c * binomialMean a b := by
    intro a b c _ _ hc
    simp only [binomialMean, Real.sqrt_mul hc.le]
    calc
      (Real.sqrt c * Real.sqrt a + Real.sqrt c * Real.sqrt b) ^ 2 / 4 =
          Real.sqrt c ^ 2 * ((Real.sqrt a + Real.sqrt b) ^ 2 / 4) := by ring
      _ = _ := by rw [Real.sq_sqrt hc.le]
  have hmono : ∀ a b c d : ℝ, 0 < a → 0 < b → a ≤ c → b ≤ d →
      binomialMean a b ≤ binomialMean c d := by
    intro a b c d _ _ hac hbd
    exact binomialMean_le hac hbd
  have hcont : Continuous (fun p : ℝ × ℝ => binomialMean p.1 p.2) := by
    unfold binomialMean
    exact ((((Real.continuous_sqrt.comp continuous_fst).add
      (Real.continuous_sqrt.comp continuous_snd)).pow 2).div_const 4)
  have hgeom : ∀ a b : ℝ, 0 < a → 0 < b → Real.sqrt (a * b) ≤ binomialMean a b := by
    intro a b ha _
    rw [Real.sqrt_mul ha.le]
    unfold binomialMean
    nlinarith only [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  obtain ⟨z, _, hcount⟩ := ThreePoint.exists_threePoint
    (γ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let nodes : Fin 3 → ℝ := ![Real.exp (-2 * z), 1, Real.exp (2 * z)]
  have hnodes : ∀ i, 0 < nodes i := by
    intro i
    fin_cases i <;> simp [nodes, Real.exp_pos]
  have hA := h binomialMean hsym hbounds hhom hmono hcont.continuousOn hgeom 2 nodes hnodes
  have hmatrix : ((fun i j => binomialMean (nodes i) (nodes j)) : Matrix (Fin 3) (Fin 3) ℝ) =
      Defs.stolarskyMatrix (1 / 2) nodes := by
    ext i j
    simpa only [Defs.stolarskyMatrix, Matrix.of_apply] using
      (stolarsky_half_eq_binomialMean (hnodes i) (hnodes j)).symm
  have hOne : Defs.numPosEig (Defs.stolarskyMatrix (1 / 2) nodes) = 1 := by
    rw [← hmatrix]
    exact hA.2
  change 2 ≤ Defs.numPosEig (Defs.stolarskyMatrix (1 / 2) nodes) at hcount
  omega
