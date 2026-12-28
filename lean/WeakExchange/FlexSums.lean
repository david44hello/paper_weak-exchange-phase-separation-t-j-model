-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexDefs
import Mathlib

/-! # Spatially weighted integrals for each rectangular partition -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

variable [Mesh]

variable {L l : ℕ} [NeZero L]

open HubbardTexture

/-! The separate terms of HubbardTexture.Body.Bracket for the spatially
weighted family. All integrals are over the joint spin measurement. -/

def sumF (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, freeE l v ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L)

def sumD (b l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, dipE b l v Y ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L)

def sumG (b l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (g Y) ω ∂allMeasure (T3 L) (T3 L)

open Classical in
def sumW (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, (if WeakB κ l v Y ω a x then
    ‖amplAt l v Y (g Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (g Y) ω x‖ ^ 2 else 0)
    ∂allMeasure (T3 L) (T3 L)

open Classical in
def sumM (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y (g Y) ω x‖ ^ 2 else 0)
    ∂allMeasure (T3 L) (T3 L)

def sumV (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (g Y) ω x‖ ^ 2
    ∂allMeasure (T3 L) (T3 L)

open Classical in
def sumKi (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0

def residual (b l : ℕ) (κ δ w β₁ : ℝ) (v : T3 L) (G : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) :=
  w * sumW κ l v G + β₁ * sumM b κ l v G +
    alpha3 * (sumV κ l v G - (1-δ)*sumG b l v G)

end WeakExchange.Flex
