import LawIdentification
import LawOrbitCheck
import LawScoresA
import LawScoresB

/-!
# Removing the finite-table premise

Each axis is checked by the kernel on all of its representatives.
The cover, the score symmetry and the sign checks then apply to every
compatible reduced residue, including axes with no active layer.
-/
noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set
open GrossCrossings.Directional.LongAxis GrossCrossings.Directional.Tail
open OrbitData

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem all_scores : ∀ d ∈ List.range 300, 3 ≤ d → ∀ z ∈ reps d, score d z.1 = z.2 := by
  intro d hd h3
  have ht := List.mem_range.mp hd
  clear hd
  interval_cases d
  · exact scores3
  · exact scores4
  · exact scores5
  · exact scores6
  · exact scores7
  · exact scores8
  · exact scores9
  · exact scores10
  · exact scores11
  · exact scores12
  · exact scores13
  · exact scores14
  · exact scores15
  · exact scores16
  · exact scores17
  · exact scores18
  · exact scores19
  · exact scores20
  · exact scores21
  · exact scores22
  · exact scores23
  · exact scores24
  · exact scores25
  · exact scores26
  · exact scores27
  · exact scores28
  · exact scores29
  · exact scores30
  · exact scores31
  · exact scores32
  · exact scores33
  · exact scores34
  · exact scores35
  · exact scores36
  · exact scores37
  · exact scores38
  · exact scores39
  · exact scores40
  · exact scores41
  · exact scores42
  · exact scores43
  · exact scores44
  · exact scores45
  · exact scores46
  · exact scores47
  · exact scores48
  · exact scores49
  · exact scores50
  · exact scores51
  · exact scores52
  · exact scores53
  · exact scores54
  · exact scores55
  · exact scores56
  · exact scores57
  · exact scores58
  · exact scores59
  · exact scores60
  · exact scores61
  · exact scores62
  · exact scores63
  · exact scores64
  · exact scores65
  · exact scores66
  · exact scores67
  · exact scores68
  · exact scores69
  · exact scores70
  · exact scores71
  · exact scores72
  · exact scores73
  · exact scores74
  · exact scores75
  · exact scores76
  · exact scores77
  · exact scores78
  · exact scores79
  · exact scores80
  · exact scores81
  · exact scores82
  · exact scores83
  · exact scores84
  · exact scores85
  · exact scores86
  · exact scores87
  · exact scores88
  · exact scores89
  · exact scores90
  · exact scores91
  · exact scores92
  · exact scores93
  · exact scores94
  · exact scores95
  · exact scores96
  · exact scores97
  · exact scores98
  · exact scores99
  · exact scores100
  · exact scores101
  · exact scores102
  · exact scores103
  · exact scores104
  · exact scores105
  · exact scores106
  · exact scores107
  · exact scores108
  · exact scores109
  · exact scores110
  · exact scores111
  · exact scores112
  · exact scores113
  · exact scores114
  · exact scores115
  · exact scores116
  · exact scores117
  · exact scores118
  · exact scores119
  · exact scores120
  · exact scores121
  · exact scores122
  · exact scores123
  · exact scores124
  · exact scores125
  · exact scores126
  · exact scores127
  · exact scores128
  · exact scores129
  · exact scores130
  · exact scores131
  · exact scores132
  · exact scores133
  · exact scores134
  · exact scores135
  · exact scores136
  · exact scores137
  · exact scores138
  · exact scores139
  · exact scores140
  · exact scores141
  · exact scores142
  · exact scores143
  · exact scores144
  · exact scores145
  · exact scores146
  · exact scores147
  · exact scores148
  · exact scores149
  · exact scores150
  · exact scores151
  · exact scores152
  · exact scores153
  · exact scores154
  · exact scores155
  · exact scores156
  · exact scores157
  · exact scores158
  · exact scores159
  · exact scores160
  · exact scores161
  · exact scores162
  · exact scores163
  · exact scores164
  · exact scores165
  · exact scores166
  · exact scores167
  · exact scores168
  · exact scores169
  · exact scores170
  · exact scores171
  · exact scores172
  · exact scores173
  · exact scores174
  · exact scores175
  · exact scores176
  · exact scores177
  · exact scores178
  · exact scores179
  · exact scores180
  · exact scores181
  · exact scores182
  · exact scores183
  · exact scores184
  · exact scores185
  · exact scores186
  · exact scores187
  · exact scores188
  · exact scores189
  · exact scores190
  · exact scores191
  · exact scores192
  · exact scores193
  · exact scores194
  · exact scores195
  · exact scores196
  · exact scores197
  · exact scores198
  · exact scores199
  · exact scores200
  · exact scores201
  · exact scores202
  · exact scores203
  · exact scores204
  · exact scores205
  · exact scores206
  · exact scores207
  · exact scores208
  · exact scores209
  · exact scores210
  · exact scores211
  · exact scores212
  · exact scores213
  · exact scores214
  · exact scores215
  · exact scores216
  · exact scores217
  · exact scores218
  · exact scores219
  · exact scores220
  · exact scores221
  · exact scores222
  · exact scores223
  · exact scores224
  · exact scores225
  · exact scores226
  · exact scores227
  · exact scores228
  · exact scores229
  · exact scores230
  · exact scores231
  · exact scores232
  · exact scores233
  · exact scores234
  · exact scores235
  · exact scores236
  · exact scores237
  · exact scores238
  · exact scores239
  · exact scores240
  · exact scores241
  · exact scores242
  · exact scores243
  · exact scores244
  · exact scores245
  · exact scores246
  · exact scores247
  · exact scores248
  · exact scores249
  · exact scores250
  · exact scores251
  · exact scores252
  · exact scores253
  · exact scores254
  · exact scores255
  · exact scores256
  · exact scores257
  · exact scores258
  · exact scores259
  · exact scores260
  · exact scores261
  · exact scores262
  · exact scores263
  · exact scores264
  · exact scores265
  · exact scores266
  · exact scores267
  · exact scores268
  · exact scores269
  · exact scores270
  · exact scores271
  · exact scores272
  · exact scores273
  · exact scores274
  · exact scores275
  · exact scores276
  · exact scores277
  · exact scores278
  · exact scores279
  · exact scores280
  · exact scores281
  · exact scores282
  · exact scores283
  · exact scores284
  · exact scores285
  · exact scores286
  · exact scores287
  · exact scores288
  · exact scores289
  · exact scores290
  · exact scores291
  · exact scores292
  · exact scores293
  · exact scores294
  · exact scores295
  · exact scores296
  · exact scores297
  · exact scores298
  · exact scores299

theorem finite_rows : FiniteRows score :=
  OrbitData.checked score score_square_class all_scores

theorem row_mass {x : ℝ} (hx : 20 < x) : rowFraction x = mass x :=
  compress finite_rows hx

theorem cut_density {x : ℝ} (hx : 20 < x) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      Tendsto (primeDensity (fun p => statistic p ≤ slope x + ε)) atTop (𝓝 (mass x)) :=
  from_reduction hx (gross_reduces finite_rows hx)

theorem exact_cdf {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw statistic) atTop (𝓝 μ))
    {x : ℝ} (hx : 20 < x) : (μ : Measure ℝ).real (Iic (slope x)) = mass x :=
  cdf_from_reduction hx (gross_reduces finite_rows hx) hw

/-- The measure exists and the prime thresholds are strict, even at jumps. -/
theorem identified :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (primeLaw statistic) atTop (𝓝 μ) ∧
      ∀ x : ℝ, 20 < x →
        (μ : Measure ℝ).real (Iic (1/6 + 1/(6*x))) =
          (1/2:ℝ)^(9 + (piLT 13 (3*x)+piLT 17 x+piLT 19 (5*x)+piLT 23 (25*x))) *
            (1+(1/2:ℝ)^(piLT 17 (25*x/7)-piLT 17 x)) := by
  obtain ⟨μ,hw⟩ := gross_weak
  exact ⟨μ,hw,fun x hx => (exact_cdf hw hx).trans (mass_formula x)⟩

end LowerLaw
end

#print axioms LowerLaw.all_scores
#print axioms LowerLaw.finite_rows
#print axioms LowerLaw.cut_density
#print axioms LowerLaw.identified
