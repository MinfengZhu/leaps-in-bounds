module
public import LeapsInBounds.Statements.ThreeColorRamsey
import all LeapsInBounds.Proofs.ThreeColorBase
import all LeapsInBounds.Proofs.ThreeColor32
section
namespace LeapsInBounds.Proofs.ThreeColorBatch
open ThreeColorRamsey

theorem p_3_3_4 : P 3 3 4 32 :=
  sharp32

theorem p_3_3_5 : P 3 3 5 59 :=
  step p_2_3_5 p_2_3_5.swap p_3_3_4 (by decide) (by decide)

theorem p_3_3_6 : P 3 3 6 93 :=
  step p_2_3_6 p_2_3_6.swap p_3_3_5 (by decide) (by decide)

theorem p_3_3_7 : P 3 3 7 142 :=
  step p_2_3_7 p_2_3_7.swap p_3_3_6 (by decide) (by decide)

theorem p_3_3_8 : P 3 3 8 207 :=
  step p_2_3_8 p_2_3_8.swap p_3_3_7 (by decide) (by decide)

theorem p_3_3_9 : P 3 3 9 289 :=
  step p_2_3_9 p_2_3_9.swap p_3_3_8 (by decide) (by decide)

theorem p_3_3_10 : P 3 3 10 390 :=
  step p_2_3_10 p_2_3_10.swap p_3_3_9 (by decide) (by decide)

theorem p_3_3_11 : P 3 3 11 513 :=
  step p_2_3_11 p_2_3_11.swap p_3_3_10 (by decide) (by decide)

theorem p_3_3_12 : P 3 3 12 658 :=
  step p_2_3_12 p_2_3_12.swap p_3_3_11 (by decide) (by decide)

theorem p_3_3_13 : P 3 3 13 829 :=
  step p_2_3_13 p_2_3_13.swap p_3_3_12 (by decide) (by decide)

theorem p_3_3_14 : P 3 3 14 1026 :=
  step p_2_3_14 p_2_3_14.swap p_3_3_13 (by decide) (by decide)

theorem p_3_3_15 : P 3 3 15 1253 :=
  step p_2_3_15 p_2_3_15.swap p_3_3_14 (by decide) (by decide)

theorem p_3_3_16 : P 3 3 16 1510 :=
  step p_2_3_16 p_2_3_16.swap p_3_3_15 (by decide) (by decide)

theorem p_3_4_4 : P 3 4 4 81 :=
  step p_2_4_4 p_3_3_4 p_3_3_4.last (by decide) (by decide)

theorem p_3_4_5 : P 3 4 5 170 :=
  step p_2_4_5 p_3_3_5 p_3_4_4 (by decide) (by decide)

theorem p_3_4_6 : P 3 4 6 311 :=
  step p_2_4_6 p_3_3_6 p_3_4_5 (by decide) (by decide)

theorem p_3_4_7 : P 3 4 7 525 :=
  step p_2_4_7 p_3_3_7 p_3_4_6 (by decide) (by decide)

theorem p_3_4_8 : P 3 4 8 838 :=
  step p_2_4_8 p_3_3_8 p_3_4_7 (by decide) (by decide)

theorem p_3_4_9 : P 3 4 9 1275 :=
  step p_2_4_9 p_3_3_9 p_3_4_8 (by decide) (by decide)

theorem p_3_4_10 : P 3 4 10 1863 :=
  step p_2_4_10 p_3_3_10 p_3_4_9 (by decide) (by decide)

theorem p_3_5_5 : P 3 5 5 401 :=
  step p_2_5_5 p_3_4_5 p_3_4_5.last (by decide) (by decide)

theorem p_3_5_6 : P 3 5 6 822 :=
  step p_2_5_6 p_3_4_6 p_3_5_5 (by decide) (by decide)

theorem p_3_5_7 : P 3 5 7 1531 :=
  step p_2_5_7 p_3_4_7 p_3_5_6 (by decide) (by decide)

theorem p_3_5_8 : P 3 5 8 2659 :=
  step p_2_5_8 p_3_4_8 p_3_5_7 (by decide) (by decide)

theorem p_3_5_9 : P 3 5 9 4374 :=
  step p_2_5_9 p_3_4_9 p_3_5_8 (by decide) (by decide)

theorem p_3_5_10 : P 3 5 10 6877 :=
  step p_2_5_10 p_3_4_10 p_3_5_9 (by decide) (by decide)

theorem p_3_6_6 : P 3 6 6 1865 :=
  step p_2_6_6 p_3_5_6 p_3_5_6.last (by decide) (by decide)

theorem p_3_6_7 : P 3 6 7 3802 :=
  step p_2_6_7 p_3_5_7 p_3_6_6 (by decide) (by decide)

theorem p_3_6_8 : P 3 6 8 7159 :=
  step p_2_6_8 p_3_5_8 p_3_6_7 (by decide) (by decide)

theorem p_3_6_9 : P 3 6 9 12671 :=
  step p_2_6_9 p_3_5_9 p_3_6_8 (by decide) (by decide)

theorem p_3_6_10 : P 3 6 10 21328 :=
  step p_2_6_10 p_3_5_10 p_3_6_9 (by decide) (by decide)

theorem p_3_7_7 : P 3 7 7 8417 :=
  step p_2_7_7 p_3_6_7 p_3_6_7.last (by decide) (by decide)

theorem p_3_7_8 : P 3 7 8 17088 :=
  step p_2_7_8 p_3_6_8 p_3_7_7 (by decide) (by decide)

theorem p_3_7_9 : P 3 7 9 32411 :=
  step p_2_7_9 p_3_6_9 p_3_7_8 (by decide) (by decide)

theorem p_3_7_10 : P 3 7 10 58171 :=
  step p_2_7_10 p_3_6_10 p_3_7_9 (by decide) (by decide)

theorem p_3_8_8 : P 3 8 8 37201 :=
  step p_2_8_8 p_3_7_8 p_3_7_8.last (by decide) (by decide)

theorem p_3_8_9 : P 3 8 9 75290 :=
  step p_2_8_9 p_3_7_9 p_3_8_8 (by decide) (by decide)

theorem p_3_8_10 : P 3 8 10 143573 :=
  step p_2_8_10 p_3_7_10 p_3_8_9 (by decide) (by decide)

theorem p_3_9_9 : P 3 9 9 161937 :=
  step p_2_9_9 p_3_8_9 p_3_8_9.last (by decide) (by decide)

theorem p_3_9_10 : P 3 9 10 326980 :=
  step p_2_9_10 p_3_8_10 p_3_9_9 (by decide) (by decide)

theorem p_3_10_10 : P 3 10 10 696901 :=
  step p_2_10_10 p_3_9_10 p_3_9_10.last (by decide) (by decide)

theorem p_4_4_4 : P 4 4 4 242 :=
  step p_3_4_4 p_3_4_4.swap p_3_4_4.swap.last (by decide) (by decide)

theorem p_4_4_5 : P 4 4 5 581 :=
  step p_3_4_5 p_3_4_5.swap p_4_4_4 (by decide) (by decide)

theorem p_4_4_6 : P 4 4 6 1202 :=
  step p_3_4_6 p_3_4_6.swap p_4_4_5 (by decide) (by decide)

theorem p_4_4_7 : P 4 4 7 2251 :=
  step p_3_4_7 p_3_4_7.swap p_4_4_6 (by decide) (by decide)

theorem p_4_4_8 : P 4 4 8 3925 :=
  step p_3_4_8 p_3_4_8.swap p_4_4_7 (by decide) (by decide)

theorem p_4_4_9 : P 4 4 9 6474 :=
  step p_3_4_9 p_3_4_9.swap p_4_4_8 (by decide) (by decide)

theorem p_4_4_10 : P 4 4 10 10199 :=
  step p_3_4_10 p_3_4_10.swap p_4_4_9 (by decide) (by decide)

theorem p_4_5_5 : P 4 5 5 1562 :=
  step p_3_5_5 p_4_4_5 p_4_4_5.last (by decide) (by decide)

theorem p_4_5_6 : P 4 5 6 3585 :=
  step p_3_5_6 p_4_4_6 p_4_5_5 (by decide) (by decide)

theorem p_4_5_7 : P 4 5 7 7366 :=
  step p_3_5_7 p_4_4_7 p_4_5_6 (by decide) (by decide)

theorem p_4_5_8 : P 4 5 8 13949 :=
  step p_3_5_8 p_4_4_8 p_4_5_7 (by decide) (by decide)

theorem p_4_5_9 : P 4 5 9 24795 :=
  step p_3_5_9 p_4_4_9 p_4_5_8 (by decide) (by decide)

theorem p_4_5_10 : P 4 5 10 41870 :=
  step p_3_5_10 p_4_4_10 p_4_5_9 (by decide) (by decide)

theorem p_4_6_6 : P 4 6 6 9034 :=
  step p_3_6_6 p_4_5_6 p_4_5_6.last (by decide) (by decide)

theorem p_4_6_7 : P 4 6 7 20201 :=
  step p_3_6_7 p_4_5_7 p_4_6_6 (by decide) (by decide)

theorem p_4_6_8 : P 4 6 8 41308 :=
  step p_3_6_8 p_4_5_8 p_4_6_7 (by decide) (by decide)

theorem p_4_6_9 : P 4 6 9 78773 :=
  step p_3_6_9 p_4_5_9 p_4_6_8 (by decide) (by decide)

theorem p_4_6_10 : P 4 6 10 141969 :=
  step p_3_6_10 p_4_5_10 p_4_6_9 (by decide) (by decide)

theorem p_4_7_7 : P 4 7 7 48818 :=
  step p_3_7_7 p_4_6_7 p_4_6_7.last (by decide) (by decide)

theorem p_4_7_8 : P 4 7 8 107213 :=
  step p_3_7_8 p_4_6_8 p_4_7_7 (by decide) (by decide)

theorem p_4_7_9 : P 4 7 9 218396 :=
  step p_3_7_9 p_4_6_9 p_4_7_8 (by decide) (by decide)

theorem p_4_7_10 : P 4 7 10 418535 :=
  step p_3_7_10 p_4_6_10 p_4_7_9 (by decide) (by decide)

theorem p_4_8_8 : P 4 8 8 251626 :=
  step p_3_8_8 p_4_7_8 p_4_7_8.last (by decide) (by decide)

theorem p_4_8_9 : P 4 8 9 545311 :=
  step p_3_8_9 p_4_7_9 p_4_8_8 (by decide) (by decide)

theorem p_4_8_10 : P 4 8 10 1107418 :=
  step p_3_8_10 p_4_7_10 p_4_8_9 (by decide) (by decide)

theorem p_4_9_9 : P 4 9 9 1252558 :=
  step p_3_9_9 p_4_8_9 p_4_8_9.last (by decide) (by decide)

theorem p_4_9_10 : P 4 9 10 2686955 :=
  step p_3_9_10 p_4_8_10 p_4_9_9 (by decide) (by decide)

theorem p_4_10_10 : P 4 10 10 6070810 :=
  step p_3_10_10 p_4_9_10 p_4_9_10.last (by decide) (by decide)

theorem p_5_5_5 : P 5 5 5 4685 :=
  step p_4_5_5 p_4_5_5.swap p_4_5_5.swap.last (by decide) (by decide)

theorem p_5_5_6 : P 5 5 6 11854 :=
  step p_4_5_6 p_4_5_6.swap p_5_5_5 (by decide) (by decide)

theorem p_5_5_7 : P 5 5 7 26585 :=
  step p_4_5_7 p_4_5_7.swap p_5_5_6 (by decide) (by decide)

theorem p_5_5_8 : P 5 5 8 54482 :=
  step p_4_5_8 p_4_5_8.swap p_5_5_7 (by decide) (by decide)

theorem p_5_5_9 : P 5 5 9 104071 :=
  step p_4_5_9 p_4_5_9.swap p_5_5_8 (by decide) (by decide)

theorem p_5_5_10 : P 5 5 10 187809 :=
  step p_4_5_10 p_4_5_10.swap p_5_5_9 (by decide) (by decide)

theorem p_5_6_6 : P 5 6 6 32741 :=
  step p_4_6_6 p_5_5_6 p_5_5_6.last (by decide) (by decide)

theorem p_5_6_7 : P 5 6 7 79526 :=
  step p_4_6_7 p_5_5_7 p_5_6_6 (by decide) (by decide)

theorem p_5_6_8 : P 5 6 8 175315 :=
  step p_4_6_8 p_5_5_8 p_5_6_7 (by decide) (by decide)

theorem p_5_6_9 : P 5 6 9 358158 :=
  step p_4_6_9 p_5_5_9 p_5_6_8 (by decide) (by decide)

theorem p_5_6_10 : P 5 6 10 687935 :=
  step p_4_6_10 p_5_5_10 p_5_6_9 (by decide) (by decide)

theorem p_5_7_7 : P 5 7 7 207869 :=
  step p_4_7_7 p_5_6_7 p_5_6_7.last (by decide) (by decide)

theorem p_5_7_8 : P 5 7 8 490396 :=
  step p_4_7_8 p_5_6_8 p_5_7_7 (by decide) (by decide)

theorem p_5_7_9 : P 5 7 9 1066949 :=
  step p_4_7_9 p_5_6_9 p_5_7_8 (by decide) (by decide)

theorem p_5_7_10 : P 5 7 10 2173418 :=
  step p_4_7_10 p_5_6_10 p_5_7_9 (by decide) (by decide)

theorem p_5_8_8 : P 5 8 8 1232417 :=
  step p_4_8_8 p_5_7_8 p_5_7_8.last (by decide) (by decide)

theorem p_5_8_9 : P 5 8 9 2844676 :=
  step p_4_8_9 p_5_7_9 p_5_8_8 (by decide) (by decide)

theorem p_5_8_10 : P 5 8 10 6125511 :=
  step p_4_8_10 p_5_7_10 p_5_8_9 (by decide) (by decide)

theorem p_5_9_9 : P 5 9 9 6941909 :=
  step p_4_9_9 p_5_8_9 p_5_8_9.last (by decide) (by decide)

theorem p_5_9_10 : P 5 9 10 15754374 :=
  step p_4_9_10 p_5_8_10 p_5_9_9 (by decide) (by decide)

theorem p_5_10_10 : P 5 10 10 37579557 :=
  step p_4_10_10 p_5_9_10 p_5_9_10.last (by decide) (by decide)

theorem p_6_6_6 : P 6 6 6 98222 :=
  step p_5_6_6 p_5_6_6.swap p_5_6_6.swap.last (by decide) (by decide)

theorem p_6_6_7 : P 6 6 7 257273 :=
  step p_5_6_7 p_5_6_7.swap p_6_6_6 (by decide) (by decide)

theorem p_6_6_8 : P 6 6 8 607902 :=
  step p_5_6_8 p_5_6_8.swap p_6_6_7 (by decide) (by decide)

theorem p_6_6_9 : P 6 6 9 1324217 :=
  step p_5_6_9 p_5_6_9.swap p_6_6_8 (by decide) (by decide)

theorem p_6_6_10 : P 6 6 10 2700086 :=
  step p_5_6_10 p_5_6_10.swap p_6_6_9 (by decide) (by decide)

theorem p_6_7_7 : P 6 7 7 722414 :=
  step p_5_7_7 p_6_6_7 p_6_6_7.last (by decide) (by decide)

theorem p_6_7_8 : P 6 7 8 1820711 :=
  step p_5_7_8 p_6_6_8 p_6_7_7 (by decide) (by decide)

theorem p_6_7_9 : P 6 7 9 4211876 :=
  step p_5_7_9 p_6_6_9 p_6_7_8 (by decide) (by decide)

theorem p_6_7_10 : P 6 7 10 9085379 :=
  step p_5_7_10 p_6_6_10 p_6_7_9 (by decide) (by decide)

theorem p_6_8_8 : P 6 8 8 4873838 :=
  step p_5_8_8 p_6_7_8 p_6_7_8.last (by decide) (by decide)

theorem p_6_8_9 : P 6 8 9 11930389 :=
  step p_5_8_9 p_6_7_9 p_6_8_8 (by decide) (by decide)

theorem p_6_8_10 : P 6 8 10 27141278 :=
  step p_5_8_10 p_6_7_10 p_6_8_9 (by decide) (by decide)

theorem p_6_9_9 : P 6 9 9 30802686 :=
  step p_5_9_9 p_6_8_9 p_6_8_9.last (by decide) (by decide)

theorem p_6_9_10 : P 6 9 10 73698337 :=
  step p_5_9_10 p_6_8_10 p_6_9_9 (by decide) (by decide)

theorem p_6_10_10 : P 6 10 10 184976230 :=
  step p_5_10_10 p_6_9_10 p_6_9_10.last (by decide) (by decide)

theorem p_7_7_7 : P 7 7 7 2167241 :=
  step p_6_7_7 p_6_7_7.swap p_6_7_7.swap.last (by decide) (by decide)

theorem p_7_7_8 : P 7 7 8 5808662 :=
  step p_6_7_8 p_6_7_8.swap p_7_7_7 (by decide) (by decide)

theorem p_7_7_9 : P 7 7 9 14232413 :=
  step p_6_7_9 p_6_7_9.swap p_7_7_8 (by decide) (by decide)

theorem p_7_7_10 : P 7 7 10 32403170 :=
  step p_6_7_10 p_6_7_10.swap p_7_7_9 (by decide) (by decide)

theorem p_7_8_8 : P 7 8 8 16491161 :=
  step p_6_8_8 p_7_7_8 p_7_7_8.last (by decide) (by decide)

theorem p_7_8_9 : P 7 8 9 42653962 :=
  step p_6_8_9 p_7_7_9 p_7_8_8 (by decide) (by decide)

theorem p_7_8_10 : P 7 8 10 102198409 :=
  step p_6_8_10 p_7_7_10 p_7_8_9 (by decide) (by decide)

theorem p_7_9_9 : P 7 9 9 116110609 :=
  step p_6_9_9 p_7_8_9 p_7_8_9.last (by decide) (by decide)

theorem p_7_9_10 : P 7 9 10 292007354 :=
  step p_6_9_10 p_7_8_10 p_7_9_9 (by decide) (by decide)

theorem p_7_10_10 : P 7 10 10 768990937 :=
  step p_6_10_10 p_7_9_10 p_7_9_10.last (by decide) (by decide)

theorem p_8_8_8 : P 8 8 8 49473482 :=
  step p_7_8_8 p_7_8_8.swap p_7_8_8.swap.last (by decide) (by decide)

theorem p_8_8_9 : P 8 8 9 134781405 :=
  step p_7_8_9 p_7_8_9.swap p_8_8_8 (by decide) (by decide)

theorem p_8_8_10 : P 8 8 10 339178222 :=
  step p_7_8_10 p_7_8_10.swap p_8_8_9 (by decide) (by decide)

theorem p_8_9_9 : P 8 9 9 385673418 :=
  step p_7_9_9 p_8_8_9 p_8_8_9.last (by decide) (by decide)

theorem p_8_9_10 : P 8 9 10 1016858993 :=
  step p_7_9_10 p_8_8_10 p_8_9_9 (by decide) (by decide)

theorem p_8_10_10 : P 8 10 10 2802708922 :=
  step p_7_10_10 p_8_9_10 p_8_9_10.last (by decide) (by decide)

theorem p_9_9_9 : P 9 9 9 1157020253 :=
  step p_8_9_9 p_8_9_9.swap p_8_9_9.swap.last (by decide) (by decide)

theorem p_9_9_10 : P 9 9 10 3190738238 :=
  step p_8_9_10 p_8_9_10.swap p_9_9_9 (by decide) (by decide)

theorem p_9_10_10 : P 9 10 10 9184185397 :=
  step p_8_10_10 p_9_9_10 p_9_9_10.last (by decide) (by decide)

theorem p_10_10_10 : P 10 10 10 27552556190 :=
  step p_9_10_10 p_9_10_10.swap p_9_10_10.swap.last (by decide) (by decide)

/-! ## Bounds in the registry’s statement format -/


public theorem upper_3_3_5 : UpperBound 3 3 5 59 := toUpper p_3_3_5

public theorem upper_3_3_6 : UpperBound 3 3 6 93 := toUpper p_3_3_6

public theorem upper_3_3_7 : UpperBound 3 3 7 142 := toUpper p_3_3_7

public theorem upper_3_3_8 : UpperBound 3 3 8 207 := toUpper p_3_3_8

public theorem upper_3_3_9 : UpperBound 3 3 9 289 := toUpper p_3_3_9

public theorem upper_3_3_10 : UpperBound 3 3 10 390 := toUpper p_3_3_10

public theorem upper_3_3_11 : UpperBound 3 3 11 513 := toUpper p_3_3_11

public theorem upper_3_3_12 : UpperBound 3 3 12 658 := toUpper p_3_3_12

public theorem upper_3_3_13 : UpperBound 3 3 13 829 := toUpper p_3_3_13

public theorem upper_3_3_14 : UpperBound 3 3 14 1026 := toUpper p_3_3_14

public theorem upper_3_3_15 : UpperBound 3 3 15 1253 := toUpper p_3_3_15

public theorem upper_3_3_16 : UpperBound 3 3 16 1510 := toUpper p_3_3_16

public theorem upper_3_4_4 : UpperBound 3 4 4 81 := toUpper p_3_4_4

public theorem upper_3_4_5 : UpperBound 3 4 5 170 := toUpper p_3_4_5

public theorem upper_3_4_6 : UpperBound 3 4 6 311 := toUpper p_3_4_6

public theorem upper_3_4_7 : UpperBound 3 4 7 525 := toUpper p_3_4_7

public theorem upper_3_4_8 : UpperBound 3 4 8 838 := toUpper p_3_4_8

public theorem upper_3_4_9 : UpperBound 3 4 9 1275 := toUpper p_3_4_9

public theorem upper_3_4_10 : UpperBound 3 4 10 1863 := toUpper p_3_4_10

public theorem upper_3_5_5 : UpperBound 3 5 5 401 := toUpper p_3_5_5

public theorem upper_3_5_6 : UpperBound 3 5 6 822 := toUpper p_3_5_6

public theorem upper_3_5_7 : UpperBound 3 5 7 1531 := toUpper p_3_5_7

public theorem upper_3_5_8 : UpperBound 3 5 8 2659 := toUpper p_3_5_8

public theorem upper_3_5_9 : UpperBound 3 5 9 4374 := toUpper p_3_5_9

public theorem upper_3_5_10 : UpperBound 3 5 10 6877 := toUpper p_3_5_10

public theorem upper_3_6_6 : UpperBound 3 6 6 1865 := toUpper p_3_6_6

public theorem upper_3_6_7 : UpperBound 3 6 7 3802 := toUpper p_3_6_7

public theorem upper_3_6_8 : UpperBound 3 6 8 7159 := toUpper p_3_6_8

public theorem upper_3_6_9 : UpperBound 3 6 9 12671 := toUpper p_3_6_9

public theorem upper_3_6_10 : UpperBound 3 6 10 21328 := toUpper p_3_6_10

public theorem upper_3_7_7 : UpperBound 3 7 7 8417 := toUpper p_3_7_7

public theorem upper_3_7_8 : UpperBound 3 7 8 17088 := toUpper p_3_7_8

public theorem upper_3_7_9 : UpperBound 3 7 9 32411 := toUpper p_3_7_9

public theorem upper_3_7_10 : UpperBound 3 7 10 58171 := toUpper p_3_7_10

public theorem upper_3_8_8 : UpperBound 3 8 8 37201 := toUpper p_3_8_8

public theorem upper_3_8_9 : UpperBound 3 8 9 75290 := toUpper p_3_8_9

public theorem upper_3_8_10 : UpperBound 3 8 10 143573 := toUpper p_3_8_10

public theorem upper_3_9_9 : UpperBound 3 9 9 161937 := toUpper p_3_9_9

public theorem upper_3_9_10 : UpperBound 3 9 10 326980 := toUpper p_3_9_10

public theorem upper_3_10_10 : UpperBound 3 10 10 696901 := toUpper p_3_10_10

public theorem upper_4_4_4 : UpperBound 4 4 4 242 := toUpper p_4_4_4

public theorem upper_4_4_5 : UpperBound 4 4 5 581 := toUpper p_4_4_5

public theorem upper_4_4_6 : UpperBound 4 4 6 1202 := toUpper p_4_4_6

public theorem upper_4_4_7 : UpperBound 4 4 7 2251 := toUpper p_4_4_7

public theorem upper_4_4_8 : UpperBound 4 4 8 3925 := toUpper p_4_4_8

public theorem upper_4_4_9 : UpperBound 4 4 9 6474 := toUpper p_4_4_9

public theorem upper_4_4_10 : UpperBound 4 4 10 10199 := toUpper p_4_4_10

public theorem upper_4_5_5 : UpperBound 4 5 5 1562 := toUpper p_4_5_5

public theorem upper_4_5_6 : UpperBound 4 5 6 3585 := toUpper p_4_5_6

public theorem upper_4_5_7 : UpperBound 4 5 7 7366 := toUpper p_4_5_7

public theorem upper_4_5_8 : UpperBound 4 5 8 13949 := toUpper p_4_5_8

public theorem upper_4_5_9 : UpperBound 4 5 9 24795 := toUpper p_4_5_9

public theorem upper_4_5_10 : UpperBound 4 5 10 41870 := toUpper p_4_5_10

public theorem upper_4_6_6 : UpperBound 4 6 6 9034 := toUpper p_4_6_6

public theorem upper_4_6_7 : UpperBound 4 6 7 20201 := toUpper p_4_6_7

public theorem upper_4_6_8 : UpperBound 4 6 8 41308 := toUpper p_4_6_8

public theorem upper_4_6_9 : UpperBound 4 6 9 78773 := toUpper p_4_6_9

public theorem upper_4_6_10 : UpperBound 4 6 10 141969 := toUpper p_4_6_10

public theorem upper_4_7_7 : UpperBound 4 7 7 48818 := toUpper p_4_7_7

public theorem upper_4_7_8 : UpperBound 4 7 8 107213 := toUpper p_4_7_8

public theorem upper_4_7_9 : UpperBound 4 7 9 218396 := toUpper p_4_7_9

public theorem upper_4_7_10 : UpperBound 4 7 10 418535 := toUpper p_4_7_10

public theorem upper_4_8_8 : UpperBound 4 8 8 251626 := toUpper p_4_8_8

public theorem upper_4_8_9 : UpperBound 4 8 9 545311 := toUpper p_4_8_9

public theorem upper_4_8_10 : UpperBound 4 8 10 1107418 := toUpper p_4_8_10

public theorem upper_4_9_9 : UpperBound 4 9 9 1252558 := toUpper p_4_9_9

public theorem upper_4_9_10 : UpperBound 4 9 10 2686955 := toUpper p_4_9_10

public theorem upper_4_10_10 : UpperBound 4 10 10 6070810 := toUpper p_4_10_10

public theorem upper_5_5_5 : UpperBound 5 5 5 4685 := toUpper p_5_5_5

public theorem upper_5_5_6 : UpperBound 5 5 6 11854 := toUpper p_5_5_6

public theorem upper_5_5_7 : UpperBound 5 5 7 26585 := toUpper p_5_5_7

public theorem upper_5_5_8 : UpperBound 5 5 8 54482 := toUpper p_5_5_8

public theorem upper_5_5_9 : UpperBound 5 5 9 104071 := toUpper p_5_5_9

public theorem upper_5_5_10 : UpperBound 5 5 10 187809 := toUpper p_5_5_10

public theorem upper_5_6_6 : UpperBound 5 6 6 32741 := toUpper p_5_6_6

public theorem upper_5_6_7 : UpperBound 5 6 7 79526 := toUpper p_5_6_7

public theorem upper_5_6_8 : UpperBound 5 6 8 175315 := toUpper p_5_6_8

public theorem upper_5_6_9 : UpperBound 5 6 9 358158 := toUpper p_5_6_9

public theorem upper_5_6_10 : UpperBound 5 6 10 687935 := toUpper p_5_6_10

public theorem upper_5_7_7 : UpperBound 5 7 7 207869 := toUpper p_5_7_7

public theorem upper_5_7_8 : UpperBound 5 7 8 490396 := toUpper p_5_7_8

public theorem upper_5_7_9 : UpperBound 5 7 9 1066949 := toUpper p_5_7_9

public theorem upper_5_7_10 : UpperBound 5 7 10 2173418 := toUpper p_5_7_10

public theorem upper_5_8_8 : UpperBound 5 8 8 1232417 := toUpper p_5_8_8

public theorem upper_5_8_9 : UpperBound 5 8 9 2844676 := toUpper p_5_8_9

public theorem upper_5_8_10 : UpperBound 5 8 10 6125511 := toUpper p_5_8_10

public theorem upper_5_9_9 : UpperBound 5 9 9 6941909 := toUpper p_5_9_9

public theorem upper_5_9_10 : UpperBound 5 9 10 15754374 := toUpper p_5_9_10

public theorem upper_5_10_10 : UpperBound 5 10 10 37579557 := toUpper p_5_10_10

public theorem upper_6_6_6 : UpperBound 6 6 6 98222 := toUpper p_6_6_6

public theorem upper_6_6_7 : UpperBound 6 6 7 257273 := toUpper p_6_6_7

public theorem upper_6_6_8 : UpperBound 6 6 8 607902 := toUpper p_6_6_8

public theorem upper_6_6_9 : UpperBound 6 6 9 1324217 := toUpper p_6_6_9

public theorem upper_6_6_10 : UpperBound 6 6 10 2700086 := toUpper p_6_6_10

public theorem upper_6_7_7 : UpperBound 6 7 7 722414 := toUpper p_6_7_7

public theorem upper_6_7_8 : UpperBound 6 7 8 1820711 := toUpper p_6_7_8

public theorem upper_6_7_9 : UpperBound 6 7 9 4211876 := toUpper p_6_7_9

public theorem upper_6_7_10 : UpperBound 6 7 10 9085379 := toUpper p_6_7_10

public theorem upper_6_8_8 : UpperBound 6 8 8 4873838 := toUpper p_6_8_8

public theorem upper_6_8_9 : UpperBound 6 8 9 11930389 := toUpper p_6_8_9

public theorem upper_6_8_10 : UpperBound 6 8 10 27141278 := toUpper p_6_8_10

public theorem upper_6_9_9 : UpperBound 6 9 9 30802686 := toUpper p_6_9_9

public theorem upper_6_9_10 : UpperBound 6 9 10 73698337 := toUpper p_6_9_10

public theorem upper_6_10_10 : UpperBound 6 10 10 184976230 := toUpper p_6_10_10

public theorem upper_7_7_7 : UpperBound 7 7 7 2167241 := toUpper p_7_7_7

public theorem upper_7_7_8 : UpperBound 7 7 8 5808662 := toUpper p_7_7_8

public theorem upper_7_7_9 : UpperBound 7 7 9 14232413 := toUpper p_7_7_9

public theorem upper_7_7_10 : UpperBound 7 7 10 32403170 := toUpper p_7_7_10

public theorem upper_7_8_8 : UpperBound 7 8 8 16491161 := toUpper p_7_8_8

public theorem upper_7_8_9 : UpperBound 7 8 9 42653962 := toUpper p_7_8_9

public theorem upper_7_8_10 : UpperBound 7 8 10 102198409 := toUpper p_7_8_10

public theorem upper_7_9_9 : UpperBound 7 9 9 116110609 := toUpper p_7_9_9

public theorem upper_7_9_10 : UpperBound 7 9 10 292007354 := toUpper p_7_9_10

public theorem upper_7_10_10 : UpperBound 7 10 10 768990937 := toUpper p_7_10_10

public theorem upper_8_8_8 : UpperBound 8 8 8 49473482 := toUpper p_8_8_8

public theorem upper_8_8_9 : UpperBound 8 8 9 134781405 := toUpper p_8_8_9

public theorem upper_8_8_10 : UpperBound 8 8 10 339178222 := toUpper p_8_8_10

public theorem upper_8_9_9 : UpperBound 8 9 9 385673418 := toUpper p_8_9_9

public theorem upper_8_9_10 : UpperBound 8 9 10 1016858993 := toUpper p_8_9_10

public theorem upper_8_10_10 : UpperBound 8 10 10 2802708922 := toUpper p_8_10_10

public theorem upper_9_9_9 : UpperBound 9 9 9 1157020253 := toUpper p_9_9_9

public theorem upper_9_9_10 : UpperBound 9 9 10 3190738238 := toUpper p_9_9_10

public theorem upper_9_10_10 : UpperBound 9 10 10 9184185397 := toUpper p_9_10_10

public theorem upper_10_10_10 : UpperBound 10 10 10 27552556190 := toUpper p_10_10_10

end LeapsInBounds.Proofs.ThreeColorBatch

end
