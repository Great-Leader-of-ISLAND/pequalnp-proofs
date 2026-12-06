import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30357

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [2, 10], [4, 12], [5, 7], [3, 6], [7, 14], [3, 5], [0, 1], [1, 9], [1, 2], [2, 11], [2, 4], [4, 13], [3, 4], [0, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 6 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [170, 0, 0, 1, 84, 170, 170, 88, 170, 0, 116, 120, 124, 149, 170]), (13, [171, 2, 171, 0, 0, 171, 171, 22, 171, 171, 27, 58, 171, 0, 171]), (14, [0, 172, 172, 3, 8, 173, 173, 0, 14, 18, 172, 172, 172, 172, 0]), (4, [174, 175, 176, 0, 0, 4, 0, 177, 178, 179, 180, 181, 182, 183, 6]), (3, [184, 5, 185, 0, 186, 0, 187, 0, 188, 189, 190, 191, 192, 193, 194]), (7, [0, 0, 195, 196, 196, 197, 197, 0, 198, 199, 200, 201, 202, 203, 197]), (3, [184, 7, 204, 0, 186, 0, 205, 0, 188, 189, 190, 191, 206, 207, 194]), (7, [0, 0, 208, 196, 196, 197, 197, 0, 198, 199, 200, 201, 209, 210, 197]), (6, [211, 212, 212, 0, 9, 0, 0, 213, 214, 215, 212, 212, 212, 212, 13]), (4, [10, 175, 176, 0, 0, 216, 0, 217, 11, 12, 180, 181, 182, 183, 218]), (7, [0, 0, 219, 220, 196, 220, 220, 0, 221, 222, 200, 201, 223, 224, 220]), (7, [0, 0, 225, 196, 196, 226, 226, 0, 198, 199, 200, 201, 227, 228, 226]), (7, [0, 0, 229, 196, 196, 230, 230, 0, 198, 199, 200, 201, 231, 232, 230]), (5, [233, 234, 234, 235, 235, 0, 236, 0, 237, 238, 239, 240, 234, 234, 0]), (0, [0, 0, 15, 241, 241, 242, 242, 241, 0, 243, 244, 245, 16, 17, 242]), (4, [246, 175, 176, 0, 0, 247, 0, 248, 249, 250, 180, 181, 182, 183, 251]), (4, [252, 253, 254, 0, 0, 255, 0, 256, 257, 258, 259, 181, 182, 183, 260]), (4, [261, 262, 263, 0, 0, 264, 0, 265, 266, 267, 268, 181, 269, 183, 270]), (4, [271, 175, 176, 0, 0, 19, 0, 272, 273, 20, 180, 181, 182, 183, 21]), (8, [274, 0, 275, 274, 274, 276, 276, 274, 0, 0, 277, 278, 279, 280, 276]), (7, [0, 0, 229, 196, 196, 230, 230, 0, 198, 199, 200, 201, 231, 232, 230]), (8, [274, 0, 281, 274, 274, 276, 276, 274, 0, 0, 277, 278, 282, 283, 276]), (3, [184, 284, 23, 0, 186, 0, 24, 0, 188, 189, 190, 191, 25, 26, 285]), (4, [286, 175, 176, 0, 0, 185, 0, 287, 288, 289, 180, 181, 182, 183, 204]), (4, [290, 175, 176, 0, 0, 187, 0, 291, 292, 293, 180, 181, 182, 183, 205]), (4, [294, 253, 254, 0, 0, 192, 0, 295, 296, 297, 259, 181, 182, 183, 206]), (4, [298, 262, 263, 0, 0, 193, 0, 299, 300, 301, 268, 181, 269, 183, 207]), (14, [0, 172, 302, 28, 37, 173, 173, 0, 46, 53, 302, 302, 302, 302, 0]), (4, [174, 175, 176, 0, 0, 29, 0, 177, 178, 179, 180, 181, 182, 183, 32]), (3, [184, 30, 185, 0, 186, 0, 187, 0, 188, 189, 31, 191, 192, 193, 194]), (7, [0, 0, 195, 196, 196, 197, 197, 0, 198, 199, 303, 201, 202, 203, 197]), (1, [304, 0, 0, 305, 305, 304, 304, 305, 304, 304, 0, 306, 307, 308, 304])]
private def br_1 : List (Nat × List Nat) := [(5, [309, 234, 310, 311, 33, 0, 236, 0, 312, 313, 310, 310, 310, 310, 0]), (6, [314, 315, 316, 0, 34, 0, 0, 317, 318, 319, 316, 316, 316, 316, 235]), (3, [184, 35, 204, 0, 186, 0, 205, 0, 188, 189, 36, 191, 206, 207, 194]), (7, [0, 0, 208, 196, 196, 197, 197, 0, 198, 199, 320, 201, 209, 210, 197]), (1, [304, 0, 0, 305, 305, 304, 304, 305, 304, 304, 0, 306, 321, 322, 304]), (6, [211, 212, 323, 0, 38, 0, 0, 213, 214, 215, 323, 323, 323, 323, 45]), (4, [39, 175, 176, 0, 0, 216, 0, 217, 41, 43, 180, 181, 182, 183, 218]), (7, [0, 0, 219, 220, 196, 220, 220, 0, 221, 222, 40, 201, 223, 224, 220]), (1, [324, 0, 0, 325, 324, 326, 325, 325, 327, 328, 0, 329, 330, 331, 332]), (7, [0, 0, 225, 196, 196, 226, 226, 0, 198, 199, 42, 201, 227, 228, 226]), (1, [333, 0, 0, 305, 305, 333, 333, 305, 333, 333, 0, 306, 334, 335, 333]), (1, [336, 0, 0, 305, 305, 336, 336, 305, 336, 44, 0, 306, 337, 338, 336]), (7, [0, 0, 339, 196, 196, 340, 340, 0, 198, 199, 333, 201, 341, 342, 340]), (5, [233, 234, 310, 235, 235, 0, 236, 0, 237, 238, 310, 240, 310, 310, 0]), (0, [0, 0, 47, 241, 241, 242, 242, 241, 0, 243, 48, 245, 51, 52, 242]), (4, [246, 175, 176, 0, 0, 247, 0, 248, 249, 250, 180, 181, 182, 183, 251]), (1, [343, 0, 0, 305, 305, 344, 344, 305, 344, 344, 0, 345, 49, 50, 344]), (4, [346, 175, 347, 0, 0, 307, 0, 348, 334, 337, 349, 181, 182, 183, 321]), (4, [346, 175, 350, 0, 0, 308, 0, 348, 335, 338, 351, 181, 352, 183, 322]), (4, [252, 253, 254, 0, 0, 255, 0, 256, 257, 258, 259, 181, 182, 183, 260]), (4, [261, 262, 263, 0, 0, 264, 0, 265, 266, 267, 268, 181, 269, 183, 270]), (4, [271, 175, 176, 0, 0, 54, 0, 272, 273, 55, 180, 181, 182, 183, 57]), (8, [274, 0, 275, 274, 274, 276, 276, 274, 0, 0, 353, 278, 279, 280, 276]), (1, [354, 0, 0, 305, 305, 336, 336, 305, 355, 56, 0, 356, 337, 338, 336]), (7, [0, 0, 339, 196, 196, 340, 340, 0, 198, 199, 333, 201, 341, 342, 340]), (8, [274, 0, 281, 274, 274, 276, 276, 274, 0, 0, 357, 278, 282, 283, 276]), (4, [59, 175, 176, 0, 0, 69, 0, 217, 73, 76, 180, 181, 182, 183, 78]), (14, [0, 172, 358, 174, 60, 174, 174, 0, 346, 271, 302, 359, 360, 361, 0]), (5, [61, 234, 362, 363, 65, 0, 363, 0, 364, 365, 310, 366, 367, 368, 0]), (6, [211, 369, 370, 0, 62, 0, 0, 371, 214, 215, 372, 370, 370, 370, 233]), (7, [0, 0, 219, 220, 196, 220, 220, 0, 221, 222, 63, 64, 223, 224, 220]), (1, [324, 0, 0, 325, 324, 373, 325, 325, 327, 328, 0, 329, 330, 331, 332])]
private def br_2 : List (Nat × List Nat) := [(10, [374, 374, 0, 375, 374, 376, 375, 375, 377, 378, 0, 0, 379, 380, 381]), (6, [314, 369, 370, 0, 66, 0, 0, 371, 318, 319, 372, 370, 370, 370, 233]), (7, [0, 0, 219, 220, 196, 220, 220, 0, 221, 222, 67, 68, 223, 224, 220]), (1, [324, 0, 0, 325, 324, 373, 325, 325, 327, 328, 0, 329, 330, 331, 332]), (10, [374, 374, 0, 375, 374, 376, 375, 375, 377, 378, 0, 0, 379, 380, 381]), (3, [184, 70, 185, 0, 186, 0, 187, 0, 188, 189, 71, 72, 192, 193, 285]), (7, [0, 0, 195, 196, 196, 197, 197, 0, 198, 199, 303, 382, 202, 203, 197]), (1, [304, 0, 0, 383, 383, 304, 304, 383, 304, 304, 0, 384, 307, 308, 304]), (10, [385, 385, 0, 386, 386, 385, 385, 385, 385, 385, 0, 0, 387, 388, 385]), (7, [0, 0, 225, 196, 196, 226, 226, 0, 198, 199, 74, 75, 227, 228, 226]), (1, [333, 0, 0, 383, 383, 333, 333, 383, 333, 333, 0, 389, 334, 335, 333]), (10, [390, 390, 0, 386, 386, 390, 390, 386, 390, 390, 0, 0, 391, 392, 390]), (10, [393, 386, 0, 386, 386, 393, 393, 386, 393, 77, 0, 0, 394, 395, 393]), (7, [0, 0, 396, 196, 196, 230, 230, 0, 198, 199, 397, 390, 398, 399, 230]), (5, [309, 234, 366, 311, 79, 0, 236, 0, 312, 313, 310, 366, 366, 366, 0]), (6, [314, 315, 400, 0, 80, 0, 0, 317, 318, 319, 316, 400, 400, 400, 235]), (3, [184, 81, 204, 0, 186, 0, 205, 0, 188, 189, 82, 83, 206, 207, 285]), (7, [0, 0, 208, 196, 196, 197, 197, 0, 198, 199, 320, 401, 209, 210, 197]), (1, [304, 0, 0, 383, 383, 304, 304, 383, 304, 304, 0, 402, 321, 322, 304]), (10, [385, 385, 0, 386, 386, 385, 385, 385, 385, 385, 0, 0, 403, 404, 385]), (4, [405, 406, 85, 0, 0, 407, 0, 408, 409, 410, 411, 181, 86, 87, 412]), (11, [413, 413, 0, 413, 0, 413, 413, 413, 413, 413, 413, 0, 414, 415, 413]), (2, [416, 416, 0, 416, 0, 416, 416, 416, 416, 416, 416, 416, 0, 417, 416]), (12, [418, 418, 418, 418, 0, 418, 418, 418, 418, 418, 418, 418, 0, 0, 418]), (3, [89, 419, 420, 0, 421, 0, 102, 0, 103, 106, 422, 423, 424, 425, 108]), (4, [90, 175, 176, 0, 0, 426, 0, 408, 100, 101, 180, 181, 182, 183, 427]), (14, [0, 428, 358, 174, 91, 174, 174, 0, 429, 430, 431, 432, 360, 361, 0]), (5, [92, 433, 362, 363, 96, 0, 363, 0, 434, 435, 436, 437, 367, 368, 0]), (7, [0, 0, 219, 220, 93, 220, 220, 0, 221, 222, 94, 95, 223, 224, 220]), (11, [438, 439, 0, 439, 0, 439, 439, 439, 438, 438, 439, 0, 440, 441, 439]), (1, [324, 0, 0, 325, 324, 373, 325, 325, 327, 328, 0, 329, 330, 331, 332]), (10, [374, 374, 0, 375, 374, 376, 375, 375, 377, 378, 0, 0, 379, 380, 381])]
private def br_3 : List (Nat × List Nat) := [(7, [0, 0, 219, 220, 97, 220, 220, 0, 221, 222, 98, 99, 223, 224, 220]), (11, [438, 439, 0, 439, 0, 439, 439, 439, 438, 438, 439, 0, 440, 441, 439]), (1, [324, 0, 0, 325, 324, 373, 325, 325, 327, 328, 0, 329, 330, 331, 332]), (10, [374, 374, 0, 375, 374, 376, 375, 375, 377, 378, 0, 0, 379, 380, 381]), (7, [0, 0, 225, 226, 442, 443, 443, 0, 444, 445, 446, 447, 227, 228, 443]), (7, [0, 0, 229, 230, 448, 443, 443, 0, 444, 445, 449, 450, 231, 232, 443]), (4, [290, 175, 176, 0, 0, 187, 0, 291, 292, 293, 180, 181, 182, 183, 205]), (4, [451, 175, 176, 0, 0, 452, 0, 453, 104, 105, 180, 181, 182, 183, 454]), (7, [0, 0, 225, 226, 442, 455, 455, 0, 442, 456, 446, 447, 227, 228, 455]), (0, [0, 0, 250, 457, 458, 242, 242, 459, 0, 460, 461, 462, 258, 267, 242]), (4, [463, 175, 176, 0, 0, 464, 0, 465, 466, 107, 180, 181, 182, 183, 467]), (7, [0, 0, 229, 230, 448, 468, 468, 0, 442, 448, 449, 450, 231, 232, 468]), (14, [0, 469, 470, 471, 471, 173, 173, 0, 109, 113, 472, 473, 474, 475, 0]), (4, [429, 175, 176, 0, 0, 476, 0, 477, 110, 111, 180, 181, 182, 183, 112]), (7, [0, 0, 225, 226, 442, 478, 478, 0, 479, 480, 446, 447, 227, 228, 226]), (0, [0, 0, 250, 457, 481, 242, 242, 482, 0, 483, 484, 485, 258, 267, 242]), (0, [0, 0, 251, 486, 487, 242, 242, 482, 0, 483, 488, 489, 260, 270, 242]), (4, [430, 175, 176, 0, 0, 490, 0, 491, 492, 114, 180, 181, 182, 183, 115]), (7, [0, 0, 229, 230, 448, 478, 478, 0, 479, 480, 449, 450, 231, 232, 230]), (8, [276, 0, 281, 493, 494, 276, 276, 495, 0, 0, 357, 496, 282, 283, 276]), (4, [497, 406, 117, 0, 0, 498, 0, 408, 499, 500, 411, 181, 118, 119, 501]), (11, [413, 413, 0, 413, 0, 413, 413, 413, 413, 413, 413, 0, 414, 415, 413]), (2, [416, 416, 0, 416, 0, 416, 416, 416, 416, 416, 416, 416, 0, 417, 416]), (12, [418, 418, 418, 418, 0, 418, 418, 418, 418, 418, 418, 418, 0, 0, 418]), (4, [502, 406, 121, 0, 0, 503, 0, 408, 504, 505, 411, 181, 122, 123, 506]), (11, [413, 413, 0, 413, 0, 413, 413, 413, 413, 413, 413, 0, 414, 415, 413]), (2, [416, 416, 0, 416, 0, 416, 416, 416, 416, 416, 416, 416, 0, 417, 416]), (12, [418, 418, 418, 418, 0, 418, 418, 418, 418, 418, 418, 418, 0, 0, 418]), (13, [507, 125, 171, 0, 0, 507, 507, 133, 507, 507, 141, 145, 507, 0, 507]), (2, [508, 126, 0, 127, 0, 508, 508, 128, 508, 508, 129, 130, 0, 131, 508]), (4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515]), (4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515])]
private def br_4 : List (Nat × List Nat) := [(4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515]), (4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515]), (4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515]), (4, [516, 253, 254, 0, 0, 517, 0, 511, 518, 519, 259, 181, 417, 132, 520]), (12, [418, 418, 418, 418, 0, 418, 418, 418, 418, 418, 418, 418, 0, 0, 418]), (2, [508, 134, 0, 135, 0, 508, 508, 136, 508, 508, 137, 138, 0, 139, 508]), (4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515]), (4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515]), (4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515]), (4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515]), (4, [509, 253, 254, 0, 0, 510, 0, 511, 512, 513, 259, 181, 416, 514, 515]), (4, [516, 253, 254, 0, 0, 517, 0, 511, 518, 519, 259, 181, 417, 140, 520]), (12, [418, 418, 418, 418, 0, 418, 418, 418, 418, 418, 418, 418, 0, 0, 418]), (11, [521, 142, 0, 143, 0, 521, 521, 144, 521, 521, 521, 0, 521, 521, 521]), (4, [439, 253, 414, 0, 0, 522, 0, 511, 523, 524, 259, 181, 525, 526, 527]), (4, [439, 528, 414, 0, 0, 522, 0, 529, 523, 524, 259, 181, 525, 526, 527]), (4, [439, 528, 414, 0, 0, 522, 0, 511, 523, 524, 259, 181, 525, 526, 527]), (11, [530, 146, 0, 147, 0, 530, 530, 148, 530, 530, 521, 0, 530, 530, 530]), (4, [439, 253, 414, 0, 0, 522, 0, 511, 523, 524, 259, 181, 525, 526, 527]), (4, [439, 531, 414, 0, 0, 522, 0, 532, 523, 524, 533, 181, 525, 526, 527]), (4, [439, 531, 414, 0, 0, 522, 0, 511, 523, 524, 533, 181, 525, 526, 527]), (13, [534, 150, 171, 0, 0, 534, 534, 156, 534, 534, 162, 166, 507, 0, 534]), (12, [535, 151, 535, 152, 0, 535, 535, 153, 535, 535, 154, 155, 0, 0, 535]), (4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541]), (4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541]), (4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541]), (4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541]), (4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541]), (12, [535, 157, 535, 158, 0, 535, 535, 159, 535, 535, 160, 161, 0, 0, 535]), (4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541]), (4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541]), (4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541])]
private def br_5 : List (Nat × List Nat) := [(4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541]), (4, [536, 262, 263, 0, 0, 537, 0, 538, 539, 540, 268, 181, 269, 418, 541]), (11, [542, 163, 0, 164, 0, 542, 542, 165, 542, 542, 542, 0, 521, 542, 542]), (4, [439, 262, 415, 0, 0, 522, 0, 538, 523, 524, 268, 181, 543, 526, 527]), (4, [439, 544, 415, 0, 0, 522, 0, 545, 523, 524, 268, 181, 543, 526, 527]), (4, [439, 544, 415, 0, 0, 522, 0, 538, 523, 524, 268, 181, 543, 526, 527]), (11, [546, 167, 0, 168, 0, 546, 546, 169, 546, 546, 542, 0, 530, 546, 546]), (4, [439, 262, 415, 0, 0, 522, 0, 538, 523, 524, 268, 181, 543, 526, 527]), (4, [439, 547, 415, 0, 0, 522, 0, 548, 523, 524, 549, 181, 543, 526, 527]), (4, [439, 547, 415, 0, 0, 522, 0, 538, 523, 524, 549, 181, 543, 526, 527])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(158, 17249), (3226, 29541), (921, 31846), (159, 16480), (23, 16488), (22, 17385), (20, 17385), (151, 16488), (278, 16488), (532, 16488), (1044, 17385), (2064, 30703), (4112, 17385), (8208, 17385), (793, 31974), (3251, 12364), (24, 32743), (183, 72), (792, 31975), (536, 32231), (3096, 29671), (2072, 30695), (183, 12360), (183, 8264), (16408, 16359), (19507, 12492), (152, 32615), (30, 16608), (920, 31847), (664, 32103), (3224, 29543), (2200, 30567)]
private def lf_1 : List (Nat × Nat) := [(16439, 12488), (16439, 8392), (19475, 12364), (16407, 72), (16407, 12360), (16407, 8264), (19475, 12524), (16407, 12520), (16407, 8424), (16440, 16199), (16440, 15430), (16440, 16327), (16440, 16198), (16440, 15942), (16432, 16335), (150, 17257), (16400, 16367), (3091, 28908), (23, 16616), (23, 17384), (23, 17128), (23, 28904), (23, 24808), (3346, 28908), (278, 16616), (278, 28904), (278, 24808), (3602, 28908), (532, 16616), (532, 28904), (532, 24808), (825, 31942)]
private def lf_2 : List (Nat × Nat) := [(921, 15462), (56, 32711), (159, 96), (824, 31943), (568, 32199), (3128, 29639), (2104, 30663), (153, 32614), (158, 16481), (665, 32102), (3225, 29542), (2201, 30566), (21, 17256), (19762, 12493), (149, 17256), (3346, 28909), (3602, 28909), (19730, 12525), (4113, 17256), (22, 29673), (20, 29673), (16694, 12489), (4241, 17256), (278, 28905), (532, 28905), (1044, 29673), (16662, 12521), (8209, 17256), (22, 25577), (20, 25577), (16694, 8393), (8337, 17256)]
private def lf_3 : List (Nat × Nat) := [(278, 24809), (532, 24809), (1044, 25577), (4112, 25577), (16662, 8425), (23, 17000), (151, 17000), (278, 17000), (409, 32358), (20018, 12749), (158, 16737), (3481, 29286), (2457, 30310), (16948, 12745), (16948, 8649), (19986, 12781), (16916, 12777), (16916, 8681), (3098, 29669), (17177, 15590), (3091, 12364), (3219, 12364), (3346, 12364), (3602, 12364), (23, 72), (151, 72), (278, 72), (532, 72), (23, 12360), (151, 12360), (278, 12360), (532, 12360)]
private def lf_4 : List (Nat × Nat) := [(23, 8264), (151, 8264), (278, 8264), (532, 8264), (921, 31844), (3248, 12366), (1052, 17379), (154, 32613), (2202, 30565), (17205, 12490), (17205, 8394), (16534, 873), (921, 15460), (16407, 104), (16407, 872), (16407, 616), (56, 16199), (56, 15430), (56, 15428), (56, 16327), (56, 16198), (56, 15942), (19600, 12366), (17173, 12522), (17173, 8426), (16440, 15428), (19, 31980), (789, 16618), (16435, 15564), (275, 31980), (531, 31980), (2067, 29932)]
private def lf_5 : List (Nat × Nat) := [(789, 28906), (789, 24810), (16403, 15596), (1180, 17251), (788, 28907), (788, 24811), (532, 16875), (532, 29163), (532, 25067), (156, 17251), (530, 16616), (4248, 17251), (8344, 17251), (155, 32612), (1181, 17250), (2203, 30564), (23, 17256), (20, 29675), (151, 17256), (1044, 29675), (20, 25579), (1044, 25579), (4112, 25579), (19761, 12494), (155, 32356), (411, 32356), (2203, 30308), (19729, 12526), (3091, 28780), (921, 30820), (23, 28776), (23, 24680)]
private def lf_6 : List (Nat × Nat) := [(3091, 12396), (23, 104), (23, 872), (23, 616), (921, 14436), (23, 12392), (23, 8296), (825, 15430), (825, 14404), (825, 15558), (825, 15428), (51, 15564), (1043, 30956), (789, 17642), (1075, 14540), (1299, 30956), (1555, 30956), (789, 29930), (789, 25834), (17427, 14572), (2224, 13390), (154, 31589), (2227, 13388), (2072, 18403), (1178, 31589), (17205, 13514), (17205, 9418), (2322, 29932), (2200, 18275), (788, 29931), (788, 25835), (532, 17899)]
private def lf_7 : List (Nat × Nat) := [(532, 30187), (532, 26091), (156, 18275), (1688, 31079), (4248, 18275), (8344, 18275), (56, 14404), (18576, 13390), (18451, 13388), (17173, 13546), (17173, 9450), (785, 31982), (3090, 29677), (17201, 15566), (3218, 29549), (784, 31983), (528, 32239), (3088, 29679), (17169, 15598), (20, 20459), (20, 32747), (20, 28651), (4112, 20463), (4112, 28655), (8208, 24559), (30, 17377), (28, 17377), (24, 17377), (1052, 17377), (2072, 17377), (4120, 17377), (8216, 17377)]
private def lf_8 : List (Nat × Nat) := [(3250, 13133), (19602, 13133), (913, 31854), (3091, 29548), (3091, 29292), (913, 31852), (913, 30828), (913, 15470), (3091, 13164), (3091, 12908), (913, 15468), (913, 14444), (152, 20323), (789, 19690), (789, 31978), (789, 27882), (912, 31855), (31, 16608), (31, 17376), (31, 17120), (3984, 28783), (2960, 29807), (656, 32111), (3728, 29039), (2704, 30063), (3091, 13132), (3251, 13132), (3219, 13132), (19475, 13132), (286, 16608), (286, 17120), (532, 16617)]
private def lf_9 : List (Nat × Nat) := [(657, 15694), (286, 16609), (286, 17121), (3729, 12622), (2705, 13646), (3091, 12876), (3251, 12876), (3219, 12876), (3346, 12876), (19475, 12876), (540, 16608), (16414, 993), (16412, 993), (16408, 993), (17436, 993), (18456, 993), (20504, 993), (24600, 993), (3251, 29516), (3219, 29548), (16415, 224), (16415, 992), (16415, 736), (657, 32110), (16670, 225), (16670, 737), (3729, 29038), (2705, 30062), (16662, 233), (16401, 15598), (19473, 12526), (18449, 13550)]
private def lf_10 : List (Nat × Nat) := [(3251, 29260), (3219, 29292), (3346, 29292), (16916, 489), (16657, 15598), (16924, 481), (18705, 13550), (3857, 28910), (20273, 12494), (3856, 28911), (3600, 29167), (20241, 12526), (2833, 29934), (19249, 13518), (2832, 29935), (2576, 30191), (19217, 13550), (158, 29537), (3226, 17253), (4881, 19694), (21297, 3278), (150, 29545), (4880, 19695), (4624, 19951), (8208, 20463), (21265, 3310), (4881, 27886), (21297, 11470), (4880, 27887), (4624, 28143), (21265, 11502), (158, 32609)]
private def lf_11 : List (Nat × Nat) := [(17205, 3274), (788, 19691), (532, 19947), (4112, 20459), (8208, 20459), (17173, 3306), (22, 32745), (150, 32617), (158, 31585), (22, 31721), (150, 31593), (1044, 31721), (158, 25441), (3226, 21349), (8977, 23790), (25393, 7374), (150, 25449), (8976, 23791), (8720, 24047), (25361, 7406), (158, 28513), (4112, 28651), (22, 28649), (150, 28521), (158, 27489), (22, 27625), (150, 27497), (1044, 27625)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 170 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 170
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

private def g_s1 : Graph := extend g_0 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 2 (extend g_s1 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 22 (extend g_s1 13 7) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 28 (extend g_s2 14 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 37 (extend g_s2 14 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 46 (extend g_s2 14 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 53 (extend g_s2 14 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 921) (b := 31846) sub' (by decide)
  · exact good_sound (a := 921) (b := 31844) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_2
  · exact sound deg 5 37 _ sub' cert_3
  · exact good_sound (a := 159) (b := 16480) sub' (by decide)
  · exact good_sound (a := 159) (b := 16480) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 46 _ sub' cert_4
  · exact sound deg 4 53 _ sub' cert_5
  · exact good_sound (a := 921) (b := 31844) sub' (by decide)
  · exact good_sound (a := 921) (b := 31844) sub' (by decide)
  · exact good_sound (a := 921) (b := 31844) sub' (by decide)
  · exact good_sound (a := 921) (b := 31844) sub' (by decide)
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_s1 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 59 (extend g_s3 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 69 (extend g_s3 4 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 73 (extend g_s3 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 76 (extend g_s3 4 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 78 (extend g_s3 4 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 59 _ sub' cert_6
  · exact good_sound (a := 22) (b := 17385) sub' (by decide)
  · exact good_sound (a := 20) (b := 17385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact sound deg 3 69 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact good_sound (a := 150) (b := 17257) sub' (by decide)
  · exact sound deg 3 73 _ sub' cert_8
  · exact sound deg 3 76 _ sub' cert_9
  · exact good_sound (a := 1044) (b := 17385) sub' (by decide)
  · exact good_sound (a := 2064) (b := 30703) sub' (by decide)
  · exact good_sound (a := 4112) (b := 17385) sub' (by decide)
  · exact good_sound (a := 8208) (b := 17385) sub' (by decide)
  · exact sound deg 5 78 _ sub' cert_10

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3226) (b := 29541) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_0
  · exact good_sound (a := 3226) (b := 29541) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3226) (b := 29541) sub' (by decide)
  · exact good_sound (a := 3226) (b := 29541) sub' (by decide)
  · exact sound deg 3 22 _ sub' cert_1
  · exact good_sound (a := 3226) (b := 29541) sub' (by decide)
  · exact good_sound (a := 3226) (b := 29541) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 3226) (b := 29541) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3226) (b := 29541) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 84 (extend g_0 9 4) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 9 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 89 (extend g_s4 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 102 (extend g_s4 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 103 (extend g_s4 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 106 (extend g_s4 3 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 108 (extend g_s4 3 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 89 _ sub' cert_12
  · exact good_sound (a := 30) (b := 17377) sub' (by decide)
  · exact good_sound (a := 28) (b := 17377) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24) (b := 17377) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 102 _ sub' cert_13
  · exact absurd (by decide) hn
  · exact sound deg 3 103 _ sub' cert_14
  · exact sound deg 3 106 _ sub' cert_15
  · exact good_sound (a := 1052) (b := 17377) sub' (by decide)
  · exact good_sound (a := 2072) (b := 17377) sub' (by decide)
  · exact good_sound (a := 4120) (b := 17377) sub' (by decide)
  · exact good_sound (a := 8216) (b := 17377) sub' (by decide)
  · exact sound deg 4 108 _ sub' cert_16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 116 (extend g_0 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 120 (extend g_0 9 11) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 125 (extend g_s5 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 133 (extend g_s5 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 141 (extend g_s5 13 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 145 (extend g_s5 13 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 158) (b := 29537) sub' (by decide)
  · exact sound deg 4 125 _ sub' cert_19
  · exact good_sound (a := 3226) (b := 29541) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 158) (b := 29537) sub' (by decide)
  · exact good_sound (a := 158) (b := 29537) sub' (by decide)
  · exact sound deg 4 133 _ sub' cert_20
  · exact good_sound (a := 158) (b := 29537) sub' (by decide)
  · exact good_sound (a := 158) (b := 29537) sub' (by decide)
  · exact sound deg 3 141 _ sub' cert_21
  · exact sound deg 3 145 _ sub' cert_22
  · exact good_sound (a := 158) (b := 29537) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 158) (b := 29537) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 4 149 (extend g_0 9 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 158) (b := 17249) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact sound deg 3 84 _ sub' cert_11
  · exact good_sound (a := 158) (b := 17249) sub' (by decide)
  · exact good_sound (a := 158) (b := 17249) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 158) (b := 17249) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 116 _ sub' cert_17
  · exact sound deg 3 120 _ sub' cert_18
  · exact node_5 deg sub'
  · exact sound deg 4 149 _ sub' cert_23
  · exact good_sound (a := 158) (b := 17249) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30357

theorem PEqualNP.Outside.L_lib_30357 : let N : List (List ℕ) := [[1, 8], [2, 10], [4, 12], [5, 7], [3, 6], [7, 14], [3, 5], [0, 1], [1, 9], [1, 2], [2, 11], [2, 4], [4, 13], [3, 4], [0, 7]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30357.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
