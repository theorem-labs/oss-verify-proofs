(*         (Part D, unit E, E16 raw deflate,           ): the wrap values D6U's read_buf walk covers. read_buf (deflate.c)
   updates strm->adler with adler32 at wrap 1 and with crc32 at wrap 2, and leaves it alone at any other wrap. The
   fill_window walk and every block function's SAFE carry [rb_wrap (ds_wrap s)] and only pass it on. E16: wrap 0 (raw)
   and wrap 1 (zlib). E14 (gzip,             's ruling (a')): wrap 2, with the crc32 branch in FillWin6uB (and in
   D6S's FillWin6B on the efl image). *)
From Stdlib Require Import ZArith Lia.
Local Open Scope Z_scope.

Definition rb_wrap (w : Z) : Prop := w = 0 \/ w = 1 \/ w = 2.

Lemma rb_wrap_1 : rb_wrap 1.
Proof. right; left; reflexivity. Qed.

Lemma rb_wrap_0 : rb_wrap 0.
Proof. left; reflexivity. Qed.

Lemma rb_wrap_2 : rb_wrap 2.
Proof. right; right; reflexivity. Qed.

Lemma rb_wrap_of_1 : forall w, w = 1 -> rb_wrap w.
Proof. intros w ->; exact rb_wrap_1. Qed.

(** the case split read_buf's walk makes *)
Lemma rb_wrap_cases : forall w, rb_wrap w -> w = 0 \/ w = 1 \/ w = 2.
Proof. intros w H; exact H. Qed.
