(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(** * ImgTop: the end of the program image

    The images of two builds, or of two programs, end at different addresses.  A file that more than one build loads
    names this end [img_top]: a field of the class [imgTopT], with a lower and an upper bound (the image starts at
    0x10000 and lies below ASan's low shadow).  The symbol records [HeapS.t] and [AsanS.t] hold one value of the class,
    [top]; Link/Rec_<Build>.v gives it.  For a program with ASan it is the image's end, in whole pages.  For a program
    without ASan it is one page more than that: the facts of [HeapS.t] leave 0x1000 bytes between an address and
    [img_top], and some objects lie in the image's last page.  So a proof may read [img_top] as a bound of the image,
    not as its end.  A shared walk has the class as a variable of its Section. *)
From Stdlib Require Import ZArith Bool.

Class imgTopT : Type := ImgTop {
  img_top : Z;
  img_top_lo : (0x10000 <= img_top)%Z;
  img_top_hi : (img_top <= 0x7fff7000)%Z
}.

Definition top_ok (x : Z) : bool := ((0x10000 <=? x) && (x <=? 0x7fff7000))%Z.
Lemma top_ok_lo (x : Z) : top_ok x = true -> (0x10000 <= x)%Z.
Proof. unfold top_ok. intro H. apply andb_prop in H. apply Z.leb_le. exact (proj1 H). Qed.
Lemma top_ok_hi (x : Z) : top_ok x = true -> (x <= 0x7fff7000)%Z.
Proof. unfold top_ok. intro H. apply andb_prop in H. apply Z.leb_le. exact (proj2 H). Qed.
(** A build's value: the number, and its bounds by computation ([mk_top n eq_refl]). *)
Definition mk_top (x : Z) (H : top_ok x = true) : imgTopT := ImgTop x (top_ok_lo x H) (top_ok_hi x H).

Lemma img_top_range {ZT : imgTopT} : (0x10000 <= img_top <= 0x7fff7000)%Z.
Proof. split; [apply img_top_lo | apply img_top_hi]. Qed.
(** The image box of the closing theorems: it lies below ASan's low shadow. *)
Lemma img_top_box {ZT : imgTopT} : (0 <= 0x10000 /\ 0x10000 + (img_top - 0x10000) <= 0x7fff8000)%Z.
Proof.
  split; [apply Z.leb_le; reflexivity |]. rewrite Z.add_comm, Z.sub_add.
  apply (Z.le_trans _ 0x7fff7000); [apply img_top_hi | apply Z.leb_le; reflexivity].
Qed.

Lemma img_top_64 {ZT : imgTopT} : (0 <= 0x10000 /\ 0x10000 + (img_top - 0x10000) <= 2 ^ 64)%Z.
Proof. split; [apply Z.leb_le; reflexivity |].
  eapply Z.le_trans; [apply img_top_box | apply Z.leb_le; reflexivity].
Qed.

(** Before the arithmetic solver runs: the bounds of a variable image end that the goal or a hypothesis names; for a
    build's own value, the number in its place. *)
Ltac top_number T := let v := eval vm_compute in (@img_top T) in change (@img_top T) with v in *.
Ltac top_fact T :=
  lazymatch T with
  | _ ?S => tryif is_var S then pose proof (@img_top_range T) else top_number T
  | _ => tryif is_var T then pose proof (@img_top_range T) else top_number T
  end.
Ltac top_facts :=
  lazymatch goal with
  | _ : (0x10000 <= @img_top _ <= 0x7fff7000)%Z |- _ => idtac
  | |- context [@img_top ?T] => top_fact T
  | _ : context [@img_top ?T] |- _ => top_fact T
  | _ => idtac
  end.
