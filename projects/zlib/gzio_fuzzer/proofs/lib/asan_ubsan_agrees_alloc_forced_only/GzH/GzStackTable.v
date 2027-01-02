(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 451c6e0629af431859fb780078b7fdd7 *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzContracts.
Import ListNotations.
Local Open Scope Z_scope.

(** The callees outside [GzContracts.gz_callee] that a gz function calls. *)
Inductive gz_xcallee : Type :=
| XRead | XInflateInit2_ | XInflate | XInflateReset | XVsnprintf | XMemmove | XMemchr | XFcntl.

Definition gzio_xcallee_pc (x : gz_xcallee) : Z :=
  match x with
  | XRead => 0x2c4f4
  | XInflateInit2_ => 0x20d34
  | XInflate => 0x20ec0
  | XInflateReset => 0x20bb0
  | XVsnprintf => 0x2b72c
  | XMemmove => 0x2bda4
  | XMemchr => 0x2b8d4
  | XFcntl => 0x2448c
  end.

Definition lmax (l : list Z) : Z := fold_right Z.max 0 l.

(** A frame of [n] bytes with these calls and tail jumps. *)
Definition fr (n : Z) (calls tails : list Z) : Z := lmax ((n + lmax calls) :: tails).

Lemma lmax_nonneg : forall l, 0 <= lmax l.
Proof.
  induction l as [|x l IH]; unfold lmax in *; cbn [fold_right]; [apply Z.le_refl|].
  apply (Z.le_trans _ _ _ IH). apply Z.le_max_r.
Qed.

Lemma lmax_in : forall l x, In x l -> x <= lmax l.
Proof.
  induction l as [|y l IH]; intros x H; [destruct H|]. unfold lmax in *. cbn [fold_right].
  destruct H as [<-|H]; [apply Z.le_max_l|]. apply (Z.le_trans _ _ _ (IH x H)). apply Z.le_max_r.
Qed.

Lemma fr_call : forall n calls tails x, In x calls -> n + x <= fr n calls tails.
Proof.
  intros n calls tails x H. unfold fr. pose proof (lmax_in _ _ H).
  pose proof (lmax_in ((n + lmax calls) :: tails) (n + lmax calls) (or_introl eq_refl)). lia.
Qed.

Lemma fr_tail : forall n calls tails x, In x tails -> x <= fr n calls tails.
Proof. intros n calls tails x H. unfold fr. apply lmax_in. right. exact H. Qed.

Lemma fr_ge : forall n calls tails, n <= fr n calls tails.
Proof.
  intros n calls tails. unfold fr. pose proof (lmax_nonneg calls).
  pose proof (lmax_in ((n + lmax calls) :: tails) (n + lmax calls) (or_introl eq_refl)). lia.
Qed.

Lemma fr_call_le : forall n calls tails x y, In y calls -> x <= n + y -> x <= fr n calls tails.
Proof. intros n calls tails x y H E. pose proof (fr_call n calls tails y H). lia. Qed.

Lemma fr_tail_le : forall n calls tails x y, In y tails -> x <= y -> x <= fr n calls tails.
Proof. intros n calls tails x y H E. pose proof (fr_tail n calls tails y H). lia. Qed.

Ltac in_tac := cbn [In]; repeat (first [left; reflexivity | right]).
Ltac in_strict := cbn [In]; solve [repeat (first [left; reflexivity | right])].

(** [x <= fr n calls tails], every budget in it unfolded: [x] a call's budget plus at most the
    frame, or at most a tail jump's budget (recursively). *)
Ltac stk_go :=
  lazymatch goal with
  | |- ?x <= fr _ _ ?tails =>
      first [ apply fr_call; in_strict
            | apply fr_tail; in_strict
            | lazymatch x with ?N + ?z => apply (fr_call_le _ _ _ _ z); [in_strict | lia] end
            | stk_tails tails ]
  end
with stk_tails tails :=
  lazymatch tails with
  | ?y :: ?rest => first [ apply (fr_tail_le _ _ _ _ y); [in_strict | stk_go] | stk_tails rest ]
  end.

Section Table.
Variable cs : gz_callee -> Z.
Variable xs : gz_xcallee -> Z.

(** gz_open (0x17074): frame 80; calls default_malloc strlen snprintf fcntl free open __lseek. *)
Definition sk_Gz_open : Z := fr 80 [cs CMalloc; cs CStrlen; cs CSnprintf; xs XFcntl; cs CFree; cs COpen; cs CLseek] [].
(** gzopen (0x17068): frame 0; tail gz_open. *)
Definition sk_Gzopen : Z := fr 0 [] [sk_Gz_open].
(** gzbuffer (0x17448): frame 0. *)
Definition sk_Gzbuffer : Z := fr 0 [] [].
(** gzrewind (0x17494): frame 16; calls __lseek free. *)
Definition sk_Gzrewind : Z := fr 16 [cs CLseek; cs CFree] [].
(** gzseek64 (0x17578): frame 32; calls __lseek free gzrewind. *)
Definition sk_Gzseek64 : Z := fr 32 [cs CLseek; cs CFree; sk_Gzrewind] [].
(** gz_error (0x17730): frame 48; calls free strlen default_malloc; tail snprintf. *)
Definition sk_Gz_error : Z := fr 48 [cs CFree; cs CStrlen; cs CMalloc] [cs CSnprintf].
(** gzseek (0x1782c): frame 0; tail gzseek64. *)
Definition sk_Gzseek : Z := fr 0 [] [sk_Gzseek64].
(** gztell (0x17830): frame 0. *)
Definition sk_Gztell : Z := fr 0 [] [].
(** gzoffset (0x17878): frame 16; calls __lseek. *)
Definition sk_Gzoffset : Z := fr 16 [cs CLseek] [].
(** gzeof (0x178f4): frame 0. *)
Definition sk_Gzeof : Z := fr 0 [] [].
(** gzerror (0x17918): frame 0. *)
Definition sk_Gzerror : Z := fr 0 [] [].
(** gzclearerr (0x17974): frame 16; calls free. *)
Definition sk_Gzclearerr : Z := fr 16 [cs CFree] [].
(** gzclose_r (0x206d0): frame 32; calls inflateEnd free gz_error close. *)
Definition sk_Gzclose_r : Z := fr 32 [cs CInflateEnd; cs CFree; sk_Gz_error; cs CClose] [].
(** gz_init (0x181ec): frame 16; calls default_malloc gz_error deflateInit2_ free. *)
Definition sk_Gz_init : Z := fr 16 [cs CMalloc; sk_Gz_error; cs CDeflateInit2_; cs CFree] [].
(** gz_comp (0x18498): frame 80; calls gz_init ___errno_location write deflateReset deflate strerror gz_error. *)
Definition sk_Gz_comp : Z := fr 80 [sk_Gz_init; cs CErrno_location; cs CWrite; cs CDeflateReset; cs CDeflate; cs CStrerror; sk_Gz_error] [].
(** gz_zero (0x17db0): frame 48; calls gz_init gz_comp memset. *)
Definition sk_Gz_zero : Z := fr 48 [sk_Gz_init; sk_Gz_comp; cs CMemset] [].
(** gzclose_w (0x18868): frame 32; calls gz_zero gz_comp deflateEnd free gz_error close. *)
Definition sk_Gzclose_w : Z := fr 32 [sk_Gz_zero; sk_Gz_comp; cs CDeflateEnd; cs CFree; sk_Gz_error; cs CClose] [].
(** gzclose (0x23a04): frame 0; tail gzclose_r gzclose_w. *)
Definition sk_Gzclose : Z := fr 0 [] [sk_Gzclose_r; sk_Gzclose_w].
(** gz_write (0x179e0): frame 64; calls gz_init gz_zero memcpy gz_comp. *)
Definition sk_Gz_write : Z := fr 64 [sk_Gz_init; sk_Gz_zero; cs CMemcpy; sk_Gz_comp] [].
(** gzfwrite (0x17bbc): frame 48; calls gz_error gz_write. *)
Definition sk_Gzfwrite : Z := fr 48 [sk_Gz_error; sk_Gz_write] [].
(** gzputc (0x17c90): frame 32; calls gz_error gz_zero gz_write. *)
Definition sk_Gzputc : Z := fr 32 [sk_Gz_error; sk_Gz_zero; sk_Gz_write] [].
(** gzputs (0x17efc): frame 48; calls gz_error strlen gz_write. *)
Definition sk_Gzputs : Z := fr 48 [sk_Gz_error; cs CStrlen; sk_Gz_write] [].
(** gzflush (0x183f0): frame 32; calls gz_error gz_zero gz_comp. *)
Definition sk_Gzflush : Z := fr 32 [sk_Gz_error; sk_Gz_zero; sk_Gz_comp] [].
(** gzsetparams (0x18710): frame 32; calls gz_error gz_zero gz_comp deflateParams. *)
Definition sk_Gzsetparams : Z := fr 32 [sk_Gz_error; sk_Gz_zero; sk_Gz_comp; cs CDeflateParams] [].
(** gz_vacate (0x18314): frame 16; calls gz_comp memmove. *)
Definition sk_gz_vacate : Z := fr 16 [sk_Gz_comp; xs XMemmove] [].
(** gzvprintf (0x17fc4): frame 48; calls gz_error gz_init gz_zero gz_comp memmove vsnprintf gz_vacate. *)
Definition sk_Gzvprintf : Z := fr 48 [sk_Gz_error; sk_Gz_init; sk_Gz_zero; sk_Gz_comp; xs XMemmove; xs XVsnprintf; sk_gz_vacate] [].
(** gzprintf (0x183b8): frame 64; calls gzvprintf. *)
Definition sk_Gzprintf : Z := fr 64 [sk_Gzvprintf] [].
(** gz_avail (0x2093c): frame 48; calls ___errno_location read strerror gz_error. *)
Definition sk_Gz_avail : Z := fr 48 [cs CErrno_location; xs XRead; cs CStrerror; sk_Gz_error] [].
(** gz_decomp (0x20790): frame 96; calls gz_avail inflate gz_error. *)
Definition sk_Gz_decomp : Z := fr 96 [sk_Gz_avail; xs XInflate; sk_Gz_error] [].
(** gz_look (0x1ffbc): frame 32; calls gz_avail default_malloc inflateInit2_ free inflateReset gz_error memcpy. *)
Definition sk_Gz_look : Z := fr 32 [sk_Gz_avail; cs CMalloc; xs XInflateInit2_; cs CFree; xs XInflateReset; sk_Gz_error; cs CMemcpy] [].
(** gz_fetch (0x2048c): frame 48; calls gz_decomp gz_look ___errno_location read gz_error strerror. *)
Definition sk_Gz_fetch : Z := fr 48 [sk_Gz_decomp; sk_Gz_look; cs CErrno_location; xs XRead; sk_Gz_error; cs CStrerror] [].
(** gz_read (0x1f7c8): frame 112; calls gz_fetch gz_error memcpy ___errno_location read gz_decomp strerror. *)
Definition sk_Gz_read : Z := fr 112 [sk_Gz_fetch; sk_Gz_error; cs CMemcpy; cs CErrno_location; xs XRead; sk_Gz_decomp; cs CStrerror] [].
(** gzread (0x1f6a8): frame 48; calls gz_error gz_read ___errno_location strerror. *)
Definition sk_Gzread : Z := fr 48 [sk_Gz_error; sk_Gz_read; cs CErrno_location; cs CStrerror] [].
(** gzfread (0x1faf4): frame 48; calls gz_error gz_read. *)
Definition sk_Gzfread : Z := fr 48 [sk_Gz_error; sk_Gz_read] [].
(** gzgetc (0x1fbfc): frame 32; calls gz_error gz_read. *)
Definition sk_Gzgetc : Z := fr 32 [sk_Gz_error; sk_Gz_read] [].
(** gzgetc_ (0x1fcbc): frame 32; calls gz_error gz_read. *)
Definition sk_Gzgetc_ : Z := fr 32 [sk_Gz_error; sk_Gz_read] [].
(** gzungetc (0x1fd7c): frame 32; calls gz_look gz_error gz_fetch. *)
Definition sk_Gzungetc : Z := fr 32 [sk_Gz_look; sk_Gz_error; sk_Gz_fetch] [].
(** gzgets (0x2020c): frame 96; calls gz_error gz_fetch memchr memcpy. *)
Definition sk_Gzgets : Z := fr 96 [sk_Gz_error; sk_Gz_fetch; xs XMemchr; cs CMemcpy] [].
(** gzdirect (0x20634): frame 16; calls gz_look. *)
Definition sk_Gzdirect : Z := fr 16 [sk_Gz_look] [].

Definition gzio_stack_of (f : gz_fn) : Z :=
  match f with
  | FGzopen => sk_Gzopen
  | FGz_open => sk_Gz_open
  | FGzbuffer => sk_Gzbuffer
  | FGzrewind => sk_Gzrewind
  | FGzseek64 => sk_Gzseek64
  | FGz_error => sk_Gz_error
  | FGzseek => sk_Gzseek
  | FGztell => sk_Gztell
  | FGzoffset => sk_Gzoffset
  | FGzeof => sk_Gzeof
  | FGzerror => sk_Gzerror
  | FGzclearerr => sk_Gzclearerr
  | FGzclose => sk_Gzclose
  | FGz_write => sk_Gz_write
  | FGzfwrite => sk_Gzfwrite
  | FGzputc => sk_Gzputc
  | FGz_zero => sk_Gz_zero
  | FGzputs => sk_Gzputs
  | FGz_init => sk_Gz_init
  | FGz_comp => sk_Gz_comp
  | FGzflush => sk_Gzflush
  | FGzsetparams => sk_Gzsetparams
  | FGzclose_w => sk_Gzclose_w
  | FGzvprintf => sk_Gzvprintf
  | FGzprintf => sk_Gzprintf
  | FGzread => sk_Gzread
  | FGz_read => sk_Gz_read
  | FGzfread => sk_Gzfread
  | FGzgetc => sk_Gzgetc
  | FGzgetc_ => sk_Gzgetc_
  | FGzungetc => sk_Gzungetc
  | FGz_look => sk_Gz_look
  | FGzgets => sk_Gzgets
  | FGz_fetch => sk_Gz_fetch
  | FGzdirect => sk_Gzdirect
  | FGzclose_r => sk_Gzclose_r
  | FGz_decomp => sk_Gz_decomp
  | FGz_avail => sk_Gz_avail
  end.

Definition gz_fns : list gz_fn :=
  [FGzopen; FGz_open; FGzbuffer; FGzrewind; FGzseek64; FGz_error; FGzseek; FGztell; FGzoffset; FGzeof; FGzerror; FGzclearerr; FGzclose; FGz_write; FGzfwrite; FGzputc; FGz_zero; FGzputs; FGz_init; FGz_comp; FGzflush; FGzsetparams; FGzclose_w; FGzvprintf; FGzprintf; FGzread; FGz_read; FGzfread; FGzgetc; FGzgetc_; FGzungetc; FGz_look; FGzgets; FGz_fetch; FGzdirect; FGzclose_r; FGz_decomp; FGz_avail].

(** The harness's [GZ_STACK]: the largest budget. *)
Definition gzio_gz_stack : Z := lmax (map gzio_stack_of gz_fns).

(** Each budget at least its frames down the deepest chain of gz functions, whatever the leaves. *)
Lemma lb_sk_Gz_open : 80 <= sk_Gz_open.
Proof. unfold sk_Gz_open. apply fr_ge. Qed.
Lemma lb_sk_Gzopen : 80 <= sk_Gzopen.
Proof. apply (Z.le_trans _ sk_Gz_open); [exact lb_sk_Gz_open | unfold sk_Gzopen; apply fr_tail; in_tac]. Qed.
Lemma lb_sk_Gzbuffer : 0 <= sk_Gzbuffer.
Proof. unfold sk_Gzbuffer. apply fr_ge. Qed.
Lemma lb_sk_Gzrewind : 16 <= sk_Gzrewind.
Proof. unfold sk_Gzrewind. apply fr_ge. Qed.
Lemma lb_sk_Gzseek64 : 48 <= sk_Gzseek64.
Proof. apply (Z.le_trans _ (32 + sk_Gzrewind)); [pose proof lb_sk_Gzrewind; lia | unfold sk_Gzseek64; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gz_error : 48 <= sk_Gz_error.
Proof. unfold sk_Gz_error. apply fr_ge. Qed.
Lemma lb_sk_Gzseek : 48 <= sk_Gzseek.
Proof. apply (Z.le_trans _ sk_Gzseek64); [exact lb_sk_Gzseek64 | unfold sk_Gzseek; apply fr_tail; in_tac]. Qed.
Lemma lb_sk_Gztell : 0 <= sk_Gztell.
Proof. unfold sk_Gztell. apply fr_ge. Qed.
Lemma lb_sk_Gzoffset : 16 <= sk_Gzoffset.
Proof. unfold sk_Gzoffset. apply fr_ge. Qed.
Lemma lb_sk_Gzeof : 0 <= sk_Gzeof.
Proof. unfold sk_Gzeof. apply fr_ge. Qed.
Lemma lb_sk_Gzerror : 0 <= sk_Gzerror.
Proof. unfold sk_Gzerror. apply fr_ge. Qed.
Lemma lb_sk_Gzclearerr : 16 <= sk_Gzclearerr.
Proof. unfold sk_Gzclearerr. apply fr_ge. Qed.
Lemma lb_sk_Gzclose_r : 80 <= sk_Gzclose_r.
Proof. apply (Z.le_trans _ (32 + sk_Gz_error)); [pose proof lb_sk_Gz_error; lia | unfold sk_Gzclose_r; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gz_init : 64 <= sk_Gz_init.
Proof. apply (Z.le_trans _ (16 + sk_Gz_error)); [pose proof lb_sk_Gz_error; lia | unfold sk_Gz_init; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gz_comp : 144 <= sk_Gz_comp.
Proof. apply (Z.le_trans _ (80 + sk_Gz_init)); [pose proof lb_sk_Gz_init; lia | unfold sk_Gz_comp; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gz_zero : 192 <= sk_Gz_zero.
Proof. apply (Z.le_trans _ (48 + sk_Gz_comp)); [pose proof lb_sk_Gz_comp; lia | unfold sk_Gz_zero; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzclose_w : 224 <= sk_Gzclose_w.
Proof. apply (Z.le_trans _ (32 + sk_Gz_zero)); [pose proof lb_sk_Gz_zero; lia | unfold sk_Gzclose_w; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzclose : 224 <= sk_Gzclose.
Proof. apply (Z.le_trans _ sk_Gzclose_w); [exact lb_sk_Gzclose_w | unfold sk_Gzclose; apply fr_tail; in_tac]. Qed.
Lemma lb_sk_Gz_write : 256 <= sk_Gz_write.
Proof. apply (Z.le_trans _ (64 + sk_Gz_zero)); [pose proof lb_sk_Gz_zero; lia | unfold sk_Gz_write; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzfwrite : 304 <= sk_Gzfwrite.
Proof. apply (Z.le_trans _ (48 + sk_Gz_write)); [pose proof lb_sk_Gz_write; lia | unfold sk_Gzfwrite; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzputc : 288 <= sk_Gzputc.
Proof. apply (Z.le_trans _ (32 + sk_Gz_write)); [pose proof lb_sk_Gz_write; lia | unfold sk_Gzputc; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzputs : 304 <= sk_Gzputs.
Proof. apply (Z.le_trans _ (48 + sk_Gz_write)); [pose proof lb_sk_Gz_write; lia | unfold sk_Gzputs; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzflush : 224 <= sk_Gzflush.
Proof. apply (Z.le_trans _ (32 + sk_Gz_zero)); [pose proof lb_sk_Gz_zero; lia | unfold sk_Gzflush; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzsetparams : 224 <= sk_Gzsetparams.
Proof. apply (Z.le_trans _ (32 + sk_Gz_zero)); [pose proof lb_sk_Gz_zero; lia | unfold sk_Gzsetparams; apply fr_call; in_tac]. Qed.
Lemma lb_sk_gz_vacate : 160 <= sk_gz_vacate.
Proof. apply (Z.le_trans _ (16 + sk_Gz_comp)); [pose proof lb_sk_Gz_comp; lia | unfold sk_gz_vacate; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzvprintf : 240 <= sk_Gzvprintf.
Proof. apply (Z.le_trans _ (48 + sk_Gz_zero)); [pose proof lb_sk_Gz_zero; lia | unfold sk_Gzvprintf; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzprintf : 304 <= sk_Gzprintf.
Proof. apply (Z.le_trans _ (64 + sk_Gzvprintf)); [pose proof lb_sk_Gzvprintf; lia | unfold sk_Gzprintf; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gz_avail : 96 <= sk_Gz_avail.
Proof. apply (Z.le_trans _ (48 + sk_Gz_error)); [pose proof lb_sk_Gz_error; lia | unfold sk_Gz_avail; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gz_decomp : 192 <= sk_Gz_decomp.
Proof. apply (Z.le_trans _ (96 + sk_Gz_avail)); [pose proof lb_sk_Gz_avail; lia | unfold sk_Gz_decomp; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gz_look : 128 <= sk_Gz_look.
Proof. apply (Z.le_trans _ (32 + sk_Gz_avail)); [pose proof lb_sk_Gz_avail; lia | unfold sk_Gz_look; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gz_fetch : 240 <= sk_Gz_fetch.
Proof. apply (Z.le_trans _ (48 + sk_Gz_decomp)); [pose proof lb_sk_Gz_decomp; lia | unfold sk_Gz_fetch; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gz_read : 352 <= sk_Gz_read.
Proof. apply (Z.le_trans _ (112 + sk_Gz_fetch)); [pose proof lb_sk_Gz_fetch; lia | unfold sk_Gz_read; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzread : 400 <= sk_Gzread.
Proof. apply (Z.le_trans _ (48 + sk_Gz_read)); [pose proof lb_sk_Gz_read; lia | unfold sk_Gzread; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzfread : 400 <= sk_Gzfread.
Proof. apply (Z.le_trans _ (48 + sk_Gz_read)); [pose proof lb_sk_Gz_read; lia | unfold sk_Gzfread; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzgetc : 384 <= sk_Gzgetc.
Proof. apply (Z.le_trans _ (32 + sk_Gz_read)); [pose proof lb_sk_Gz_read; lia | unfold sk_Gzgetc; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzgetc_ : 384 <= sk_Gzgetc_.
Proof. apply (Z.le_trans _ (32 + sk_Gz_read)); [pose proof lb_sk_Gz_read; lia | unfold sk_Gzgetc_; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzungetc : 272 <= sk_Gzungetc.
Proof. apply (Z.le_trans _ (32 + sk_Gz_fetch)); [pose proof lb_sk_Gz_fetch; lia | unfold sk_Gzungetc; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzgets : 336 <= sk_Gzgets.
Proof. apply (Z.le_trans _ (96 + sk_Gz_fetch)); [pose proof lb_sk_Gz_fetch; lia | unfold sk_Gzgets; apply fr_call; in_tac]. Qed.
Lemma lb_sk_Gzdirect : 144 <= sk_Gzdirect.
Proof. apply (Z.le_trans _ (16 + sk_Gz_look)); [pose proof lb_sk_Gz_look; lia | unfold sk_Gzdirect; apply fr_call; in_tac]. Qed.

Definition gzio_stack_lb0 (f : gz_fn) : Z :=
  match f with
  | FGzopen => 80
  | FGz_open => 80
  | FGzbuffer => 0
  | FGzrewind => 16
  | FGzseek64 => 48
  | FGz_error => 48
  | FGzseek => 48
  | FGztell => 0
  | FGzoffset => 16
  | FGzeof => 0
  | FGzerror => 0
  | FGzclearerr => 16
  | FGzclose => 224
  | FGz_write => 256
  | FGzfwrite => 304
  | FGzputc => 288
  | FGz_zero => 192
  | FGzputs => 304
  | FGz_init => 64
  | FGz_comp => 144
  | FGzflush => 224
  | FGzsetparams => 224
  | FGzclose_w => 224
  | FGzvprintf => 240
  | FGzprintf => 304
  | FGzread => 400
  | FGz_read => 352
  | FGzfread => 400
  | FGzgetc => 384
  | FGzgetc_ => 384
  | FGzungetc => 272
  | FGz_look => 128
  | FGzgets => 336
  | FGz_fetch => 240
  | FGzdirect => 144
  | FGzclose_r => 80
  | FGz_decomp => 192
  | FGz_avail => 96
  end.

Lemma gzio_stack_lb : forall f, gzio_stack_lb0 f <= gzio_stack_of f.
Proof.
  destruct f; cbn [gzio_stack_lb0 gzio_stack_of];
    [exact lb_sk_Gzopen | exact lb_sk_Gz_open | exact lb_sk_Gzbuffer | exact lb_sk_Gzrewind | exact lb_sk_Gzseek64 | exact lb_sk_Gz_error | exact lb_sk_Gzseek | exact lb_sk_Gztell | exact lb_sk_Gzoffset | exact lb_sk_Gzeof | exact lb_sk_Gzerror | exact lb_sk_Gzclearerr | exact lb_sk_Gzclose | exact lb_sk_Gz_write | exact lb_sk_Gzfwrite | exact lb_sk_Gzputc | exact lb_sk_Gz_zero | exact lb_sk_Gzputs | exact lb_sk_Gz_init | exact lb_sk_Gz_comp | exact lb_sk_Gzflush | exact lb_sk_Gzsetparams | exact lb_sk_Gzclose_w | exact lb_sk_Gzvprintf | exact lb_sk_Gzprintf | exact lb_sk_Gzread | exact lb_sk_Gz_read | exact lb_sk_Gzfread | exact lb_sk_Gzgetc | exact lb_sk_Gzgetc_ | exact lb_sk_Gzungetc | exact lb_sk_Gz_look | exact lb_sk_Gzgets | exact lb_sk_Gz_fetch | exact lb_sk_Gzdirect | exact lb_sk_Gzclose_r | exact lb_sk_Gz_decomp | exact lb_sk_Gz_avail].
Qed.

Lemma gzio_stack_nonneg : forall f, 0 <= gzio_stack_of f.
Proof. intros f. pose proof (gzio_stack_lb f). destruct f; cbn [gzio_stack_lb0] in *; lia. Qed.

(** The harness's [STK] at [GZ_STACK := gzio_gz_stack]. *)
Lemma gzio_STK : forall f, 0 <= gzio_stack_of f <= gzio_gz_stack.
Proof.
  intros f. split; [apply gzio_stack_nonneg|]. unfold gzio_gz_stack. apply lmax_in. apply in_map.
  destruct f; cbn [gz_fns]; in_tac.
Qed.

Lemma gzio_gz_stack_nonneg : 0 <= gzio_gz_stack.
Proof. unfold gzio_gz_stack. apply lmax_nonneg. Qed.

End Table.

(** A budget inequality at this table: [N + x <= gzio_stack_of cs xs f] with [x] a callee's budget,
    [x <= gzio_stack_of cs xs f] with [x] a tail jump's, or [c <= gzio_stack_of cs xs f] with [c] at
    most the frames down the deepest chain. *)
Ltac stk_solve :=
  lazymatch goal with
  | |- _ <= gzio_stack_of ?cs ?xs ?f =>
      first [ solve [ cbn [gzio_stack_of];
                      unfold sk_Gzdirect, sk_Gzgets, sk_Gzungetc, sk_Gzgetc_, sk_Gzgetc, sk_Gzfread, sk_Gzread, sk_Gz_read, sk_Gz_fetch, sk_Gz_look, sk_Gz_decomp, sk_Gz_avail, sk_Gzprintf, sk_Gzvprintf, sk_gz_vacate, sk_Gzsetparams, sk_Gzflush, sk_Gzputs, sk_Gzputc, sk_Gzfwrite, sk_Gz_write, sk_Gzclose, sk_Gzclose_w, sk_Gz_zero, sk_Gz_comp, sk_Gz_init, sk_Gzclose_r, sk_Gzclearerr, sk_Gzerror, sk_Gzeof, sk_Gzoffset, sk_Gztell, sk_Gzseek, sk_Gz_error, sk_Gzseek64, sk_Gzrewind, sk_Gzbuffer, sk_Gzopen, sk_Gz_open;
                      stk_go ]
            | pose proof (gzio_stack_lb cs xs f) as LB; cbn [gzio_stack_lb0] in LB; lia ]
  end.

