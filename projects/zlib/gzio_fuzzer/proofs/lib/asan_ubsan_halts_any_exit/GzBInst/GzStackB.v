(* SPDX-License-Identifier: MIT *)
(* f7e (r2 ): gz_skip, a function of its own on the both image, is a callee of gz_read, gzungetc and gzgets: [sk_Gz_skip]; the cap is B + 1184 (gzgetc / gzgetc_ over gz_read over gz_skip). *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzContracts.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The callees outside [GzContracts.gz_callee] that a gz function calls on the ASan image. *)
Inductive gz_xcA : Type :=
  XARead | XAInflateInit2_ | XAInflate | XAInflateReset | XAVsnprintf | XAMemchr | XAMemmove.

Definition gz_callees : list gz_callee :=
  [CDeflateInit2_; CDeflate; CDeflateReset; CDeflateParams; CDeflateEnd; CInflateEnd; COpen; CClose; CLseek;
   CWrite; CMalloc; CFree; CSnprintf; CStrlen; CMemcpy; CMemset; CStrerror; CErrno_location].
Definition gz_xcAs : list gz_xcA :=
  [XARead; XAInflateInit2_; XAInflate; XAInflateReset; XAVsnprintf; XAMemchr; XAMemmove].

Definition cpcA (c : gz_callee) : Z :=
  match c with
  | CDeflateInit2_ => 0x9b70c
  | CDeflate => 0x9e0a4
  | CDeflateReset => 0x9c3c4
  | CDeflateParams => 0x9d9c8
  | CDeflateEnd => 0x9bff0
  | CInflateEnd => 0x95608
  | COpen => 0xb84e8
  | CClose => 0xc7168
  | CLseek => 0xc7214
  | CWrite => 0x473a8
  | CMalloc => 0x58a70
  | CFree => 0x58a6c
  | CSnprintf => 0x473c8
  | CStrlen => 0x47384
  | CMemcpy => 0x56eec
  | CMemset => 0x57388
  | CStrerror => 0x473d8
  | CErrno_location => 0xb7f68
  end.

Definition xpcA (x : gz_xcA) : Z :=
  match x with
  | XARead => 0x473a4
  | XAInflateInit2_ => 0x8e630
  | XAInflate => 0x8e8f0
  | XAInflateReset => 0x8dbdc
  | XAVsnprintf => 0x473c0
  | XAMemchr => 0x4739c
  | XAMemmove => 0x575c8
  end.

Definition lmaxA (l : list Z) : Z := fold_right Z.max 0 l.

Lemma lmaxA_in : forall l x, In x l -> x <= lmaxA l.
Proof.
  induction l as [|y l IH]; intros x H; [destruct H|]. unfold lmaxA in *. cbn [fold_right].
  destruct H as [<-|H]; [apply Z.le_max_l|]. apply (Z.le_trans _ _ _ (IH x H)). apply Z.le_max_r.
Qed.

Lemma lmaxA_nonneg : forall l, 0 <= lmaxA l.
Proof.
  induction l as [|x l IH]; unfold lmaxA in *; cbn [fold_right]; [apply Z.le_refl|].
  apply (Z.le_trans _ _ _ IH). apply Z.le_max_r.
Qed.

(** A frame of [n] bytes with these callee budgets. *)
Definition frA (n : Z) (calls : list Z) : Z := n + lmaxA calls.

Lemma frA_le : forall n calls y N x, In y calls -> x <= y -> N <= n -> N + x <= frA n calls.
Proof. intros n calls y N x H E F. unfold frA. pose proof (lmaxA_in calls y H). lia. Qed.

Lemma frA_ge : forall n calls, n <= frA n calls.
Proof. intros n calls. unfold frA. pose proof (lmaxA_nonneg calls). lia. Qed.

Lemma lmaxA_le : forall l U, 0 <= U -> Forall (fun x => x <= U) l -> lmaxA l <= U.
Proof.
  induction l as [|x l IH]; intros U H0 H; unfold lmaxA in *; cbn [fold_right]; [exact H0|].
  pose proof (List.Forall_inv H) as Hx. cbv beta in Hx. pose proof (IH U H0 (List.Forall_inv_tail H)) as Hl. lia.
Qed.

Lemma frA_ub : forall n calls U, Forall (fun x => x <= U) calls -> 0 <= U -> frA n calls <= n + U.
Proof. intros n calls U H H0. unfold frA. pose proof (lmaxA_le calls U H0 H). lia. Qed.

Ltac in_tacA := cbn [In]; repeat (first [left; reflexivity | right]).
Ltac in_strictA := cbn [In]; solve [repeat (first [left; reflexivity | right])].

Section TableA.
Variable cs : gz_callee -> Z.
Variable xs : gz_xcA -> Z.

(** Every leaf callee's budget. *)
Definition leafA : Z := lmaxA (RT_STACK :: map cs gz_callees ++ map xs gz_xcAs).

Lemma leafA_rt : RT_STACK <= leafA.
Proof. unfold leafA. apply lmaxA_in. left. reflexivity. Qed.

Lemma leafA_cs : forall c, cs c <= leafA.
Proof.
  intros c. unfold leafA. apply lmaxA_in. right. apply in_or_app. left. apply in_map.
  destruct c; in_tacA.
Qed.

Lemma leafA_xs : forall x, xs x <= leafA.
Proof.
  intros x. unfold leafA. apply lmaxA_in. right. apply in_or_app. right. apply in_map.
  destruct x; in_tacA.
Qed.

(** gz_open (0x875e8): 1.4 frame 176; leaves lseek open free malloc snprintf strlen. *)
Definition sk_Gz_open : Z := frA 176 [leafA].
(** gzopen (0x875dc): 1.4 frame 0; calls gz_open. *)
Definition sk_Gzopen : Z := frA 0 [leafA; sk_Gz_open].
(** gzbuffer (0x880e8): 1.4 frame 16. *)
Definition sk_Gzbuffer : Z := frA 16 [leafA].
(** gzrewind (0x881c8): 1.4 frame 64; leaves lseek free. *)
Definition sk_Gzrewind : Z := frA 64 [leafA].
(** gzseek64 (0x88554): 1.4 frame 80; the table keeps 1.3.1's 96; calls gzrewind; leaves lseek free. *)
Definition sk_Gzseek64 : Z := frA 96 [leafA; sk_Gzrewind].
(** gz_error (0x88a58): 1.4 frame 80; leaves free malloc snprintf strlen. *)
Definition sk_Gz_error : Z := frA 80 [leafA].
(** gzseek (0x88c68): 1.4 frame 0; calls gzseek64. *)
Definition sk_Gzseek : Z := frA 0 [leafA; sk_Gzseek64].
(** gztell (0x88c6c): 1.4 frame 16. *)
Definition sk_Gztell : Z := frA 16 [leafA].
(** gzoffset (0x88d54): 1.4 frame 48; leaves lseek. *)
Definition sk_Gzoffset : Z := frA 48 [leafA].
(** gzeof (0x88e80): 1.4 frame 16. *)
Definition sk_Gzeof : Z := frA 16 [leafA].
(** gzerror (0x88f14): 1.4 frame 16. *)
Definition sk_Gzerror : Z := frA 16 [leafA].
(** gzclearerr (0x89050): 1.4 frame 48; leaves free. *)
Definition sk_Gzclearerr : Z := frA 48 [leafA].
(** gzclose_r (0xa56c4): 1.4 frame 32; calls gz_error; leaves close inflateEnd free. *)
Definition sk_Gzclose_r : Z := frA 32 [leafA; sk_Gz_error].
(** gz_init (0x8a824): 1.4 frame 112; calls gz_error; leaves deflateInit2_ free malloc __asan_memset. *)
Definition sk_Gz_init : Z := frA 112 [leafA; sk_Gz_error].
(** gz_comp (0x8b0f0): 1.4 frame 256; calls gz_error gz_init; leaves __errno_location deflate deflateReset strerror write. *)
Definition sk_Gz_comp : Z := frA 256 [leafA; sk_Gz_error; sk_Gz_init].
(** gz_zero (0x89c0c): 1.4 frame 144; calls gz_comp gz_init; leaves __asan_memset. *)
Definition sk_Gz_zero : Z := frA 144 [leafA; sk_Gz_comp; sk_Gz_init].
(** gzclose_w (0x8bb7c): 1.4 frame 32; calls gz_comp gz_error gz_zero; leaves close deflateEnd free. *)
Definition sk_Gzclose_w : Z := frA 32 [leafA; sk_Gz_comp; sk_Gz_error; sk_Gz_zero].
(** gzclose (0xaee4c): 1.4 frame 16; calls gzclose_r gzclose_w. *)
Definition sk_Gzclose : Z := frA 16 [leafA; sk_Gzclose_r; sk_Gzclose_w].
(** gz_write (0x891cc): 1.4 frame 160; calls gz_comp gz_init gz_zero; leaves __asan_memcpy. *)
Definition sk_Gz_write : Z := frA 160 [leafA; sk_Gz_comp; sk_Gz_init; sk_Gz_zero].
(** gzfwrite (0x896b0): 1.4 frame 48; calls gz_error gz_write. *)
Definition sk_Gzfwrite : Z := frA 48 [leafA; sk_Gz_error; sk_Gz_write].
(** gzputc (0x89800): 1.4 frame 96 + 16 (realigned); calls gz_error gz_write gz_zero. *)
Definition sk_Gzputc : Z := frA 112 [leafA; sk_Gz_write; sk_Gz_zero; sk_Gz_error].
(** gzputs (0x89fd0): 1.4 frame 48; calls gz_error gz_write; leaves strlen. *)
Definition sk_Gzputs : Z := frA 48 [leafA; sk_Gz_error; sk_Gz_write].
(** gzflush (0x8af74): 1.4 frame 48; calls gz_error gz_comp gz_zero. *)
Definition sk_Gzflush : Z := frA 48 [leafA; sk_Gz_comp; sk_Gz_zero; sk_Gz_error].
(** gzsetparams (0x8b87c): 1.4 frame 80; calls gz_error gz_comp gz_zero; leaves deflateParams. *)
Definition sk_Gzsetparams : Z := frA 80 [leafA; sk_Gz_comp; sk_Gz_zero; sk_Gz_error].
(** gzvprintf (0x8a11c): 1.4 frame 128; calls gz_error gz_comp gz_init gz_zero; leaves vsnprintf __asan_memmove. *)
Definition sk_Gzvprintf : Z := frA 128 [leafA; sk_Gz_comp; sk_Gz_init; sk_Gz_zero; sk_Gz_error].
(** gzprintf (0x8add4): 1.4 frame 128 + 16 (realigned); calls gzvprintf. *)
Definition sk_Gzprintf : Z := frA 144 [leafA; sk_Gzvprintf].
(** gz_avail (0xa5ce0): 1.4 frame 176; calls gz_error; leaves __errno_location read strerror. *)
Definition sk_Gz_avail : Z := frA 208 [leafA; sk_Gz_error].
(** gz_decomp (0xa5860): 1.4 frame 144; calls gz_avail gz_error; leaves inflate. *)
Definition sk_Gz_decomp : Z := frA 160 [leafA; sk_Gz_avail; sk_Gz_error].
(** gz_look (0xa4258): 1.4 frame 96; calls gz_avail gz_error; leaves inflateInit2_ inflateReset free malloc __asan_memcpy __asan_memset. *)
Definition sk_Gz_look : Z := frA 112 [leafA; sk_Gz_avail; sk_Gz_error].
(** gz_fetch (0xa4f48): 1.4 frame 208; calls gz_decomp gz_error gz_look; leaves __errno_location read strerror. *)
Definition sk_Gz_fetch : Z := frA 208 [leafA; sk_Gz_decomp; sk_Gz_error; sk_Gz_look].
(** gz_read (0xa281c): 1.4 frame 272; calls gz_decomp gz_error gz_fetch; leaves __errno_location read strerror __asan_memcpy. *)
(** gz_skip: a function of its own on the both image; not a [gz_fn], so no [gstkA] row of its own: the instance passes [sk_Gz_skip] as its callers' [skip_stack]. *)
Definition sk_Gz_skip : Z := frA 144 [leafA; sk_Gz_fetch; sk_Gz_error].

Definition sk_Gz_read : Z := frA 272 [leafA; sk_Gz_decomp; sk_Gz_error; sk_Gz_fetch; sk_Gz_skip].
(** gzread (0xa2598): 1.4 frame 80; calls gz_error gz_read. *)
Definition sk_Gzread : Z := frA 80 [leafA; sk_Gz_error; sk_Gz_read].
(** gzfread (0xa3138): 1.4 frame 64; calls gz_error gz_read. *)
Definition sk_Gzfread : Z := frA 64 [leafA; sk_Gz_error; sk_Gz_read].
(** gzgetc (0xa3330): 1.4 frame 96 + 16 (realigned); calls gz_error gz_read. *)
Definition sk_Gzgetc : Z := frA 112 [leafA; sk_Gz_read; sk_Gz_error].
(** gzgetc_ (0xa36a8): 1.4 frame 96 + 16 (realigned); calls gz_error gz_read. *)
Definition sk_Gzgetc_ : Z := frA 112 [leafA; sk_Gz_read; sk_Gz_error].
(** gzungetc (0xa3a20): 1.4 frame 192; calls gz_error gz_fetch gz_look. *)
Definition sk_Gzungetc : Z := frA 192 [leafA; sk_Gz_error; sk_Gz_fetch; sk_Gz_look; sk_Gz_skip].
(** gzgets (0xa4924): 1.4 frame 176; calls gz_error gz_fetch; leaves memchr __asan_memcpy. *)
Definition sk_Gzgets : Z := frA 176 [leafA; sk_Gz_fetch; sk_Gz_error; sk_Gz_skip].
(** gzdirect (0xa54e0): 1.4 frame 32; calls gz_look. *)
Definition sk_Gzdirect : Z := frA 48 [leafA; sk_Gz_look].

Definition gstkA (f : gz_fn) : Z :=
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

Lemma gstkA_nonneg : forall f, 0 <= gstkA f.
Proof.
  intros f. destruct f; cbn [gstkA];
    match goal with |- 0 <= ?h => unfold h; eapply Z.le_trans; [| apply frA_ge]; lia end.
Qed.

Section Bound.
Variable B : Z.
Hypothesis HB0 : 0 <= B.
Hypothesis HBrt : RT_STACK <= B.
Hypothesis HBcs : forall c, cs c <= B.
Hypothesis HBxs : forall x, xs x <= B.

Lemma leafA_ub : leafA <= B.
Proof.
  unfold leafA. apply lmaxA_le; [exact HB0|]. constructor; [exact HBrt|]. apply Forall_app. split.
  - apply Forall_forall. intros y Hy. apply in_map_iff in Hy as (c & <- & _). apply HBcs.
  - apply Forall_forall. intros y Hy. apply in_map_iff in Hy as (x & <- & _). apply HBxs.
Qed.

Lemma ub_sk_Gz_open : sk_Gz_open <= B + 176.
Proof. pose proof leafA_ub. unfold sk_Gz_open. apply (Z.le_trans _ (176 + (B + 0))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzopen : sk_Gzopen <= B + 176.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_open. unfold sk_Gzopen. apply (Z.le_trans _ (0 + (B + 176))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzbuffer : sk_Gzbuffer <= B + 16.
Proof. pose proof leafA_ub. unfold sk_Gzbuffer. apply (Z.le_trans _ (16 + (B + 0))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzrewind : sk_Gzrewind <= B + 64.
Proof. pose proof leafA_ub. unfold sk_Gzrewind. apply (Z.le_trans _ (64 + (B + 0))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzseek64 : sk_Gzseek64 <= B + 160.
Proof. pose proof leafA_ub. pose proof ub_sk_Gzrewind. unfold sk_Gzseek64. apply (Z.le_trans _ (96 + (B + 64))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_error : sk_Gz_error <= B + 80.
Proof. pose proof leafA_ub. unfold sk_Gz_error. apply (Z.le_trans _ (80 + (B + 0))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzseek : sk_Gzseek <= B + 160.
Proof. pose proof leafA_ub. pose proof ub_sk_Gzseek64. unfold sk_Gzseek. apply (Z.le_trans _ (0 + (B + 160))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gztell : sk_Gztell <= B + 16.
Proof. pose proof leafA_ub. unfold sk_Gztell. apply (Z.le_trans _ (16 + (B + 0))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzoffset : sk_Gzoffset <= B + 48.
Proof. pose proof leafA_ub. unfold sk_Gzoffset. apply (Z.le_trans _ (48 + (B + 0))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzeof : sk_Gzeof <= B + 16.
Proof. pose proof leafA_ub. unfold sk_Gzeof. apply (Z.le_trans _ (16 + (B + 0))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzerror : sk_Gzerror <= B + 16.
Proof. pose proof leafA_ub. unfold sk_Gzerror. apply (Z.le_trans _ (16 + (B + 0))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzclearerr : sk_Gzclearerr <= B + 48.
Proof. pose proof leafA_ub. unfold sk_Gzclearerr. apply (Z.le_trans _ (48 + (B + 0))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzclose_r : sk_Gzclose_r <= B + 112.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_error. unfold sk_Gzclose_r. apply (Z.le_trans _ (32 + (B + 80))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_init : sk_Gz_init <= B + 192.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_error. unfold sk_Gz_init. apply (Z.le_trans _ (112 + (B + 80))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_comp : sk_Gz_comp <= B + 448.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_init. unfold sk_Gz_comp. apply (Z.le_trans _ (256 + (B + 192))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_zero : sk_Gz_zero <= B + 592.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_comp. pose proof ub_sk_Gz_init. unfold sk_Gz_zero. apply (Z.le_trans _ (144 + (B + 448))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzclose_w : sk_Gzclose_w <= B + 624.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_comp. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_zero. unfold sk_Gzclose_w. apply (Z.le_trans _ (32 + (B + 592))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzclose : sk_Gzclose <= B + 640.
Proof. pose proof leafA_ub. pose proof ub_sk_Gzclose_r. pose proof ub_sk_Gzclose_w. unfold sk_Gzclose. apply (Z.le_trans _ (16 + (B + 624))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_write : sk_Gz_write <= B + 752.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_comp. pose proof ub_sk_Gz_init. pose proof ub_sk_Gz_zero. unfold sk_Gz_write. apply (Z.le_trans _ (160 + (B + 592))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzfwrite : sk_Gzfwrite <= B + 800.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_write. unfold sk_Gzfwrite. apply (Z.le_trans _ (48 + (B + 752))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzputc : sk_Gzputc <= B + 864.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_write. pose proof ub_sk_Gz_zero. pose proof ub_sk_Gz_error. unfold sk_Gzputc. apply (Z.le_trans _ (112 + (B + 752))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzputs : sk_Gzputs <= B + 800.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_write. unfold sk_Gzputs. apply (Z.le_trans _ (48 + (B + 752))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzflush : sk_Gzflush <= B + 640.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_comp. pose proof ub_sk_Gz_zero. pose proof ub_sk_Gz_error. unfold sk_Gzflush. apply (Z.le_trans _ (48 + (B + 592))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzsetparams : sk_Gzsetparams <= B + 672.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_comp. pose proof ub_sk_Gz_zero. pose proof ub_sk_Gz_error. unfold sk_Gzsetparams. apply (Z.le_trans _ (80 + (B + 592))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzvprintf : sk_Gzvprintf <= B + 720.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_comp. pose proof ub_sk_Gz_init. pose proof ub_sk_Gz_zero. pose proof ub_sk_Gz_error. unfold sk_Gzvprintf. apply (Z.le_trans _ (128 + (B + 592))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzprintf : sk_Gzprintf <= B + 864.
Proof. pose proof leafA_ub. pose proof ub_sk_Gzvprintf. unfold sk_Gzprintf. apply (Z.le_trans _ (144 + (B + 720))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_avail : sk_Gz_avail <= B + 288.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_error. unfold sk_Gz_avail. apply (Z.le_trans _ (208 + (B + 80))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_decomp : sk_Gz_decomp <= B + 448.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_avail. pose proof ub_sk_Gz_error. unfold sk_Gz_decomp. apply (Z.le_trans _ (160 + (B + 288))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_look : sk_Gz_look <= B + 400.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_avail. pose proof ub_sk_Gz_error. unfold sk_Gz_look. apply (Z.le_trans _ (112 + (B + 288))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_fetch : sk_Gz_fetch <= B + 656.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_decomp. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_look. unfold sk_Gz_fetch. apply (Z.le_trans _ (208 + (B + 448))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_skip : sk_Gz_skip <= B + 800.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_fetch. pose proof ub_sk_Gz_error. unfold sk_Gz_skip. apply (Z.le_trans _ (144 + (B + 656))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gz_read : sk_Gz_read <= B + 1072.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_decomp. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_fetch. pose proof ub_sk_Gz_skip. unfold sk_Gz_read. apply (Z.le_trans _ (272 + (B + 800))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzread : sk_Gzread <= B + 1152.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_read. unfold sk_Gzread. apply (Z.le_trans _ (80 + (B + 1072))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzfread : sk_Gzfread <= B + 1136.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_read. unfold sk_Gzfread. apply (Z.le_trans _ (64 + (B + 1072))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzgetc : sk_Gzgetc <= B + 1184.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_read. pose proof ub_sk_Gz_error. unfold sk_Gzgetc. apply (Z.le_trans _ (112 + (B + 1072))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzgetc_ : sk_Gzgetc_ <= B + 1184.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_read. pose proof ub_sk_Gz_error. unfold sk_Gzgetc_. apply (Z.le_trans _ (112 + (B + 1072))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzungetc : sk_Gzungetc <= B + 992.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_fetch. pose proof ub_sk_Gz_look. pose proof ub_sk_Gz_skip. unfold sk_Gzungetc. apply (Z.le_trans _ (192 + (B + 800))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzgets : sk_Gzgets <= B + 976.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_fetch. pose proof ub_sk_Gz_error. pose proof ub_sk_Gz_skip. unfold sk_Gzgets. apply (Z.le_trans _ (176 + (B + 800))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.
Lemma ub_sk_Gzdirect : sk_Gzdirect <= B + 448.
Proof. pose proof leafA_ub. pose proof ub_sk_Gz_look. unfold sk_Gzdirect. apply (Z.le_trans _ (48 + (B + 400))); [apply frA_ub; [repeat constructor; cbv beta; lia | lia] | lia]. Qed.

Lemma gstkA_ub : forall f, gstkA f <= B + 1184.
Proof.
  intros f. destruct f; cbn [gstkA];
    [pose proof ub_sk_Gzopen; lia | pose proof ub_sk_Gz_open; lia | pose proof ub_sk_Gzbuffer; lia | pose proof ub_sk_Gzrewind; lia | pose proof ub_sk_Gzseek64; lia | pose proof ub_sk_Gz_error; lia | pose proof ub_sk_Gzseek; lia | pose proof ub_sk_Gztell; lia | pose proof ub_sk_Gzoffset; lia | pose proof ub_sk_Gzeof; lia | pose proof ub_sk_Gzerror; lia | pose proof ub_sk_Gzclearerr; lia | pose proof ub_sk_Gzclose; lia | pose proof ub_sk_Gz_write; lia | pose proof ub_sk_Gzfwrite; lia | pose proof ub_sk_Gzputc; lia | pose proof ub_sk_Gz_zero; lia | pose proof ub_sk_Gzputs; lia | pose proof ub_sk_Gz_init; lia | pose proof ub_sk_Gz_comp; lia | pose proof ub_sk_Gzflush; lia | pose proof ub_sk_Gzsetparams; lia | pose proof ub_sk_Gzclose_w; lia | pose proof ub_sk_Gzvprintf; lia | pose proof ub_sk_Gzprintf; lia | pose proof ub_sk_Gzread; lia | pose proof ub_sk_Gz_read; lia | pose proof ub_sk_Gzfread; lia | pose proof ub_sk_Gzgetc; lia | pose proof ub_sk_Gzgetc_; lia | pose proof ub_sk_Gzungetc; lia | pose proof ub_sk_Gz_look; lia | pose proof ub_sk_Gzgets; lia | pose proof ub_sk_Gz_fetch; lia | pose proof ub_sk_Gzdirect; lia | pose proof ub_sk_Gzclose_r; lia | pose proof ub_sk_Gz_decomp; lia | pose proof ub_sk_Gz_avail; lia].
Qed.

End Bound.

End TableA.

Definition gpcA (f : gz_fn) : Z :=
  match f with
  | FGzopen => 0x87934
  | FGz_open => 0x87940
  | FGzbuffer => 0x883b8
  | FGzrewind => 0x884a4
  | FGzseek64 => 0x8883c
  | FGz_error => 0x88d4c
  | FGzseek => 0x88f6c
  | FGztell => 0x88f70
  | FGzoffset => 0x89078
  | FGzeof => 0x891bc
  | FGzerror => 0x8925c
  | FGzclearerr => 0x893ac
  | FGzclose => 0x98788
  | FGz_write => 0x9880c
  | FGzfwrite => 0x98d80
  | FGzputc => 0x98ecc
  | FGz_zero => 0x99320
  | FGzputs => 0x99768
  | FGz_init => 0x9a0a4
  | FGz_comp => 0x9a984
  | FGzflush => 0x9a7fc
  | FGzsetparams => 0x9b1a0
  | FGzclose_w => 0x9b4ac
  | FGzvprintf => 0x998c0
  | FGzprintf => 0x9a65c
  | FGzread => 0x8a780
  | FGz_read => 0x8aa18
  | FGzfread => 0x8af70
  | FGzgetc => 0x8b16c
  | FGzgetc_ => 0x8b510
  | FGzungetc => 0x8b514
  | FGz_look => 0x8bb40
  | FGzgets => 0x8c5dc
  | FGz_fetch => 0x8c9e0
  | FGzdirect => 0x8cd9c
  | FGzclose_r => 0x8cfd4
  | FGz_decomp => 0x8d460
  | FGz_avail => 0x8d914
  end.

(** A walk's order [N + x <= gstkA cs xs f]: [x] one of [f]'s callee budgets, or a leaf; [N] at most the frame. *)
Ltac stkA_le :=
  cbn [gstkA];
  lazymatch goal with
  | |- ?N + ?x <= ?h _ _ =>
      unfold h;
      first [ eapply (frA_le _ _ x); [in_strictA | lia | lia]
            | eapply frA_le; [in_strictA | first [apply leafA_rt | apply leafA_cs | apply leafA_xs] | lia] ]
  end.

