(* SPDX-License-Identifier: MIT *)
(** * GzUInst.UStackTable — the gz functions' stack budgets on gzio_fuzzer's patched UBSan image

    GzH/GzStackTable's shape ([fr n calls tails]: the frame [n] plus the largest budget of what the function calls,
    or a tail's budget, whichever is larger) at the U link's frames.  Each row is read off the U walks' own stack
    hypotheses (GzU: [N + x <= stack_of f], [N <= stack_of f]), so every such hypothesis holds of this table at any
    leaf budgets ([fr_call] / [fr_tail]); the instance proves them by computation at its [cs] / [xs].  Two rows
    are U's own: gz_load and gz_skip are functions of their own in this build ([GzPcU.GZ_LOAD_PC_U] /
    [GZ_SKIP_PC_U]), so their budgets are the U read walks' [load_stack] / [skip_stack]: [sk_Gz_load_u],
    [sk_Gz_skip_u].  The leaf budgets [cs] / [xs] are parameters, as in GzStackTable; [gzio_gz_stack_u] is the
    largest budget (the U harness's [GZ_STACK]) and [gzio_STK_u] the harness's [STK]. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
Import ListNotations.
Local Open Scope Z_scope.

Section TableU.
Variable cs : gz_callee -> Z.
Variable xs : gz_xcallee -> Z.

(** The open side (UGzOpenP: 64-byte frame). *)
Definition sk_Gz_open_u : Z := fr 64 [cs CMalloc; cs CStrlen; cs CSnprintf; xs XFcntl; cs CFree; cs COpen; cs CLseek] [].
Definition sk_Gzopen_u : Z := fr 0 [] [sk_Gz_open_u].
(** The leaf calls (UGzLeaf, UGzSeek, UGzRewind, UGzOffset, UGzClear, UGzLibP). *)
Definition sk_Gzbuffer_u : Z := fr 0 [] [].
Definition sk_Gzrewind_u : Z := fr 16 [cs CLseek; cs CFree] [].
Definition sk_Gz_error_u : Z := fr 48 [cs CFree; cs CStrlen; cs CMalloc] [cs CSnprintf].
Definition sk_Gzseek64_u : Z := fr 32 [cs CLseek; sk_Gz_error_u; sk_Gzrewind_u] [].
Definition sk_Gzseek_u : Z := fr 0 [] [sk_Gzseek64_u].
Definition sk_Gztell_u : Z := fr 0 [] [].
Definition sk_Gzoffset_u : Z := fr 16 [cs CLseek] [].
Definition sk_Gzeof_u : Z := fr 0 [] [].
Definition sk_Gzerror_u : Z := fr 0 [] [].
Definition sk_Gzclearerr_u : Z := fr 16 [cs CFree] [].
(** The write side (UGzInit, UGzComp, UGzZero, UGzCloseW, UPWrite, UGzFwrite, UGzPutc, UGzPuts, UGzFlush,
    UGzSetparams, UGzVprintf, UGzPrintf). *)
(* gz_init's 1.4 frame is 16; the row says 32 = UGzInit's budgets (32 + callee), an over-approximation *)
Definition sk_Gz_init_u : Z := fr 32 [cs CMalloc; sk_Gz_error_u; cs CDeflateInit2_; cs CFree] [].
Definition sk_Gz_comp_u : Z :=
  fr 80 [sk_Gz_init_u; cs CErrno_location; cs CWrite; cs CDeflateReset; cs CDeflate; cs CStrerror; sk_Gz_error_u] [].
Definition sk_Gz_zero_u : Z := fr 48 [sk_Gz_init_u; sk_Gz_comp_u; cs CMemset] [].
Definition sk_Gzclose_w_u : Z :=
  fr 32 [sk_Gz_zero_u; sk_Gz_comp_u; cs CDeflateEnd; cs CFree; sk_Gz_error_u; cs CClose] [].
Definition sk_Gz_write_u : Z := fr 64 [sk_Gz_init_u; sk_Gz_zero_u; cs CMemcpy; sk_Gz_comp_u] [].
Definition sk_Gzfwrite_u : Z := fr 48 [sk_Gz_error_u; sk_Gz_write_u] [].
Definition sk_Gzputc_u : Z := fr 32 [sk_Gz_error_u; sk_Gz_zero_u; sk_Gz_write_u] [].
Definition sk_Gzputs_u : Z := fr 48 [sk_Gz_error_u; cs CStrlen; sk_Gz_write_u] [].
Definition sk_Gzflush_u : Z := fr 32 [sk_Gz_error_u; sk_Gz_zero_u; sk_Gz_comp_u] [].
Definition sk_Gzsetparams_u : Z := fr 32 [sk_Gz_error_u; sk_Gz_zero_u; sk_Gz_comp_u; cs CDeflateParams] [].
Definition sk_Gz_vacate_u : Z := fr 16 [sk_Gz_comp_u; xs XMemmove] [].
Definition sk_Gzvprintf_u : Z :=
  fr 48 [sk_Gz_error_u; sk_Gz_init_u; sk_Gz_zero_u; sk_Gz_comp_u; xs XMemmove; xs XVsnprintf; sk_Gz_vacate_u] [].
Definition sk_Gzprintf_u : Z := fr 64 [sk_Gzvprintf_u] [].
(** The read side (UPAvail / UPAvailKit, UPLook, UPFetch, UPSkip / UPSkipH, UPRead, UPApi, UPGetc, UPUngetc,
    UPGets, UPDirect, UPCloseR).  gz_load and gz_skip are U's own functions. *)
Definition sk_Gz_load_u : Z := fr 64 [cs CErrno_location; xs XRead; cs CStrerror; sk_Gz_error_u] [].
Definition sk_Gz_avail_u : Z := fr 32 [sk_Gz_load_u] [48 + xs XRead].
Definition sk_Gz_decomp_u : Z := fr 96 [sk_Gz_avail_u; xs XInflate; sk_Gz_error_u] [].
Definition sk_Gz_look_u : Z :=
  fr 32 [sk_Gz_avail_u; xs XInflateReset; cs CMalloc; xs XInflateInit2_; cs CFree; sk_Gz_error_u; cs CMemcpy] [64].
Definition sk_Gz_fetch_u : Z := fr 32 [sk_Gz_decomp_u; sk_Gz_look_u; sk_Gz_load_u; sk_Gz_error_u] [64].
Definition sk_Gz_skip_u : Z := fr 32 [sk_Gz_fetch_u; sk_Gz_error_u] [64].
Definition sk_Gz_read_u : Z :=
  fr 80 [sk_Gz_skip_u; cs CMemcpy; sk_Gz_fetch_u; sk_Gz_load_u; sk_Gz_decomp_u; sk_Gz_error_u] [96].
Definition sk_Gzread_u : Z := fr 48 [sk_Gz_error_u; sk_Gz_read_u; cs CErrno_location; cs CStrerror] [].
Definition sk_Gzfread_u : Z := fr 48 [sk_Gz_error_u; sk_Gz_read_u] [].
Definition sk_Gzgetc_u : Z := fr 32 [sk_Gz_error_u; sk_Gz_read_u] [].
Definition sk_Gzgetc__u : Z := fr 0 [] [sk_Gzgetc_u].
Definition sk_Gzungetc_u : Z := fr 32 [sk_Gz_look_u; sk_Gz_error_u; sk_Gz_skip_u] [64].
Definition sk_Gzgets_u : Z := fr 96 [sk_Gz_error_u; sk_Gz_skip_u; sk_Gz_fetch_u; xs XMemchr; cs CMemcpy] [96].
Definition sk_Gzdirect_u : Z := fr 16 [sk_Gz_look_u] [64].
Definition sk_Gzclose_r_u : Z := fr 32 [cs CInflateEnd; cs CFree; sk_Gz_error_u; cs CClose] [64].
Definition sk_Gzclose_u : Z := fr 0 [] [sk_Gzclose_r_u; sk_Gzclose_w_u].

Definition gzio_stack_of_u (f : gz_fn) : Z :=
  match f with
  | FGzopen => sk_Gzopen_u
  | FGz_open => sk_Gz_open_u
  | FGzbuffer => sk_Gzbuffer_u
  | FGzrewind => sk_Gzrewind_u
  | FGzseek64 => sk_Gzseek64_u
  | FGz_error => sk_Gz_error_u
  | FGzseek => sk_Gzseek_u
  | FGztell => sk_Gztell_u
  | FGzoffset => sk_Gzoffset_u
  | FGzeof => sk_Gzeof_u
  | FGzerror => sk_Gzerror_u
  | FGzclearerr => sk_Gzclearerr_u
  | FGzclose => sk_Gzclose_u
  | FGz_write => sk_Gz_write_u
  | FGzfwrite => sk_Gzfwrite_u
  | FGzputc => sk_Gzputc_u
  | FGz_zero => sk_Gz_zero_u
  | FGzputs => sk_Gzputs_u
  | FGz_init => sk_Gz_init_u
  | FGz_comp => sk_Gz_comp_u
  | FGzflush => sk_Gzflush_u
  | FGzsetparams => sk_Gzsetparams_u
  | FGzclose_w => sk_Gzclose_w_u
  | FGzvprintf => sk_Gzvprintf_u
  | FGzprintf => sk_Gzprintf_u
  | FGzread => sk_Gzread_u
  | FGz_read => sk_Gz_read_u
  | FGzfread => sk_Gzfread_u
  | FGzgetc => sk_Gzgetc_u
  | FGzgetc_ => sk_Gzgetc__u
  | FGzungetc => sk_Gzungetc_u
  | FGz_look => sk_Gz_look_u
  | FGzgets => sk_Gzgets_u
  | FGz_fetch => sk_Gz_fetch_u
  | FGzdirect => sk_Gzdirect_u
  | FGzclose_r => sk_Gzclose_r_u
  | FGz_decomp => sk_Gz_decomp_u
  | FGz_avail => sk_Gz_avail_u
  end.

(** The U harness's [GZ_STACK]: the largest budget. *)
Definition gzio_gz_stack_u : Z := lmax (map gzio_stack_of_u gz_fns).

Lemma gzio_stack_nonneg_u : forall f, 0 <= gzio_stack_of_u f.
Proof.
  intros f. destruct f; cbn [gzio_stack_of_u];
    unfold sk_Gz_open_u, sk_Gzopen_u, sk_Gzbuffer_u, sk_Gzrewind_u, sk_Gzseek64_u, sk_Gz_error_u, sk_Gzseek_u,
      sk_Gztell_u, sk_Gzoffset_u, sk_Gzeof_u, sk_Gzerror_u, sk_Gzclearerr_u, sk_Gz_init_u, sk_Gz_comp_u, sk_Gz_zero_u,
      sk_Gzclose_w_u, sk_Gz_write_u, sk_Gzfwrite_u, sk_Gzputc_u, sk_Gzputs_u, sk_Gzflush_u, sk_Gzsetparams_u,
      sk_Gzvprintf_u, sk_Gzprintf_u, sk_Gz_avail_u, sk_Gz_decomp_u, sk_Gz_look_u, sk_Gz_fetch_u,
      sk_Gz_read_u, sk_Gzread_u, sk_Gzfread_u, sk_Gzgetc_u, sk_Gzgetc__u, sk_Gzungetc_u, sk_Gzgets_u, sk_Gzdirect_u,
      sk_Gzclose_r_u, sk_Gzclose_u;
    (eapply Z.le_trans; [| apply fr_ge]; lia).
Qed.

(** The U harness's [STK] at [GZ_STACK := gzio_gz_stack_u]. *)
Lemma gzio_STK_u : forall f, 0 <= gzio_stack_of_u f <= gzio_gz_stack_u.
Proof.
  intros f. split; [apply gzio_stack_nonneg_u|]. unfold gzio_gz_stack_u. apply lmax_in. apply in_map.
  destruct f; cbn [gz_fns In]; repeat (first [left; reflexivity | right]).
Qed.


End TableU.
