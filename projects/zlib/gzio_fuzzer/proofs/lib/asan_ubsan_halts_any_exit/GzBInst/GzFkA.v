(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** FKORD: the body of [fake_frame_orders] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v at [fk_pcr] / [cr_pcr], with the gzdirect pair before the
    last conjunct. *)
Lemma gA_fake_frame_orders :
  (fk_pcr FGz_read + 1 <= fk_pcr FGzgetc)%nat /\ cr_pcr FGz_read + 1 <= cr_pcr FGzgetc
  /\ (fk_pcr FGz_read + 1 <= fk_pcr FGzgetc_)%nat /\ cr_pcr FGz_read + 1 <= cr_pcr FGzgetc_
  /\ (fk_pcr FGz_look <= fk_pcr FGzdirect)%nat /\ cr_pcr FGz_look <= cr_pcr FGzdirect
  /\ (forall fn, 0 <= cr_pcr fn).
Proof.
  pose proof cr_pcr_rows as (_ & _ & _ & _ & _ & _ & _ & _ & _ & G1 & G2 & _ & D & _ & _ & _ & _ & _ & _ & NN).
  cbn [fk_pcr]. repeat split; try lia. exact NN.
Qed.

Lemma cr_pcr_nonneg : forall fn, 0 <= cr_pcr fn.
Proof. intros fn. destruct fn; cbn [cr_pcr]; rewrite ?cri_A_val; unfold mc1_A; lia. Qed.

Definition lv_pd (fn : gz_fn) : nat :=
  match fn with
  | FGzopen | FGz_open => 2
  | FGz_error | FGzseek64 | FGzseek => 1
  | FGzbuffer | FGzrewind | FGztell | FGzoffset | FGzeof | FGzerror | FGzclearerr => 0
  | FGz_init => 8
  | FGz_write | FGz_zero | FGz_comp => 8
  (* 1.4's gzputs / gzfwrite / gzflush / gzputc also call gz_error (1), as gzclose_w (17):
     the s1 contracts' [Hlvw] / [Hlvzc] / gzputc's row count it beside their other callees *)
  | FGzfwrite | FGzputs => 9
  | FGzsetparams => 16
  | FGzputc | FGzflush => 17
  | FGzvprintf | FGzprintf => 24
  | FGzclose | FGzclose_w => 17
  | FGzclose_r => 1
  (* zlib 1.4, the read side on the empty file:
     gz_fetch = gz_look + gz_decomp (6); gz_read = gz_fetch + 2 gz_error (8; gzread / gzfread the same); gzgetc =
     gz_read + gz_error (9); gzungetc = gz_look + gz_fetch + gz_error (11); gzgets = 2 gz_fetch + gz_error (13).
     All within the harness's bound 24 ([lv24_pd]).  The rows before: 4 / 4 / 5 / 5 / 5. *)
  | FGz_look | FGzdirect => 4
  | FGz_fetch => 6
  (* f7e, the both image: gz_skip out of line:
     gz_read = skip + gz_fetch + gz_error = 14 (GzBS/PGz_readBK's Hres); gzread / gzfread sit on it (14); gzgetc /
     gzgetc_ = gz_read + gz_error = 15 (A's form, [gA_err_rows]); gzungetc = gz_look + skip + gz_error = 12
     (GzB/PGzungetcOkB); gzgets = gz_fetch + skip = 13 as A. *)
  | FGzread | FGz_read | FGzfread => 14
  | FGzgetc | FGzgetc_ => 15
  | FGzungetc => 12
  | FGzgets => 13
  | FGz_decomp => 2
  | FGz_avail => 1
  end.

(** LVORD: the body of [live_orders] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v at [lv_pd]. *)
Lemma gA_live_orders :
  (lv_pd FGz_read <= lv_pd FGzgetc)%nat /\ (lv_pd FGz_read <= lv_pd FGzgetc_)%nat
  /\ (lv_pd FGz_look <= lv_pd FGzdirect)%nat.
Proof. cbn. lia. Qed.

(** the premises GzB/PGzgetcOkB's
    Hres0 / Hres1 and GzB/PGzgetsOkB's Hres add for gz_error, at [fk_pcr] / [cr_pcr] / [lv_pd].  The live room these
    rows leave stays within the harness's bound, [lv_pd fn <= 24] (GzBT/GzCasesInstB's [lv24_inst], the [LV24] that
    GzBH/HarnessKitB's [call_budgetsA] turns into every case's LIVE_MAX premise). *)
Lemma gA_err_rows :
  (fk_pcr FGz_read + 1 <= fk_pcr FGzgetc)%nat /\ (fk_pcr FGz_error + 1 <= fk_pcr FGzgetc)%nat
  /\ 0 <= cr_pcr FGz_error /\ cr_pcr FGz_read + cr_pcr FGz_error + 1 <= cr_pcr FGzgetc
  /\ (lv_pd FGz_read + lv_pd FGz_error <= lv_pd FGzgetc)%nat
  /\ (fk_pcr FGz_read + 1 <= fk_pcr FGzgetc_)%nat /\ (fk_pcr FGz_error + 1 <= fk_pcr FGzgetc_)%nat
  /\ cr_pcr FGz_read + cr_pcr FGz_error + 1 <= cr_pcr FGzgetc_
  /\ (lv_pd FGz_read + lv_pd FGz_error <= lv_pd FGzgetc_)%nat
  /\ (fk_pcr FGz_fetch <= fk_pcr FGzgets)%nat /\ (fk_pcr FGz_error <= fk_pcr FGzgets)%nat
  /\ 0 <= cr_pcr FGz_fetch /\ cr_pcr FGz_fetch + cr_pcr FGz_error <= cr_pcr FGzgets
  /\ (lv_pd FGz_fetch + lv_pd FGz_error <= lv_pd FGzgets)%nat.
Proof. cbn [fk_pcr cr_pcr lv_pd]. unfold mc1_A. repeat split; lia. Qed.

(** the fake-frame, credit and live
    premises of GzB/PGzfetchB (Hres), GzBS/PGz_readBK (Hres), GzB/PGzungetcOkB (Hres) and GzB/PGzgetsOkB (Hres) at
    [fk_pcr] / [cr_pcr] / [lv_pd]; the credit sums are GzBH/HarnessB's [cr_pcr_rows14]. *)
Lemma gA_rd14_rows :
  (* gz_fetch over gz_look and gz_decomp *)
  ((fk_pcr FGz_look <= fk_pcr FGz_fetch)%nat /\ (fk_pcr FGz_decomp <= fk_pcr FGz_fetch)%nat
   /\ cr_pcr FGz_look + cr_pcr FGz_decomp <= cr_pcr FGz_fetch
   /\ (lv_pd FGz_look + lv_pd FGz_decomp <= lv_pd FGz_fetch)%nat)
  (* gz_read over gz_fetch, gz_error and gz_decomp *)
  /\ ((fk_pcr FGz_fetch <= fk_pcr FGz_read)%nat /\ (fk_pcr FGz_error <= fk_pcr FGz_read)%nat
      /\ (fk_pcr FGz_decomp <= fk_pcr FGz_read)%nat
      /\ cr_pcr FGz_fetch + cr_pcr FGz_error + cr_pcr FGz_error <= cr_pcr FGz_read
      /\ cr_pcr FGz_decomp + cr_pcr FGz_error <= cr_pcr FGz_read
      /\ (lv_pd FGz_fetch + lv_pd FGz_error + lv_pd FGz_error <= lv_pd FGz_read)%nat
      /\ (lv_pd FGz_decomp + lv_pd FGz_error <= lv_pd FGz_read)%nat)
  (* gzungetc over gz_look, gz_fetch and gz_error *)
  /\ (cr_pcr FGz_look + cr_pcr FGz_fetch + cr_pcr FGz_error <= cr_pcr FGzungetc
      /\ (lv_pd FGz_look + lv_pd FGz_fetch + lv_pd FGz_error <= lv_pd FGzungetc)%nat)
  (* gzgets over two gz_fetch and gz_error *)
  /\ (cr_pcr FGz_fetch + cr_pcr FGz_fetch + cr_pcr FGz_error <= cr_pcr FGzgets
      /\ (lv_pd FGz_fetch + lv_pd FGz_fetch + lv_pd FGz_error <= lv_pd FGzgets)%nat)
  (* gzread / gzfread over gz_read *)
  /\ (cr_pcr FGz_read <= cr_pcr FGzread /\ (lv_pd FGz_read <= lv_pd FGzread)%nat
      /\ cr_pcr FGz_read <= cr_pcr FGzfread /\ (lv_pd FGz_read <= lv_pd FGzfread)%nat).
Proof. cbn [fk_pcr cr_pcr lv_pd]. unfold mc1_A. repeat split; lia. Qed.

(** The table's live bound with both sides' 1.4 rows (the same statement as GzBT/GzCasesInstB's [lv24_inst],
    HarnessKitB's [LV24]). *)
Lemma lv24_pd : forall fn, (lv_pd fn <= 24)%nat.
Proof. intros fn. destruct fn; cbn; lia. Qed.

Lemma lv_pd_s3 : (lv_pd FGz_write <= lv_pd FGzfwrite)%nat /\ (lv_pd FGz_zero + lv_pd FGz_comp <= lv_pd FGzflush)%nat.
Proof. cbn. lia. Qed.
