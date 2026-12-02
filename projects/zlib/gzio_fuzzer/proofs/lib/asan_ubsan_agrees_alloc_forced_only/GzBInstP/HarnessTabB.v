(* SPDX-License-Identifier: MIT *)
(* twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzAInstP/HarnessTabA.v on the combined image: names only (GzBS.GzCloseContractsB,
   GzBH.HarnessB, GzBInstP.HarnessPotLawsB); the table GzBH/HarnessB's cr_pcr has the same rows as GzBH/HarnessB's *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInstP Require Import HarnessPotLawsB.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section Tab.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable phi : DS -> Z.
Hypothesis Hphi : forall d, 0 <= phi d.

Local Ltac rows := cbn [cr_pcr] in *; rewrite ?cri_A_val in *; try unfold mc1_A in *.

(** gzputs / gzfwrite (cases 1 and 2): gz_init's part and [(C + K) n]. *)
Lemma tab_cr_bytes : forall (f : option G) (n R : Z), 0 <= n -> cr_pcr FGz_init + 13 * n <= R ->
  cr_byteso 1 12 phi 0 (cr_pcr FGz_init) f n <= cr_potw 1 12 phi f + R.
Proof.
  intros [g|] n R Hn HR.
  - destruct (Z.eq_dec (g_mode g) GZ_WRITE) as [EW | NW].
    + rewrite (cr_byteso_write _ _ _ _ _ g n EW), (cr_potw_write _ _ _ g EW).
      unfold cr_bytesa, cr_bytes, cr_alloc. destruct (g_size g =? 0); rows; lia.
    + rewrite (cr_byteso_other _ _ _ _ _ g n NW), (cr_potw_other _ _ _ g NW). rows; lia.
  - cbn [cr_byteso cr_potw]. rows; lia.
Qed.

Lemma tab_cr_puts : forall (f : option G) (n : Z), 0 <= n <= 16 -> gz_room f n -> mode_ok f -> api_ok f ->
  cr_byteso 1 12 phi 0 (cr_pcr FGz_init) f n + cr_pcr FGz_error <= cr_potw 1 12 phi f + cr_pcr FGzputs.
Proof.
  intros f n Hn _ _ _.
  pose proof (tab_cr_bytes f n (cr_pcr FGzputs - cr_pcr FGz_error) ltac:(lia) ltac:(rows; lia)) as H. lia.
Qed.

Lemma tab_cr_fwrite : forall (f : option G) (n : Z), 0 <= n <= 256 -> gz_room f n -> mode_ok f -> api_ok f ->
  cr_byteso 1 12 phi 0 (cr_pcr FGz_init) f n + cr_pcr FGz_error <= cr_potw 1 12 phi f + cr_pcr FGzfwrite.
Proof.
  intros f n Hn _ _ _.
  pose proof (tab_cr_bytes f n (cr_pcr FGzfwrite - cr_pcr FGz_error) ltac:(lia) ltac:(rows; lia)) as H. lia.
Qed.

(** gzflush / gzsetparams / gzputc (cases 10, 9 and P): twice gz_init's part, [K], and the call's own terms. *)
Lemma tab_cr_flush_plus : forall (f : option G) (x R : Z), 0 <= x -> 2 * cr_pcr FGz_init + 12 + x <= R ->
  cr_flusho 1 12 phi 0 (cr_pcr FGz_init) f + x <= cr_potw 1 12 phi f + R.
Proof.
  intros [g|] x R Hx HR.
  - destruct (Z.eq_dec (g_mode g) GZ_WRITE) as [EW | NW].
    + rewrite (cr_flusho_write _ _ _ _ _ g EW), (cr_potw_write _ _ _ g EW).
      unfold cr_flusha, cr_alloc. destruct (g_size g =? 0); rows; lia.
    + rewrite (cr_flusho_other _ _ _ _ _ g NW), (cr_potw_other _ _ _ g NW). rows; lia.
  - cbn [cr_flusho cr_potw]. rows; lia.
Qed.

Lemma tab_cr_flush : forall f : option G, gz_room f 0 -> api_ok f ->
  cr_flusho 1 12 phi 0 (cr_pcr FGz_init) f + cr_pcr FGz_error <= cr_potw 1 12 phi f + cr_pcr FGzflush.
Proof.
  intros f _ _. apply tab_cr_flush_plus; [rows; lia | rows; lia].
Qed.

Lemma tab_cr_setp : forall f : option G, gz_room f 0 -> api_ok f ->
  cr_flusho 1 12 phi 0 (cr_pcr FGz_init) f + 3 + cr_pcr FGz_error <= cr_potw 1 12 phi f + cr_pcr FGzsetparams.
Proof.
  intros f _ _. pose proof (tab_cr_flush_plus f (3 + cr_pcr FGz_error) (cr_pcr FGzsetparams) ltac:(rows; lia) ltac:(rows; lia)) as H.
  lia.
Qed.

Lemma tab_cr_putc : forall f : option G, gz_room f 1 -> api_ok f ->
  cr_flusho 1 12 phi 0 (cr_pcr FGz_init) f + 1 + 1 + cr_pcr FGz_error <= cr_potw 1 12 phi f + cr_pcr FGzputc.
Proof.
  intros f _ _. pose proof (tab_cr_flush_plus f (2 + cr_pcr FGz_error) (cr_pcr FGzputc) ltac:(rows; lia) ltac:(rows; lia)) as H.
  lia.
Qed.

(** gzprintf (cases 11 / 113 / 114 / 11S): twice gz_init's part, [K], [(C + K) n] and 1, for a text of at most
    [GzPrintf.SN_TEXT_MAX] bytes. *)
Lemma tab_cr_printf : forall (f : option G) (n : Z), 0 <= n <= GzPrintf.SN_TEXT_MAX ->
  gz_room f GzPrintf.SN_TEXT_MAX -> mode_ok f -> api_ok f ->
  cr_flusho 1 12 phi 0 (cr_pcr FGz_init) f + (1 + 12) * n + 1 + 2 * cr_pcr FGz_error <= cr_potw 1 12 phi f + cr_pcr FGzprintf.
Proof.
  intros f n Hn _ _ _. unfold GzPrintf.SN_TEXT_MAX in Hn.
  pose proof (tab_cr_flush_plus f ((1 + 12) * n + 1 + 2 * cr_pcr FGz_error) (cr_pcr FGzprintf) ltac:(rows; lia) ltac:(rows; lia))
    as H. lia.
Qed.

(** gzclose (case 21 and the epilogue): HarnessPotLawsB's [cr_close_A_table] at the table's two close rows. *)
Lemma tab_cr_close : forall f : option G, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_pcr 1 12 phi 0 f <= cr_potw 1 12 phi f + cr_pcr FGzclose.
Proof.
  pose proof cr_pcr_rows as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CRR & CRW & _ & _ & _ & NN).
  intros f H1 H2 H3.
  apply (cr_close_A_table 1 12 phi ltac:(lia) cr_pcr 0 (NN _) ltac:(lia) (NN _) CRW CRR f H1 H2 H3).
Qed.

(** gzseek (case 4): CR_CK and CR_SEEK_A at C = 1, K = 12. *)


End Tab.
