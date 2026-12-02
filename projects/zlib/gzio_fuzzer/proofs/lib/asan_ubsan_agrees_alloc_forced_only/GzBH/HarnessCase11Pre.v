(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessCase11W.
Import ListNotations.
Local Open Scope Z_scope.

(** A static format inside formats[4][4] lies in its ACC_LITS row. *)
Lemma c11_lits : forall (Fm : Z) (fmt : list Z), FMT_D_A <= Fm -> Fm + zlen fmt + 1 <= FMT_D_A + 16 ->
  exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k.
Proof.
  intros Fm fmt H1 H2. exists 0x21060, 16. unfold FMT_D_A in *.
  split; [unfold ACC_LITS; repeat (first [left; reflexivity | right]) | lia].
Qed.

(** 11/0 .. 11/2: a static format in formats[4][4], no "%s" string. *)
Lemma c11_pre_static : forall (spv Fm : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (P : Prop),
  FMT_D_A <= Fm -> Fm + zlen fmt + 1 <= FMT_D_A + 16 -> IcptSnB.str_bufs slots args = [] -> P ->
  (args <> [] -> Fm + zlen fmt + 1 <= GzPrintf.FMT_HI)
  /\ (forall str w ws, args = [GaStr str] -> slots = w :: ws -> spv <= bv_unsigned w)
  /\ (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k)
  /\ P.
Proof.
  intros spv Fm fmt args slots P H1 H2 HSB HP.
  split; [intros _; unfold FMT_D_A, GzPrintf.FMT_HI in *; lia |].
  split; [intros str w ws -> ->; cbn [IcptSnB.str_bufs] in HSB; discriminate |].
  split; [intros _; exact (c11_lits Fm fmt H1 H2) | exact HP].
Qed.

(** 11/3: "%s" at FMT_S_A, its string at or above the call's sp. *)
Lemma c11_pre_s : forall (spv : Z) (str : list Z) (w0 : word) (ws : list word) (P : Prop),
  spv <= bv_unsigned w0 -> P ->
  ([GaStr str] <> [] -> FMT_S_A + zlen FMT_S + 1 <= GzPrintf.FMT_HI)
  /\ (forall str' w ws', [GaStr str] = [GaStr str'] -> w0 :: ws = w :: ws' -> spv <= bv_unsigned w)
  /\ (IcptSnB.fmt_atA bsegs FMT_S_A FMT_S ->
        exists L k, In (L, k) ACC_LITS /\ L <= FMT_S_A /\ FMT_S_A + zlen FMT_S + 1 <= L + k)
  /\ P.
Proof.
  intros spv str w0 ws P HW HP.
  split; [intros _; unfold FMT_S_A, FMT_S, GzPrintf.FMT_HI, zlen; cbn [length]; lia |].
  split; [intros str' w ws' _ E; injection E as <- _; exact HW |].
  split; [intros _; apply c11_lits; unfold FMT_S_A, FMT_S, FMT_D_A, zlen; cbn [length]; lia | exact HP].
Qed.

(** 11/4's default: no argument, the format on the stack above FMT_HI. *)
Lemma c11_pre_default : forall (spv Fm : Z) (fmt : list Z) (slots : list word) (P : Prop),
  GzPrintf.FMT_HI <= Fm -> P ->
  (([] : list gz_arg) <> [] -> Fm + zlen fmt + 1 <= GzPrintf.FMT_HI)
  /\ (forall str w ws, ([] : list gz_arg) = [GaStr str] -> slots = w :: ws -> spv <= bv_unsigned w)
  /\ (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k)
  /\ P.
Proof.
  intros spv Fm fmt slots P HF HP.
  split; [intros E; exfalso; exact (E eq_refl) |].
  split; [intros str w ws E; discriminate E |].
  split; [| exact HP].
  intros (_ & _ & _ & FH & _). exfalso. unfold zlen in FH. lia.
Qed.
