(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/I_lkit.v, from W5A md5                                  *)
(* w5a-carry (            ): A/I_lkit.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma asegs_w_r : forallb (fun seg => negb (seg_writable seg) || seg_readable seg) asegs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma find_segment_in : forall segs a n seg, find_segment segs a n = Some seg -> In seg segs.
Proof.
  induction segs as [|s segs IH]; intros a n seg H; cbn in H; [discriminate|].
  destruct (_ && _); [injection H as <-; left; reflexivity| right; eapply IH; eassumption].
Qed.

Lemma wview_mrd_A : forall (m : mem) a, wview asegs m a <> None -> exists b, mrd asegs m a = Some b.
Proof.
  intros m a H. unfold wview, mrd in *. destruct (m a) as [b|]; [exists b; reflexivity|].
  unfold seg_rom, memory_read.
  destruct (find_segment asegs (bv_unsigned a) 1) as [seg|] eqn:FS; [| contradiction].
  change (Z.of_N 1) with 1. rewrite FS.
  pose proof (find_segment_in _ _ _ _ FS) as IN.
  pose proof asegs_w_r as W. rewrite forallb_forall in W. specialize (W seg IN).
  destruct (seg_writable seg) eqn:SW; [| contradiction]. cbn in W. rewrite W.
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at _ _) as [b|]; [| contradiction]. exists b. reflexivity.
Qed.

Lemma wr_at_stk : forall (m : mem) d n, wr_at asegs m d n -> stk asegs m d (d + n).
Proof.
  intros m d n (H0 & H1 & H). split; [lia|]. split; [lia|]. intros a Ha.
  assert (W : wview asegs m (wa a) <> None) by (replace a with (d + (a - d)) by lia; apply H; lia).
  split; [exact W| exact (wview_mrd_A m _ W)].
Qed.

Lemma wr_at_rw_CB : forall (m : mem) d n, wr_at asegs m d n -> 0 <= n -> exists junk, rw_cells asegs m d [CB (Z.to_nat n) junk].
Proof.
  intros m d n W N0. pose proof (wr_at_stk m d n W) as S.
  destruct (stk_carve asegs m d (d + n) (Z.to_nat n) S ltac:(lia)) as [_ (junk & FR)].
  exists junk. replace (d + n - Z.of_nat (Z.to_nat n)) with d in FR by lia. exact FR.
Qed.
