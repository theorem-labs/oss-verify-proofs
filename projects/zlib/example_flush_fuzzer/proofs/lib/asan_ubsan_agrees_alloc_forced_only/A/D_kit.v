(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 12 lemmas that no proof uses are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr ImageA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import RT_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition agree_on (P : Z -> Prop) (m m' : mem) : Prop := forall a : word, P (bv_unsigned a) -> m' a = m a.

Lemma agree_sub : forall (P Q : Z -> Prop) m m', agree_on P m m' -> (forall x, Q x -> P x) -> agree_on Q m m'.
Proof. intros P Q m m' H HQ a Ha. exact (H a (HQ _ Ha)). Qed.

Section Transport.
Variable segs : list Segment.

Lemma bytes_at_agree : forall m m' a bs, bytes_at segs m a bs ->
  agree_on (fun x => a <= x < a + Z.of_nat (length bs)) m m' -> bytes_at segs m' a bs.
Proof.
  intros m m' a bs (H0 & H1 & H) HA. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd. rewrite (HA (wa (a + Z.of_nat i))); [reflexivity|].
  unfold wa. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  destruct (Z.eq_dec (a + Z.of_nat i) (2^64)) as [E|E]; [lia|].
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma cells_at_agree : forall m m' a cs, cells_at segs m a cs ->
  agree_on (fun x => a <= x < a + Z.of_nat (cells_size cs)) m m' -> cells_at segs m' a cs.
Proof.
  intros m m' a cs [Hwf Hb] HA. split; [exact Hwf|]. apply (bytes_at_agree m m' a _ Hb).
  rewrite cells_bytes_length by exact Hwf. exact HA.
Qed.

Lemma ro_cells_agree : forall m m' a cs, ro_cells segs m a cs ->
  agree_on (fun x => a <= x < a + Z.of_nat (cells_size cs)) m m' -> ro_cells segs m' a cs.
Proof. intros m m' a cs H HA. exact (cells_at_agree m m' a cs H HA). Qed.

Lemma rw_cells_agree : forall m m' a cs, rw_cells segs m a cs ->
  agree_on (fun x => a <= x < a + Z.of_nat (cells_size cs)) m m' -> wmono segs m m' -> rw_cells segs m' a cs.
Proof.
  intros m m' a cs [Hc Hw] HA WM. split; [exact (cells_at_agree m m' a cs Hc HA)|].
  exact (wr_at_transport segs m m' a _ Hw WM).
Qed.

End Transport.
