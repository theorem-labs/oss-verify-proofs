(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileLlitB (        ,           , item 3). NEW. The B twin of A's                    (          ):
    the discharge of the B file walk's Section laws LLIT (env c s m O sp tp lo -> acc psegs m lffb_sys 3 /\ acc psegs m
    lffb_proc 4: the .rodata literals "sys" / "proc" bcmp reads) and LEA (env c s m O sp tp lo -> acc psegs m EA 4 at
    EA := D_defs.ERRNO_A, the errno cell) at any env whose states carry an ART_A record, by computation on the v6 B
    image (each range inside one client-static pair of W5B/A/RT_rep.CS_ACC; RT_facts.rta_acc_static_cs).  The A text
    with the A -> B name map (                    ); [lea_cs_ok] / [lea_artA] / [lea_env] are the errno cell's lines. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB
  AsanUbsan.ZL2W.UB_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_defs.
Import ListNotations.
Open Scope Z_scope.

(** a literal [a, a + n) inside one client-static range, as a boolean the image computes *)
Definition cs_in (a n : Z) : bool := existsb (fun r => (fst r <=? a) && (a + n <=? snd r)) CS_ACC.

Lemma cs_in_ex : forall a n, cs_in a n = true -> exists r, In r CS_ACC /\ fst r <= a /\ a + n <= snd r.
Proof.
  intros a n H. unfold cs_in in H. apply existsb_exists in H. destruct H as (r & Hr & Hb).
  apply andb_true_iff in Hb. destruct Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  exists r. split; [exact Hr| split; assumption].
Qed.

Lemma acc_of_cs_in : forall (Σ : rtsA) (m : word -> option byte) a n, ART_A Σ m -> cs_in a n = true ->
  acc RtImageB.rtb_psegs m a n.
Proof.
  intros Σ m a n HA H. destruct (cs_in_ex a n H) as (r & Hr & H1 & H2).
  exact (rta_acc_static_cs Σ m HA r a n Hr H1 H2).
Qed.

(** the image fact LLIT needs: "sys" (3 bytes) and "proc" (4 bytes) each inside a CS_ACC pair *)
Definition llit_cs_ok : bool :=
  cs_in UB_rt_entry_file.lffb_sys 3 && cs_in UB_rt_entry_file.lffb_proc 4.

Lemma llit_of_art : forall (Σ : rtsA) (m : word -> option byte), ART_A Σ m -> llit_cs_ok = true ->
  acc RtImageB.rtb_psegs m UB_rt_entry_file.lffb_sys 3 /\ acc RtImageB.rtb_psegs m UB_rt_entry_file.lffb_proc 4.
Proof.
  intros Σ m HA H. unfold llit_cs_ok in H. apply andb_true_iff in H. destruct H as [H1 H2].
  split; [exact (acc_of_cs_in Σ m _ _ HA H1)| exact (acc_of_cs_in Σ m _ _ HA H2)].
Qed.

(** the image fact on the v6 image (a boolean the image computes) *)
Lemma llit_cs_ok_true : llit_cs_ok = true.
Proof. vm_compute. reflexivity. Qed.

(** LLIT at any state whose runtime record holds *)
Lemma llit_artA : forall (Σ : rtsA) (m : word -> option byte), ART_A Σ m ->
  acc RtImageB.rtb_psegs m UB_rt_entry_file.lffb_sys 3 /\ acc RtImageB.rtb_psegs m UB_rt_entry_file.lffb_proc 4.
Proof. intros Σ m HA. exact (llit_of_art Σ m HA llit_cs_ok_true). Qed.

(** the instance line: RtM2FileJKB's Section law LLIT for any env whose states carry an ART_A record *)
Lemma llit_env : forall {St ptr Cl : Type}
    (env : Cl -> St -> (word -> option byte) -> list (ptr * Z) -> word -> word -> Z -> Prop),
  (forall c s m O sp tp lo, env c s m O sp tp lo -> exists Σ : rtsA, ART_A Σ m) ->
  forall c s m O sp tp lo, env c s m O sp tp lo ->
  acc RtImageB.rtb_psegs m UB_rt_entry_file.lffb_sys 3 /\ acc RtImageB.rtb_psegs m UB_rt_entry_file.lffb_proc 4.
Proof.
  intros St ptr Cl env HART c s m O sp tp lo E. destruct (HART c s m O sp tp lo E) as [Σ HA].
  exact (llit_artA Σ m HA).
Qed.

(**          (B): the errno cell D_defs.ERRNO_A (4 bytes) inside a CS_ACC pair: LEA at the instance *)
Definition lea_cs_ok : bool := cs_in
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.ERRNO_A 4.

(**          (B): the errno cell is a nonzero, 4-aligned int (RtM2FileJKB's Section law EA_OK at EA := ERRNO_A) *)
Lemma ea_ok_B : 0 < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.ERRNO_A
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.ERRNO_A mod 4 = 0
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.ERRNO_A + 4 <= 2 ^ 64.
Proof. split; [| split]; [apply Z.ltb_lt| apply Z.eqb_eq| apply Z.leb_le]; vm_compute; reflexivity. Qed.

Lemma lea_cs_ok_true : lea_cs_ok = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lea_artA : forall (Σ : rtsA) (m : word -> option byte), ART_A Σ m ->
  acc RtImageB.rtb_psegs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.ERRNO_A 4.
Proof. intros Σ m HA. exact (acc_of_cs_in Σ m _ _ HA lea_cs_ok_true). Qed.

Lemma lea_env : forall {St ptr Cl : Type}
    (env : Cl -> St -> (word -> option byte) -> list (ptr * Z) -> word -> word -> Z -> Prop),
  (forall c s m O sp tp lo, env c s m O sp tp lo -> exists Σ : rtsA, ART_A Σ m) ->
  forall c s m O sp tp lo, env c s m O sp tp lo ->
  acc RtImageB.rtb_psegs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.ERRNO_A 4.
Proof.
  intros St ptr Cl env HART c s m O sp tp lo E. destruct (HART c s m O sp tp lo E) as [Σ HA].
  exact (lea_artA Σ m HA).
Qed.
