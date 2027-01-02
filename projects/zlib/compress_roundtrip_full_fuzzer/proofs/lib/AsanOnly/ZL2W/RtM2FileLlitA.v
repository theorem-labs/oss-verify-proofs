(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileLlitA —            (    of team-lead                   ,           ). NEW.
    The discharge of RtM2FileA's Section law LLIT (env c s m O sp tp lo -> acc psegs m lffa_sys 3 /\ acc psegs m
    lffa_proc 4: the v6 file walk's .rodata literals "sys" / "proc", read by bcmp) at the A instance, by computation
    on the v6 image, the way the other image facts are discharged (W5A.A.RT_facts.rta_acc_lits):
    - [llit_of_art]: at any state whose runtime record holds (W5A.A.RT_rep.ART_A), a literal that lies inside one
      client-static range (RT_rep.CS_ACC) is addressable (RT_facts.rta_acc_static_cs);
    - at the instance (RtM2FileAX, envR = envAX at RTBA; envAX's first conjunct is ART RTBA B m, and
      W5D.RtbArA.art_rtba_rtb gives ART RTB B m = ART_B B m, whose first conjunct is ART_A (fst B) m), LLIT is
      [fun c s m O sp tp lo H => match H with ex_intro _ B HB =>
         llit_of_art (fst B) m (proj1 (RtbArA.art_rtba_rtb B m (proj1 HB))) LLIT_CS end]
      with LLIT_CS : llit_cs_ok = true by vm_compute (W5AB.RT_B / W5D.RtbArA are not built in b1, so that line
      waits at the instance).
    [llit_cs_ok] is the one image fact: each literal lies inside a CS_ACC pair.
               (          ,          's word of       ): the image fact is now TRUE (           's two CS_ACC pairs,
    W5A/A/RT_rep Lit1 d260ce0b / Lit1b 3d6dad65): [llit_cs_ok_true] by vm_compute, [llit_artA] (LLIT at ART_A) and
    the instance line [llit_env]: for any env whose states carry an ART_A record, LLIT holds.  At RtM2FileAX (env :=
    envAX at RTBA) its premise is the ART projection
      [fun c s m O sp tp lo H => match H with ex_intro _ B HB =>
         ex_intro _ (fst B) (proj1 (RtbArA.art_rtba_rtb B m (proj1 HB))) end]
    (W5D.RtbArA is behind ZL2/RtMSpecANRa's open red in b1, so that projection stays at the instance). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA
  AsanOnly.ZL2W.UA_rt_entry_file.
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
  acc RtImageA.rta_psegs m a n.
Proof.
  intros Σ m a n HA H. destruct (cs_in_ex a n H) as (r & Hr & H1 & H2).
  exact (rta_acc_static_cs Σ m HA r a n Hr H1 H2).
Qed.

(** the image fact LLIT needs: "sys" (3 bytes) and "proc" (4 bytes) each inside a CS_ACC pair *)
Definition llit_cs_ok : bool :=
  cs_in UA_rt_entry_file.lffa_sys 3 && cs_in UA_rt_entry_file.lffa_proc 4.

Lemma llit_of_art : forall (Σ : rtsA) (m : word -> option byte), ART_A Σ m -> llit_cs_ok = true ->
  acc RtImageA.rta_psegs m UA_rt_entry_file.lffa_sys 3 /\ acc RtImageA.rta_psegs m UA_rt_entry_file.lffa_proc 4.
Proof.
  intros Σ m HA H. unfold llit_cs_ok in H. apply andb_true_iff in H. destruct H as [H1 H2].
  split; [exact (acc_of_cs_in Σ m _ _ HA H1)| exact (acc_of_cs_in Σ m _ _ HA H2)].
Qed.

(** the image fact on the v6 image (a boolean the image computes) *)
Lemma llit_cs_ok_true : llit_cs_ok = true.
Proof. vm_compute. reflexivity. Qed.

(** LLIT at any state whose runtime record holds *)
Lemma llit_artA : forall (Σ : rtsA) (m : word -> option byte), ART_A Σ m ->
  acc RtImageA.rta_psegs m UA_rt_entry_file.lffa_sys 3 /\ acc RtImageA.rta_psegs m UA_rt_entry_file.lffa_proc 4.
Proof. intros Σ m HA. exact (llit_of_art Σ m HA llit_cs_ok_true). Qed.

(** the instance line: RtM2FileA's Section law LLIT for any env whose states carry an ART_A record *)
Lemma llit_env : forall {St ptr Cl : Type}
    (env : Cl -> St -> (word -> option byte) -> list (ptr * Z) -> word -> word -> Z -> Prop),
  (forall c s m O sp tp lo, env c s m O sp tp lo -> exists Σ : rtsA, ART_A Σ m) ->
  forall c s m O sp tp lo, env c s m O sp tp lo ->
  acc RtImageA.rta_psegs m UA_rt_entry_file.lffa_sys 3 /\ acc RtImageA.rta_psegs m UA_rt_entry_file.lffa_proc 4.
Proof.
  intros St ptr Cl env HART c s m O sp tp lo E. destruct (HART c s m O sp tp lo E) as [Σ HA].
  exact (llit_artA Σ m HA).
Qed.

