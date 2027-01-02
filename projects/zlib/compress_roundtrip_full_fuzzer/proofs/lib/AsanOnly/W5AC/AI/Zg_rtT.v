(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** The runtime signature with a transfer ghost.  [RTT RT Σ0] is RT whose state invariant ART also says that every model
    invariant of the fixed state Σ0 holds at the current state; its model invariant and every projection are RT's.
    The facts record lifts from RT to RTT (a frame release carries the transfer), and so does the fake-frame contract
    (its post carries the transfer).  So a theorem proved over a runtime signature with these two holds at RTT, and at
    an end state its ART gives the transfer from Σ0.  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Step.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Section GhostT.
Variable RT : rt_sig.
Variable Σ0 : rts RT.

Definition RTT : rt_sig :=
  mkRTS (rts RT) (fun S m => ART RT S m /\ (forall mo, ARTM RT Σ0 mo -> ARTM RT S mo)) (ARTM RT)
    (rt_live RT) (rt_frames RT) (rt_allow RT) (rt_sp0 RT) (rt_credit RT) (rt_vsh RT).

(** ** the facts *)
Lemma art_facts_T : art_facts RT -> art_facts RTT.
Proof.
  intros AF. constructor.
  - intros S m [HA _]. exact (@af_client_consts RT AF S m HA).
  - intros S m m' sp [HA HT] H1 H2 H3. split; [exact (@af_frame RT AF S m m' sp HA H1 H2 H3) | exact HT].
  - intros S mo fds H. exact (@af_with_fds RT AF S mo fds H).
  - intros S. exact (@af_mat_stable RT AF S).
  - intros S m p n [HA _] H. exact (@af_acc_live RT AF S m p n HA H).
  - intros S m p n [HA _] H. exact (@af_live_slack RT AF S m p n HA H).
  - intros S m a n [HA _] H1 H2. exact (@af_acc_stack RT AF S m a n HA H1 H2).
  - intros S m a n [HA _] H1 H2. exact (@af_acc_static RT AF S m a n HA H1 H2).
  - intros S m p n [HA _] H. exact (@af_live_range RT AF S m p n HA H).
  - intros S m p1 n1 p2 n2 l1 l2 [HA _] H1 H2. exact (@af_live_disj RT AF S m p1 n1 p2 n2 l1 l2 HA H1 H2).
  - intros S m f k [HA _] H. exact (@af_frames_range RT AF S m f k HA H).
  - intros S m [HA _]. exact (@af_sp0_range RT AF S m HA).
  - intros S m [HA _]. exact (@af_sp0_win RT AF S m HA).
  - intros S m f k fr [HA HT] H.
    destruct (@af_frame_release RT AF S m f k fr HA H) as (S' & fl & R1 & R2 & R3 & R4 & R5 & R6).
    exists S', fl. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [exact R5|].
    intros m' M1 M2 M3. destruct (R6 m' M1 M2 M3) as (A' & E1 & E2 & E3 & E4 & E5 & E6 & E7).
    split; [split; [exact A' | intros mo Hmo; exact (E7 mo (HT mo Hmo))]|].
    exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 E7)))))).
  - intros S m f k [HA _] H. exact (@af_frames_align RT AF S m f k HA H).
  - intros S m f1 k1 f2 k2 l1 l2 [HA _] H1 H2. exact (@af_frames_disj RT AF S m f1 k1 f2 k2 l1 l2 HA H1 H2).
  - intros S m f k [HA _] H. exact (@af_fshadow_apart RT AF S m f k HA H).
  - intros S m [HA _]. exact (@af_got_lib RT AF S m HA).
  - intros S m [HA _]. exact (@af_acc_lits RT AF S m HA).
  - intros S m f k [HA _] H. exact (@af_frames_hi RT AF S m f k HA H).
  - intros S m f k [HA _] H. exact (@af_frames_wr RT AF S m f k HA H).
  - intros S m [HA _]. exact (@af_vsh_bytes RT AF S m HA).
Qed.

(** ** the fake frame: its post's transfer composes with the ghost's *)
Lemma smVF_T : forall k, stack_malloc_contractVF RT k -> stack_malloc_contractVF RTT k.
Proof.
  intros k SM S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    VS MS Hk Htp Hlen [HA HT] MI CALL.
  eapply cps_conseq;
    [exact (SM S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
              VS MS Hk Htp Hlen HA MI CALL)
    | intros c Hc; exact Hc |].
  intros c (S' & f & HAST & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
  exists S', f. split.
  - unfold ASTA in *. eapply AST_conseq; [exact HAST | | intros mo Hmo; exact Hmo].
    intros ms (m' & RS & (A' & MI' & WM & ST) & PR & W1 & W2). exists m'. split; [exact RS|].
    split; [split; [split; [exact A' | intros mo Hmo; exact (E9 mo (HT mo Hmo))] | split; [exact MI' | split; [exact WM | exact ST]]] |].
    split; [exact PR | split; [exact W1 | exact W2]].
  - exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj E8 E9)))))))).
Qed.

(** at the ghost's own state the transfer is the identity *)
Lemma ART_T_refl : forall (m : mem), ART RT Σ0 m -> ART RTT Σ0 m.
Proof. intros m H. split; [exact H | intros mo Hmo; exact Hmo]. Qed.

Lemma ART_T_drop : forall (S : rts RT) (m : mem), ART RTT S m -> ART RT S m /\ (forall mo, ARTM RT Σ0 mo -> ARTM RT S mo).
Proof. intros S m H. exact H. Qed.
End GhostT.
