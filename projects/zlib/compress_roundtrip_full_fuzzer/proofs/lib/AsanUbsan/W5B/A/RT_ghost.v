(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (          s3, the F4 RtDeflBXJK): the B twin of                (        ,
                ), by the rename W5A.A -> W5B.A and RtImageA.rta_psegs -> RtImageB.rtb_psegs; no other change.
                     (the B twin of                  ) reads it. *)
(** * W5A.A.RT_ghost — the ghost-credit runtime signature (              ,           ; the fake-frame fix,           s1
    and        s1).  NEW.

    [RTG RT c0] is RT with a ghost credit: its state is a pair [(Σ, g)], its credit is the ghost [g], its ART is RT's ART
    at [Σ] together with [rt_credit RT Σ = c0], and every other projection is RT's at [Σ].

    Over a base RT whose fake-frame push costs no credit ([stack_malloc_contractVF], W5A/A/RT_ifaceVF), RTG meets the
    OLD contracts the deflate cone reads ([rt_contractsV]: memcpy, memset, stack_malloc class 1, art_facts): the ghost
    pays the old frame charge, and every one of those contracts keeps the REAL credit, so ART's [rt_credit RT Σ = c0]
    survives.  So any theorem proved generically over an RT with [rt_contractsV] holds at RTG, and at every end state
    its ART says the real credit is still its entry value: the code it covers spends no real credit.  That is how the
    deflate donor (DAA_Closed4.deflate_in_closedG4, proved today) runs at zero with no walk re-cut.

    The limit: only contracts that keep the real credit can be met at RTG; malloc spends it, so a cone that mallocs
    does not run at RTG. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Section Ghost.
Variable RT : rt_sig.
Variable c0 : Z.

Definition RTG : rt_sig :=
  mkRTS (rts RT * Z) (fun B m => ART RT (fst B) m /\ rt_credit RT (fst B) = c0) (fun B mo => ARTM RT (fst B) mo)
    (fun B => rt_live RT (fst B)) (fun B => rt_frames RT (fst B)) (fun B => rt_allow RT (fst B))
    (fun B => rt_sp0 RT (fst B)) (fun B => snd B) (fun B => rt_vsh RT (fst B)).

(** ** the facts *)
Lemma art_facts_G : art_facts RT -> art_facts RTG.
Proof.
  intros AF. constructor.
  - intros [S g] m [HA _]. exact (@af_client_consts RT AF S m HA).
  - intros [S g] m m' sp [HA HC] H1 H2 H3. split; [exact (@af_frame RT AF S m m' sp HA H1 H2 H3) | exact HC].
  - intros [S g] mo fds H. exact (@af_with_fds RT AF S mo fds H).
  - intros [S g]. exact (@af_mat_stable RT AF S).
  - intros [S g] m p n [HA _] H. exact (@af_acc_live RT AF S m p n HA H).
  - intros [S g] m p n [HA _] H. exact (@af_live_slack RT AF S m p n HA H).
  - intros [S g] m a n [HA _] H1 H2. exact (@af_acc_stack RT AF S m a n HA H1 H2).
  - intros [S g] m a n [HA _] H1 H2. exact (@af_acc_static RT AF S m a n HA H1 H2).
  - intros [S g] m p n [HA _] H. exact (@af_live_range RT AF S m p n HA H).
  - intros [S g] m p1 n1 p2 n2 l1 l2 [HA _] H1 H2. exact (@af_live_disj RT AF S m p1 n1 p2 n2 l1 l2 HA H1 H2).
  - intros [S g] m f k [HA _] H. exact (@af_frames_range RT AF S m f k HA H).
  - intros [S g] m [HA _]. exact (@af_sp0_range RT AF S m HA).
  - intros [S g] m [HA _]. exact (@af_sp0_win RT AF S m HA).
  - intros [S g] m f k fr [HA HC] H.
    destruct (@af_frame_release RT AF S m f k fr HA H) as (S' & fl & R1 & R2 & R3 & R4 & R5 & R6).
    exists (S', g), fl. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [exact R5|].
    intros m' M1 M2 M3. destruct (R6 m' M1 M2 M3) as (A' & E1 & E2 & E3 & E4 & E5 & E6 & E7).
    split; [split; [exact A' | cbn [fst]; rewrite E5; exact HC]|].
    split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [reflexivity|].
    split; [exact E6 | exact E7].
  - intros [S g] m f k [HA _] H. exact (@af_frames_align RT AF S m f k HA H).
  - intros [S g] m f1 k1 f2 k2 l1 l2 [HA _] H1 H2. exact (@af_frames_disj RT AF S m f1 k1 f2 k2 l1 l2 HA H1 H2).
  - intros [S g] m f k [HA _] H. exact (@af_fshadow_apart RT AF S m f k HA H).
  - intros [S g] m [HA _]. exact (@af_got_lib RT AF S m HA).
  - intros [S g] m [HA _]. exact (@af_acc_lits RT AF S m HA).
  - intros [S g] m f k [HA _] H. exact (@af_frames_hi RT AF S m f k HA H).
  - intros [S g] m f k [HA _] H. exact (@af_frames_wr RT AF S m f k HA H).
  - intros [S g] m [HA _]. exact (@af_vsh_bytes RT AF S m HA).
Qed.

(** ** the interceptor contracts: the same state at both ends, so the real credit is kept *)
Lemma icpt_post_G : forall (S : rts RT) (g : Z) PMc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word)
    (fc : bv 32) (lo d n : Z) (m : mem) (Q : mem -> Prop) c,
  rt_credit RT S = c0 ->
  icpt_post RT S PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc lo d n m Q c ->
  icpt_post RTG (S, g) PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc lo d n m Q c.
Proof.
  intros S g PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc lo d n m Q c HC Hc.
  unfold icpt_post, ASTA in *. eapply AST_conseq; [exact Hc | | intros mo Hmo; exact Hmo].
  intros ms (m' & RS & (A' & MI' & WM & ST) & PR & HQ). exists m'. split; [exact RS|].
  split; [| split; [exact PR | exact HQ]].
  split; [split; [exact A' | exact HC] | split; [exact MI' | split; [exact WM | exact ST]]].
Qed.

Lemma memcpyV_G : forall e, memcpy_icontractV RT e -> memcpy_icontractV RTG e.
Proof.
  intros e MC [S g] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    d s bs lo VS MS E0 E1 E2 Hd Hs Hn BA CS CD DJ [HA HC] MI CALL.
  eapply cps_conseq;
    [exact (MC S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
              d s bs lo VS MS E0 E1 E2 Hd Hs Hn BA CS CD DJ HA MI CALL)
    | intros c Hc; exact Hc |].
  intros c Hc. exact (icpt_post_G S g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hc).
Qed.

Lemma memsetV_G : forall e, memset_icontractV RT e -> memset_icontractV RTG e.
Proof.
  intros e MS0 [S g] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    d n cb lo VS MS E0 E1 E2 Hd Hn CD [HA HC] MI CALL.
  eapply cps_conseq;
    [exact (MS0 S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
              d n cb lo VS MS E0 E1 E2 Hd Hn CD HA MI CALL)
    | intros c Hc; exact Hc |].
  intros c Hc. exact (icpt_post_G S g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hc).
Qed.

(** ** the fake frame: the ghost pays the old charge, the real credit is kept (the F contract) *)
Lemma smV_G : forall k, stack_malloc_contractVF RT k -> stack_malloc_contractV RTG k.
Proof.
  intros k SM [S g] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    VS MS Hk Htp Hlen Hcr [HA HC] MI CALL.
  eapply cps_conseq;
    [exact (SM S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
              VS MS Hk Htp Hlen HA MI CALL)
    | intros c Hc; exact Hc |].
  intros c (S' & f & HAST & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
  exists (S', g - 1), f. split.
  - unfold ASTA in *. eapply AST_conseq; [exact HAST | | intros mo Hmo; exact Hmo].
    intros ms (m' & RS & (A' & MI' & WM & ST) & PR & W1 & W2). exists m'. split; [exact RS|].
    split; [split; [split; [exact A' | cbn [fst]; rewrite E5; exact HC] | split; [exact MI' | split; [exact WM | exact ST]]] |].
    split; [exact PR | split; [exact W1 | exact W2]].
  - split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [reflexivity|].
    exact (conj E6 (conj E7 (conj E8 E9))).
Qed.

(** ** the deflate cone's record, at RTG *)
Theorem rt_contractsV_G : memcpy_icontractV RT e_asan_memcpy -> memset_icontractV RT e_asan_memset ->
  stack_malloc_contractVF RT 1 -> art_facts RT -> rt_contractsV RTG.
Proof.
  intros MC MS SM AF. constructor.
  - exact (memcpyV_G _ MC).
  - exact (memsetV_G _ MS).
  - exact (smV_G 1 SM).
  - exact (art_facts_G AF).
Qed.

End Ghost.
