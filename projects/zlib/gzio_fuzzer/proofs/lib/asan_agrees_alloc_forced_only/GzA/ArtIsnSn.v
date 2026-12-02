(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface R_prim_defs RT_state RT_rep RT_facts0
  RT_icfacts TopA_iodefs F_achk FX_Layout I_vprintfw I_vprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA Require Import BridgeA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require I_vprintfw I_vsnw2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import I_rtaGz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Module GPw := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.I_vprintfw.
Module GVs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.I_vsnw2.

(** one cell of a row (A/Zg_dresetGA's) *)
Lemma ro_cells_sub' : forall (m : mem) A cs pre mid post, ro_cells asegs m A cs -> cs = pre ++ mid ++ post ->
  ro_cells asegs m (A + Z.of_nat (cells_size pre)) mid.
Proof.
  intros m A cs pre mid post H ->. unfold ro_cells, cells_at in H |- *.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app in H. destruct H as ((W1 & W2) & (B1 & B2)).
  rewrite (cells_bytes_length pre W1) in B2.
  rewrite cells_wf_app in W2. rewrite cells_bytes_app, bytes_at_app in B2. destruct W2 as [W2 _]. destruct B2 as [B2 _].
  split; [exact W2| exact B2].
Qed.

(** the stack guard's eight bytes lie in the writable data segment, so they are readable and writable whatever the
    runtime memory holds *)
Lemma ssp_guard_stk : forall (m : mem), stk asegs m ssp_guard (ssp_guard + 8).
Proof.
  intros m. unfold ssp_guard. split; [lia|]. split; [lia|]. intros a Ha.
  assert (C : a = 0x622458 \/ a = 0x622459 \/ a = 0x62245a \/ a = 0x62245b \/ a = 0x62245c \/ a = 0x62245d
              \/ a = 0x62245e \/ a = 0x62245f) by lia.
  unfold wview, mrd.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]];
    (match goal with |- context [m ?x] => destruct (m x) as [b|] eqn:E end;
     [split; [discriminate| exists b; reflexivity]|]);
    vm_compute; split; first [discriminate | eexists; reflexivity].
Qed.

Lemma ssp_guard_word : forall (m : mem), exists w, ro_cells asegs m ssp_guard [C8 w].
Proof. intros m. exact (word_of_stk m ssp_guard (ssp_guard + 8) ssp_guard (ssp_guard_stk m) ltac:(lia) ltac:(lia)). Qed.

(** the cells printf_common reads (A/I_vprintfw's pfcells) *)
Lemma rta_pfcells : forall (Σ : rts RTA) (m : mem), ART RTA Σ m -> pfcells m.
Proof.
  intros Σ m HA.
  destruct (rta_io Σ m HA) as (_ & IRO).
  assert (G58 : ro_cells asegs m 0xc7eb8 [C8 (Z_to_bv 64 0xbeb20); C8 (Z_to_bv 64 0xbba10); C8 (Z_to_bv 64 0xbeb3c)])
    by (apply (ro_row m); [exact IRO| cbv [io_ro]; cbn [In]; repeat (first [left; reflexivity | right])]).
  assert (MMG : rw_cells asegs m 0xc6140 [C8 (Z_to_bv 64 0x160fa8)]).
  { pose proof (ART_consts Σ m HA) as C. unfold consts_rep, mm_gcells in C.
    repeat match goal with X : _ /\ _ |- _ => destruct X end. assumption. }
  unfold pfcells. split; [| split; [| split; [| split]]].
  - exact (rta_inited Σ m HA).
  - exact (proj1 MMG).
  - apply (ro_row m); [exact IRO| cbv [io_ro]; cbn [In]; repeat (first [left; reflexivity | right])].
  - exact (ro_cells_sub' m _ _ [] [C8 (Z_to_bv 64 0xbeb20)] [C8 (Z_to_bv 64 0xbba10); C8 (Z_to_bv 64 0xbeb3c)] G58 eq_refl).
  - exact (ro_cells_sub' m _ _ [C8 (Z_to_bv 64 0xbeb20)] [C8 (Z_to_bv 64 0xbba10)] [C8 (Z_to_bv 64 0xbeb3c)] G58 eq_refl).
Qed.

Lemma rta_ictx : forall (Σ : rts RTA) (m : mem), ART RTA Σ m -> ictx m.
Proof.
  intros Σ m HA. destruct (rta_icells_all Σ m HA) as (I1 & I2 & _ & I4 & I5).
  split; [exact I1| split; [exact I2| split; [exact I4| exact I5]]].
Qed.

Local Ltac cs_in := cbv [CS_ACC]; cbn [In]; repeat (first [left; reflexivity | right]).

(** A/I_vprintf's and A/I_fprintf's AF_PF at RTA *)
Lemma rta_pf_consts : forall (Σ : rts RTA) (m : mem), ART RTA Σ m -> pf_consts m.
Proof.
  intros Σ m HA.
  pose proof (ART_shadow Σ m HA) as (_ & _ & _ & SA). unfold static_acc in SA. rewrite Forall_forall in SA.
  unfold pf_consts.
  split; [exact (rta_pfcells Σ m HA)|]. split; [exact (rta_ictx Σ m HA)|].
  split; [exact (SA (0x147d0, 0x147d4) ltac:(cs_in))|]. split; [exact (SA (0x10b6c, 0x10b76) ltac:(cs_in))|].
  split; [exact (SA (0x26780, 0x26790) ltac:(cs_in))|]. split; [exact (SA (0x207d2, 0x207d9) ltac:(cs_in))|].
  split; [exact (SA (0x1585c, 0x1586d) ltac:(cs_in))|]. split; [exact (SA (0x1d841, 0x1d856) ltac:(cs_in))|].
  split; [exact (SA (0x1d856, 0x1d86d) ltac:(cs_in))| exact (SA (0x1974b, 0x1976c) ltac:(cs_in))].
Qed.

(** ISnBr's AF_SN at RTA *)
Lemma rta_sn_consts : forall (Σ : rts RTA) (m : mem), ART RTA Σ m ->
  GPw.pfcells m /\ GVs.vsncells m /\ GAc.ictx m /\ GAc.rod_chk m /\ GKit.rod_chk_fp m /\ GKit.frx_cell m
  /\ exists canary, GLa.ssp_cells m canary.
Proof.
  intros Σ m HA.
  destruct (rta_io Σ m HA) as (_ & IRO).
  assert (G58 : ro_cells asegs m 0xc7eb8 [C8 (Z_to_bv 64 0xbeb20); C8 (Z_to_bv 64 0xbba10); C8 (Z_to_bv 64 0xbeb3c)])
    by (apply (ro_row m); [exact IRO| cbv [io_ro]; cbn [In]; repeat (first [left; reflexivity | right])]).
  assert (GOT : rw_cells asegs m 0xc6de0 [C8 (Z_to_bv 64 0x622458)]).
  { pose proof (ART_consts Σ m HA) as C. unfold consts_rep, icells_rep in C.
    repeat match goal with X : _ /\ _ |- _ => destruct X end. assumption. }
  destruct (rta_pfcells Σ m HA) as (P1 & P2 & P3 & P4 & P5).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - unfold GPw.pfcells. split; [| split; [| split; [| split]]].
    + apply (proj1 (rw_cells_to _ _ _ _)). cbn [map c_to]. exact P1.
    + apply (proj1 (ro_cells_to _ _ _ _)). cbn [map c_to]. exact P2.
    + apply (proj1 (ro_cells_to _ _ _ _)). cbn [map c_to]. exact P3.
    + apply (proj1 (ro_cells_to _ _ _ _)). cbn [map c_to]. exact P4.
    + apply (proj1 (ro_cells_to _ _ _ _)). cbn [map c_to]. exact P5.
  - unfold GVs.vsncells. apply (proj1 (ro_cells_to _ _ _ _)). cbn [map c_to].
    exact (ro_cells_sub' m _ _ [C8 (Z_to_bv 64 0xbeb20); C8 (Z_to_bv 64 0xbba10)] [C8 (Z_to_bv 64 0xbeb3c)] [] G58 eq_refl).
  - apply ictx_to. exact (rta_ictx Σ m HA).
  - unfold GAc.rod_chk. rewrite <- !chkr_to.
    split; [| split].
    + exact (rta_chkr_cs Σ m 0x10b6c 0x10b76 HA ltac:(cs_in) ltac:(lia) ltac:(lia) ltac:(unfold SEGTOP_A; lia) ltac:(lia)).
    + exact (rta_chkr_cs Σ m 0x26780 0x26790 HA ltac:(cs_in) ltac:(lia) ltac:(lia) ltac:(unfold SEGTOP_A; lia) ltac:(lia)).
    + exact (rta_chkr_cs Σ m 0x207d2 0x207d9 HA ltac:(cs_in) ltac:(lia) ltac:(lia) ltac:(unfold SEGTOP_A; lia) ltac:(lia)).
  - apply rod_to. exact (rta_rod Σ m HA).
  - apply frx_to. exact (rta_frx Σ m HA).
  - destruct (ssp_guard_word m) as (w & W). exists w. apply ssp_to. split; [exact (proj1 GOT)| exact W].
Qed.
