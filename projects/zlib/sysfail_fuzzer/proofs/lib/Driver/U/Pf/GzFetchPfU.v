(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadFuelSPf GzReadRunPf GzReadUiPf GzBytesL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel StrError GzErrorS GzReadTurnKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzCstoreP GzDpostSeqP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzRclientLaws GzGrantLaws GzLoopAccP GzLoopNewP GzLoopTurnP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzFetchTurnP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzRocDSU GzWriteDSU GzReadSUW GzLoadXhaveSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallStoresU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzFetchWalkU GzReadBridgeU GzAvailPfU GzFetchRetU GzErrorNullU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz := (Z_to_bv 64).

 
Lemma head_view : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  length pad1 = 4%nat -> length pad2 = 4%nat -> GzStateP.gz_rd g = true ->
  rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m p
    (GzFetchWalkU.glk_hd (gz_have g) (if GzStateP.gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g)
       (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g)
       (gz_eof g) (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g) (gz_err g) ma pad1 pad2 (le4 (wz fn))).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 R H.
  destruct (GzReadBridgeU.gz_cells_view m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 H)
    as [H1 _].
  unfold GzReadBridgeU.rd_head, GzStateP.pick in H1. rewrite R in H1. cbn [negb] in H1.
  destruct (GzReadBridgeU.pad0_parts pad1 (gz_junk g) (gz_again g) pad2 L1 L2) as (E1 & E2 & E3 & E4).
  eapply GzReadBridgeU.rw_cells_rebytes; [exact H1| |].
  - unfold GzFetchWalkU.glk_hd. cbn [cells_wf cell_wf]. rewrite L1, L2. repeat split; reflexivity.
  - unfold GzFetchWalkU.glk_hd, RehostTac.gz_head. rewrite E1, E2, E3, E4. reflexivity.
Qed.



Lemma head_unview : forall (m : mem) p g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 nxw,
  length pad1 = 4%nat -> length pad2 = 4%nat -> GzStateP.gz_rd g = true -> gz_have g = 0 ->
  rw_cells psegsUS m p
    (GzFetchWalkU.glk_hd (gz_have g) nxw (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa
       (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g)
       (gz_strategy g) rs (gz_skip g) (gz_err g) ma pad1 pad2 (le4 (wz fn))) ->
  rw_cells psegsUS m (p + 136)
    (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
       (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
       (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2) ->
  rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nxw st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros m p g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 nxw L1 L2 R H0 H1 H2.
  destruct (GzReadBridgeU.pad0_parts pad1 (gz_junk g) (gz_again g) pad2 L1 L2) as (E1 & E2 & E3 & E4).
  assert (H1' : rw_cells psegsUS m p
            (RehostTac.gz_head (gz_have g) nxw (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa
               (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g) 0
               (gz_err g) ma (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn)))).
  { eapply GzReadBridgeU.rw_cells_rebytes; [exact H1| |].
    - unfold RehostTac.gz_head. rewrite E1, E2, E3, E4. cbn [cells_wf cell_wf]. rewrite L1, L2. repeat split; reflexivity.
    - unfold GzFetchWalkU.glk_hd, RehostTac.gz_head. rewrite E1, E2, E3, E4. reflexivity. }
  pose proof (GzReadBridgeU.gz_cells_unview m p (gz_have g) nxw (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g)
                (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g) (gz_strategy g)
                rs (gz_skip g) (gz_err g) ma (gz_junk g) (gz_again g) fn pad1 pad2 _ L1 L2 H1' H2) as H.
  assert (NL : GzStateP.gz_next_live g = false) by (unfold GzStateP.gz_next_live; rewrite R, H0; reflexivity).
  unfold GzStateP.gz_cells. rewrite ?NL, ?R. cbn [GzStateP.pick negb].
  try (replace (0 <? gz_have g) with false by (rewrite H0; reflexivity)).
  exact H.
Qed.

 
Lemma zcur_view : forall (m : mem) A ni ai no ao (zr1 zr2 : list byte), length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m A (GzReadBridgeU.zs_cur ni ai no ao zr1 zr2) ->
  rw_cells psegsUS m A (RehostTac.zs_head ni ai (bv_unsigned (le_bytes_to_word (skipn 4 zr1))) no ao
                          (bv_unsigned (le_bytes_to_word (firstn 8 (skipn 4 zr2)))) (firstn 4 zr1) (firstn 4 zr2)).
Proof.
  intros m A ni ai no ao zr1 zr2 L1 L2 H.
  assert (H' : rw_cells psegsUS m A
                 (RehostTac.zs_head ni ai (bv_unsigned (le_bytes_to_word (skipn 4 zr1))) no ao
                    (bv_unsigned (le_bytes_to_word (firstn 8 (skipn 4 zr2)))) (firstn 4 zr1) (firstn 4 zr2)
                  ++ [CB 64 (skipn 12 zr2)])).
  { eapply GzReadBridgeU.rw_cells_rebytes; [exact H| |].
    - unfold RehostTac.zs_head. cbn [app cells_wf cell_wf].
      rewrite !firstn_length, !skipn_length, L1, L2. repeat split; reflexivity.
    - unfold RehostTac.zs_head, GzReadBridgeU.zs_cur, GzStateP.c8, GzStateP.c4. cbn [app cells_bytes cbytes].
      rewrite !Z_to_bv_bv_unsigned.
      rewrite (GzDpostSeqP.gzpn_le8_inv (skipn 4 zr1)) by (rewrite skipn_length; lia).
      rewrite (GzDpostSeqP.gzpn_le8_inv (firstn 8 (skipn 4 zr2))) by (rewrite firstn_length, skipn_length; lia).
      rewrite !app_nil_r.
      replace (skipn 12 zr2) with (skipn 8 (skipn 4 zr2)) by (rewrite skipn_skipn; reflexivity).
      rewrite !app_assoc. rewrite <- (app_assoc _ (firstn 4 zr1) (skipn 4 zr1)), firstn_skipn.
      rewrite <- (app_assoc _ (firstn 8 (skipn 4 zr2)) (skipn 8 (skipn 4 zr2))), firstn_skipn.
      rewrite <- (app_assoc _ (firstn 4 zr2) (skipn 4 zr2)), firstn_skipn.
      rewrite <- !app_assoc. reflexivity. }
  apply GzReadBridgeU.rw_cells_split2 in H' as [H1 _]. exact H1.
Qed.

 
Lemma glk_hd_next : forall (m : mem) p have nxt pos mode fd path size want inp outp direct jk how ag start eof past level
    strategy reset skip err msg pa pd pad1,
  rw_cells psegsUS m p (GzFetchWalkU.glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past
                          level strategy reset skip err msg pa pd pad1) ->
  rw_cells psegsUS m (p + 8) [C8 (wz nxt)].
Proof.
  intros m p have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err
    msg pa pd pad1 H.
  unfold GzFetchWalkU.glk_hd in H.
  match type of H with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?rest) =>
    change (c1 :: c2 :: c3 :: rest) with ([c1; c2] ++ [c3] ++ rest) in H end.
  apply GzReadBridgeU.rw_cells_split2 in H as [_ H2].
  apply GzReadBridgeU.rw_cells_split2 in H2 as [H2 _].
  exact H2.
Qed.

Section GzFetchPfU.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variables GZLOOK_DEPTH_SU GZDECOMP_DEPTH_SU GZLOAD_DEPTH_SU : Z.
  Hypothesis HDK : 0 <= GZLOOK_DEPTH_SU.
  Hypothesis HDD : 0 <= GZDECOMP_DEPTH_SU.
  Hypothesis HDL : 0 <= GZLOAD_DEPTH_SU.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_PRELRO_HSTORE : GzCallP.GZ_PRELRO_HSTORE psegsUS RHEAP prelro0S.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_SHIFT : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
   
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
   
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.

  #[local] Abbreviation accU :=
    (GzLoopAccP.acc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS).
  #[local] Abbreviation cpreU :=
    (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpostU :=
    (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Lemma gf_acc0U : forall (m0 : mem) (st : PState) (d : DS) (LB LBL : list block) (ra spk tp : word) (fc : bv 32)
      (lo B p : Z) (g : gzst),
    cpreU 0 0 m0 st d LB LBL ra spk tp fc lo B -> mem_inv psegsUS m0 -> stk psegsUS m0 lo (bv_unsigned spk) ->
    accU spk tp LB LBL lo B p GzReadP.no_buf m0 d g st d m0 LBL fc g.
  Proof.
    intros m0 st d LB LBL ra spk tp fc lo B p g CPK MI ST.
    apply (GzLoopAccP.acc_init psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
             BMAP_IN).
    - exact (@GzDpostSeqP.gz_call_post_frame rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
               rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
               GZ_SCHED_BELOW 0 0 m0 st d LB LBL ra spk tp fc lo B (bv_unsigned spk) m0 _ CPK
               ltac:(clear; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI ST).
    - exact (proj1 (proj2 (proj1 CPK))).
  Qed.

   
  Lemma gf_foldU : forall (DF TF : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B p : Z) (g : gzst) (m0 : mem) (st' : PState) (d' : DS) (m' : mem) (LBL' : list block)
      (fc' : bv 32) (g' : gzst),
    cpreU DF TF m st d LB LBL ra sp tp fc lo B -> 32 <= DF -> 32 <= bv_unsigned sp < 2 ^ 64 ->
    munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m0 -> Frame.wmono psegsUS m m0 ->
    accU (wz (bv_unsigned sp - 32)) tp LB LBL lo B p GzReadP.no_buf m0 d g st' d' m' LBL' fc' g' ->
    mem_inv psegsUS m' -> stk psegsUS m' (bv_unsigned sp - 32) (bv_unsigned sp) ->
    cpostU sp tp LB LBL (fun a => gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m st' d'
      m' LBL' fc' B
    /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
    /\ GzReadPW2.blk_mkeep g g' (bmapS (DState.d_blocks d) LBL) (bmapS (DState.d_blocks d') LBL').
  Proof.
    intros DF TF m st d LB LBL ra sp tp fc lo B p g m0 st' d' m' LBL' fc' g' PRE HDF F_SP MUN WM
      (CP & LK & MK & _) MI' ST'.
    assert (USP : bv_unsigned (wz (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (apply unsigned_lit; clear - F_SP; lia).
    split; [| exact (conj LK MK)].
    refine (@GzDpostSeqP.gz_call_post_seq_w rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
              rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
              GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN DF TF m st d LB LBL
              ra sp (wz (bv_unsigned sp - 32)) tp fc fc' lo B m0 m' m' _ _ st' d' LBL'
              PRE ltac:(rewrite USP; clear - HDF; lia) _ WM CP _ (Frame.wmono_refl _ _) MI' _ (fun a H => H)).
    - intros x H1 _. apply (GzDpostSeqP.munch1_word _ _ m m0 MUN). rewrite USP in H1. exact H1.
    - intros x _ _. reflexivity.
    - rewrite USP. exact ST'.
  Qed.

   
  Lemma gf_cpre_nextU : forall (D T D2 T2 : Z) (m0 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 spk tp : word) (fc : bv 32) (lo B p : Z) (g : gzst) (st1 : PState) (d1 : DS) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32) (g1 : gzst),
    cpreU D T m0 st d LB LBL ra spk tp fc lo B ->
    accU spk tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1 LBL1 fc1 g1 ->
    (forall a, gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall i, 0 <= i < 8 -> ~ gzfp (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned tp - 48 + i)) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d1 + T2 < 2 ^ 31 ->
    cpreU D2 T2 m1 st1 d1 LB LBL1 ra2 spk tp fc1 lo B.
  Proof.
    intros D T D2 T2 m0 st d LB LBL ra ra2 spk tp fc lo B p g st1 d1 m1 LBL1 fc1 g1 CPK
      (CP & _ & _ & _ & _ & S1 & C1 & A1) HX HXT HD2 Hra2 HT.
    refine (@GzDpostSeqP.gz_call_pre_next rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
              rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT D T D2 T2 m0 st d LB LBL
              ra ra2 spk tp fc lo B _ st1 d1 m1 LBL1 fc1 CPK CP _ _ HD2 Hra2 S1 C1 A1 HT).
    - intros a [Ha|[]]. exact (HX a Ha).
    - intros i Hi [Ha|[]]. exact (HXT i Hi Ha).
  Qed.

   
  Definition gf_postU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (d : DS) (LB LBL : list block)
      (m : mem) (lo B p : Z) (g : gzst) : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (LBL' : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                      s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegsUS)
        /\ cpostU sp tp LB LBL (fun a => gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m st'
             d' m' LBL' fc' B
        /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
        /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') (snd res) (LB ++ LBL')
        /\ GzReadPW2.rd_f2s (snd res) d'
        /\ (GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep snd p res m' (bmapS (DState.d_blocks d') LBL')
            /\ GzReadPW2.blk_mkeep g (snd res) (bmapS (DState.d_blocks d) LBL) (bmapS (DState.d_blocks d') LBL')
            /\ GzReadRun.gz_msgok (snd res) /\ GzReadRun.gz_rdWB (snd res)).

  

  Lemma gf_exitU : forall (DF TF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst)
      (m0 : mem) (rv : Z) (g' : gzst) (d' : DS) (st' : PState) (m' : mem) (LBL' : list block) (fc' : bv 32)
      (F' : bvmap 5 word) (ms : machine_state),
    cpreU DF TF m st d LB LBL ra sp tp fc lo B -> 32 <= DF -> 32 <= bv_unsigned sp < 2 ^ 64 ->
    munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m0 -> Frame.wmono psegsUS m m0 ->
    accU (wz (bv_unsigned sp - 32)) tp LB LBL lo B p GzReadP.no_buf m0 d g st' d' m' LBL' fc' g' ->
    mem_inv psegsUS m' -> stk psegsUS m' (bv_unsigned sp - 32) (bv_unsigned sp) ->
    gz_in_heap (bmapS (DState.d_blocks d') LBL') g' (LB ++ LBL') ->
    GzReadPW2.rd_f2s g' d' ->
    GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep snd p (rv, g') m' (bmapS (DState.d_blocks d') LBL') ->
    GzReadRun.gz_msgok g' -> GzReadRun.gz_rdWB g' ->
    evt psegsUS (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz rv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                      s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegsUS)) ms ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun _ => ZIface.sret (rv, g')) d') st'
      (gf_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g) ms.
  Proof.
    intros DF TF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 rv g' d' st' m'
      LBL' fc' F' ms PRE HDF HSP MUN WM ACC MI' ST' INH F2S HPO MSG RDWB EV.
    apply (GzAvailPfU.avail_implMU _ _ (rv, g') d' st' _ ms); [reflexivity|].
    destruct (gf_foldU DF TF m st d LB LBL ra sp tp fc lo B p g m0 st' d' m' LBL' fc' g' PRE HDF HSP MUN WM ACC MI'
                ST') as (CP & LK & MK).
    eapply evt_cut; [exact EV|].
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
    apply evt_done. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
    split; [reflexivity|]. split; [exact CP|]. split; [exact LK|]. split; [exact INH|]. split; [exact F2S|].
    exact (conj HPO (conj MK (conj MSG RDWB))).
  Qed.

   
  Lemma gf_exit_evtU : forall (DF TF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst)
      (m0 : mem) (rv : Z) (g' : gzst) (d' : DS) (st' : PState) (m' : mem) (LBL' : list block) (fc' : bv 32)
      (F' : bvmap 5 word) (ms : machine_state),
    cpreU DF TF m st d LB LBL ra sp tp fc lo B -> 32 <= DF -> 32 <= bv_unsigned sp < 2 ^ 64 ->
    munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m0 -> Frame.wmono psegsUS m m0 ->
    accU (wz (bv_unsigned sp - 32)) tp LB LBL lo B p GzReadP.no_buf m0 d g st' d' m' LBL' fc' g' ->
    mem_inv psegsUS m' -> stk psegsUS m' (bv_unsigned sp - 32) (bv_unsigned sp) ->
    gz_in_heap (bmapS (DState.d_blocks d') LBL') g' (LB ++ LBL') ->
    GzReadPW2.rd_f2s g' d' ->
    GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep snd p (rv, g') m' (bmapS (DState.d_blocks d') LBL') ->
    GzReadRun.gz_msgok g' -> GzReadRun.gz_rdWB g' ->
    evt psegsUS (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz rv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                      s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegsUS)) ms ->
    evt psegsUS (gf_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g ((rv, g'), d') st') ms.
  Proof.
    intros DF TF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 rv g' d' st' m'
      LBL' fc' F' ms PRE HDF HSP MUN WM ACC MI' ST' INH F2S HPO MSG RDWB EV.
    destruct (gf_foldU DF TF m st d LB LBL ra sp tp fc lo B p g m0 st' d' m' LBL' fc' g' PRE HDF HSP MUN WM ACC MI'
                ST') as (CP & LK & MK).
    eapply evt_cut; [exact EV|].
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
    apply evt_done. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
    split; [reflexivity|]. split; [exact CP|]. split; [exact LK|]. split; [exact INH|]. split; [exact F2S|].
    exact (conj HPO (conj MK (conj MSG RDWB))).
  Qed.

  

  Lemma rep_nout_store : forall (m m' : mem) (L : N -> option block) p g (no' ao' : Z),
    GzStateP.gz_rd g = true -> GzStateP.gz_has_def g = false ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m L p g ->
    0 <= p -> p + 248 <= 2 ^ 64 ->
    (forall a, gz_blks_fp L (gz_owned g) a -> 0 <= a < 2 ^ 64) ->
    munch [(p + 160, p + 172)] m m' -> Frame.wmono psegsUS m m' ->
    rw_cells psegsUS m' (p + 160) [C8 (wz no'); C4 (wz ao')] ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m' L p g.
  Proof.
    intros m m' L p g no' ao' RD HDEF HR HP0 HP1 HFP MU WM HNO.
    pose proof HR as HR0. unfold GzReadP.rep, gzrep in HR0 |- *.
    destruct HR0 as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & Hself & HC & HL1 & HL2 & HL3 & HL4 & Hr & Hrest & Hb & Hm & Hap).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no', ao', pad1, pad2, zr1, zr2.
    pose proof (DrvAgree.magree_of_munch psegsUS _ m m' MU WM) as MG.
    split; [exact Hself|]. split.
    - destruct (GzReadBridgeU.gz_cells_view m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HL1 HL2 HC)
        as [H1 H2].
      apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG) in H1;
        [| unfold GzReadBridgeU.rd_head, RehostTac.gz_head; cbn [cells_size csize Nat.add];
           intros a Ha; split; [clear - Ha; lia | exact I]].
      rewrite HDEF in H2. cbn [GzStateP.pick] in H2. unfold GzReadBridgeU.zs_cur in H2.
      match type of H2 with rw_cells _ _ _ [?c1; ?c2; ?c3; ?c4; ?c5; ?c6] =>
        change [c1; c2; c3; c4; c5; c6] with ([c1; c2; c3] ++ [c4; c5] ++ [c6]) in H2 end.
      apply GzReadBridgeU.rw_cells_split2 in H2 as [Z1 Z23].
      apply GzReadBridgeU.rw_cells_split2 in Z23 as [_ Z3].
      apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG) in Z1;
        [| cbn [cells_size csize GzStateP.c8 GzStateP.c4 Nat.add]; intros a Ha; split; [clear - Ha; lia | exact I]].
      apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG) in Z3;
        [| cbn [cells_size csize GzStateP.c8 GzStateP.c4 Nat.add]; intros a Ha; split; [clear - Ha; lia | exact I]].
      cbn [cells_size csize GzStateP.c8 GzStateP.c4 Nat.add] in Z3.
      unfold GzReadBridgeU.rd_head in H1.
      pose proof (GzReadBridgeU.gz_cells_unview m' p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pad1 pad2
                    ([GzStateP.c8 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g));
                      GzStateP.c4 (gz_avail_in g); CB 12 zr1] ++ [GzStateP.c8 no'; GzStateP.c4 ao'] ++ [CB 76 zr2])
                    HL1 HL2 H1) as H.
      rewrite RD in H. cbn [GzStateP.pick negb] in H.
      unfold GzStateP.gz_cells. rewrite RD, HDEF. cbn [GzStateP.pick negb].
      apply H.
      apply GzReadBridgeU.rw_cells_join2; [exact Z1|].
      apply GzReadBridgeU.rw_cells_join2.
      + cbn [cells_size csize GzStateP.c8 GzStateP.c4 Nat.add].
        replace (p + 136 + Z.of_nat 24) with (p + 160) by (clear; lia). exact HNO.
      + cbn [cells_size csize GzStateP.c8 GzStateP.c4 Nat.add app].
        exact Z3.
    - split; [exact HL1|]. split; [exact HL2|]. split; [exact HL3|]. split; [exact HL4|]. split; [exact Hr|].
      split; [| exact (conj Hb (conj Hm Hap))].
      apply (GzStateP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH Hrest Hap WM).
      intros a Ha Hnw. unfold gz_state_w in Hnw.
      assert (AR : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [clear - Ha HP0 HP1; lia | exact (HFP a Ha)]).
      apply MU. rewrite wa_unsigned by exact AR. split; [clear - Hnw; lia | exact I].
  Qed.

   
  Lemma cpre_depth_le : forall (D D' TICKS TICKS' : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc : bv 32) (lo B : Z),
    0 <= D' <= D -> TICKS' <= TICKS ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp tp fc lo B ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D' TICKS' m st d LB LBL
      ra sp tp fc lo B.
  Proof.
    intros D D' TICKS TICKS' m st d LB LBL ra sp tp fc lo B HD HT H.
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct H as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTP) & (E1 & E2 & E3) & HSCH & HATOP
                    & HBRK) & (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS)).
    split.
    - split; [exact HR|]. split; [exact HL|]. split; [exact HND|]. split; [exact HAUX|]. split; [exact HSPB|].
      split; [split; [exact HSYS|]; split; [exact HSTK|]; split; [lia|]; split; [exact HMI|]; split; [lia | exact HTP]|].
      split; [split; [exact E1|]; split; [lia | exact E3]|].
      split; [exact HSCH|]. split; [exact HATOP | exact HBRK].
    - repeat (split; [assumption|]). split; [lia|]. split; [exact HCFG | exact HIDS].
  Qed.

  #[local] Notation LOOKC := (@GzReadSUW.gz_look_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                               prelro0S rclientS bmapS gz_defrep gz_infrep GZLOOK_DEPTH_SU).
  #[local] Notation DECOMPC := (@GzReadSUW.gz_decomp_out_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                 RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZDECOMP_DEPTH_SU).
  #[local] Notation LOADXC := (@GzLoadXhaveSUW.gz_load_xhave_KH_stmtSU rc RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZLOAD_DEPTH_SU).
  #[local] Notation FETCH_DEPTH := (GzRocDSU.GZFETCH_FRAME_U + Z.max GZDECOMP_DEPTH_SU
                                     (Z.max GZLOOK_DEPTH_SU (Z.max GzWriteDSU.GZERROR_DEPTH_U GZLOAD_DEPTH_SU))).

   
  Definition gf_hpreU (g1 : gzst) : Prop :=
    GzReadM.gz_rinv g1 /\ GzReadRun.gz_wq g1 /\ GzReadRun.gz_ui g1 /\ GzReadRun.gz_msgok g1 /\ GzReadRun.gz_rdWB g1
    /\ (gz_how g1 = COPY -> gz_avail_in g1 = 0)
    /\ (gz_size g1 = 0 -> gz_how g1 = LOOK /\ gz_again g1 = 0)
    /\ GzBoundS.gz_lowU g1 /\ GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP.

  

  Lemma RC_LOOK : forall g1 gh rc0 g2 gh', GzReadM.gz_rinv g1 ->
    GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g1 gh = Prog.MRet ((rc0, g2), gh') ->
    rc0 = 0 \/ rc0 = -1.
  Proof.
    intros g1 gh rc0 g2 gh' RI E. exact (proj1 (GzReadTurnKeep.turn_look_keep g1 gh rc0 g2 gh' RI E)).
  Qed.
  Lemma RC_DECOMP : forall (c : nat) g1 gh rc0 bs g2 gh', GzReadM.gz_rinv g1 -> gz_how g1 = GZIP ->
    GzReadFuel.rd_decomp StrError.strerror_m c (ZHooksS.hooksS ZHooksD.G0) g1 GzReadM.GzToOut (2 * gz_size g1) gh
      = Prog.MRet ((rc0, bs, g2), gh') ->
    rc0 = 0 \/ rc0 = -1.
  Proof.
    intros c g1 gh rc0 bs g2 gh' RI HG E. exact (proj1 (GzReadTurnKeep.turn_decomp_keep c g1 gh rc0 bs g2 gh' RI HG E)).
  Qed.
  Lemma KEEP_LOOK : forall g1 gh rc0 g2 gh', gf_hpreU g1 -> gz_how g1 = LOOK ->
    GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g1 gh = Prog.MRet ((rc0, g2), gh') ->
    rc0 <> -1 -> gz_how g2 <> LOOK -> GzReadM.gz_rhinv g2 -> gz_have g2 = 0 ->
    GzBoundS.gz_lowU g2 /\ GzBoundS.gz_sum g2 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
    /\ (gz_size g2 = 0 -> gz_how g2 = LOOK /\ gz_again g2 = 0).
  Proof.
    intros g1 gh rc0 g2 gh' HP HL E HR HN RH2 HV2.
    destruct HP as ((RH1 & HV1) & _ & _ & _ & _ & _ & _ & LW1 & SM1).
    destruct (GzReadTurnKeep.turn_look_keep g1 gh rc0 g2 gh' (conj RH1 HV1) E) as (_ & EP & ES & SZ).
    unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite EP, ES, HV2. rewrite HV1 in LW1, SM1.
    split; [lia|]. split; [lia|]. intros H0. specialize (SZ HR HN). lia.
  Qed.
  Lemma KEEP_DECOMP : forall (c : nat) g1 gh rc0 bs g2 gh', gf_hpreU g1 -> gz_how g1 = GZIP ->
    GzReadFuel.rd_decomp StrError.strerror_m c (ZHooksS.hooksS ZHooksD.G0) g1 GzReadM.GzToOut (2 * gz_size g1) gh
      = Prog.MRet ((rc0, bs, g2), gh') ->
    rc0 <> -1 -> GzReadM.gz_rhinv g2 -> gz_have g2 = 0 ->
    GzBoundS.gz_lowU g2 /\ GzBoundS.gz_sum g2 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
    /\ (gz_size g2 = 0 -> gz_how g2 = LOOK /\ gz_again g2 = 0).
  Proof.
    intros c g1 gh rc0 bs g2 gh' HP HG E HR RH2 HV2.
    destruct HP as ((RH1 & HV1) & _ & _ & _ & _ & _ & SZ1 & LW1 & SM1).
    destruct (GzReadTurnKeep.turn_decomp_keep c g1 gh rc0 bs g2 gh' (conj RH1 HV1) HG E) as (_ & EP & ES & ESZ).
    unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite EP, ES, HV2. rewrite HV1 in LW1, SM1.
    split; [lia|]. split; [lia|]. intros H0. rewrite ESZ in H0. destruct (SZ1 H0) as (HL & _).
    rewrite HG in HL. unfold GZIP, LOOK in HL. discriminate HL.
  Qed.

   
  Section Loop.
    Variable f : nat.
    Variables (d : DS) (st : PState) (LB LBL : list block) (m : mem).
    Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst).
     
    Variables (m0 : mem) (j : list byte) (rak : word).
    #[local] Notation L0 := (bmapS (DState.d_blocks d) LBL).
    #[local] Notation spk := (wz (bv_unsigned sp - 32)).

    Hypothesis HPRE : cpreU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W m st d LB LBL ra sp tp fc lo B.
    Hypothesis HCPK : cpreU (FETCH_DEPTH - 32) GzReadPW2.GZFETCH_TICKS_W m0 st d LB LBL rak spk tp fc lo B.
    Hypothesis HMU0 : munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m0.
    Hypothesis HWM0 : Frame.wmono psegsUS m m0.
    Hypothesis HHEAP0 : gz_in_heap L0 g (LB ++ LBL).
    Hypothesis HIDS0 : GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d).
    Hypothesis HFP0 : forall a, gzfp L0 p g a -> GzCallP.gz_in_blks (LB ++ LBL) a.
    Hypothesis HTLS0 : forall i, 0 <= i < 8 -> ~ gzfp L0 p g (bv_unsigned tp - 48 + i).
    Hypothesis HSP32 : ATOP <= bv_unsigned sp - 32.
    Hypothesis HSP63 : bv_unsigned sp < 2 ^ 63.
    Hypothesis HP0 : 0 < p.
    Hypothesis HP8 : p mod 8 = 0.
    Hypothesis HPB : p + 248 <= ATOP.
    Hypothesis HTK0 : DState.d_alloc_n d + GzReadPW2.GZFETCH_TICKS_W < 2 ^ 31.

     
    Definition INV (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) : Prop :=
      accU spk tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1 LBL1 fc1 g1
      /\ GzReadP.rep psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1
      /\ gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1)
      /\ gf_hpreU g1 /\ GzReadPW2.rd_f2s g1 d1
      /\ GzReadFuelSPf.fj g1 (ZHooksS.gs0 d1) /\ GzReadFuelSPf.fm g1 (ZHooksS.gs0 d1) < Z.of_nat n
      /\ rw_cells psegsUS m1 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]
      /\ mem_inv psegsUS m1
      /\ DState.d_alloc_n d1 + GzReadRun.gz_phi g1 <= DState.d_alloc_n d + GzReadRun.gz_phi g.

    Lemma spk_val : bv_unsigned spk = bv_unsigned sp - 32.
    Proof using HSP32. pose proof (@ATOP_lo rc) as ATL. apply unsigned_lit. pose proof (bv_unsigned_in_range _ sp) as R.
      unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2 ^ 64) in R. clear - HSP32 ATL R. lia. Qed.

     
    Lemma turn_postU : forall (n : nat) g1 d1 st1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc2 g2 kept,
      INV n g1 d1 st1 m1 LBL1 fc1 ->
      cpostU spk tp LB LBL1 (fun a => gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a) lo m1 st2 d2
        m2 LBL2 fc2 B ->
      GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 ->
      gz_in_heap (bmapS (DState.d_blocks d2) LBL2) g2 (LB ++ LBL2) ->
      GzReadPW2.blk_mkeep g1 g2 (bmapS (DState.d_blocks d1) LBL1) (bmapS (DState.d_blocks d2) LBL2) ->
      (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
         ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x) ->
      (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
         ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e \/ In x (gz_blks g1)) ->
      Permutation.Permutation (gz_blks g2) kept ->
      (forall b, In b kept -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
      gz_self g2 = gz_self g1 ->
      DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
      DState.d_alloc_n d1 <= DState.d_alloc_n d2 ->
      accU spk tp LB LBL lo B p GzReadP.no_buf m0 d g st2 d2 m2 LBL2 fc2 g2
      /\ rw_cells psegsUS m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]
      /\ mem_inv psegsUS m2 /\ stk psegsUS m2 lo (bv_unsigned sp - 32).
    Proof.
      intros n g1 d1 st1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc2 g2 kept
        (ACC & REP1 & INH1 & _ & _ & _ & _ & FR1 & MI1 & _) POST LK INH2 MK F1 F2 PERM KEPT SELF S2 C2 A2.
      pose proof spk_val as USPK.
      pose proof ACC as (CP1 & _). pose proof CP1 as ((_ & _ & _ & HR1 & _) & _).
      pose proof POST as ((MI2 & ST2 & _ & _ & _ & RP2 & _) & _).
      rewrite USPK in ST2.
       
      assert (FPB : forall a, gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a ->
                      GzCallP.gz_in_blks (LB ++ LBL1) a /\ a < bv_unsigned spk).
      { intros a Ha. rewrite USPK. pose proof INH1 as (_ & HIN1 & _).
        destruct Ha as [Ha | (b & k & Hb & Hbs & Hk & Hka)].
        - pose proof REP1 as REP10. unfold GzReadP.rep, gzrep in REP10.
          destruct REP10 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                             & zr2 & Hself & _).
          destruct Hself as (k' & Hk' & Ha' & Hsz').
          destruct (HIN1 (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
          pose proof (eq_trans (eq_sym Hk') Hk0) as Hkk. injection Hkk as <-.
          split; [exists k'; split; [exact Hin0 | clear - Ha Ha' Hsz'; lia] | clear - Ha HPB HSP32; lia].
        - destruct (HIN1 b Hb) as (k2 & Hk2 & Hin2).
          pose proof (eq_trans (eq_sym Hk) Hk2) as Hkk. injection Hkk as <-.
          pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k HR1 Hin2) as (HB0 & HB1 & HB2).
          split; [exists k; split; [exact Hin2 | clear - Hka; lia] | clear - Hka HB2 HSP32; lia]. }
      split.
      { exact (GzLoopTurnP.acc_turn psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                 rclientS bmapS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP
                 NODUP GZ_RHEAP_DISJ UNKEPT NAMED LOOKUP spk tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1 LBL1 fc1
                 g1 _ st2 d2 m2 LBL2 fc2 g2 kept ACC HHEAP0 HIDS0 POST (fun a H => H)
                 (fun a H _ => H) LK INH2 MK FPB F1 F2 PERM KEPT SELF S2 C2 A2). }
       
      assert (MG : DrvAgree.magree psegsUS (fun a => bv_unsigned sp - 32 <= a < bv_unsigned sp) m1 m2).
      { intros a Ha Hpa.
        apply (GZ_RPRES_CLIENT (LB ++ LBL1) (bv_unsigned spk) _ m1 m2 a RP2 Ha).
        - apply GZ_RCLIENT_ABOVE. rewrite USPK. clear - Hpa. lia.
        - pose proof HPRE as ((_ & _ & _ & _ & _ & HSYSP & HERRP & _ & HATOP & _) & _).
          destruct HSYSP as (_ & _ & HLOD & _ & HSAP & _).
          assert (FD32 : 32 <= FETCH_DEPTH) by (clear - HDD; unfold GzRocDSU.GZFETCH_FRAME_U; lia).
          intros [[Hfp | []] | Hx].
          + destruct (FPB a Hfp) as (_ & Hlt). rewrite USPK in Hlt. clear - Hlt Hpa. lia.
          + unfold GzCallP.gz_xsys in Hx. destruct Hx as [Hx | [Hx | Hx]].
            * clear - HSAP Hx Hpa FD32. lia.
            * destruct HERRP as (_ & HEAP1 & _). clear - HEAP1 Hx Hpa HLOD FD32 HSP32. lia.
            * pose proof (GZ_SCHED_BELOW a Hx) as HSB. clear - HSB Hpa HSP32. lia. }
      split.
      { apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 _ _ MG FR1).
        cbn [cells_size csize Nat.add]. intros a Ha. clear - Ha. lia. }
      exact (conj MI2 ST2).
    Qed.

    Hypothesis HXP0 : errno_addr tp mod 4 = 0.
    Hypothesis HLOOKC : LOOKC.
    Hypothesis HDECOMPC : DECOMPC.
    Hypothesis HLOADXC : LOADXC.

    Definition QF := gf_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g.
    Definition HEAD (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc1 : bv 32)
        (m1 : mem) : machine_state :=
      MS (mkR ra' spk gp tp t0 t1 t2 (wz p) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz GzFetchWalkU.PC_GFT_HEAD) fc1 None m1 (seg_rom psegsUS).
    Definition LOOPGOAL (n : nat) : Prop :=
      forall g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F,
        INV n g1 d1 st1 m1 LBL1 fc1 ->
        implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f n g1) d1) st1 QF
          (HEAD ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc1 m1).

     
    Lemma test_tailU : forall (n : nat) g2 d2 st2 m2 LBL2 fc2
        (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      LOOPGOAL n ->
      accU spk tp LB LBL lo B p GzReadP.no_buf m0 d g st2 d2 m2 LBL2 fc2 g2 ->
      gz_in_heap (bmapS (DState.d_blocks d2) LBL2) g2 (LB ++ LBL2) ->
      GzReadPW2.rd_f2s g2 d2 ->
      GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep snd p (0, g2) m2 (bmapS (DState.d_blocks d2) LBL2) ->
      GzReadRun.gz_msgok g2 -> GzReadRun.gz_rdWB g2 ->
      rw_cells psegsUS m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
      mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp - 32) ->
      (gz_have g2 = 0 -> gz_eof g2 = 0 \/ 0 < gz_avail_in g2 -> INV n g2 d2 st2 m2 LBL2 fc2) ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzFetchModelP.fagain f n g2 hk) d2) st2
        QF (MS (mkR ra' spk gp tp t0 t1 t2 (wz p) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                    t5 t6) F (wz GzFetchWalkU.PC_GFT_TEST) fc2 None m2 (seg_rom psegsUS)).
    Proof.
      intros n g2 d2 st2 m2 LBL2 fc2 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F IH ACC2 INH2 F2S2 HPO2 MSG2
        RDWB2 FR2 MI2 ST2 HNEXT.
      pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
      pose proof HPRE as ((_ & _ & _ & _ & HSPB & HSYSP & _ & _ & HATOP & _) & HXP).
      destruct HSYSP as (_ & _ & HLOD & _ & _ & _).
      pose proof HXP as (_ & _ & _ & _ & HB47 & _).
      assert (FD32 : 32 <= FETCH_DEPTH) by (clear - HDD; unfold GzRocDSU.GZFETCH_FRAME_U; lia).
      assert (HAlo' : p + RehostTac.GZ_STATE_SIZE <= lo) by (clear - HPB HATOP; unfold RehostTac.GZ_STATE_SIZE; lia).
      assert (Hlo' : AddrUS.img_hi <= lo) by (clear - ATL HATOP; lia).
      assert (HA63' : p + RehostTac.GZ_STATE_SIZE < 2 ^ 63)
        by (clear - HPB HATOP HLOD HSPB HB47 FD32; unfold RehostTac.GZ_STATE_SIZE; lia).
      pose proof HPO2 as ((REP2 & RH2) & WQ2 & UI2 & CP2). cbn [snd] in REP2, RH2, WQ2, UI2, CP2.
      pose proof REP2 as REP20. unfold GzReadP.rep, gzrep in REP20.
      destruct REP20 as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pad12
                         & pad22 & zr12 & zr22 & Hself2 & HC2 & HL12 & HL22 & HL32 & HL42 & _).
      pose proof RH2 as (HMODE2 & HHOW2 & HSZC2 & HHV2 & HHN2 & HAI2 & HNI2 & HSK2 & HAG2 & HEOF2 & HPAST2 & HGZ2 &
                         HSI2 & HWANT2 & HSZM2 & _).
      assert (RD2 : gz_rd g2 = true) by (unfold gz_rd; rewrite HMODE2; apply Z.eqb_refl).
      pose proof (head_view m2 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 pad12 pad22 zr12 zr22 HL12
                    HL22 RD2 HC2) as HD2.
      assert (STK2 : stk psegsUS m2 (bv_unsigned sp - 32) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. cbn [cells_size csize Nat.add] in SK.
        replace (bv_unsigned sp + -32 + Z.of_nat 32) with (bv_unsigned sp) in SK by lia.
        replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia. exact SK. }
      assert (SPR : 32 <= bv_unsigned sp < 2 ^ 64) by (clear - HSP32 ATL HSP63; lia).
      assert (LO32 : lo <= bv_unsigned sp - 32) by (clear - HLOD FD32; lia).
      unfold GzFetchModelP.fagain.
      destruct (GzReadBridgeU.gz_cells_view m2 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 pad12
                  pad22 zr12 zr22 HL12 HL22 HC2) as [_ HZ2].
      pose proof (zcur_view m2 (p + 136) _ _ _ _ zr12 zr22 HL32 HL42 HZ2) as HZP2.
      set (ti2 := bv_unsigned (le_bytes_to_word (skipn 4 zr12))) in HZP2.
      set (to2 := bv_unsigned (le_bytes_to_word (firstn 8 (skipn 4 zr22)))) in HZP2.
      assert (HER : - 2 ^ 31 <= gz_eof g2 < 2 ^ 31) by (clear - HEOF2; lia).
      assert (HAR : 0 <= gz_avail_in g2 < 2 ^ 31) by (clear - HAI2 HSZM2; lia).
      destruct (Z.eq_dec (gz_have g2) 0) as [HV0 | HV0].
      - rewrite (proj2 (Z.eqb_eq (gz_have g2) 0) HV0). cbn [andb].
        pose proof HD2 as HD2'. rewrite HV0 in HD2'.
        destruct ((gz_eof g2 =? 0) || (0 <? gz_avail_in g2)) eqn:EAG.
        +  
          assert (EAG0 : gz_eof g2 = 0 \/ 0 < gz_avail_in g2).
          { apply orb_true_iff in EAG as [E|E]; [left; apply Z.eqb_eq; exact E | right; apply Z.ltb_lt; exact E]. }
          assert (EAG' : gz_eof g2 = 0 \/ gz_avail_in g2 <> 0) by (clear - EAG0; lia).
          match goal with |- implM ?segs ?C ?s ?Q _ =>
            refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.
          eapply evt_cut;
            [ eapply (GzFetchWalkU.gft_test_loop p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                        (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2)
                        (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22
                        (le4 (wz fn2)) ti2 to2 (firstn 4 zr12) (firstn 4 zr22) HP0 HAlo' Hlo' HA63' HP8) | ].
          all: [> exact HD2' | exact HZP2 | exact EAG' | exact HER | exact HAR | exact MI2 | ].
          intros ms4 (a0''' & ->). apply evt_done.
          eapply IH. exact (HNEXT HV0 EAG0).
        +  
          assert (EOF1 : gz_eof g2 <> 0 /\ gz_avail_in g2 = 0).
          { apply orb_false_iff in EAG as [E1 E2]. apply Z.eqb_neq in E1. apply Z.ltb_ge in E2.
            clear - E1 E2 HAR. lia. }
          eapply (gf_exitU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6
                    s7 s8 s9 s10 s11 fc lo B p g m0 0 g2 d2 st2 m2 LBL2 fc2 F _ HPRE FD32 SPR HMU0 HWM0 ACC2
                    MI2 STK2 INH2 F2S2 HPO2 MSG2 RDWB2).
          eapply evt_cut;
            [ eapply (GzFetchWalkU.gft_test_ret_eof p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2
                        (gz_size g2) (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2)
                        (gz_past g2) (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12
                        pad22 (le4 (wz fn2)) ti2 to2 (firstn 4 zr12) (firstn 4 zr22) HP0 HAlo' Hlo' HA63'
                        HP8) | ].
          all: [> exact HD2' | exact HZP2 | exact (proj1 EOF1) | exact (proj2 EOF1) | exact HER | exact MI2
               | ].
          intros ms4 (a0''' & ->).
          eapply (GzFetchRetU.gft_ret_eq p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                    (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2)
                    (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22
                    (le4 (wz fn2)) HP0 HAlo' Hlo' HA63' HP8).
          all: [> exact FR2 | exact ST2 | exact LO32 | exact HSP63 | exact HD2' | exact MI2 ].
      -  
        rewrite (proj2 (Z.eqb_neq (gz_have g2) 0) HV0). cbn [andb].
        assert (HVR : - 2 ^ 31 <= gz_have g2 < 2 ^ 31).
        { destruct (Z_lt_le_dec 0 (gz_have g2)) as [P|P];
            [destruct (HHN2 P) as [N1 N2]; clear - HHV2 N1 N2 HSZM2; lia | clear - HHV2 P; lia]. }
        eapply (gf_exitU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6
                  s7 s8 s9 s10 s11 fc lo B p g m0 0 g2 d2 st2 m2 LBL2 fc2 F _ HPRE FD32 SPR HMU0 HWM0 ACC2
                  MI2 STK2 INH2 F2S2 HPO2 MSG2 RDWB2).
        eapply evt_cut;
          [ eapply (GzFetchWalkU.gft_test_ret_have p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2
                      (gz_size g2) (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2)
                      (gz_past g2) (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12
                      pad22 (le4 (wz fn2)) HP0 HAlo' Hlo' HA63' HP8) | ].
        all: [> exact HD2 | exact HV0 | exact HVR | exact MI2 | ].
        intros ms4 (a0''' & ->).
        eapply (GzFetchRetU.gft_ret0_eq p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                  (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2)
                  (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22
                  (le4 (wz fn2)) HP0 HAlo' Hlo' HA63' HP8).
        all: [> exact FR2 | exact ST2 | exact LO32 | exact HSP63 | exact HD2 | exact MI2 ].
    Qed.

     
    Lemma arm_lookU : forall (n : nat) g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F,
      INV (S n) g1 d1 st1 m1 LBL1 fc1 -> gz_how g1 = LOOK -> LOOPGOAL n ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1 QF
        (HEAD ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc1 m1).
    Proof.
      intros n g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HINV HLK IH.
      pose proof HINV as (ACC & REP1 & INH1 & HP1 & F2S1 & FJ1 & FM1 & FR1 & MI1 & TK1).
      pose proof HP1 as (HRI1 & HWQ1 & HUI1 & HMS1 & HRW1 & HCP1 & HSZ1 & HLW1 & HSM1).
      pose proof spk_val as USPK.
      pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
      pose proof HPRE as ((_ & _ & _ & _ & HSPB & HSYSP & _ & _ & HATOP & _) & HXP).
      destruct HSYSP as (_ & _ & HLOD & _ & _ & _).
      pose proof HXP as (_ & _ & _ & _ & HB47 & _).
      assert (FD32 : 32 <= FETCH_DEPTH) by (clear - HDD; unfold GzRocDSU.GZFETCH_FRAME_U; lia).
      pose proof (GzReadRunPf.phi_range g) as PR0. pose proof (GzReadRunPf.phi_range g1) as PR1.
      assert (TKL : DState.d_alloc_n d1 + GzReadP.GZLOOK_TICKS_S < 2 ^ 31).
      { clear - TK1 PR0 PR1 HTK0. unfold GzReadP.GZLOOK_TICKS_S, GzReadPW2.GZFETCH_TICKS_W in *. lia. }
      assert (CPL : cpreU GZLOOK_DEPTH_SU GzReadP.GZLOOK_TICKS_S m1 st1 d1 LB LBL1 (wz GzFetchWalkU.PC_GFT_LOOK) spk tp
                      fc1 lo B).
      { apply (gf_cpre_nextU (FETCH_DEPTH - 32) GzReadPW2.GZFETCH_TICKS_W GZLOOK_DEPTH_SU GzReadP.GZLOOK_TICKS_S m0 st d
                 LB LBL rak (wz GzFetchWalkU.PC_GFT_LOOK) spk tp fc lo B p g st1 d1 m1 LBL1 fc1 g1 HCPK ACC HFP0 HTLS0);
          [clear - HDD HDK HDL; unfold GzRocDSU.GZFETCH_FRAME_U; lia | clear; vm_compute; reflexivity | exact TKL]. }
      pose proof CPL as ((_ & _ & ND1 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & AN1 & _ & _ & IDS1)).
       
      pose proof REP1 as REP10. unfold GzReadP.rep, gzrep in REP10.
      destruct REP10 as (pa1 & ma1 & ia1 & oa1 & nx1 & st01 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & pad11
                         & pad21 & zr11 & zr21 & Hself1 & HC1 & HL11 & HL21 & HL31 & HL41 & _).
      pose proof HRI1 as (Hrh1 & Hhv1).
      pose proof Hrh1 as (HMODE1 & _).
      assert (RD1 : gz_rd g1 = true) by (unfold gz_rd; rewrite HMODE1; apply Z.eqb_refl).
      pose proof (head_view m1 p g1 pa1 ma1 ia1 oa1 nx1 st01 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 pad11 pad21 zr11 zr21 HL11
                    HL21 RD1 HC1) as HD1.
      rewrite HLK in HD1.
       
      pose proof (GzReadRunPf.gz_look_runLdW GzReadUiPf.gz_init2_ui GzReadUiPf.gz_resetH_ui ZHooksD.G0 g1
                    GzBytesL.G0_bytes (GzReadRunPf.ilt_of_rhinvE g1 (proj1 FJ1)) Hrh1 (conj HRW1 (conj HWQ1 HUI1)))
        as RL.
      assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (proj1 (proj2 (proj2 FJ1))).
      assert (NB : forall r, DState.d_alloc_n d1 + GzReadRunPf.n_look g1 r < 2 ^ 31).
      { intros [r g']. rewrite GzReadRunPf.n_look_val. pose proof (GzReadRunPf.phi_range g') as PR2.
        unfold GzReadPW2.GZFETCH_TICKS_W in HTK0. destruct (r =? -1); clear - TK1 PR0 PR1 PR2 HTK0; lia. }
       
      eapply (GzFetchTurnP.gf_turn_look psegsUS f n g1 d1 st1).
      - rewrite HLK. reflexivity.
      - exact SW1.
      - exact (conj HRI1 HMS1).
      - exact (conj HRW1 (conj HWQ1 HUI1)).
      -  
        match goal with |- implM ?segs ?C ?s ?Q _ =>
          refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.
        eapply evt_cut;
          [ eapply (GzFetchWalkU.gft_head_look p lo gp tp (gz_pos g1) (gz_mode g1) (gz_fd g1) pa1 (gz_size g1)
                      (gz_want g1) ia1 oa1 (gz_direct g1) (gz_again g1) (gz_start g1) (gz_past g1) (gz_level g1)
                      (gz_strategy g1) rs1 (gz_skip g1) (gz_err g1) ma1 pad11 pad21 (le4 (wz fn1))) | ].
        all: [> exact HP0 | clear - HPB HATOP; unfold RehostTac.GZ_STATE_SIZE; lia | clear - ATL HATOP; lia
             | clear - HPB HATOP HLOD HSPB HB47 FD32; unfold RehostTac.GZ_STATE_SIZE; lia | exact HP8 | exact HD1
             | exact MI1 | ].
        intros ms1 ->. apply evt_done.
        pose proof (HLOOKC p g1 a1 a2) as HC. unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HC.
        eapply (GzFetchTurnP.gf_leaves psegsUS _ (GzReadRunPf.n_look g1) 4 (gz_blks g1) (GzReadRunPf.rlookW g1) d1 st1
                  _ _ RL SW1 AN1 (fun r => ltac:(specialize (NB r); clear - NB; lia))).
        eapply (GzFetchTurnP.gf_leaves_blk psegsUS _ (GzReadRunPf.n_look g1) 4 (gz_blks g1) (GzReadRunPf.rlookW g1) d1
                  st1 _ _ RL SW1 AN1 NB ND1 (fun y Hy => proj1 (Forall_forall _ _) (proj1 IDS1) y Hy)).
        eapply (GzFetchTurnP.gf_leaves_run psegsUS _ (GzReadRunPf.n_look g1) 4 (gz_blks g1) (GzReadRunPf.rlookW g1) d1
                  st1 _ _ RL SW1).
        eapply (HC d1 st1 LB LBL1 m1).
        all: [> split; [exact (unsigned_lit p ltac:(clear - HP0 HPB ATH; lia)) | split; reflexivity]
             | exact CPL | exact REP1 | exact INH1
             | exact (conj (conj HP0 HP8) (conj HRI1 (conj HWQ1 (conj HUI1 (conj HMS1 (conj HRW1 (conj HLK
                        (conj HLW1 HSM1))))))))
             | exact F2S1 | exact HXP0 | intros a [] | intros a [] ].
      -  
        intros [rc0 g2] d2 st2 ms2 HQ.
        destruct HQ as (((HQC & gh' & ERUN & ESYS) & BF1 & BF2 & kept & (RLK & KB)) & S3 & C3 & (A3l & A3u) & _).
        cbn [fst snd] in *.
        destruct HQC as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                         & m2 & LBL2 & -> & POST & LK & INH2 & F2S2 & (HPO2 & MK2 & MSG2 & RDWB2)).
        destruct RLK as ((PERM & SELF & _) & RH2 & RW2).
        destruct (turn_postU (S n) g1 d1 st1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc' g2 kept HINV POST LK INH2 MK2 BF1 BF2 PERM
                    KB SELF S3 C3 A3l) as (ACC2 & FR2 & MI2 & ST2).
        cbn [snd] in RH2, RW2.
        pose proof HPO2 as ((REP2 & _) & WQ2 & UI2 & CP2). cbn [snd] in REP2, WQ2, UI2, CP2.
        rewrite ret_pc_even by (clear; unfold GzFetchWalkU.PC_GFT_LOOK; vm_compute; repeat split; congruence).
        assert (HAlo' : p + RehostTac.GZ_STATE_SIZE <= lo) by (clear - HPB HATOP; unfold RehostTac.GZ_STATE_SIZE; lia).
        assert (Hlo' : AddrUS.img_hi <= lo) by (clear - ATL HATOP; lia).
        assert (HA63' : p + RehostTac.GZ_STATE_SIZE < 2 ^ 63)
          by (clear - HPB HATOP HLOD HSPB HB47 FD32; unfold RehostTac.GZ_STATE_SIZE; lia).
         
        pose proof REP2 as REP20. unfold GzReadP.rep, gzrep in REP20.
        destruct REP20 as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pad12
                           & pad22 & zr12 & zr22 & Hself2 & HC2 & HL12 & HL22 & HL32 & HL42 & _).
        pose proof RH2 as (HMODE2 & HHOW2 & HSZC2 & HHV2 & HHN2 & HAI2 & HNI2 & HSK2 & HAG2 & HEOF2 & HPAST2 & HGZ2 &
                           HSI2 & HWANT2 & HSZM2 & _).
        assert (RD2 : gz_rd g2 = true) by (unfold gz_rd; rewrite HMODE2; apply Z.eqb_refl).
        pose proof (head_view m2 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 pad12 pad22 zr12 zr22 HL12
                      HL22 RD2 HC2) as HD2.
        assert (STK2 : stk psegsUS m2 (bv_unsigned sp - 32) (bv_unsigned sp)).
        { pose proof (Frame.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. cbn [cells_size csize Nat.add] in SK.
          replace (bv_unsigned sp + -32 + Z.of_nat 32) with (bv_unsigned sp) in SK by lia.
          replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia. exact SK. }
        assert (SPR : 32 <= bv_unsigned sp < 2 ^ 64) by (clear - HSP32 ATL HSP63; lia).
        assert (LO32 : lo <= bv_unsigned sp - 32) by (clear - HLOD FD32; lia).
        destruct (RC_LOOK g1 (ZHooksS.gs0 d1) rc0 g2 gh' HRI1 ERUN) as [-> | ->].
        +  
          unfold GzFetchModelP.frest_look. cbn [Z.eqb Pos.eqb].
          destruct (gz_how g2 =? LOOK) eqn:EH.
          *  
            apply Z.eqb_eq in EH. rewrite EH in HD2.
            eapply (gf_exitU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8
                      s9 s10 s11 fc lo B p g m0 0 g2 d2 st2 m2 LBL2 fc' F' _ HPRE FD32 SPR HMU0 HWM0 ACC2 MI2 STK2 INH2
                      F2S2 HPO2 MSG2 RDWB2).
            eapply evt_cut;
              [ eapply (GzFetchWalkU.gft_look_look p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                          (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2) (gz_level g2)
                          (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22 (le4 (wz fn2))
                          HP0 HAlo' Hlo' HA63' HP8) | ].
            all: [> exact HD2 | exact MI2 | ].
            intros ms3 (a0'' & a1'' & ->).
            eapply (GzFetchRetU.gft_ret0_eq p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                      (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2) (gz_level g2)
                      (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22 (le4 (wz fn2)) HP0 HAlo' Hlo' HA63'
                      HP8).
            all: [> exact FR2 | exact ST2 | exact LO32 | exact HSP63 | exact HD2 | exact MI2 ].
          *  
            apply Z.eqb_neq in EH.
            assert (HWR : - 2 ^ 31 <= gz_how g2 < 2 ^ 31)
              by (clear - HHOW2; unfold LOOK, COPY, GZIP in HHOW2; lia).
            match goal with |- implM ?segs ?C ?s ?Q _ =>
              refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.
            eapply evt_cut;
              [ eapply (GzFetchWalkU.gft_look_go p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                          (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2) (gz_level g2)
                          (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22 (le4 (wz fn2))
                          HP0 HAlo' Hlo' HA63' HP8) | ].
            all: [> exact HD2 | clear - EH; unfold LOOK in EH; exact EH | exact HWR | exact MI2 | ].
            intros ms3 (a0'' & a1'' & ->).
            apply evt_done.
            unfold GzFetchModelP.fagain.
            destruct (GzReadBridgeU.gz_cells_view m2 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 pad12
                        pad22 zr12 zr22 HL12 HL22 HC2) as [_ HZ2].
            pose proof (zcur_view m2 (p + 136) _ _ _ _ zr12 zr22 HL32 HL42 HZ2) as HZP2.
            set (ti2 := bv_unsigned (le_bytes_to_word (skipn 4 zr12))) in HZP2.
            set (to2 := bv_unsigned (le_bytes_to_word (firstn 8 (skipn 4 zr22)))) in HZP2.
            assert (HER : - 2 ^ 31 <= gz_eof g2 < 2 ^ 31) by (clear - HEOF2; lia).
            assert (HAR : 0 <= gz_avail_in g2 < 2 ^ 31) by (clear - HAI2 HSZM2; lia).
            destruct (Z.eq_dec (gz_have g2) 0) as [HV0 | HV0].
            -- rewrite (proj2 (Z.eqb_eq (gz_have g2) 0) HV0). cbn [andb].
               pose proof HD2 as HD2'. rewrite HV0 in HD2'.
               destruct ((gz_eof g2 =? 0) || (0 <? gz_avail_in g2)) eqn:EAG.
               ++  
                  assert (EAG0 : gz_eof g2 = 0 \/ 0 < gz_avail_in g2).
                  { apply orb_true_iff in EAG as [E|E]; [left; apply Z.eqb_eq; exact E | right; apply Z.ltb_lt; exact E]. }
                  assert (EAG' : gz_eof g2 = 0 \/ gz_avail_in g2 <> 0) by (clear - EAG0; lia).
                  match goal with |- implM ?segs ?C ?s ?Q _ =>
                    refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.
                  eapply evt_cut;
                    [ eapply (GzFetchWalkU.gft_test_loop p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                                (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2)
                                (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22
                                (le4 (wz fn2)) ti2 to2 (firstn 4 zr12) (firstn 4 zr22) HP0 HAlo' Hlo' HA63' HP8) | ].
                  all: [> exact HD2' | exact HZP2 | exact EAG' | exact HER | exact HAR | exact MI2 | ].
                  intros ms4 (a0''' & ->). apply evt_done.
                   
                  destruct (KEEP_LOOK g1 (ZHooksS.gs0 d1) 0 g2 gh' HP1 HLK ERUN ltac:(discriminate) EH RH2 HV0)
                    as (LW2 & SM2 & SZ2).
                  destruct (GzReadFuelSPf.fl_turn_look g1 (ZHooksS.gs0 d1) 0 g2 gh' FJ1 Hhv1 HLK ERUN
                              ltac:(discriminate) EH HV0 EAG0) as (FJ2' & FM2').
                  pose proof (GzFetchModelP.fj_sys g2 gh' (ZHooksS.gs0 d2) (eq_sym ESYS) FJ2') as FJ2.
                  pose proof (GzFetchModelP.fm_sys g2 gh' (ZHooksS.gs0 d2) (eq_sym ESYS)) as FME.
                  assert (FM2 : GzReadFuelSPf.fm g2 (ZHooksS.gs0 d2) < Z.of_nat n).
                  { rewrite <- FME. rewrite Nat2Z.inj_succ in FM1. clear - FM1 FM2'. lia. }
                  assert (NL : GzReadRunPf.n_look g1 (0, g2) = GzReadRun.gz_phi g1 - GzReadRun.gz_phi g2)
                    by (rewrite GzReadRunPf.n_look_val; reflexivity).
                  assert (TK2 : DState.d_alloc_n d2 + GzReadRun.gz_phi g2 <=
                                DState.d_alloc_n d + GzReadRun.gz_phi g) by (clear - A3u NL TK1; lia).
                  eapply IH.
                  refine (conj ACC2 (conj REP2 (conj INH2 (conj _ (conj F2S2 (conj FJ2 (conj FM2 (conj FR2
                            (conj MI2 TK2))))))))).
                  exact (conj (conj RH2 HV0) (conj WQ2 (conj UI2 (conj MSG2 (conj RDWB2 (conj CP2 (conj SZ2
                           (conj LW2 SM2)))))))).
               ++  
                  assert (EOF1 : gz_eof g2 <> 0 /\ gz_avail_in g2 = 0).
                  { apply orb_false_iff in EAG as [E1 E2]. apply Z.eqb_neq in E1. apply Z.ltb_ge in E2.
                    clear - E1 E2 HAR. lia. }
                  eapply (gf_exitU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6
                            s7 s8 s9 s10 s11 fc lo B p g m0 0 g2 d2 st2 m2 LBL2 fc' F' _ HPRE FD32 SPR HMU0 HWM0 ACC2
                            MI2 STK2 INH2 F2S2 HPO2 MSG2 RDWB2).
                  eapply evt_cut;
                    [ eapply (GzFetchWalkU.gft_test_ret_eof p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2
                                (gz_size g2) (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2)
                                (gz_past g2) (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12
                                pad22 (le4 (wz fn2)) ti2 to2 (firstn 4 zr12) (firstn 4 zr22) HP0 HAlo' Hlo' HA63'
                                HP8) | ].
                  all: [> exact HD2' | exact HZP2 | exact (proj1 EOF1) | exact (proj2 EOF1) | exact HER | exact MI2
                       | ].
                  intros ms4 (a0''' & ->).
                  eapply (GzFetchRetU.gft_ret_eq p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                            (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2)
                            (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22
                            (le4 (wz fn2)) HP0 HAlo' Hlo' HA63' HP8).
                  all: [> exact FR2 | exact ST2 | exact LO32 | exact HSP63 | exact HD2' | exact MI2 ].
            --  
               rewrite (proj2 (Z.eqb_neq (gz_have g2) 0) HV0). cbn [andb].
               assert (HVR : - 2 ^ 31 <= gz_have g2 < 2 ^ 31).
               { destruct (Z_lt_le_dec 0 (gz_have g2)) as [P|P];
                   [destruct (HHN2 P) as [N1 N2]; clear - HHV2 N1 N2 HSZM2; lia | clear - HHV2 P; lia]. }
               eapply (gf_exitU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6
                         s7 s8 s9 s10 s11 fc lo B p g m0 0 g2 d2 st2 m2 LBL2 fc' F' _ HPRE FD32 SPR HMU0 HWM0 ACC2
                         MI2 STK2 INH2 F2S2 HPO2 MSG2 RDWB2).
               eapply evt_cut;
                 [ eapply (GzFetchWalkU.gft_test_ret_have p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2
                             (gz_size g2) (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2)
                             (gz_past g2) (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12
                             pad22 (le4 (wz fn2)) HP0 HAlo' Hlo' HA63' HP8) | ].
               all: [> exact HD2 | exact HV0 | exact HVR | exact MI2 | ].
               intros ms4 (a0''' & ->).
               eapply (GzFetchRetU.gft_ret0_eq p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                         (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2)
                         (gz_level g2) (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22
                         (le4 (wz fn2)) HP0 HAlo' Hlo' HA63' HP8).
               all: [> exact FR2 | exact ST2 | exact LO32 | exact HSP63 | exact HD2 | exact MI2 ].
        +  
          unfold GzFetchModelP.frest_look. cbn [Z.eqb Pos.eqb].
          eapply (gf_exitU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8
                    s9 s10 s11 fc lo B p g m0 (-1) g2 d2 st2 m2 LBL2 fc' F' _ HPRE FD32 SPR HMU0 HWM0 ACC2 MI2 STK2 INH2
                    F2S2 HPO2 MSG2 RDWB2).
          eapply evt_cut; [ eapply (GzFetchWalkU.gft_look_m1 p lo gp tp HP0 HAlo' Hlo' HA63' HP8) | ].
          all: [> exact MI2 | ].
          intros ms3 ->.
          eapply (GzFetchRetU.gft_ret_eq p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                    (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2) (gz_level g2)
                    (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22 (le4 (wz fn2)) HP0 HAlo' Hlo' HA63'
                    HP8).
          all: [> exact FR2 | exact ST2 | exact LO32 | exact HSP63 | exact HD2 | exact MI2 ].
    Qed.

    Hypothesis HFUEL : (GzReadM.GZ_RD_FUEL <= f)%nat.

     
    Definition QDC (g1 : gzst) (d1 : DS) (m1 : mem) (LBL1 : list block) :
        (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop :=
      fun r st' ms' => let '(res, d') := r in
        exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
               (m' : mem) (LBL' : list block),
          ms' = MS (mkR (wz GzFetchWalkU.PC_GFT_DECOMP) spk gp tp t0' t1' t2' (wz p) (wz 2) (wz (fst (fst res))) a1'
                        a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F' (ret_pc (wz GzFetchWalkU.PC_GFT_DECOMP)) fc' None m' (seg_rom psegsUS)
          /\ cpostU spk tp LB LBL1 (fun a => gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a) lo m1
               st' d' m' LBL' fc' B
          /\ GzCallP.gz_lkeep bmapS d1 d' LBL1 LBL'
          /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') (snd res) (LB ++ LBL')
          /\ GzReadPW2.rd_f2s (snd res) d'
          /\ (GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep snd p res m' (bmapS (DState.d_blocks d') LBL')
              /\ GzReadPW2.blk_mkeep g1 (snd res) (bmapS (DState.d_blocks d1) LBL1) (bmapS (DState.d_blocks d') LBL')
              /\ GzReadRun.gz_msgok (snd res) /\ GzReadRun.gz_rdWB (snd res)).

     
    Lemma arm_gzipU : forall (n : nat) g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F,
      INV (S n) g1 d1 st1 m1 LBL1 fc1 -> gz_how g1 = GZIP -> LOOPGOAL n ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1 QF
        (HEAD ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc1 m1).
    Proof.
      intros n g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HINV HGZ IH.
      pose proof HINV as (ACC & REP1 & INH1 & HP1 & F2S1 & FJ1 & FM1 & FR1 & MI1 & TK1).
      pose proof HP1 as (HRI1 & HWQ1 & HUI1 & HMS1 & HRW1 & HCP1 & HSZ1 & HLW1 & HSM1).
      pose proof spk_val as USPK.
      pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
      pose proof HPRE as ((_ & _ & _ & _ & HSPB & HSYSP & _ & _ & HATOP & _) & HXP).
      destruct HSYSP as (_ & _ & HLOD & _ & _ & _).
      pose proof HXP as (_ & _ & _ & _ & HB47 & _).
      assert (FD32 : 32 <= FETCH_DEPTH) by (clear - HDD; unfold GzRocDSU.GZFETCH_FRAME_U; lia).
      assert (HAlo' : p + RehostTac.GZ_STATE_SIZE <= lo) by (clear - HPB HATOP; unfold RehostTac.GZ_STATE_SIZE; lia).
      assert (Hlo' : AddrUS.img_hi <= lo) by (clear - ATL HATOP; lia).
      assert (HA63' : p + RehostTac.GZ_STATE_SIZE < 2 ^ 63)
        by (clear - HPB HATOP HLOD HSPB HB47 FD32; unfold RehostTac.GZ_STATE_SIZE; lia).
      pose proof (GzReadRunPf.phi_range g) as PR0. pose proof (GzReadRunPf.phi_range g1) as PR1.
      assert (TKD : DState.d_alloc_n d1 + GzReadSUW.GZDECOMP_TICKS_WU < 2 ^ 31).
      { clear - TK1 PR0 PR1 HTK0. unfold GzReadSUW.GZDECOMP_TICKS_WU, GzReadPW2.GZFETCH_TICKS_W in *. lia. }
      assert (CPD : cpreU GZDECOMP_DEPTH_SU GzReadSUW.GZDECOMP_TICKS_WU m1 st1 d1 LB LBL1 (wz GzFetchWalkU.PC_GFT_DECOMP)
                      spk tp fc1 lo B).
      { apply (gf_cpre_nextU (FETCH_DEPTH - 32) GzReadPW2.GZFETCH_TICKS_W GZDECOMP_DEPTH_SU GzReadSUW.GZDECOMP_TICKS_WU m0
                 st d LB LBL rak (wz GzFetchWalkU.PC_GFT_DECOMP) spk tp fc lo B p g st1 d1 m1 LBL1 fc1 g1 HCPK ACC HFP0
                 HTLS0);
          [clear - HDD HDK HDL; unfold GzRocDSU.GZFETCH_FRAME_U; lia | clear; vm_compute; reflexivity | exact TKD]. }
      pose proof CPD as ((HR1 & _ & ND1 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & AN1 & _ & _ & IDS1)).
       
      pose proof REP1 as REP10. unfold GzReadP.rep, gzrep in REP10.
      destruct REP10 as (pa1 & ma1 & ia1 & oa1 & nx1 & st01 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & pad11
                         & pad21 & zr11 & zr21 & Hself1 & HC1 & HL11 & HL21 & HL31 & HL41 & Hr1 & Hrest1 & Hb1 & Hm1
                         & Hap1).
      pose proof HRI1 as (Hrh1 & Hhv1).
      pose proof Hrh1 as (HMODE1 & HHOW1 & HSZC1 & HHV1 & HHN1 & HAI1 & HNI1 & HSK1 & HAG1 & HEOF1 & HPAST1 & HGZS1 &
                          HSI1 & HWANT1 & HSZM1 & _).
      assert (RD1 : gz_rd g1 = true) by (unfold gz_rd; rewrite HMODE1; apply Z.eqb_refl).
      destruct HSZC1 as [(HS0 & _ & _) | (HSP & bi & ii & bo & oo & Hin & Hlen & Hout & Hlo)].
      { exfalso. destruct (HSZ1 HS0) as (HL0 & _). rewrite HGZ in HL0. unfold GZIP, LOOK in HL0. discriminate HL0. }
      assert (HDEF : GzStateP.gz_has_def g1 = false).
      { destruct (HGZS1 HGZ) as (z & ist & Hz). unfold GzStateP.gz_has_def. rewrite Hz. reflexivity. }
      assert (BU : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; clear - HSP; lia).
      pose proof Hrest1 as (_ & _ & _ & Hbuf1 & _).
      destruct (Hbuf1 BU) as [_ Hob].
      pose proof Hob as Hob0. unfold buf_ok in Hob0. rewrite Hout in Hob0.
      destruct Hob0 as ((ko & Hko & HAo & Hno) & _ & _ & _).
      pose proof (head_view m1 p g1 pa1 ma1 ia1 oa1 nx1 st01 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 pad11 pad21 zr11 zr21 HL11
                    HL21 RD1 HC1) as HD1.
      rewrite HGZ in HD1.
      destruct (GzReadBridgeU.gz_cells_view m1 p g1 pa1 ma1 ia1 oa1 nx1 st01 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 pad11 pad21
                  zr11 zr21 HL11 HL21 HC1) as [_ HZ1].
      pose proof (zcur_view m1 (p + 136) _ _ _ _ zr11 zr21 HL31 HL41 HZ1) as HZP1.
      set (ti1 := bv_unsigned (le_bytes_to_word (skipn 4 zr11))) in HZP1.
      set (to1 := bv_unsigned (le_bytes_to_word (firstn 8 (skipn 4 zr21)))) in HZP1.
      pose proof INH1 as (_ & HIN1 & _).
      assert (HFPB1 : forall a, gz_blks_fp (bmapS (DState.d_blocks d1) LBL1) (gz_owned g1) a -> 0 <= a < 2 ^ 64).
      { intros a (b & k & Hb & Hk & Hka).
        destruct (HIN1 b ltac:(change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact Hb))
          as (k2 & Hk2 & Hin2).
        pose proof (eq_trans (eq_sym Hk) Hk2) as Hkk. injection Hkk as <-.
        pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k HR1 Hin2) as (HB0 & HB1 & HB2). clear - Hka HB0 HB2 ATH; lia. }
      destruct (HIN1 (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
      pose proof Hself1 as (k' & Hk' & Ha0' & Hsz0). pose proof (eq_trans (eq_sym Hk') Hk0) as Hkk.
      injection Hkk as <-.
       
      pose proof (GzReadRunPf.decomp_out_runLd GzReadUiPf.gz_inflate_hm_ui ZHooksD.G0 f g1 (proj1 FJ1)
                    (conj HRW1 (conj HWQ1 HUI1)) HSP) as RL.
      assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (proj1 (proj2 (proj2 FJ1))).
      assert (NB : forall r, DState.d_alloc_n d1 + GzReadRunPf.n_dout g1 r < 2 ^ 31).
      { intros [[r b] g']. rewrite GzReadRunPf.n_dout_val. pose proof (GzReadRunPf.phi_range g') as PR2.
        unfold GzReadPW2.GZFETCH_TICKS_W in HTK0.
        destruct ((r =? -1) || GzReadRun.gz_atE g'); clear - TK1 PR0 PR1 PR2 HTK0; lia. }
      assert (HCD : (GzReadFuelSPf.CD <= f)%nat).
      { eapply Nat.le_trans; [| exact HFUEL]. apply Nat.leb_le. vm_compute. reflexivity. }
      eapply (GzFetchTurnP.gf_turn_decomp psegsUS f n g1 d1 st1).
      - exact HGZ.
      - exact SW1.
      - exact (conj HRI1 HMS1).
      - exact (conj HRW1 (conj HWQ1 HUI1)).
      -  
        eapply (GzFetchTurnP.gf_leaves psegsUS _ (GzReadRunPf.n_dout g1) 2 (gz_blks g1) (GzReadRun.rrelW g1) d1 st1
                  _ _ RL SW1 AN1 (fun r => ltac:(specialize (NB r); clear - NB; lia))).
        eapply (GzFetchTurnP.gf_leaves_blk psegsUS _ (GzReadRunPf.n_dout g1) 2 (gz_blks g1) (GzReadRun.rrelW g1) d1
                  st1 _ _ RL SW1 AN1 NB ND1 (fun y Hy => proj1 (Forall_forall _ _) (proj1 IDS1) y Hy)).
        eapply (GzFetchTurnP.gf_leaves_run psegsUS _ (GzReadRunPf.n_dout g1) 2 (gz_blks g1) (GzReadRun.rrelW g1) d1
                  st1 _ _ RL SW1).
        refine (implM_mono psegsUS _ _ (QDC g1 d1 m1 LBL1) _ _ _ (fun r s ms H => H)).
        match goal with |- implM ?segs ?C ?s ?Q _ =>
          refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.
        eapply evt_cut;
          [ eapply (GzFetchRetU.gft_head_gzip_eq p lo gp tp (gz_pos g1) (gz_mode g1) (gz_fd g1) pa1 (gz_size g1)
                      (gz_want g1) ia1 oa1 (gz_direct g1) (gz_again g1) (gz_start g1) (gz_past g1) (gz_level g1)
                      (gz_strategy g1) rs1 (gz_skip g1) (gz_err g1) ma1 pad11 pad21 (le4 (wz fn1)) HP0 HAlo' Hlo'
                      HA63' HP8 ti1 to1 (firstn 4 zr11) (firstn 4 zr21)) | ].
        all: [> exact HD1 | exact HZP1 | clear - HSP HSZM1; lia | exact MI1 | ].
        intros ms1 (a1c & m1' & -> & HD1' & HZP1' & MU1 & WM1 & MI1').
        apply evt_done.
         
        assert (HNO : rw_cells psegsUS m1' (p + 160) [C8 (wz oa1); C4 (wz (gz_size g1 * 2))]).
        { unfold RehostTac.zs_head in HZP1'.
          match type of HZP1' with rw_cells _ _ _ [?c1; ?c2; ?c3; ?c4; ?c5; ?c6; ?c7; ?c8] =>
            change [c1; c2; c3; c4; c5; c6; c7; c8] with ([c1; c2; c3; c4] ++ [c5; c6] ++ [c7; c8]) in HZP1' end.
          apply GzReadBridgeU.rw_cells_split2 in HZP1' as [_ HZ'].
          apply GzReadBridgeU.rw_cells_split2 in HZ' as [HZ' _].
          cbn [cells_size csize Nat.add] in HZ'. replace (p + 136 + Z.of_nat 24) with (p + 160) in HZ' by lia.
          exact HZ'. }
        pose proof HNO as HNOc.
        change [C8 (wz oa1); C4 (wz (gz_size g1 * 2))] with ([C8 (wz oa1)] ++ [C4 (wz (gz_size g1 * 2))]) in HNOc.
        apply GzReadBridgeU.rw_cells_split2 in HNOc as [HNO8 HNO4].
        cbn [cells_size csize Nat.add] in HNO4. replace (p + 160 + Z.of_nat 8) with (p + 168) in HNO4 by lia.
        rewrite Z.mul_comm in HNO4.
         
        assert (REP1' : GzReadP.rep psegsUS gz_defrep gz_infrep m1' (bmapS (DState.d_blocks d1) LBL1) p g1)
          by exact (rep_nout_store m1 m1' _ p g1 oa1 (gz_size g1 * 2) RD1 HDEF REP1 ltac:(clear - HP0; lia)
                      ltac:(clear - HPB ATH; lia) HFPB1 MU1 WM1 HNO).
        assert (CPD' : cpreU GZDECOMP_DEPTH_SU GzReadSUW.GZDECOMP_TICKS_WU m1' st1 d1 LB LBL1
                         (wz GzFetchWalkU.PC_GFT_DECOMP) spk tp fc1 lo B).
        { apply (GzCallStoresU.gz_call_pre_stores psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                   rauxv_okS RATPS prelro0S rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME
                   GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS
                   GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS
                   GZDECOMP_DEPTH_SU GzReadSUW.GZDECOMP_TICKS_WU GZDECOMP_DEPTH_SU GzReadSUW.GZDECOMP_TICKS_WU m1 m1' st1 d1 LB
                   LBL1 (wz GzFetchWalkU.PC_GFT_DECOMP) (wz GzFetchWalkU.PC_GFT_DECOMP) spk tp fc1 lo B
                   (fun a => p + 160 <= a < p + 172) CPD HDD).
          all: [> intros a Ha; exists k'; split; [exact Hin0 | clear - Ha Ha0' Hsz0; lia]
               | intros x Hx; apply MU1; split; [exact Hx | exact I] | exact WM1 | exact MI1' | lia
               | clear; vm_compute; reflexivity | exact TKD ]. }
        pose proof (HDECOMPC p g1 a1c a2 f HFUEL) as HC.
        unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HC.
        eapply implM_mono; [ eapply (HC d1 st1 LB LBL1 m1') | ].
        all: [> split; [exact (unsigned_lit p ltac:(clear - HP0 HPB ATH; lia)) | split; reflexivity]
             | exact CPD' | exact REP1' | exact INH1
             | exact (conj (conj HP0 HP8) (conj HRI1 (conj HGZ (conj HWQ1 (conj HUI1 (conj HMS1 (conj HRW1
                        (conj HLW1 HSM1))))))))
             | exact F2S1
             | (split; [exact HXP0|]; exists bo, oo, ko; split; [exact Hout|]; split; [exact Hko|];
                split; [rewrite HAo; exact HNO8 | exact HNO4])
             | intros a [] | intros a [] | ].
         
        intros [[[rc0 bs] g2] d2] st2 ms2 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5'
                                            & t6' & F' & fc' & m2 & LBL2 & -> & POSTc & LK & INH2 & F2S2 & QQ).
        pose proof POSTc as ((MI2 & _) & _).
        exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m2, LBL2.
        split; [reflexivity|].
        split; [| exact (conj LK (conj INH2 (conj F2S2 QQ)))].
        refine (@GzDpostSeqP.gz_call_post_seq_w rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                  GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZDECOMP_DEPTH_SU
                  GzReadSUW.GZDECOMP_TICKS_WU m1 st1 d1 LB LBL1 (wz GzFetchWalkU.PC_GFT_DECOMP) spk spk tp fc1 fc' lo B
                  m1' m2 m2 _ _ st2 d2 LBL2 CPD ltac:(clear - HDD; lia) _ WM1 POSTc (fun x _ _ => eq_refl)
                  (Frame.wmono_refl _ _) MI2 _ (fun a H => H)).
        + intros x _ Hx. apply MU1. split; [intros Hw; apply Hx; left; left; clear - Hw HP0; lia | exact I].
        + rewrite USPK. split; [clear - HSP32 ATL; lia|]. split; [clear - HSP63; lia|]. intros a Ha. clear - Ha. lia.
      -  
        intros [[rc0 bs] g2] d2 st2 ms2 HQ.
        destruct HQ as (((HQC & gh' & ERUN & ESYS) & BF1 & BF2 & kept & (RLK & KB)) & S3 & C3 & (A3l & A3u) & _).
        cbn [fst snd] in *.
        destruct HQC as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                         & m2 & LBL2 & -> & POST & LK & INH2 & F2S2 & (HPO2 & MK2 & MSG2 & RDWB2)).
        destruct RLK as ((_ & PERM & SELF) & _).
        destruct (turn_postU (S n) g1 d1 st1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc' g2 kept HINV POST LK INH2 MK2 BF1 BF2 PERM
                    KB SELF S3 C3 A3l) as (ACC2 & FR2 & MI2 & ST2).
        pose proof HPO2 as ((REP2 & RH2) & WQ2 & UI2 & CP2). cbn [snd] in REP2, RH2, WQ2, UI2, CP2.
        rewrite ret_pc_even by (clear; unfold GzFetchWalkU.PC_GFT_DECOMP; vm_compute; repeat split; congruence).
        destruct (RC_DECOMP f g1 (ZHooksS.gs0 d1) rc0 bs g2 gh' HRI1 HGZ ERUN) as [-> | ->].
        +  
          unfold GzFetchModelP.frest_decomp. cbn [Z.eqb Pos.eqb].
          match goal with |- implM ?segs ?C ?s ?Q _ =>
            refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.
          eapply evt_cut; [ eapply (GzFetchWalkU.gft_dc_go p lo gp tp HP0 HAlo' Hlo' HA63' HP8) | ].
          all: [> exact MI2 | ].
          intros ms3 ->. apply evt_done.
          eapply (test_tailU n g2 d2 st2 m2 LBL2 fc' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F' IH ACC2 INH2 F2S2 HPO2 MSG2
                    RDWB2 FR2 MI2 ST2).
          intros HV0 EAG0.
          destruct (KEEP_DECOMP f g1 (ZHooksS.gs0 d1) 0 bs g2 gh' HP1 HGZ ERUN ltac:(discriminate) RH2 HV0)
            as (LW2 & SM2 & SZ2).
          destruct (GzReadFuelSPf.fl_turn_decomp f g1 (ZHooksS.gs0 d1) 0 bs g2 gh' HCD FJ1 Hhv1 HGZ ERUN
                      ltac:(discriminate) HV0 EAG0) as (FJ2' & FM2').
          pose proof (GzFetchModelP.fj_sys g2 gh' (ZHooksS.gs0 d2) (eq_sym ESYS) FJ2') as FJ2.
          pose proof (GzFetchModelP.fm_sys g2 gh' (ZHooksS.gs0 d2) (eq_sym ESYS)) as FME.
          assert (FM2 : GzReadFuelSPf.fm g2 (ZHooksS.gs0 d2) < Z.of_nat n).
          { rewrite <- FME. rewrite Nat2Z.inj_succ in FM1. clear - FM1 FM2'. lia. }
          assert (ATE : GzReadRun.gz_atE g2 = false).
          { unfold GzReadRun.gz_atE. destruct EAG0 as [E|E].
            - rewrite E. reflexivity.
            - apply andb_false_iff. right. apply Z.eqb_neq. clear - E. lia. }
          assert (ND : GzReadRunPf.n_dout g1 (0, bs, g2) = GzReadRun.gz_phi g1 - GzReadRun.gz_phi g2)
            by (rewrite GzReadRunPf.n_dout_val, ATE; cbn [Z.eqb orb]; lia).
          assert (TK2 : DState.d_alloc_n d2 + GzReadRun.gz_phi g2 <= DState.d_alloc_n d + GzReadRun.gz_phi g)
            by (clear - A3u ND TK1; lia).
          refine (conj ACC2 (conj REP2 (conj INH2 (conj _ (conj F2S2 (conj FJ2 (conj FM2 (conj FR2
                    (conj MI2 TK2))))))))).
          exact (conj (conj RH2 HV0) (conj WQ2 (conj UI2 (conj MSG2 (conj RDWB2 (conj CP2 (conj SZ2
                   (conj LW2 SM2)))))))).
        +  
          unfold GzFetchModelP.frest_decomp. cbn [Z.eqb Pos.eqb].
          pose proof REP2 as REP20. unfold GzReadP.rep, gzrep in REP20.
          destruct REP20 as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pad12
                             & pad22 & zr12 & zr22 & Hself2 & HC2 & HL12 & HL22 & _).
          pose proof RH2 as (HMODE2 & _).
          assert (RD2 : gz_rd g2 = true) by (unfold gz_rd; rewrite HMODE2; apply Z.eqb_refl).
          pose proof (head_view m2 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 pad12 pad22 zr12 zr22
                        HL12 HL22 RD2 HC2) as HD2.
          assert (STK2 : stk psegsUS m2 (bv_unsigned sp - 32) (bv_unsigned sp)).
          { pose proof (Frame.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. cbn [cells_size csize Nat.add] in SK.
            replace (bv_unsigned sp + -32 + Z.of_nat 32) with (bv_unsigned sp) in SK by lia.
            replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia. exact SK. }
          assert (SPR : 32 <= bv_unsigned sp < 2 ^ 64) by (clear - HSP32 ATL HSP63; lia).
          assert (LO32 : lo <= bv_unsigned sp - 32) by (clear - HLOD FD32; lia).
          eapply (gf_exitU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8
                    s9 s10 s11 fc lo B p g m0 (-1) g2 d2 st2 m2 LBL2 fc' F' _ HPRE FD32 SPR HMU0 HWM0 ACC2 MI2 STK2
                    INH2 F2S2 HPO2 MSG2 RDWB2).
          eapply evt_cut; [ eapply (GzFetchWalkU.gft_dc_m1 p lo gp tp HP0 HAlo' Hlo' HA63' HP8) | ].
          all: [> exact MI2 | ].
          intros ms3 ->.
          eapply (GzFetchRetU.gft_ret_eq p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa2 (gz_size g2)
                    (gz_want g2) ia2 oa2 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2) (gz_level g2)
                    (gz_strategy g2) rs2 (gz_skip g2) (gz_err g2) ma2 pad12 pad22 (le4 (wz fn2)) HP0 HAlo' Hlo' HA63'
                    HP8).
          all: [> exact FR2 | exact ST2 | exact LO32 | exact HSP63 | exact HD2 | exact MI2 ].
    Qed.

     
    Lemma arm_copyU : forall (n : nat) g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F,
      INV (S n) g1 d1 st1 m1 LBL1 fc1 -> gz_how g1 = COPY ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1 QF
        (HEAD ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc1 m1).
    Proof.
      intros n g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HINV HCOPY.
      pose proof HINV as (ACC & REP1 & INH1 & HP1 & F2S1 & FJ1 & FM1 & FR1 & MI1 & TK1).
      pose proof HP1 as (HRI1 & HWQ1 & HUI1 & HMS1 & HRW1 & HCP1 & HSZ1 & HLW1 & HSM1).
      pose proof spk_val as USPK.
      pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
      pose proof HPRE as ((_ & _ & _ & _ & HSPB & HSYSP & _ & _ & HATOP & _) & HXP).
      destruct HSYSP as (_ & _ & HLOD & _ & _ & _).
      pose proof HXP as (HTPE & _ & _ & _ & HB47 & _).
      assert (FD32 : 32 <= FETCH_DEPTH) by (clear - HDD; unfold GzRocDSU.GZFETCH_FRAME_U; lia).
      assert (HAlo' : p + RehostTac.GZ_STATE_SIZE <= lo) by (clear - HPB HATOP; unfold RehostTac.GZ_STATE_SIZE; lia).
      assert (Hlo' : AddrUS.img_hi <= lo) by (clear - ATL HATOP; lia).
      assert (HA63' : p + RehostTac.GZ_STATE_SIZE < 2 ^ 63)
        by (clear - HPB HATOP HLOD HSPB HB47 FD32; unfold RehostTac.GZ_STATE_SIZE; lia).
      assert (SPR : 32 <= bv_unsigned sp < 2 ^ 64) by (clear - HSP32 ATL HSP63; lia).
      assert (LO32 : lo <= bv_unsigned sp - 32) by (clear - HLOD FD32; lia).
      assert (WP : bv_unsigned (wz p) = p) by (apply wa_unsigned; clear - HP0 HPB ATH ATL; lia).
      pose proof (GzReadRunPf.phi_range g) as PR0. pose proof (GzReadRunPf.phi_range g1) as PR1.
      assert (TKX : DState.d_alloc_n d1 + GzReadP.GZAVAIL_TICKS_S < 2 ^ 31).
      { clear - TK1 PR0 PR1 HTK0. unfold GzReadP.GZAVAIL_TICKS_S, GzReadPW2.GZFETCH_TICKS_W in *. lia. }
      assert (CPX : cpreU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S m1 st1 d1 LB LBL1 (wz GzFetchWalkU.PC_GFT_LRET) spk tp
                      fc1 lo B).
      { apply (gf_cpre_nextU (FETCH_DEPTH - 32) GzReadPW2.GZFETCH_TICKS_W GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S m0 st
                 d LB LBL rak (wz GzFetchWalkU.PC_GFT_LRET) spk tp fc lo B p g st1 d1 m1 LBL1 fc1 g1 HCPK ACC HFP0 HTLS0);
          [clear - HDD HDK HDL; unfold GzRocDSU.GZFETCH_FRAME_U; lia | clear; vm_compute; reflexivity | exact TKX]. }
      pose proof CPX as ((HR1 & _ & ND1 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & AN1 & _ & _ & IDS1)).
       
      pose proof REP1 as REP10. unfold GzReadP.rep, gzrep in REP10.
      destruct REP10 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & Hself & HC & HL1 & HL2 & HL3 & HL4 & Hr & Hrest & Hb & Hm & Hap).
      pose proof HRI1 as (Hrh1 & Hhave0).
      pose proof Hrh1 as (HMODE1 & HHOW1 & HSZC1 & HHV1 & HHN1 & HAI1 & HNI1 & HSK1 & HAG1 & HEOF1 & HPAST1 & HGZS1 &
                          HSI1 & HWANT1 & HSZM1 & _ & _ & _ & HPATH1).
      assert (RD : gz_rd g1 = true) by (unfold gz_rd; rewrite HMODE1; apply Z.eqb_refl).
      destruct HSZC1 as [(HS0 & _ & _) | (HSP & bi & ii & bo & oo & Hin & Hlen & Hout & Hlo)].
      { exfalso. destruct (HSZ1 HS0) as (HL0 & _). rewrite HCOPY in HL0. unfold COPY, LOOK in HL0. discriminate HL0. }
      assert (BU : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; clear - HSP; lia).
      pose proof Hrest as (_ & _ & _ & Hbuf & _).
      destruct (Hbuf BU) as [_ Hob].
      pose proof Hob as Hob0. unfold buf_ok in Hob0. rewrite Hout in Hob0.
      destruct Hob0 as ((ko & Hko & HAo & Hno) & _ & _ & _).
      pose proof INH1 as (_ & HIN1 & _).
      assert (OIN : In bo (gz_blks g1)) by (change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right;
                                            exact (in_owned_out g1 bo oo Hout)).
      destruct (HIN1 bo OIN) as (k1 & Hk1 & Hino). pose proof (eq_trans (eq_sym Hko) Hk1) as Hkk. injection Hkk as <-.
      assert (OR : 0 <= oa /\ 0 <= blk_size ko /\ oa + blk_size ko <= ATOP).
      { pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 ko HR1 Hino) as (H0 & H1 & H2). clear - H0 H1 H2 HAo. lia. }
      destruct (HIN1 (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
      pose proof Hself as (k' & Hk' & Ha0' & Hsz0). pose proof (eq_trans (eq_sym Hk') Hk0) as Hkk.
      injection Hkk as <-.
      pose proof (head_view m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HL1 HL2 RD HC) as HD1.
      assert (HD1c : rw_cells psegsUS m1 p
                       (GzFetchWalkU.glk_hd (gz_have g1) (if GzStateP.gz_next_live g1 then oa + gz_next g1 else nx)
                          (gz_pos g1) (gz_mode g1) (gz_fd g1) pa (gz_size g1) (gz_want g1) ia oa (gz_direct g1)
                          (gz_junk g1) 1 (gz_again g1) (gz_start g1) (gz_eof g1) (gz_past g1) (gz_level g1)
                          (gz_strategy g1) rs (gz_skip g1) (gz_err g1) ma pad1 pad2 (le4 (wz fn)))).
      { rewrite HCOPY in HD1. exact HD1. }
       
      match goal with |- implM ?segs ?C ?s ?Q _ =>
        refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.
      eapply evt_cut;
        [ eapply (GzFetchWalkU.gft_head_copy p lo gp tp (gz_pos g1) (gz_mode g1) (gz_fd g1) pa (gz_size g1) (gz_want g1)
                    ia oa (gz_direct g1) (gz_again g1) (gz_start g1) (gz_past g1) (gz_level g1) (gz_strategy g1) rs
                    (gz_skip g1) (gz_err g1) ma pad1 pad2 (le4 (wz fn)) HP0 HAlo' Hlo' HA63' HP8) | ].
      all: [> exact HD1c | clear - HSP HSZM1; lia | clear - OR ATH; lia | exact MI1 | ].
      intros ms2 (a2c & m2 & -> & Ha2c & HD2 & MU2 & WM2 & MI2).
      apply evt_done.
       
      assert (CPX' : cpreU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S m2 st1 d1 LB LBL1 (wz GzFetchWalkU.PC_GFT_LRET) spk tp
                       fc1 lo B).
      { apply (GzCallStoresU.gz_call_pre_stores psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME
                 GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS
                 GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS
                 GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S m1 m2 st1 d1 LB LBL1
                 (wz GzFetchWalkU.PC_GFT_LRET) (wz GzFetchWalkU.PC_GFT_LRET) spk tp fc1 lo B
                 (fun a => p <= a < p + 136) CPX HDL).
        all: [> intros a Ha; exists k'; split; [exact Hin0 | clear - Ha Ha0' Hsz0; lia]
             | intros x Hx; apply MU2; split; [exact Hx | exact I] | exact WM2 | exact MI2 | lia
             | clear; vm_compute; reflexivity | exact TKX ]. }
      assert (REP2 : GzReadP.rep psegsUS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d1) LBL1) p g1).
      { unfold GzReadP.rep, gzrep.
        exists pa, ma, ia, oa, oa, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
        split; [exact Hself|]. split.
        - destruct (GzReadBridgeU.gz_cells_view m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                      HL1 HL2 HC) as [_ HT].
          apply head_unview; [exact HL1 | exact HL2 | exact RD | exact Hhave0 | rewrite HCOPY; exact HD2 |].
          apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 _ _ (DrvAgree.magree_of_munch psegsUS _ m1 m2 MU2 WM2) HT).
          intros a Ha.
          match type of Ha with context [Z.of_nat (cells_size ?c)] =>
            replace (Z.of_nat (cells_size c)) with 112 in Ha by reflexivity end.
          split; [clear - Ha; lia | exact I].
        - split; [exact HL1|]. split; [exact HL2|]. split; [exact HL3|]. split; [exact HL4|]. split; [exact Hr|].
          split; [| exact (conj Hb (conj Hm Hap))].
          apply (GzStateP.gzrest_munch psegsUS gz_defrep gz_infrep m1 m2 _ p g1 pa ma ia oa FDH FIH Hrest Hap WM2).
          intros a Ha Hnw. unfold gz_state_w in Hnw.
          assert (AR : 0 <= a < 2 ^ 64).
          { destruct Ha as [Ha | (b & k & Hb' & Hk & Hka)]; [clear - Ha HP0 HPB ATH; lia|].
            destruct (HIN1 b ltac:(change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact Hb'))
              as (k2 & Hk2 & Hin2).
            pose proof (eq_trans (eq_sym Hk) Hk2) as Hkk. injection Hkk as <-.
            pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k HR1 Hin2) as (H0 & H1 & H2). clear - H0 H2 Hka ATH. lia. }
          apply MU2. rewrite wa_unsigned by exact AR. split; [clear - Hnw; lia | exact I]. }
      assert (XP : (exists k, bmapS (DState.d_blocks d1) LBL1 bo = Some k /\ bv_unsigned (wz oa) = blk_addr k
                      /\ rw_cells psegsUS m2 (p + 8) [C8 (GzReadP.wz (blk_addr k))]
                      /\ (forall a, blk_addr k <= a < blk_addr k + 2 * gz_size g1 ->
                            ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)))
                   /\ errno_addr tp mod 4 = 0
                   /\ (forall a, p <= a < p + 4 -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))).
      { split; [|split; [exact HXP0|]].
        - exists ko. split; [exact Hko|]. split; [rewrite HAo; apply wa_unsigned; clear - OR ATH; lia|].
          split; [rewrite HAo; eapply glk_hd_next; exact HD2|].
          intros a Ha. rewrite HTPE.
          apply (GZ_RHEAP_TLS st1 (LB ++ LBL1) m1 a HR1). exists ko. split; [exact Hino|].
          clear - Ha Hno Hlo Hlen. lia.
        - intros a Ha. rewrite HTPE.
          apply (GZ_RHEAP_TLS st1 (LB ++ LBL1) m1 a HR1). exists k'. split; [exact Hin0|].
          clear - Ha Ha0' Hsz0. lia. }
       
      set (g0 := GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1).
      assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (proj1 (proj2 (proj2 FJ1))).
      pose proof (GzReadRunPf.gz_load_runLd2 ZHooksD.G0 g0 (2 * gz_size g1) (gz_blks g1) ltac:(clear - HSP; lia) HMS1
                    HPATH1 (Permutation.Permutation_refl _)) as RLX.
      assert (NBX : forall r : Z * list Z * gzst, DState.d_alloc_n d1 + GzReadRunPf.n_rc1 r < 2 ^ 31).
      { intros [[r b] g']. unfold GzReadRunPf.n_rc1. cbn [fst].
        unfold GzReadPW2.GZFETCH_TICKS_W in HTK0. destruct (r =? -1); clear - TK1 PR0 PR1 HTK0; lia. }
      pose proof (HLOADXC p g1 (wz oa) a2c (wz p) bo oo Hout Ha2c WP) as HLX.
      unfold GzReadPW2.rdo_contractBKDH in HLX.
      eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsUS _ _ ZHooksD.G0 _
                (fun hk => GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g0 (2 * gz_size g1)) _
                (fun r : Z * list Z * gzst => let '(rc0, bytes, gl) := r in
                   (if rc0 =? -1 then -1 else 0,
                    gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) gl)))
                d1 st1 _ QF _).
      -  
        unfold GzFetchModelP.floop. cbn [GzReadM.gz_fetch_loop].
        rewrite HCOPY. unfold GzStateS.LOOK, GzStateS.COPY. cbn [Z.eqb Pos.eqb]. rewrite Hout. reflexivity.
      -  
        intros [[rc0 bytes] gl] gg. cbn [fst snd]. destruct (rc0 =? -1); reflexivity.
      -  
        eapply (GzFetchTurnP.gf_leaves psegsUS _ GzReadRunPf.n_rc1 1 (gz_blks g1) (GzReadRunPf.rload2 g0 (2 * gz_size g1))
                  d1 st1 _ _ RLX SW1 AN1 (fun r => ltac:(specialize (NBX r); clear - NBX; lia))).
        eapply (GzFetchTurnP.gf_leaves_blk psegsUS _ GzReadRunPf.n_rc1 1 (gz_blks g1)
                  (GzReadRunPf.rload2 g0 (2 * gz_size g1)) d1 st1 _ _ RLX SW1 AN1 NBX ND1
                  (fun y Hy => proj1 (Forall_forall _ _) (proj1 IDS1) y Hy)).
        eapply (GzFetchTurnP.gf_leaves_run psegsUS _ GzReadRunPf.n_rc1 1 (gz_blks g1)
                  (GzReadRunPf.rload2 g0 (2 * gz_size g1)) d1 st1 _ _ RLX SW1).
        eapply (HLX d1 st1 LB LBL1 m2).
        all: [> exact (conj WP (conj eq_refl (conj eq_refl eq_refl))) | exact CPX' | exact REP2 | exact INH1
             | exact (conj (conj HP0 HP8) (conj Hrh1 (conj HCOPY (conj Hhave0 (conj HWQ1 (conj HUI1 (conj (HCP1 HCOPY)
                        (conj HMS1 (conj HRW1 (conj HLW1 HSM1))))))))))
             | exact F2S1 | exact XP | intros a Ha; destruct Ha | intros a Ha; destruct Ha ].
      -  
        intros [[rc0 bytes] gl] gh1 ERUN0 d2 st2 ms3 HQ.
        destruct HQ as (((HQC & gh' & ERUN & ESYS) & BF1 & BF2 & kept & (RLK & KB)) & S3 & C3 & (A3l & A3u) & _).
        cbn [fst snd] in *. cbv beta iota in HQC.
        destruct HQC as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                         & m3 & LBL2 & -> & POSTc & LK & INH2 & F2S2 & (REP3 & RH3 & WQ3 & UI3 & AI3 & MK3 & MSG3
                         & RDWB3)).
        set (g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) gl))
          in *.
        destruct (GzReadFacts.gz_load_m_keeps _ _ _ _ _ _ _ _ _ _ ERUN0) as (HRC & _).
        destruct RLK as (PERMl & _ & COREl & _).
        pose proof COREl as (SELFl & _ & _ & _ & _ & _ & OUTl & _).
        assert (EB : gz_blks g2 = gz_blks gl).
        { subst g2. unfold gz_blks. cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm gz_set_have gz_set_out].
          rewrite OUTl. change (gz_out g0) with (gz_out g1). rewrite Hout. reflexivity. }
        assert (PERM2 : Permutation.Permutation (gz_blks g2) kept) by (rewrite EB; exact PERMl).
        assert (SELF2 : gz_self g2 = gz_self g1) by (subst g2; cbn [gz_self gz_set_have gz_set_out]; exact SELFl).
        pose proof POSTc as ((MI3 & _) & _).
         
        assert (POST : cpostU spk tp LB LBL1 (fun a => gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a)
                         lo m1 st2 d2 m3 LBL2 fc' B).
        { refine (@GzDpostSeqP.gz_call_post_seq_w rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                    rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                    GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZLOAD_DEPTH_SU
                    GzReadP.GZAVAIL_TICKS_S m1 st1 d1 LB LBL1 (wz GzFetchWalkU.PC_GFT_LRET) spk spk tp fc1 fc' lo B
                    m2 m3 m3 _ _ st2 d2 LBL2 CPX ltac:(clear - HDL; lia) _ WM2 POSTc (fun x _ _ => eq_refl)
                    (Frame.wmono_refl _ _) MI3 _ (fun a H => H)).
          - intros x _ Hx. apply MU2. split; [intros Hw; apply Hx; left; left; clear - Hw HP0; lia | exact I].
          - rewrite USPK. split; [clear - HSP32 ATL; lia|]. split; [clear - HSP63; lia|]. intros a Ha. clear - Ha.
            lia. }
        destruct (turn_postU (S n) g1 d1 st1 m1 LBL1 fc1 st2 d2 m3 LBL2 fc' g2 kept HINV POST LK INH2 MK3 BF1 BF2 PERM2
                    KB SELF2 S3 C3 A3l) as (ACC2 & FR3 & MI3' & ST3).
         
        pose proof REP3 as REP30. unfold GzReadP.rep, gzrep in REP30.
        destruct REP30 as (pa3 & ma3 & ia3 & oa3 & nx3 & st3 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pad13
                           & pad23 & zr13 & zr23 & Hself3 & HC3 & HL13 & HL23 & _).
        pose proof RH3 as (HMODE3 & _).
        assert (RD3 : gz_rd g2 = true) by (unfold gz_rd; rewrite HMODE3; apply Z.eqb_refl).
        pose proof (head_view m3 p g2 pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3 ef3 rs3 fn3 ni3 no3 ao3 pad13 pad23 zr13 zr23 HL13
                      HL23 RD3 HC3) as HD3.
        assert (STK3 : stk psegsUS m3 (bv_unsigned sp - 32) (bv_unsigned sp)).
        { pose proof (Frame.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. cbn [cells_size csize Nat.add] in SK.
          replace (bv_unsigned sp + -32 + Z.of_nat 32) with (bv_unsigned sp) in SK by lia.
          replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia. exact SK. }
        rewrite ret_pc_even by (clear; unfold GzFetchWalkU.PC_GFT_LRET; vm_compute; repeat split; congruence).
        destruct HRC as [-> | ->].
        + eapply (gf_exit_evtU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
                    s8 s9 s10 s11 fc lo B p g m0 0 g2 d2 st2 m3 LBL2 fc' F' _ HPRE FD32 SPR HMU0 HWM0 ACC2 MI3 STK3
                    INH2 F2S2 (conj (conj REP3 RH3) (conj WQ3 (conj UI3 (fun _ => AI3)))) MSG3 RDWB3).
          eapply (GzFetchRetU.gft_copy_ret_eq p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa3 (gz_size g2)
                    (gz_want g2) ia3 oa3 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2) (gz_level g2)
                    (gz_strategy g2) rs3 (gz_skip g2) (gz_err g2) ma3 pad13 pad23 (le4 (wz fn3)) HP0 HAlo' Hlo' HA63'
                    HP8).
          all: [> exact FR3 | exact ST3 | exact LO32 | exact HSP63 | exact HD3 | left; reflexivity | exact MI3 ].
        + eapply (gf_exit_evtU FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
                    s8 s9 s10 s11 fc lo B p g m0 (-1) g2 d2 st2 m3 LBL2 fc' F' _ HPRE FD32 SPR HMU0 HWM0 ACC2 MI3 STK3
                    INH2 F2S2 (conj (conj REP3 RH3) (conj WQ3 (conj UI3 (fun _ => AI3)))) MSG3 RDWB3).
          eapply (GzFetchRetU.gft_copy_ret_eq p lo gp tp (gz_pos g2) (gz_mode g2) (gz_fd g2) pa3 (gz_size g2)
                    (gz_want g2) ia3 oa3 (gz_direct g2) (gz_again g2) (gz_start g2) (gz_past g2) (gz_level g2)
                    (gz_strategy g2) rs3 (gz_skip g2) (gz_err g2) ma3 pad13 pad23 (le4 (wz fn3)) HP0 HAlo' Hlo' HA63'
                    HP8).
          all: [> exact FR3 | exact ST3 | exact LO32 | exact HSP63 | exact HD3 | right; reflexivity | exact MI3 ].
    Qed.

     
    Lemma gf_loopU : forall n, LOOPGOAL n.
    Proof.
      induction n as [|n IH].
      - intros g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HINV. exfalso.
        destruct HINV as (_ & _ & _ & _ & _ & FJ1 & FM1 & _).
        pose proof (GzReadFuelSPf.fm_nonneg g1 (ZHooksS.gs0 d1) FJ1) as FN. cbn in FM1. clear - FN FM1. lia.
      - intros g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HINV.
        pose proof HINV as (_ & _ & _ & ((HRH & _) & _) & _).
        pose proof HRH as (_ & HHOW & _).
        destruct HHOW as [HL | [HC | HG]].
        + exact (arm_lookU n g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HINV HL IH).
        + exact (arm_copyU n g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HINV HC).
        + exact (arm_gzipU n g1 d1 st1 m1 LBL1 fc1 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HINV HG IH).
    Qed.
  End Loop.

  Theorem gz_fetch_walkSUW2 : LOOKC -> DECOMPC -> LOADXC ->
    @GzReadSUW.gz_fetch_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep FETCH_DEPTH.
  Proof.
    intros LOOK DECOMP LOADX.
    unfold GzReadSUW.gz_fetch_stmtSUW2, GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH.
    intros p g a1 a2 f Hf d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11 t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep Hheap Hhpre Hdpre Hxpre HW HWc.
    destruct Hargs as (Ha0 & -> & ->).
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdp & Hxp).
    destruct Hdp as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct Hhpre as (Hptr & Hrinv & Hwq & Hui & Hmsgok & Hrdwb & HCOPYL & Hlow & Hsum & HSZL).
    destruct Hptr as (HP0 & HP8).
    pose proof Hrinv as (Hrh & Hhave0).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (HMODE & HHOW & HSZC & HHV & HHN & HAI & HNI & HSK & HAG & HEOF & HPAST & HGZ & HSI & HWANT & HSZM &
                      HS0 & HCAR & HERR & HPATH).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HC & HL1 & HL2 & HL3 & HL4 & Hr & Hrest & Hb & Hm & Hap).
    assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite HMODE; apply Z.eqb_refl).
    pose proof (head_view m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HL1 HL2 RD HC) as HHD.
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    assert (EA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    match goal with |- implM _ _ _ ?Q _ => set (QP := Q) end.
    destruct (GzReadM.gz_serious g && (gz_again g =? 0)) eqn:ESER.
    -  
      apply (GzAvailPfU.avail_implMU _ _ ((-1), g) d st QP _).
      { unfold GzReadM.gz_fetch_m. rewrite ESER. reflexivity. }
      apply andb_true_iff in ESER as [ES EAG]. unfold GzReadM.gz_serious in ES.
      apply negb_true_iff, orb_false_iff in ES as [E0 E5]. apply Z.eqb_neq in E0, E5. apply Z.eqb_eq in EAG.
      unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR in E0, E5.
      pose proof Hxp as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
      pose proof (@ATOP_lo rc) as ATL.
      assert (HPB : p + 248 <= ATOP).
      { destruct Hheap as (_ & HIN & _).
        destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
        destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (_ & _ & HBk). clear - HBk Ha Hsz'. lia. }
      assert (FD32 : 32 <= FETCH_DEPTH)
        by (clear - HDD; unfold GzRocDSU.GZFETCH_FRAME_U; lia).
      assert (E32 : - 2 ^ 31 <= gz_err g < 2 ^ 31).
      { clear - HERR. cbn [In] in HERR.
        unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
               ZIface.Z_MEM_ERROR in HERR. lia. }
      eapply evt_cut;
        [ eapply (GzFetchWalkU.gft_entry_m1 p lo gp tp (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa
                    (gz_direct g) (gz_again g) (gz_start g) (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g)
                    (gz_err g) ma pad1 pad2 (le4 (wz fn))) | ].
      all: [> exact HP0 | clear - HPB HATOP; unfold RehostTac.GZ_STATE_SIZE; lia | clear - ATL HATOP; lia
           | clear - HPB HATOP HLOD HSPB HB47 FD32; unfold RehostTac.GZ_STATE_SIZE; lia
           | exact HP8 | exact HSTK | clear - HLOD FD32; lia | clear - HSPB HB47; lia | exact HHD | exact E5 | exact E0
           | exact EAG | exact E32 | exact HMI | ].
      intros ms' (t7 & t8 & t9 & a8 & a9 & a10 & a11 & a12 & a13 & a14 & t10 & t11 & t12 & t13 & m' & -> & MU & WM & MI'
                  & ST' & HD').
      apply evt_done. subst QP. cbv beta iota.
      exists t7, t8, t9, a8, a9, a10, a11, a12, a13, a14, t10, t11, t12, t13, F, fc, m', LBL.
      split; [reflexivity|].
      split.
      { exact (@GzDpostSeqP.gz_call_post_frame rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                 GZ_SCHED_BELOW FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W m st d LB LBL ra sp tp fc lo B
                 (bv_unsigned sp - 32) m' _ Hpre ltac:(lia) MU WM MI' ST'). }
      split; [unfold GzCallP.gz_lkeep; intros x e k E1 E2 E3; exact (BMAP_IN _ _ _ _ E3)|].
      split; [exact Hheap|].
      split; [exact Hdpre|].
      split.
      { unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd].
        split; [split|]; [| exact Hrh |].
        - exact (@GzAvailPfU.avail_rep_munch rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m' L p g st (LB ++ LBL)
                   (bv_unsigned sp - 32) (bv_unsigned sp) ltac:(clear - HATOP HLOD FD32; lia)
                   ltac:(clear - HSPR; lia) HR Hheap Hrep MU WM).
        - exact (conj Hwq (conj Hui HCOPYL)). }
      split; [unfold GzReadPW2.blk_mkeep; intros; reflexivity|].
      exact (conj Hmsgok Hrdwb).
    -  
      destruct f as [|f'].
      { exfalso. clear - Hf. unfold GzReadM.GZ_RD_FUEL, GzReadM.GZ_RD_FILE_MAX, GzReadM.GZ_RD_BUF_MAX,
          GzReadM.GZ_RD_LEN_MAX in Hf. lia. }
      pose proof Hxp as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
      pose proof (@ATOP_lo rc) as ATL.
      assert (HPB : p + 248 <= ATOP).
      { destruct Hheap as (_ & HIN & _).
        destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
        destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (_ & _ & HBk). clear - HBk Ha Hsz'. lia. }
      assert (FD32 : 32 <= FETCH_DEPTH) by (clear - HDD; unfold GzRocDSU.GZFETCH_FRAME_U; lia).
      assert (E32 : - 2 ^ 31 <= gz_err g < 2 ^ 31).
      { clear - HERR. cbn [In] in HERR.
        unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
               ZIface.Z_MEM_ERROR in HERR. lia. }
      assert (AG32 : - 2 ^ 31 <= gz_again g < 2 ^ 31) by (clear - HAG; lia).
      assert (EGO : gz_err g = -5 \/ gz_err g = 0 \/ gz_again g <> 0).
      { clear - ESER. apply andb_false_iff in ESER. unfold GzReadM.gz_serious in ESER.
        destruct ESER as [ES|EA].
        - apply negb_false_iff, orb_true_iff in ES. unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR in ES.
          destruct ES as [E|E]; apply Z.eqb_eq in E; [right; left | left]; exact E.
        - right; right. apply Z.eqb_neq in EA. exact EA. }
       
      match goal with |- implM _ ?C _ _ _ => set (CC := C) end.
      apply (implM_evt psegsUS CC st QP (fun ms1 => implM psegsUS CC st QP ms1)); [| intros ms1 H; exact H].
      eapply evt_cut;
        [ eapply (GzFetchWalkU.gft_entry_go p lo gp tp (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa
                    (gz_direct g) (gz_again g) (gz_start g) (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g)
                    (gz_err g) ma pad1 pad2 (le4 (wz fn))) | ].
      all: [> exact HP0 | clear - HPB HATOP; unfold RehostTac.GZ_STATE_SIZE; lia | clear - ATL HATOP; lia
           | clear - HPB HATOP HLOD HSPB HB47 FD32; unfold RehostTac.GZ_STATE_SIZE; lia
           | exact HP8 | exact HSTK | clear - HLOD FD32; lia | clear - HSPB HB47; lia | exact HHD | exact EGO
           | exact E32 | exact AG32 | exact HMI | ].
      intros ms1 (a0c & a1c & m1 & j1 & -> & FR1 & ST1 & HD1 & MU1 & WM1 & MI1).
      apply evt_done.
      pose proof (@ATOP_hi rc) as ATH.
      assert (SP32 : ATOP <= bv_unsigned sp - 32) by (clear - HATOP HLOD FD32; lia).
      assert (SP63 : bv_unsigned sp < 2 ^ 63) by (clear - HSPB HB47; lia).
      assert (USPK : bv_unsigned (wz (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
        by (apply unsigned_lit; clear - SP32 HSPR ATL; lia).
       
      assert (HCPK : cpreU (FETCH_DEPTH - 32) GzReadPW2.GZFETCH_TICKS_W m1 st d LB LBL (wz 0) (wz (bv_unsigned sp - 32))
                       tp fc lo B).
      { apply (@GzErrorNullU.cpre_lower rc RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME
                 GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 FETCH_DEPTH GzReadPW2.GZFETCH_TICKS_W
                 32 (FETCH_DEPTH - 32) GzReadPW2.GZFETCH_TICKS_W m m1 st d LB LBL ra (wz 0) sp tp fc lo B).
        all: [> lia | clear - FD32; lia | lia | lia | exact Hpre
             | intros x Hx; apply (GzDpostSeqP.munch1_word _ _ m m1 MU1); clear - Hx; lia
             | exact (GzErrorNullU.magree1 m m1 _ _ MU1 WM1) | exact WM1 | exact MI1 | exact ST1
             | clear - HSP16; lia | clear; vm_compute; reflexivity ]. }
       
      pose proof Hheap as (_ & HIN & _).
      assert (HFP0 : forall a, gzfp L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a).
      { intros a Ha. destruct Ha as [Ha | (b & k & Hb' & Hbs & Hk & Hka)].
        - destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
          pose proof Hself as (k' & Hk' & Ha' & Hsz'). pose proof (eq_trans (eq_sym Hk') Hk0) as Hkk.
          injection Hkk as <-. exists k'. split; [exact Hin0 | clear - Ha Ha' Hsz'; lia].
        - destruct (HIN b Hb') as (k2 & Hk2 & Hin2). pose proof (eq_trans (eq_sym Hk) Hk2) as Hkk.
          injection Hkk as <-. exists k. split; [exact Hin2 | exact Hka]. }
      assert (HTLS0 : forall i, 0 <= i < 8 -> ~ gzfp L p g (bv_unsigned tp - 48 + i)).
      { intros i Hi Hfp. apply (GZ_RHEAP_TLS st (LB ++ LBL) m _ HR (HFP0 _ Hfp)). rewrite <- HTPE. clear - Hi. lia. }
       
      assert (FJ0 : GzReadFuelSPf.fj g (ZHooksS.gs0 d))
        by exact (GzReadFuelSPf.fj_intro g (ZHooksS.gs0 d) (conj Hrh Hmsgok) (conj Hrdwb (conj Hwq Hui))
                    (proj1 (proj2 Hdpre)) HCOPYL (proj1 Hdpre)).
      assert (FM0 : GzReadFuelSPf.fm g (ZHooksS.gs0 d) < Z.of_nat (S f')).
      { pose proof (GzReadFuelSPf.fm_lt_fuel g (ZHooksS.gs0 d) FJ0) as FL. apply Nat2Z.inj_le in Hf. clear - FL Hf. lia. }
      assert (REP1 : GzReadP.rep psegsUS gz_defrep gz_infrep m1 L p g)
        by exact (@GzAvailPfU.avail_rep_munch rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m1 L p g st (LB ++ LBL)
                    (bv_unsigned sp - 32) (bv_unsigned sp) ltac:(clear - SP32; lia) ltac:(clear - HSPR; lia) HR Hheap Hrep
                    MU1 WM1).
      assert (ACC0 : accU (wz (bv_unsigned sp - 32)) tp LB LBL lo B p GzReadP.no_buf m1 d g st d m1 LBL fc g).
      { apply (gf_acc0U m1 st d LB LBL (wz 0) (wz (bv_unsigned sp - 32)) tp fc lo B p g); [| exact MI1 | rewrite USPK; exact ST1].
        apply (cpre_depth_le (FETCH_DEPTH - 32) 0 GzReadPW2.GZFETCH_TICKS_W 0); [clear - FD32; lia | unfold GzReadPW2.GZFETCH_TICKS_W; lia
                                                                       | exact HCPK]. }
       
      subst CC.
      eapply (GzFetchTurnP.lift_run_eq psegsUS _ (GzFetchModelP.floop (S f') (S f') g)).
      { unfold GzReadM.gz_fetch_m. rewrite ESER. reflexivity. }
      eapply (gf_loopU (S f') d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m1 j1 (wz 0)).
      all: [> exact Hpre | exact HCPK | exact MU1 | exact WM1 | exact Hheap | exact HIDS | exact HFP0 | exact HTLS0
           | exact SP32 | exact SP63 | exact HP0 | exact HP8 | exact HPB | exact HANT | exact Hxpre | exact LOOK
           | exact DECOMP | exact LOADX | exact Hf | ].
      refine (conj ACC0 (conj REP1 (conj Hheap (conj _ (conj Hdpre (conj FJ0 (conj FM0 (conj FR1 (conj MI1 _))))))))).
      + exact (conj Hrinv (conj Hwq (conj Hui (conj Hmsgok (conj Hrdwb (conj HCOPYL (conj HSZL (conj Hlow Hsum)))))))).
      + lia.
  Qed.
End GzFetchPfU.
