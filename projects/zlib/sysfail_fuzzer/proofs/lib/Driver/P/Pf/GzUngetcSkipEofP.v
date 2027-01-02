(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst
  InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzReadM GzReadRun GzReadRunL
  GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzRunFacts GzPathS GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallP GzOpenS GzReadP GzDpostSeqP GzBmapLawsP GzRclientLaws
  GzGrantLaws GzLoopAccP GzLoopTurnP GzFetchTurnP GzReadReadW GzReadSkipW ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzUngetcInvP GzUngetcErrP GzUngetcSkipKitP
  GzUngetcSkipS GzUngetcSkipS2.
Import ListNotations.
Open Scope Z_scope.

Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GLS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzLiftSeqP.
Module UE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzUngetcErrP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma skeof_msg_len : Z.of_nat (length GzReadM.msg_unexpected_eof) = 22.
Proof. vm_compute. reflexivity. Qed.
Lemma skeof_msg_chars : Forall (fun c => 0 < c < 256) GzReadM.msg_unexpected_eof.
Proof.
  assert (FB : forallb (fun c => (0 <? c) && (c <? 256)) GzReadM.msg_unexpected_eof = true) by (vm_compute; reflexivity).
  apply Forall_forall. rewrite forallb_forall in FB. intros c Hc. specialize (FB c Hc).
  apply andb_prop in FB. destruct FB as [F1 F2]. apply Z.ltb_lt in F1, F2. lia.
Qed.

 
Lemma skeof_error_ghost : forall (d : DS) (g : gzst) (err : Z) (s : list Z) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err (Some s) (ZHooksS.gs0 d) = Prog.MRet (a, gh') ->
  ZHooksS.gs_sys gh' = DslZlibS.zt_sys (DState.d_t d)
  /\ (ZHooksS.gs_errno gh' = DslZlibS.zt_errno (DState.d_t d) \/ ZHooksS.gs_errno gh' = DslZlibS.ENOMEM).
Proof.
  intros d g err s a gh' E. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; cbn in E;
    repeat (match type of E with context [if ?c then _ else _] => destruct c end; cbn in E);
    try (unfold ZIface.sbind, ZHooksS.tramp_alloc in E; cbn in E;
         match type of E with context [if ?c then _ else _] => destruct c end; cbn in E);
    injection E as Ea Eg; subst gh'; cbn; (split; [reflexivity| first [left; reflexivity| right; reflexivity]]).
Qed.

 
Lemma skeof_err_fields : forall (g : gzst) (alloc : option N),
  gz_have (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = gz_have g
  /\ gz_eof (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = gz_eof g
  /\ gz_avail_in (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = gz_avail_in g
  /\ gz_pos (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = gz_pos g
  /\ gz_skip (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = gz_skip g
  /\ gz_fd (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = gz_fd g
  /\ gz_self (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = gz_self g.
Proof. intros g [b|]; repeat apply conj; reflexivity. Qed.

Lemma skeof_lowU : forall (g : gzst) (alloc : option N), GzBoundS.gz_lowU g ->
  GzBoundS.gz_lowU (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc).
Proof. intros g [b|] H; exact H. Qed.

 
Lemma skeof_inv_error : forall (g : gzst) (alloc : option N), GzUngetcInvP.INV g ->
  GzUngetcInvP.INV (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc).
Proof.
  intros g alloc (RH & RW & MO & CPY & EA & SZ0 & RNG).
  pose proof (GzReadReadW.rdl_INVW_error g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc
                (conj (conj RH MO) RW) ltac:(right; left; reflexivity)) as ((RH' & MO') & RW').
  destruct RNG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                   & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & PB).
  destruct alloc as [b5|].
  - assert (ER : gz_s32 ZIface.Z_BUF_ERROR) by (unfold gz_s32, ZIface.Z_BUF_ERROR; lia).
    assert (BM : Forall (fun c => 0 < c < 256) (gz_path g ++ [58; 32] ++ GzReadM.msg_unexpected_eof)).
    { apply Forall_app. split; [exact B1|]. apply Forall_app. split; [| exact skeof_msg_chars].
      apply Forall_forall. intros c [<-|[<-|[]]]; lia. }
    exact (conj RH' (conj RW' (conj MO' (conj CPY (conj EA (conj SZ0
             (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
             (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj ER (conj R20 (conj R21
             (conj (conj B1 (conj BM (conj B3 B4))) PB)))))))))))))))))))))))))))).
  - assert (ER : gz_s32 ZIface.Z_MEM_ERROR) by (unfold gz_s32, ZIface.Z_MEM_ERROR; lia).
    exact (conj RH' (conj RW' (conj MO' (conj CPY (conj EA (conj SZ0
             (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
             (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj ER (conj R20 (conj R21
             (conj (conj B1 (conj I (conj B3 B4))) PB)))))))))))))))))))))))))))).
Qed.

Section UngetcSkipEof.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_S GZERROR_STACK_S : Z.
  Hypothesis GZERROR_STACK_NN : 0 <= GZERROR_STACK_S.

   
  Hypothesis ERRD : @GzOpenS.gz_error_spec_s_stmtD rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                      rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep
                      GZERROR_STACK_S.
   
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT DPSImg.psegsS rpresS rclientS.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
   
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis GZ_BMAP_KEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_RHEAP_DISJ : GC.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_GRANT_UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis GZ_LBL_NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.

  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation cpre := (@GC.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

   
  Lemma skip_eofmsg_turn : @GzUngetcSkipS2.skip_eofmsg_turn_stmt rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                             rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S
                             GZERROR_STACK_S.
  Proof using ERRD GZERROR_STACK_NN GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS0 GZ_RCLIENT_ABOVE
    GZ_RHEAP_BELOW GZ_SCHED_BELOW GZ_TSYS_BELOW BMAP_IN GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT
    GZ_RCLIENT_HEAP GZ_BMAP_KEEP GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_GRANT_UNKEPT GZ_LBL_NAMED GZ_BMAP_LOOKUP.
    unfold GzUngetcSkipS2.skip_eofmsg_turn_stmt.
    intros f n' q lo B p tp LB LBL ra0 sv0 sv1 sv2 m0 d0 g0 st0 ra fc0 st d m LBL1 fc g gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
      s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F K PRE0 REP0 HEAP0 QR PLO HS1 CUR HV HEOF HAV HW HER EMP KC.
    destruct CUR as ((ACC & REP & HEAP & INVg & LOW & PSK & PSB & F2S & FR & MI) & TKP & SKP & NX).
    pose proof PRE0 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & HANT0 & _ & HIDS0)).
    pose proof INVg as (RH & RW & MO & _).
    pose proof F2S as (F2 & SWd & ERd).
    pose proof FR as (_ & FA0 & FA1 & _). cbn [cells_size csize Nat.add] in FA1.
    assert (UQ : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (apply unsigned_lit; lia).
     
    assert (PSI : 1 <= GzReadRunL.gz_psiL g).
    { apply (GzReadSkipW.psiL_eofmsg g (conj (conj RH MO) RW)).
      - rewrite HAV. destruct (gz_eof g =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction| reflexivity].
      - rewrite HW, HER, !Z.eqb_refl. reflexivity. }
     
    assert (HPRE : cpre GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL1 (Z_to_bv 64 (AddrPS.f_gzungetc + 436))
                     (Z_to_bv 64 (q - 32)) tp fc lo B).
    { apply (@GzUngetcSkipKitP.skip_call_pre rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S GZ_PRELRO_RPRES GZ_RPRES_CLIENT
               GZ_TLS_CLIENT GZ_RHEAP_TLS0 GZERROR_STACK_S GzOpenS.GZERROR_TICKS m0 st0 d0 LB LBL ra
               (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) (Z_to_bv 64 (q - 32)) tp fc0 lo B p g0 st d m LBL1 fc g
               PRE0 REP0 HEAP0 ACC (Z.le_max_r _ _) ltac:(vm_compute; reflexivity)).
      unfold GzOpenS.GZERROR_TICKS. unfold GzReadPW2.GZFETCH_TICKS_W in HANT0. lia. }
    pose proof HPRE as ((HR & HL & HND & _ & _ & (_ & _ & HLOD & _) & _ & _ & HATL & _) &
                        (_ & _ & _ & _ & _ & _ & _ & _ & HAN0 & HANT & _ & HIDS)).
    rewrite UQ in HLOD. unfold GzOpenS.GZERROR_TICKS in HANT.
    assert (HEAPL : gz_in_heap (Lof d LBL1) g LBL1).
    { destruct HEAP as (ND & HIN & HID). split; [exact ND|]. split; [| exact HID].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (BMAP_IN _ _ _ _ Hk)]. }
    assert (UAM : bv_unsigned (Z_to_bv 64 AddrPS.a_gzungetc_2) = AddrPS.a_gzungetc_2).
    { pose proof EMP as (_ & A2P & _ & (sl & _ & _ & _ & A2B)). apply unsigned_lit. lia. }
     
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) (gz_blks g) MO
                  (Permutation_refl _)) as RLE.
    specialize (RLE ltac:(intros s Es b; injection Es as <-; pose proof (GzReadM.gz_rhinv_path g RH) as PC1;
      unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1;
      apply GzWriteRunPf.req_okT_of_bool; unfold gz_msg_size; rewrite skeof_msg_len;
      apply andb_true_intro; split; apply Z.leb_le; clear - PC1; lia)).
    destruct (RLE (ZHooksS.gs0 d) SWd) as (gr & gh3 & es3 & E3 & _).
    pose proof (skeof_error_ghost d g ZIface.Z_BUF_ERROR GzReadM.msg_unexpected_eof gr gh3 E3) as (GS3 & GE3).
     
    pose proof (ERRD (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 s1
                  (Z_to_bv 64 (-5)) (Z_to_bv 64 AddrPS.a_gzungetc_2) a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m st d LB LBL1 p g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) lo B
                  HS1 ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_BUF_ERROR; lia)
                  ltac:(hnf; rewrite UAM; exact EMP) (GzReadM.gz_rhinv_path g RH) REP HEAPL HPRE) as HE0.
    pose proof (GzRunFacts.gz_runLd_of_runL 1 1 ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof)) (gz_blks g)
                  _ RLE) as RLd.
    pose proof (GzFetchTurnP.gf_leaves DPSImg.psegsS
                  (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                  (fun _ : gzst => 1) 1 (gz_blks g) _ d st _ _ RLd SWd HAN0 ltac:(intros a'; cbv beta; lia) HE0) as HE1.
    pose proof (GzFetchTurnP.gf_leaves_blk DPSImg.psegsS
                  (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                  (fun _ : gzst => 1) 1 (gz_blks g) _ d st _ _ RLd SWd HAN0 ltac:(intros a'; cbv beta; lia) HND
                  ltac:(intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 HIDS) y Hy)) HE1) as HE2.
    pose proof (GLS.gzl_implM_leaves DPSImg.psegsS gzst
                  (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))) d st _ _ _
                  HE2 (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                         (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                         d gr gh3 E3)) as HE3.
     
    refine (GLS.gzl_seq raw_malloc raw_free DPSImg.psegsS gzst (Z * gzst) ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
              (fun g1 _ => GzUngetcSkipS2.eof_after g1) d 1 1 0 0 (gz_blks g)
              (fun g2 kept => Permutation (gz_blks g2) kept
                              /\ exists alloc, g2 = gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
              (fun g2 => gz_blks g2) (fun _ _ _ => True) st _ K _ SWd RLE _ _ HE3 _).
    - intros g2 kept _. unfold GzUngetcSkipS2.eof_after. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
    - intros g2. unfold GzUngetcSkipS2.eof_after. apply GzRunFacts.gz_lfr_ret.
    -  
      intros g2 d2 st2 ms2 (((POST & S3 & C3 & A3 & _) & FR3 & DR3 & (kept & (PK & alloc & EA3) & GR3))
                            & (Eg & SCH2 & CFG2 & ALC2 & SYS2 & ERR2)).
      cbn [fst snd] in *. revert EA3. subst g2. intros EA3.
      destruct POST as (FF2 & fc2 & FEQ & ((v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5
                         & v6 & m2 & LBL2 & EMS & CPe & BKe & LKe & REPe & HEAPe) & LKPe)).
      subst ms2.
      cbv beta. unfold GzUngetcSkipS2.eof_after.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DPSImg.psegsS _ ZHooksD.G0 _ d2 st2 _ _)).
      apply implM_ret.
      assert (RP : ret_pc (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) = Z_to_bv 64 (AddrPS.f_gzungetc + 436)).
      { apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
      rewrite RP.
      pose proof (skeof_err_fields g alloc) as (FHV & FEOF & FAV & FPOS & FSK & FFD & FSELF).
      rewrite <- EA3 in FHV, FEOF, FAV, FPOS, FSK, FFD, FSELF.
      pose proof CPe as ((MI2 & _ & _ & RH2 & HL2 & _) & _).
      assert (NDL2 : List.NoDup (map blk_id LBL2)).
      { pose proof (GZ_RHEAP_NODUP _ _ _ RH2) as ND2. rewrite map_app in ND2. exact (NoDup_app_remove_l _ _ ND2). }
       
      pose proof (@GzUngetcSkipKitP.frame_kept rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    rclientS GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_SCHED_BELOW GZ_TSYS_BELOW
                    GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL1 (Z_to_bv 64 (AddrPS.f_gzungetc + 436))
                    (Z_to_bv 64 (q - 32)) tp fc lo B q (GzOpenS.gz_error_x (Lof d LBL1) p g) st2 d2 m2 LBL2 fc2
                    sv2 sv1 sv0 ra0 HPRE UQ GZERROR_STACK_NN CPe
                    (fun a HX => UE.ue_fp_in_blks gz_defrep gz_infrep m _ p g (LB ++ LBL1) a REP HEAP
                                   (UE.ue_errx_fp gz_defrep gz_infrep _ m p g a REP HX))
                    FR) as FR2.
       
      assert (F2S2 : GzReadPW2.rd_f2s gr d2).
      { split; [| split].
        - intros HD. rewrite SYS2, GS3, FFD in HD. rewrite SYS2, GS3. exact (F2 HD).
        - rewrite SYS2, GS3. exact SWd.
        - rewrite ERR2. destruct GE3 as [E|E]; rewrite E; [exact ERd| unfold DslZlibS.ENOMEM; lia]. }
       
      assert (ACC2 : GzLoopAccP.acc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                       (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m0 d0 g0 st2 d2 m2 LBL2 fc2 gr).
      { apply (GzLoopTurnP.acc_turn DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
                 GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP GZ_BMAP_KEEP
                 GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_GRANT_UNKEPT GZ_LBL_NAMED GZ_BMAP_LOOKUP
                 (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m0 d0 g0 st d m LBL1 fc g
                 (GzOpenS.gz_error_x (Lof d LBL1) p g) st2 d2 m2 LBL2 fc2 gr kept ACC HEAP0 HIDS0 CPe).
        - intros a HX. left. exact (UE.ue_errx_fp gz_defrep gz_infrep _ m p g a REP HX).
        - intros a [].
        - exact LKe.
        - exact (UE.ue_in_heap_app _ _ LB LBL2 HEAPe).
        -  
          intros b0 I0 I2.
          destruct (proj1 (proj2 HEAP) b0 I0) as (k & Lk & _).
          destruct (proj1 (proj2 HEAPe) b0 I2) as (k2 & Lk2 & _).
          pose proof (GZ_BMAP_LOOKUP _ _ _ _ HL Lk) as E1.
          pose proof (GZ_BMAP_LOOKUP _ _ _ _ HL2 Lk2) as E2.
          assert (LT : Z.of_N b0 < DState.d_alloc_n d).
          { pose proof (GLS.gzl_lookup_in b0 _ _ E1) as Ix.
            pose proof (proj1 (Forall_forall _ _) (proj1 HIDS) _ Ix) as Hx. cbn [fst] in Hx. exact Hx. }
          destruct (FR3 _ _ E2) as [E21|GE]; [| lia].
          assert (EQ : ZHooksD.blk_lookup b0 (DState.d_blocks d2) = ZHooksD.blk_lookup b0 (DState.d_blocks d))
            by (rewrite E2, E21; reflexivity).
          assert (IK : In k LBL2) by (apply (LKe b0 _ k E1); [rewrite EQ; exact E1| exact Lk]).
          rewrite Lk. exact (GZ_BMAP_KEEP _ _ _ _ b0 k HL HL2 NDL2 Lk EQ IK).
        -  
          intros a HF. split; [exact (UE.ue_fp_in_blks gz_defrep gz_infrep m _ p g (LB ++ LBL1) a REP HEAP HF)|].
          destruct (UE.ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st (LB ++ LBL1) m m _ p g a HR REP HEAP HF)
            as (HA & _).
          rewrite UQ. lia.
        - exact FR3.
        - exact DR3.
        - exact PK.
        - exact GR3.
        - exact FSELF.
        - exact SCH2.
        - exact CFG2.
        - lia. }
      apply (KC st2 d2 m2 LBL2 fc2 gr v0 v1 v2 va0 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 FF2).
      + split; [exact ACC2|]. split; [exact REPe|]. split; [exact (UE.ue_in_heap_app _ _ LB LBL2 HEAPe)|].
        split; [rewrite EA3; apply skeof_inv_error; exact INVg|].
        split; [rewrite EA3; apply skeof_lowU; exact LOW|].
        split; [rewrite FPOS, FSK; exact PSK|]. split; [rewrite FPOS, FSK; exact PSB|].
        split; [exact F2S2|]. split; [exact FR2| exact MI2].
      + lia.
      + rewrite FHV. exact HV.
      + rewrite FEOF. exact HEOF.
      + rewrite FAV. exact HAV.
  Qed.
End UngetcSkipEof.
