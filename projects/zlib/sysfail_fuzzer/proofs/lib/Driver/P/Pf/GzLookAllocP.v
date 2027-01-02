(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadCalleeS GzMallocCalleeS GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzBmapLawsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun GzBoundS
  GzRdSFuel GzRunFacts GzErrorRun GzReadRunPf GzRunS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzKeepSeqP ZliftSeqDP GzFpKeepP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadLfrS GzRdErrno GzReadCarS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCstoreP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadPW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCalleeNS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzAvailSegP GzLookSegP GzLookSegGP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateSync InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBmapHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GZ_STR_OUT_RO_lawS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadUiPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RoLitP GzStrKeptRoP GzRoLitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzErrCallSegP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).



Local Lemma glk_hd_of_cells_l :forall (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte),
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsS m p
    (GzLookSegP.glk_hd (gz_have g) (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g) (gz_fd g) pa
       (gz_size g) (gz_want g) ia oa (gz_direct g) (pick (gz_rd g) (gz_junk g) jk) (pick (gz_rd g) (gz_how g) hw)
       (gz_again g) (pick (gz_rd g) (gz_start g) st) (pick (gz_rd g) (gz_eof g) ef) (gz_past g) (gz_level g)
       (gz_strategy g) (pick (negb (gz_rd g)) (gz_reset g) rs) (gz_skip g) (gz_err g) ma pad1 pad2
       (le4 (Z_to_bv 64 (pick (negb (gz_rd g)) (gz_finish g) fn)))).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 HC.
  destruct (GzLoadWalkKitP.pf_rw_cells_firstn psegsS m p _ 26 HC) as [H1 _]. clear HC.
  unfold gz_cells in H1. cbn [firstn] in H1.
  apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m p _ _ H1).
  - unfold GzLookSegP.glk_hd. cbn [cells_wf cell_wf]. rewrite RehostTac.le4_length14.
    repeat split; first [assumption | reflexivity].
  - unfold GzLookSegP.glk_hd. cbn [cells_bytes cbytes]. reflexivity.
Qed.

 
Local Lemma cells_of_glk_hd_l : forall (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte),
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells psegsS m p
    (GzLookSegP.glk_hd (gz_have g) (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g) (gz_fd g) pa
       (gz_size g) (gz_want g) ia oa (gz_direct g) (pick (gz_rd g) (gz_junk g) jk) (pick (gz_rd g) (gz_how g) hw)
       (gz_again g) (pick (gz_rd g) (gz_start g) st) (pick (gz_rd g) (gz_eof g) ef) (gz_past g) (gz_level g)
       (gz_strategy g) (pick (negb (gz_rd g)) (gz_reset g) rs) (gz_skip g) (gz_err g) ma pad1 pad2
       (le4 (Z_to_bv 64 (pick (negb (gz_rd g)) (gz_finish g) fn)))) ->
  rw_cells psegsS m p (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 HC.
  apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m p _ _ HC).
  - unfold gz_cells. cbn [firstn cells_wf cell_wf]. repeat split; first [assumption | reflexivity].
  - unfold gz_cells, GzLookSegP.glk_hd. cbn [firstn cells_bytes cbytes]. reflexivity.
Qed.
Section GzLookAllocP.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variable str_out : Z -> Z -> Prop.
   
  Variables GZLOOK_D GZAVAIL_D D_gzerr TMALLOC_STACK_S FREE_STACK_S IINIT2_STACK_S IINIT2_TICKS_S
            IRESET_STACK_S MEMCPY_STACK_S : Z.
   
  Hypothesis HD_MALLOC : 0 <= TMALLOC_STACK_S /\ 32 + TMALLOC_STACK_S <= GZLOOK_D.
  Hypothesis HD_FREE : 0 <= FREE_STACK_S /\ 32 + FREE_STACK_S <= GZLOOK_D.
  Hypothesis HD_IINIT2 : 0 <= IINIT2_STACK_S /\ 32 + IINIT2_STACK_S <= GZLOOK_D.
  Hypothesis HD_IRESET : 0 <= IRESET_STACK_S /\ 32 + IRESET_STACK_S <= GZLOOK_D.
  Hypothesis HD_MEMCPY : 0 <= MEMCPY_STACK_S /\ 32 + MEMCPY_STACK_S <= GZLOOK_D.
  Hypothesis HD_AVAIL : 0 <= GZAVAIL_D /\ 32 + GZAVAIL_D <= GZLOOK_D.
  Hypothesis HD_GZERR : 0 <= D_gzerr /\ 32 + D_gzerr <= GZLOOK_D.
   
  Hypothesis HD_LOOK64 : 64 <= GZLOOK_D.
  

  Hypothesis HT_IINIT2 : 0 <= IINIT2_TICKS_S <= 1.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsS prelro0S.
  Hypothesis GZ_TLS_BELOW : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrPS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_SHIFT : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RCLIENT_MONO : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrPS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrPS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RHEAP_DISJ : @GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RCLIENT_BLK : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
   
  Hypothesis GZ_INFREP_WR : forall m L pv z s, gz_infrep m L pv z s -> wr_at psegsS m pv 112.
   
  Hypothesis HMALLOC : @GzMallocCalleeS.malloc_spec_zS_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                         sched_fp rauxv_okS RATPS prelro0S AddrPS.f_tramp_malloc TMALLOC_STACK_S.
  Hypothesis HIINIT2 : @GzReadCalleeS.iinit2_gz_spec_zS_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                         sched_fp rauxv_okS RATPS prelro0S bmapS gz_infrep AddrPS.f_inflateInit2_ AddrPS.a_gz_look_1
                         IINIT2_STACK_S IINIT2_TICKS_S.
  Hypothesis HFREE : @GzCloseCalleeS.free_spec_zS_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS RATPS prelro0S bmapS AddrPS.f_free FREE_STACK_S.
  Hypothesis HGERR : @GzOpenS.gz_error_spec_s_stmtD rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep D_gzerr.
   
  Hypothesis GZ_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis GZ_RCLIENT_FRESH : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
   
  Hypothesis GZ_BMAP_HEAD0 : GzBmapHead.GZ_BMAP_HEAD bmapS.
   
  Hypothesis GZ_STR_OUT_RO0 : GZ_STR_OUT_RO_lawS.GZ_STR_OUT_RO str_out.
  Hypothesis GZ_RHEAP_NOT_RO0 : GzRheapRoP.GZ_RHEAP_NOT_RO psegsS RHEAP.
   
  Hypothesis GZ_RHEAP_ALIGN8 : forall (st : PState) (LB : list block) (m : mem) (k : block),
    RHEAP st LB m -> In k LB -> blk_addr k mod 8 = 0.
  

  Hypothesis GZ_BMAP_INJ : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x y : N) (k : block),
    lbl_relS bl LBL -> List.NoDup (map fst bl) -> List.NoDup (map blk_id LBL) ->
    bmapS bl LBL x = Some k -> bmapS bl LBL y = Some k -> x = y.
  Hypothesis GZ_LBL_NAMED0 : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
   
  Hypothesis GZ_RHEAP_WR : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GzCallP.gz_in_blks LB a -> wview psegsS m (wa a) <> None.

  

  Definition look1_alloc_stmtP : Prop :=
    forall (p SP lo B : Z) (r1 r8 r9 gp tp : word) (LB : list block) (g0 : gzst)
      (m0 : mem) (st0 : PState) (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 : list block)
      (F0 : bvmap 5 word) (fc0 : bv 32)
      (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 : word)
      (k : bool * gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (Z * gzst))
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop),
    0 < p -> p + 248 <= ATOP -> ATOP <= SP + -32 -> SP < 2 ^ 64 ->
     
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      GZLOOK_D GzReadP.GZLOOK_TICKS_S m0 st0 d0 LB LBL0 r1 (Z_to_bv 64 SP) tp fc0 lo B ->
    GzReadP.rep psegsS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d0) LBL0) p g0 ->
    gz_in_heap (bmapS (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0) ->
    GzReadM.gz_rhinv g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_wq g0 -> GzReadRun.gz_ui g0 -> GzReadRun.gz_rdWB g0 ->
    gz_how g0 = LOOK -> gz_size g0 = 0 -> gz_have g0 = 0 ->
    GzBoundS.gz_lowU g0 -> GzBoundS.gz_sum g0 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
    GzReadPW2.rd_f2s g0 d0 ->
    (forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
     
    (forall g' gh, k (false, g') (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((-1, g'), gh)) ->
     
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k (true, g1))) ->
    (forall g1 gh, GzReadRunPf.ilt g1 -> 0 < gz_size g1 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
       exists b gh2, k (true, g1) (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                     /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
     
    (forall (v : Z) (g3 : gzst) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st3 : PState) (m3 : mem)
            (LBL3 : list block) (F3 : bvmap 5 word) (fc3 : bv 32)
            (w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
       GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         (Z_to_bv 64 SP) tp LB LBL0
         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m3 LBL3 fc3 B ->
       GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3 -> GzKeepSeqP.gz_oldkeep d0 d3 ->
       @GzReadPW2.rd_hpostW2 psegsS gz_defrep gz_infrep _ snd p (v, g3) m3 (bmapS (DState.d_blocks d3) LBL3) ->
       GzReadPW2.blk_mkeep g0 g3 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d3) LBL3) ->
       GzReadRun.gz_msgok g3 -> GzReadRun.gz_rdWB g3 ->
       gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g3 (LB ++ LBL3) ->
       GzReadPW2.rd_f2s g3 d3 ->
       QP ((v, g3), d3) st3
         (MS (mkR r1 (Z_to_bv 64 SP) gp tp w5 w6 w7 r8 r9 (Z_to_bv 64 v) w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8
                  s9 s10 s11 w28 w29 w30 w31) F3 (ret_pc r1) fc3 None m3 (seg_rom psegsS))) ->
     
    (forall (j : list byte) (m0' : mem) (g1 : gzst) (d1 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st1 : PState)
            (m1 : mem) (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32)
            (w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
        
       munch [(SP + -32, SP)] m0 m0' -> wmono psegsS m0 m0' -> mem_inv psegsS m0' ->
       rw_cells psegsS m0' (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
        
       GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         (Z_to_bv 64 (SP + -32)) tp LB LBL0
         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st1 d1 m1 LBL1 fc1 B ->
       GzCallP.gz_lkeep bmapS d0 d1 LBL0 LBL1 -> GzKeepSeqP.gz_oldkeep d0 d1 ->
       GzReadPW2.blk_mkeep g0 g1 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d1) LBL1) ->
       (forall b, In b (gz_blks g1) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
       incl (gz_blks g0) (gz_blks g1) ->
        
       (forall b k a, In b (gz_blks g1) -> ~ In b (gz_blks g0) -> bmapS (DState.d_blocks d1) LBL1 b = Some k ->
          blk_addr k <= a < blk_addr k + blk_size k -> ~ GzCallP.gz_in_blks (LB ++ LBL0) a) ->
       DState.d_alloc_n d0 <= DState.d_alloc_n d1 ->
        
       GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
         (GZLOOK_D - 32) 1 m1 st1 d1 LB LBL1 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 (SP + -32)) tp fc1 lo B ->
        
       GzReadP.rep psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
       gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
       GzReadM.gz_rhinv g1 -> GzReadRun.gz_msgok g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 -> GzReadRun.gz_rdWB g1 ->
       gz_how g1 = LOOK -> 0 < gz_size g1 -> gz_have g1 = 0 ->
       gz_pos g1 = gz_pos g0 -> gz_skip g1 = gz_skip g0 ->
       GzBoundS.gz_lowU g1 -> GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
       GzReadPW2.rd_f2s g1 d1 ->
        
       rw_cells psegsS m1 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
       implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (true, g1)) d1) st1 QP
         (MS (mkR w1 (Z_to_bv 64 (SP + -32)) gp tp w5 w6 w7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) w10 w11 w12 w13 w14 w15
                  w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31)
             F1 (Z_to_bv 64 GzLookSegP.PC_GLK_TST) fc1 None m1 (seg_rom psegsS))) ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                   (fun hk => ZIface.sbind (GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g0) (fun r => k r hk)) d0)
      st0 QP
      (MS (mkR r1 (Z_to_bv 64 SP) gp tp v5 v6 v7 r8 r9 (Z_to_bv 64 p) v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 v28 v29 v30 v31)
          F0 (Z_to_bv 64 GzLookSegP.GZ_LOOK) fc0 None m0 (seg_rom psegsS)).
  Local Lemma ulit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
  Proof. intros z Hz. rewrite unsigned_lit by lia. reflexivity. Qed.

  Local Lemma callee_seq_keU : forall (segs : list Segment) {A B : Type}
    (m1 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (m2 : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B)
    (n : A -> Z) (NB : Z) (jj : Z) (own : list N) (R : A -> list N -> Prop)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState)
    (Q1 : A * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop)
    (Q : B * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop) (ms : machine_state),
  GzRunFacts.gz_runLd n jj ZHooksD.G0 m1 own R ->
  (forall a, n a <= NB) ->
  (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a)) ->
  (forall a kept gh, R a kept -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
     exists b gh2, m2 a (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                   /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup own -> incl own (map fst (DState.d_blocks d)) -> List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + NB <= 2^32 ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1 (gh1 : ZHooksS.zgS),
     m1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (a, gh1) ->
     DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
     DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
     R a (GzRunS.gz_kept own es) -> GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= n a ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     Q1 (a, d1) st1 ms1 ->
     implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a) d1) st1 Q ms1) ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d)
    st Q ms.
Proof.
  intros segs A B m1 m2 n NB jj own R d st Q1 Q ms RUN HNB LFR TOT SW NDO INC ND LT T0 TR Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (RUN (ZHooksS.gs0 d) SW0) as (a1 & gh1 & es & Erun & Elog & Esch & Ecfg & EOK & Etk & Ent & _ & _ & SW1 & HR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free segs _ ZHooksD.G0 m1 NB d own st Q1 ms a1 gh1 es Erun
                ltac:(rewrite Elog; cbn [ZHooksS.gs0 ZHooksS.gs_log]; apply app_nil_r)
                EOK ltac:(pose proof (HNB a1); lia) NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [u1 sch1 cfg1 y1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EOK.
  subst sch1 cfg1.
  destruct (TOT a1 _ (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 []) HR SW1) as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [u2 sch2 cfg2 y2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, m2 a1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS u2 (DState.d_sched32 d) (DState.d_cfg d) y2 e2 (l2 ++ l))).
  { intros l. exact (LFR a1 _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free segs _ _ ZHooksD.G0 m1 m2 d a1 u1 y1 e1 l1 a2 u2 y2 e2 l2 st _ Q ms
           Erun E2l Hi').
  intros d1 st1 ms1 [HQ1 OKP] Ean Esc1 Ecf1 Edt _.
  apply (HC a1 es d1 st1 ms1 (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 l1) Erun
           ltac:(rewrite Edt; reflexivity) ltac:(rewrite Edt; reflexivity) HR EOK Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact OKP.
  - exact HQ1.
Qed.


   
  Local Lemma cells_field : forall m A cs n, rw_cells psegsS m A cs ->
  rw_cells psegsS m (A + Z.of_nat (cells_size (firstn n cs))) (firstn 1 (skipn n cs)).
Proof.
  intros m A cs n H. rewrite <- (firstn_skipn n cs) in H.
  destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m A _ _ H) as [_ H2].
  rewrite <- (firstn_skipn 1 (skipn n cs)) in H2.
  destruct (GzLoadWalkKitP.pf_rw_cells_split2 psegsS m _ _ _ H2) as [H3 _]. exact H3.
Qed.

  Local Lemma cpre_weaken : forall (D T D' T' : Z) (m : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (ra ra' sp tp : word) (fc : bv 32)
      (lo B : Z),
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m st d LB LBL
      ra sp tp fc lo B ->
    D' <= D -> T' <= T -> bv_unsigned ra' mod 2 = 0 ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D' T' m st d LB LBL
      ra' sp tp fc lo B.
  Proof using.
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre.
    intros D T D' T' m st d LB LBL ra ra' sp tp fc lo B
      [(HRH & HLR & HND & HRA & HSPB & HSYS & HERR & HSCH & HATOP & HBRK)
       (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)] HD HT Hra'.
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct HSYS as (HSC & HSTK & HLO & HMI & HWIN & HTP164). destruct HERR as (HEC & HEW1 & HEW2).
    split.
    - refine (conj HRH (conj HLR (conj HND (conj HRA (conj HSPB (conj (conj HSC (conj HSTK (conj _ (conj HMI
               (conj _ HTP164))))) (conj (conj HEC (conj _ HEW2)) (conj HSCH (conj HATOP HBRK))))))))); lia.
    - refine (conj HTP (conj HSP16 (conj Hra' (conj HFRM (conj HB47 (conj HPRE (conj HLOC (conj HS32 (conj HAN0
               (conj _ (conj HCFG HIDS))))))))))); lia.
  Qed.


   
  Local Definition tot {A : Type} (x : ZIface.SM ZHooksS.zgS A) : Prop :=
    forall gh, SysState.sys_wf (ZHooksS.gs_sys gh) ->
      exists a gh', x gh = Prog.MRet (a, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
                    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh /\ SysState.sys_wf (ZHooksS.gs_sys gh').

  Local Lemma tot_ret : forall {A : Type} (a : A), tot (ZIface.sret a).
  Proof. intros A a gh SW. exists a, gh. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity | exact SW]. Qed.

  Local Lemma tot_bind : forall {A B : Type} (x : ZIface.SM ZHooksS.zgS A) (f : A -> ZIface.SM ZHooksS.zgS B),
    tot x -> (forall a, tot (f a)) -> tot (ZIface.sbind x f).
  Proof.
    intros A B x f Hx Hf gh SW. destruct (Hx gh SW) as (a & gh1 & E1 & S1 & C1 & W1).
    destruct (Hf a gh1 W1) as (b & gh2 & E2 & S2 & C2 & W2). exists b, gh2.
    unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd]. split; [exact E2|].
    split; [congruence|]. split; [congruence | exact W2].
  Qed.

  Local Lemma tot_of_runL : forall {A : Type} n jj (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R,
    GzRunFacts.gz_runL n jj ZHooksD.G0 m own R -> tot (m (ZHooksS.hooksS ZHooksD.G0)).
  Proof.
    intros A n jj m own R H gh SW. destruct (H gh SW) as (a & gh' & es & E & _ & S & C & _ & _ & _ & _ & _ & W & _).
    exists a, gh'. exact (conj E (conj S (conj C W))).
  Qed.

  Local Lemma tot_malloc : forall n, 1 <= n <= 8388640 -> tot (ZHooksS.gh_malloc (ZHooksS.hooksS ZHooksD.G0) n).
  Proof.
    intros n Hn. apply (tot_of_runL 1 1 (fun hk => ZHooksS.gh_malloc hk n) [] (fun _ _ => True)).
    apply GzRunFacts.gz_runL_malloc; [intros b; apply GzReadRunPf.req_ok_le; exact Hn | exact I | intros t; exact I].
  Qed.

  Local Lemma tot_free : forall b, tot (ZHooksS.gh_free (ZHooksS.hooksS ZHooksD.G0) b).
  Proof.
    intros b. apply (tot_of_runL 0 0 (fun hk => ZHooksS.gh_free hk b) [b] (fun _ _ => True)).
    apply GzRunFacts.gz_runL_free; [left; reflexivity | exact I].
  Qed.

  Local Lemma tot_free_opt : forall b, tot (GzReadM.gz_free_opt (ZHooksS.hooksS ZHooksD.G0) b).
  Proof. intros [b|]; [apply tot_free | apply tot_ret]. Qed.

  Local Lemma tot_error_mem : forall g msg, GzReadRun.gz_msgok g ->
    tot (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g ZIface.Z_MEM_ERROR msg).
  Proof.
    intros g msg MO. eapply (tot_of_runL 0 0 (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR msg) (gz_blks g)).
    apply GzWriteRunPf.gz_error_mem_runL; [exact MO | apply Permutation_refl].
  Qed.

  Local Lemma tot_init2 : forall zc wb,
    tot (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) zc wb).
  Proof.
    intros zc wb. eapply (tot_of_runL 1 1 (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) zc wb) []).
    apply GzReadRunPf.init2_runL.
  Qed.

   
  Local Lemma sbind_assoc_ret : forall {A B C : Type} (m : ZIface.SM ZHooksS.zgS A) (f : A -> ZIface.SM ZHooksS.zgS B)
      (g : B -> ZIface.SM ZHooksS.zgS C) (s : ZHooksS.zgS) (a : A) (s1 : ZHooksS.zgS),
    m s = Prog.MRet (a, s1) ->
    ZIface.sbind (ZIface.sbind m f) g s = ZIface.sbind m (fun a => ZIface.sbind (f a) g) s.
  Proof.
    intros A B C m f g s a s1 E. unfold ZIface.sbind. rewrite E. reflexivity.
  Qed.

   
  Local Lemma malloc_ret : forall n s, exists r s1, ZHooksS.gh_malloc (ZHooksS.hooksS ZHooksD.G0) n s = Prog.MRet (r, s1).
  Proof.
    intros n s. rewrite GzRunFacts.hooksS_malloc_eq. unfold ZHooksS.tramp_alloc. cbv zeta.
    match goal with |- context [if ?c then _ else _] => destruct c end; eexists; eexists; reflexivity.
  Qed.

   
  Local Definition la_cases (g : gzst) (ri ro : option (Prog.blk * (Z -> Z))) (hk : ZHooksS.gzhooks ZHooksS.zgS)
      : ZIface.SM ZHooksS.zgS (bool * gzst) :=
    let w := gz_want g in
    let w2 := (2 * w) mod 4294967296 in
    match ri, ro with
    | Some (bi, fi), Some (bo, fo) =>
        let g1 := gz_set_avail_in 0 (gz_set_next_in (GpAt 0)
                    (gz_set_size w (gz_set_out (Some (bo, GzReadM.init_bytes fo w2))
                                     (gz_set_in (Some (bi, GzReadM.init_bytes fi w)) g)))) in
        ZIface.sbind (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) (ZIface.mkZCall [] 0 ZIface.zstrm0) 31)
          (fun r => let '(ost, zr) := r in
             match ost with
             | Some st => ZIface.sret (true, gz_set_strm (GzInf (ZIface.zr_strm zr) st) g1)
             | None =>
                 ZIface.sbind (ZHooksS.gh_free hk bo) (fun _ =>
                 ZIface.sbind (ZHooksS.gh_free hk bi) (fun _ =>
                 ZIface.sbind (GzErrorS.gz_error_h hk (gz_set_size 0 (gz_set_out None (gz_set_in None g1)))
                                 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                   (fun g2 => ZIface.sret (false, g2))))
             end)
    | _, _ =>
        ZIface.sbind (GzReadM.gz_free_opt hk (option_map fst ro)) (fun _ =>
        ZIface.sbind (GzReadM.gz_free_opt hk (option_map fst ri)) (fun _ =>
        ZIface.sbind (GzErrorS.gz_error_h hk (gz_set_out None (gz_set_in None g)) ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
          (fun g2 => ZIface.sret (false, g2))))
    end.

   
  Local Lemma la_split1 : forall (g : gzst) (k : bool * gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (Z * gzst))
      (s : ZHooksS.zgS), gz_size g = 0 ->
    ZIface.sbind (GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g)
      (fun r => k r (ZHooksS.hooksS ZHooksD.G0)) s
    = ZIface.sbind (ZHooksS.gh_malloc (ZHooksS.hooksS ZHooksD.G0) (gz_want g))
        (fun ri => ZIface.sbind (ZIface.sbind (ZHooksS.gh_malloc (ZHooksS.hooksS ZHooksD.G0)
                                                ((2 * gz_want g) mod 4294967296))
                                   (fun ro => la_cases g ri ro (ZHooksS.hooksS ZHooksD.G0)))
                     (fun r => k r (ZHooksS.hooksS ZHooksD.G0))) s.
  Proof.
    intros g k s S0. unfold GzReadM.gz_look_alloc. rewrite S0. cbn [Z.eqb negb].
    destruct (malloc_ret (gz_want g) s) as (r & s1 & E).
    rewrite (sbind_assoc_ret _ _ _ s r s1 E). reflexivity.
  Qed.

   
  Local Lemma la_split0 : forall (g : gzst) (s : ZHooksS.zgS), gz_size g = 0 ->
    GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g s
    = ZIface.sbind (ZHooksS.gh_malloc (ZHooksS.hooksS ZHooksD.G0) (gz_want g))
        (fun ri => ZIface.sbind (ZHooksS.gh_malloc (ZHooksS.hooksS ZHooksD.G0) ((2 * gz_want g) mod 4294967296))
                     (fun ro => la_cases g ri ro (ZHooksS.hooksS ZHooksD.G0))) s.
  Proof. intros g s S0. unfold GzReadM.gz_look_alloc. rewrite S0. cbn [Z.eqb negb]. reflexivity. Qed.


   
  Local Lemma fp_in_blks : forall L p g (LBx : list block) a, gz_in_heap L g LBx -> blk_is L (gz_self g) p 248 ->
  gzfp L p g a -> GzCallP.gz_in_blks LBx a.
Proof.
  intros L p g LBx a (_ & HIN & _) (k & Hk & Ha & Hs) [H | (b & k' & Ib & _ & Lb & R)].
  - destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Ik0).
    rewrite Hk in Hk0. injection Hk0 as <-. exists k. split; [exact Ik0 | lia].
  - destruct (HIN b Ib) as (k0 & Hk0 & Ik0). rewrite Lb in Hk0. injection Hk0 as <-. exists k'. exact (conj Ik0 R).
Qed.
  Local Lemma in_heap_app : forall L g (LB LBL : list block), gz_in_heap L g LBL -> gz_in_heap L g (LB ++ LBL).
Proof.
  intros L g LB LBL (N0 & HIN & U). split; [exact N0 | split; [| exact U]].
  intros b Hb. destruct (HIN b Hb) as (k & Hk & Ik). exists k. split; [exact Hk | apply in_or_app; right; exact Ik].
Qed.


  Local Lemma mg_weak : forall (P P' : Z -> Prop) m m', DrvAgree.magree psegsS P m m' -> (forall a, P' a -> P a) ->
    DrvAgree.magree psegsS P' m m'.
  Proof using. intros P P' m m' MG HP a Ha Hp. exact (MG a Ha (HP a Hp)). Qed.

   
  Local Lemma cpost_mono : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m
      st' d' m' LBL' fc' B ->
    (forall a, X a -> X' a) ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X' lo m
      st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_WEAKEN.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RX & RH & LR & RP & SC & EC & SR & KP) & XP) HX.
    refine (conj (conj MI (conj ST (conj RX (conj RH (conj LR (conj _ (conj SC (conj EC (conj SR _))))))))) XP).
    - apply (GZ_RPRES_WEAKEN (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp) (bv_unsigned sp) _ _ m m' RP (Z.le_refl _)
               (fun b H => H)).
      intros a [H | H]; [left; exact (HX a H) | right; exact H].
    - intros k Hk. destruct (KP k Hk) as [H | H]; [left; exact H | right; intros a Ha; exact (HX a (H a Ha))].
  Qed.


   
  Local Lemma cpost_trans : forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X1 X2 : Z -> Prop) (lo B : Z)
      (m m1 m2 : mem) (st1 st2 : PState) (d1 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (fc1 fc2 : bv 32),
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X1 lo m
      st1 d1 m1 LBL1 fc1 B ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL1 X2 lo m1
      st2 d2 m2 LBL2 fc2 B ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
      (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST.
    intros sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 (DP1 & XP1 & ND1 & ID1) (DP2 & XP2 & ND2 & ID2).
    refine (conj _ (conj XP2 (conj ND2 ID2))).
    apply (GzDpostSeqP.gz_dpost_trans psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 DP1 DP2).
    destruct DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1). exact KP1.
  Qed.

   
  Local Lemma cells_kept_call : forall (LBx : list block) (sp : Z) (X : Z -> Prop) (m m' : mem) (st : PState) (A : Z)
      (cs : list cell),
    RHEAP st LBx m ->
    rpresS LBx sp (fun a => X a \/ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a) m m' ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks LBx a /\ ~ X a) ->
    rw_cells psegsS m A cs -> rw_cells psegsS m' A cs.
  Proof using GZ_RPRES_CLIENT GZ_RCLIENT_BLK GZ_HEAP_APART_XSYS.
    intros LBx sp X m m' st A cs HR RP HIN C.
    assert (MG : DrvAgree.magree psegsS (fun a => A <= a < A + Z.of_nat (cells_size cs)) m m').
    { intros a Ha Hpa. destruct (HIN a Hpa) as (IB & NX).
      apply (GZ_RPRES_CLIENT LBx sp _ m m' a RP Ha); [apply GZ_RCLIENT_BLK; exact IB |].
      intros [Hx | Hx]; [exact (NX Hx) | exact (GZ_HEAP_APART_XSYS st LBx m a HR IB Hx)]. }
    apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ MG C). intros a Ha. exact Ha.
  Qed.


  Local Lemma cells_munch_below : forall m m' A cs q h, rw_cells psegsS m A cs -> munch [(q, h)] m m' -> wmono psegsS m m' ->
  A + Z.of_nat (cells_size cs) <= q -> rw_cells psegsS m' A cs.
Proof.
  intros m m' A cs q h C MU WM HA.
  apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ (DrvAgree.magree_of_munch psegsS _ m m' MU WM) C).
  intros a Ha. cbn [Frame.outside]. split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I].
Qed.

  Local Lemma cells_munch_above : forall m m' A cs q h, rw_cells psegsS m A cs -> munch [(q, h)] m m' -> wmono psegsS m m' ->
    h <= A -> rw_cells psegsS m' A cs.
  Proof.
    intros m m' A cs q h C MU WM HA.
    apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ (DrvAgree.magree_of_munch psegsS _ m m' MU WM) C).
    intros a Ha. cbn [Frame.outside]. split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I].
  Qed.

   
  Local Lemma la_cases_lf : forall g ri ro, GzReadLfrS.lf (la_cases g ri ro (ZHooksS.hooksS ZHooksD.G0)).
  Proof.
    intros g [[bi fi]|] [[bo fo]|]; unfold la_cases; cbv zeta;
      repeat first [ apply GzReadLfrS.init2_lf | apply GzReadLfrS.error_h_lf | apply GzReadLfrS.free_opt_lf
                   | apply GzReadLfrS.lf_free | apply GzReadLfrS.lf_ret | apply GzReadLfrS.lf_bind
                   | intros [[st|] zr] | intros ].
  Qed.

  Local Lemma la_cases_tot : forall g ri ro, GzReadRun.gz_msgok g -> tot (la_cases g ri ro (ZHooksS.hooksS ZHooksD.G0)).
  Proof.
    intros g [[bi fi]|] [[bo fo]|] MO; unfold la_cases; cbv zeta;
      repeat first [ apply tot_init2 | apply tot_error_mem; unfold GzReadRun.gz_msgok in *; cbn; exact MO
                   | apply tot_free_opt | apply tot_free | apply tot_ret | apply tot_bind
                   | intros [[st|] zr] | intros ].
  Qed.

   
  Local Lemma zliftS_run_eqP : forall {A} (m m' : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState) Q ms,
    m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
  Proof.
    intros A m m' d st Q ms E H. unfold ZHooksS.zliftS in *.
    apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
  Qed.

   

  Local Lemma lkeep_transS : forall (d d1 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL LBL1 LBL2 : list block),
    GzCallP.gz_lkeep bmapS d d1 LBL LBL1 -> GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 -> GzKeepSeqP.gz_oldkeep d1 d2 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 ->
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> List.NoDup (map blk_id LBL1) ->
    GzCallP.gz_lkeep bmapS d d2 LBL LBL2.
  Proof using GZ_BMAP_KEEP.
    intros d d1 d2 LBL LBL1 LBL2 K1 K2 OK LT TM R R1 ND1 x e k L0 L2 M0.
    assert (Xlt : Z.of_N x < DState.d_alloc_n d1).
    { pose proof (GzKeepSeqP.lookup_some_mem_k _ x e L0) as Hm. rewrite Forall_forall in LT.
      pose proof (LT _ Hm) as H. cbn in H. lia. }
    pose proof (OK x e Xlt L2) as L1.
    pose proof (K1 x e k L0 L1 M0) as I1.
    assert (M1 : bmapS (DState.d_blocks d1) LBL1 x = Some k).
    { apply (GZ_BMAP_KEEP (DState.d_blocks d) LBL (DState.d_blocks d1) LBL1 x k R R1 ND1 M0); [| exact I1].
      rewrite L0, L1. reflexivity. }
    exact (K2 x e k L1 L2 M1).
  Qed.

   
  Local Lemma frame_kept : forall (LB LBL : list block) (SP : Z) (X : Z -> Prop) (m m' : mem) (cs : list cell) (st : PState),
    RHEAP st (LB ++ LBL) m -> ATOP <= SP + -32 -> SP <= 2 ^ 64 ->
    rpresS (LB ++ LBL) (SP + -32) X m m' ->
    (forall a, SP + -32 <= a < SP -> ~ X a) ->
    Z.of_nat (cells_size cs) = 32 ->
    rw_cells psegsS m (SP + -32) cs -> rw_cells psegsS m' (SP + -32) cs.
  Proof using GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE.
    intros LB LBL SP X m m' cs st HR HA HS RP HX HC C.
    assert (MG : DrvAgree.magree psegsS (fun a => SP + -32 <= a < SP) m m').
    { intros a Ha Hpa.
      apply (GZ_RPRES_CLIENT (LB ++ LBL) (SP + -32) X m m' a RP Ha); [apply GZ_RCLIENT_ABOVE; lia | exact (HX a Hpa)]. }
    apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ MG C). intros a Ha. lia.
  Qed.

  Local Lemma gzfp_below : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : gzst) a,
    RHEAP st LB m -> gz_in_heap L g LB -> p + 248 <= ATOP -> gzfp L p g a -> a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st LB m L p g a HR (_ & HIN & _) HPB [H | (b & k & Hb & _ & Hk & H)]; [lia|].
    destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
    pose proof (GZ_RHEAP_BELOW st LB m k HR Hin) as (_ & _ & HB). lia.
  Qed.

   
  Local Lemma blks_disj : forall (st : PState) (LBx : list block) (m : mem) (L : N -> option block) (g : gzst) b1 b2 k1 k2,
    RHEAP st LBx m -> gz_in_heap L g LBx -> In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 ->
    L b1 = Some k1 -> L b2 = Some k2 ->
    blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1.
  Proof using GZ_RHEAP_DISJ.
    intros st LBx m L g b1 b2 k1 k2 HR (_ & HIN & UN) I1 I2 NE E1 E2.
    destruct (HIN b1 I1) as (k1' & E1' & IK1). rewrite E1 in E1'. injection E1' as <-.
    destruct (HIN b2 I2) as (k2' & E2' & IK2). rewrite E2 in E2'. injection E2' as <-.
    apply (GZ_RHEAP_DISJ st LBx m k1 k2 HR IK1 IK2).
    intros EI. exact (NE (UN b1 b2 k1 k2 I1 I2 E1 E2 EI)).
  Qed.

   
  Local Lemma cb64_words : forall (segs : list Segment) (m : mem) (A : Z) (r : list byte),
    length r = 64%nat -> rw_cells segs m A [CB 64 r] ->
    rw_cells segs m A [C8 (Z_to_bv 64 (bytes_le_to_Z (firstn 8 r)));
                       C8 (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 8 r))));
                       C8 (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 16 r))));
                       C8 (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 24 r))));
                       C8 (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 32 r))));
                       CB 24 (skipn 40 r)].
  Proof using.
    intros segs m A r L H.
    apply (GzLoadWalkKitP.pf_rw_cells_rebytes segs m A _ _ H).
    - cbn [cells_wf cell_wf]. rewrite length_skipn, L. repeat split; first [exact I | reflexivity].
    - cbn [cells_bytes].
      rewrite !GzLoadWalkKitP.pf_c8_bytes by (rewrite ?length_firstn, ?length_skipn, L; reflexivity).
      cbn [cbytes]. rewrite ?app_nil_r.
      clear H. do 64 (destruct r as [|? r]; [discriminate L|]).
      destruct r as [|? r]; [reflexivity | exfalso; cbn [length] in L; lia].
  Qed.

   
  Local Lemma init2_strm_cells : forall (segs : list Segment) (m : mem) (A ti no ao to : Z) (zp1 zp2 : list byte)
      (zm zst : word) (zr : list byte),
    length zp1 = 4%nat -> length zp2 = 4%nat -> length zr = 24%nat ->
    rw_cells segs m A (RehostTac.zs_head 0 0 ti no ao to zp1 zp2) ->
    rw_cells segs m (A + 48) [C8 zm; C8 zst; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 zr] ->
    rw_cells segs m A [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                       CB 52 (zp1 ++ cbytes (C8 (Z_to_bv 64 ti)) ++ cbytes (C8 (Z_to_bv 64 no)) ++ cbytes (C4 (Z_to_bv 64 ao))
                              ++ zp2 ++ cbytes (C8 (Z_to_bv 64 to)) ++ cbytes (C8 zm) ++ cbytes (C8 zst));
                       C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 zr].
  Proof using.
    intros segs m A ti no ao to zp1 zp2 zm zst zr L1 L2 L3 Z1 Z2.
    assert (H : rw_cells segs m A (RehostTac.zs_head 0 0 ti no ao to zp1 zp2
                                   ++ [C8 zm; C8 zst; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 zr])).
    { apply (GzLoadWalkKitP.pf_rw_cells_join2 segs); [exact Z1 |]. unfold RehostTac.zs_head. cbn [cells_size csize].
      exact Z2. }
    apply (GzLoadWalkKitP.pf_rw_cells_rebytes segs m A _ _ H).
    - cbn [cells_wf cell_wf]. rewrite !length_app, L1, L2.
      rewrite !cbytes_length by exact I. cbn [csize]. repeat split; first [exact I | reflexivity | lia].
    - unfold RehostTac.zs_head. cbn [app cells_bytes]. rewrite <- !app_assoc. reflexivity.
  Qed.
   
  Local Lemma nodup_app_r : forall {A : Type} (l l' : list A), List.NoDup (l ++ l') -> List.NoDup l'.
  Proof using.
    intros A l l' H. revert H. induction l as [|x l IH]; intros H; [exact H |]. cbn [app] in H.
    apply List.NoDup_cons_iff in H. exact (IH (proj2 H)).
  Qed.

  Local Lemma nodup_app_in2 : forall {A : Type} (l l' : list A) (x : A), List.NoDup (l ++ l') -> In x l -> In x l' -> False.
  Proof using.
    intros A l l' x H Hl Hl'. revert H Hl. induction l as [|y l IH]; intros H Hl; [destruct Hl |]. cbn [app] in H.
    apply List.NoDup_cons_iff in H. destruct H as (NI & H).
    destruct Hl as [<- | Hl]; [apply NI; apply in_or_app; right; exact Hl' | exact (IH H Hl)].
  Qed.

  Local Lemma nodup_app_disj : forall {A : Type} (l l' : list A), List.NoDup l -> List.NoDup l' ->
    (forall a, In a l -> ~ In a l') -> List.NoDup (l ++ l').
  Proof using.
    intros A l l' H1 H2 HD. revert HD. induction H1 as [|x l Hx H1 IH]; intros HD; [exact H2 |]. cbn [app]. constructor.
    - intros Hin. apply in_app_or in Hin.
      destruct Hin as [Hin | Hin]; [exact (Hx Hin) | exact (HD x (or_introl eq_refl) Hin)].
    - apply IH. intros a Ha. apply HD. right. exact Ha.
  Qed.

  Local Lemma nodup_map_eq : forall {A B : Type} (f : A -> B) (l : list A) (x y : A),
    List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
  Proof using.
    intros A B f l x y H Ix Iy E. revert H Ix Iy. induction l as [|a l IH]; intros H Ix Iy; [destruct Ix |].
    cbn [map] in H. apply List.NoDup_cons_iff in H. destruct H as (NI & H).
    destruct Ix as [Ex | Ix]; destruct Iy as [Ey | Iy].
    - rewrite <- Ex, <- Ey. reflexivity.
    - exfalso. apply NI. subst a. rewrite E. apply in_map. exact Iy.
    - exfalso. apply NI. subst a. rewrite <- E. apply in_map. exact Ix.
    - exact (IH H Ix Iy).
  Qed.

   
  Local Lemma le4_of_bytes : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (bytes_le_to_Z bs)) = bs.
  Proof using.
    intros bs Hl. unfold le4.
    pose proof (GzDpostSeqP.gzpn_bytes_le_bound bs) as Hbd. rewrite Hl in Hbd. change (8 * Z.of_nat 4) with 32 in Hbd.
    rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?x) with (x mod 2 ^ 64). rewrite Z.mod_small by lia.
    pose proof (GzDpostSeqP.gzpn_le_bytes_inv bs) as E. rewrite Hl in E. exact E.
  Qed.

   
  Local Lemma wr_at_cellsP : forall (m : mem) a n, wr_at psegsS m a n -> 0 <= n ->
    exists jw, rw_cells psegsS m a [CB (Z.to_nat n) jw].
  Proof using.
    intros m a n (W0 & W1 & W) N0.
    set (f := fun i : nat => match mrd psegsS m (wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
    exists (map f (seq 0 (Z.to_nat n))).
    assert (LJ : length (map f (seq 0 (Z.to_nat n))) = Z.to_nat n) by (rewrite length_map, length_seq; reflexivity).
    split; [split |].
    - cbn [cells_wf cell_wf]. split; [exact LJ | exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact W0 |]. split; [rewrite LJ; lia |].
      intros i Hi. rewrite LJ in Hi.
      assert (E : nth_error (seq 0 (Z.to_nat n)) i = Some i).
      { rewrite (nth_error_nth' _ O) by (rewrite length_seq; exact Hi). rewrite seq_nth by exact Hi. reflexivity. }
      rewrite nth_error_map, E. cbn [option_map]. unfold f.
      destruct (mrd psegsS m (wa (a + Z.of_nat i))) eqn:EM; [reflexivity |].
      exfalso. apply (GzReadFrameP.grf_wv_mrd m (wa (a + Z.of_nat i))); [apply W; lia | exact EM].
    - cbn [cells_size csize]. replace (Z.of_nat (Z.to_nat n + 0)) with n by lia.
      split; [exact W0 | split; [exact W1 | exact W]].
  Qed.

   
  Local Lemma window_cells : forall (m : mem) (A : Z) (jw : list byte), length jw = 100%nat ->
    rw_cells psegsS m A [CB 100 jw] ->
    rw_cells psegsS m A [CB 12 (firstn 12 jw); C8 (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 12 jw))));
                         C4 (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 20 jw)))); CB 76 (skipn 24 jw)].
  Proof using.
    intros m A jw L C. apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m A _ _ C).
    - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn, L. repeat split; first [exact I | reflexivity].
    - cbn [cells_bytes]. rewrite GzLoadWalkKitP.pf_c8_bytes by (rewrite length_firstn, length_skipn, L; reflexivity).
      cbn [cbytes]. rewrite le4_of_bytes by (rewrite length_firstn, length_skipn, L; reflexivity).
      rewrite !app_nil_r.
      replace (skipn 24 jw) with (skipn 4 (skipn 20 jw)) by (rewrite skipn_skipn; reflexivity).
      rewrite firstn_skipn.
      replace (skipn 20 jw) with (skipn 8 (skipn 12 jw)) by (rewrite skipn_skipn; reflexivity).
      rewrite firstn_skipn. apply firstn_skipn.
  Qed.

   
  Local Lemma cells_munch_nil : forall m m' A cs, rw_cells psegsS m A cs -> munch [] m m' -> wmono psegsS m m' ->
    rw_cells psegsS m' A cs.
  Proof using.
    intros m m' A cs C MU WM.
    apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ (DrvAgree.magree_of_munch psegsS _ m m' MU WM) C).
    intros a Ha. cbn [Frame.outside]. exact I.
  Qed.

   
  Local Lemma magree_call : forall (LBx : list block) (sp : Z) (X P : Z -> Prop) (m m' : mem) (st : PState),
    RHEAP st LBx m ->
    rpresS LBx sp (fun a => X a \/ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a) m m' ->
    (forall a, P a -> GzCallP.gz_in_blks LBx a /\ ~ X a) ->
    DrvAgree.magree psegsS P m m'.
  Proof using GZ_RPRES_CLIENT GZ_RCLIENT_BLK GZ_HEAP_APART_XSYS.
    intros LBx sp X P m m' st HR RP HIN a Ha Hpa. destruct (HIN a Hpa) as (IB & NX).
    apply (GZ_RPRES_CLIENT LBx sp _ m m' a RP Ha); [apply GZ_RCLIENT_BLK; exact IB |].
    intros [Hx | Hx]; [exact (NX Hx) | exact (GZ_HEAP_APART_XSYS st LBx m a HR IB Hx)].
  Qed.

   
  Local Lemma malloc_fill0 : forall n s b f s1,
    ZHooksS.gh_malloc (ZHooksS.hooksS ZHooksD.G0) n s = Prog.MRet (Some (b, f), s1) -> forall x, f x = 0.
  Proof using.
    intros n s b f s1 E x. rewrite GzRunFacts.hooksS_malloc_eq in E. unfold ZHooksS.tramp_alloc in E. cbv zeta in E.
    match type of E with context [if ?c then _ else _] => destruct c end; inversion E; reflexivity.
  Qed.

   
  Local Definition fb_ok (fd : Z) (s : SysState.sysS) : Prop :=
    SysState.desc_of s fd <> None -> SysState.s_size s <= GzReadM.GZ_RD_FILE_MAX.
  Local Definition fkeep {A : Type} (fd : Z) (m : ZIface.SM ZHooksS.zgS A) : Prop :=
    forall gh a gh', fb_ok fd (ZHooksS.gs_sys gh) -> m gh = Prog.MRet (a, gh') -> fb_ok fd (ZHooksS.gs_sys gh').

  Local Lemma fk_ret : forall {A : Type} fd (a : A), fkeep fd (ZIface.sret a).
  Proof using. intros A fd a gh a' gh' R E. unfold ZIface.sret in E. injection E as _ <-. exact R. Qed.

  Local Lemma fk_bind : forall {A B : Type} fd (m : ZIface.SM ZHooksS.zgS A) (k : A -> ZIface.SM ZHooksS.zgS B),
    fkeep fd m -> (forall a, fkeep fd (k a)) -> fkeep fd (ZIface.sbind m k).
  Proof using.
    intros A B fd m k Hm Hk gh b gh2 R E. unfold ZIface.sbind in E.
    destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
    exact (Hk a _ _ _ (Hm _ _ _ R E1) E).
  Qed.

  Local Lemma fk_alloc : forall fd garb req, fkeep fd (ZHooksS.tramp_alloc req garb).
  Proof using.
    intros fd garb req gh a gh' R E. unfold ZHooksS.tramp_alloc in E. cbv zeta in E.
    match type of E with context [if ?c then _ else _] => destruct c end; injection E as _ <-; exact R.
  Qed.
  Local Lemma fk_free : forall fd b, fkeep fd (ZHooksS.tramp_free b).
  Proof using. intros fd b gh a gh' R E. unfold ZHooksS.tramp_free in E. injection E as _ <-. exact R. Qed.
  Local Lemma fk_malloc : forall fd garb n, fkeep fd (ZHooksS.gh_malloc (ZHooksS.hooksS garb) n).
  Proof using. intros fd garb n. exact (fk_alloc fd garb n). Qed.
  Local Lemma fk_hfree : forall fd garb b, fkeep fd (ZHooksS.gh_free (ZHooksS.hooksS garb) b).
  Proof using. intros fd garb b. exact (fk_free fd b). Qed.
  Local Lemma fk_zalloc : forall fd garb n s, fkeep fd (ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) n s).
  Proof using. intros fd garb n s. exact (fk_alloc fd garb (ZHooksD.req_zc n s)). Qed.
  Local Lemma fk_zfree : forall fd garb b, fkeep fd (ZIface.zfree (ZHooksS.gh_z (ZHooksS.hooksS garb)) b).
  Proof using. intros fd garb b. exact (fk_free fd b). Qed.

  #[local] Ltac fk_go :=
    repeat (cbv beta iota zeta;
      match goal with
      | |- fkeep _ (ZIface.sret _) => apply fk_ret
      | |- fkeep _ (ZIface.sbind _ _) => apply fk_bind
      | |- fkeep _ (ZIface.zalloc _ _ _) => apply fk_zalloc
      | |- fkeep _ (ZIface.zfree _ _) => apply fk_zfree
      | |- fkeep _ (ZHooksS.gh_malloc _ _) => apply fk_malloc
      | |- fkeep _ (ZHooksS.gh_free _ _) => apply fk_hfree
      | |- fkeep _ (match ?x with _ => _ end) => destruct x
      | |- forall _, _ => intros ?
      end).

   
  Local Lemma reset2_fk : forall fd garb s z wb,
    fkeep fd (Inflate.inflateReset2 InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) s z wb).
  Proof using. intros fd garb s z wb. unfold Inflate.inflateReset2. fk_go. Qed.
  Local Lemma init2_fk : forall fd garb zc wb,
    fkeep fd (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) zc wb).
  Proof using. intros fd garb zc wb. unfold Inflate.inflateInit2_m. fk_go. all: apply reset2_fk. Qed.

   
  Local Definition la_g1z (g : gzst) (bi : N) (fi : Z -> Z) (bo : N) (fo : Z -> Z) (z : ZIface.zstrm)
      (s : InflateState.inflate_state) : gzst :=
    gz_set_strm (GzInf z s) (gz_set_avail_in 0 (gz_set_next_in (GpAt 0)
      (gz_set_size (gz_want g) (gz_set_out (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296)))
                                 (gz_set_in (Some (bi, GzReadM.init_bytes fi (gz_want g))) g))))).

  Local Lemma blks_g1 : forall g bi fi bo fo z s b, gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    In b (gz_blks (la_g1z g bi fi bo fo z s)) -> In b (gz_blks g) \/ b = bi \/ b = bo \/ In b (gz_inf_blks s).
  Proof using.
    intros g bi fi bo fo z s b I0 O0 N0 H. unfold la_g1z, gz_blks in *. rewrite I0, O0, N0.
    cbn [gz_set_strm gz_set_avail_in gz_set_next_in gz_set_size gz_set_out gz_set_in gz_self gz_path_blk gz_in gz_out
         gz_msg gz_strm gz_strm_blks] in H |- *.
    destruct (gz_msg g) as [|mb ms]; cbn [app In] in H |- *.
    - destruct H as [H | [H | [H | [H | H]]]];
        [left; left; exact H | left; right; left; exact H | right; left; symmetry; exact H
        | right; right; left; symmetry; exact H | right; right; right; exact H].
    - destruct H as [H | [H | [H | [H | [H | H]]]]];
        [left; left; exact H | left; right; left; exact H | right; left; symmetry; exact H
        | right; right; left; symmetry; exact H | left; right; right; left; exact H | right; right; right; exact H].
  Qed.

  Local Lemma blks_g1_incl : forall g bi fi bo fo z s b, gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    In b (gz_blks g) -> In b (gz_blks (la_g1z g bi fi bo fo z s)).
  Proof using.
    intros g bi fi bo fo z s b I0 O0 N0 H. unfold la_g1z, gz_blks in *. rewrite I0, O0, N0 in H.
    cbn [gz_set_strm gz_set_avail_in gz_set_next_in gz_set_size gz_set_out gz_set_in gz_self gz_path_blk gz_in gz_out
         gz_msg gz_strm gz_strm_blks] in H |- *.
    destruct (gz_msg g) as [|mb ms]; cbn [app In] in H |- *.
    - destruct H as [H | [H | []]]; [left; exact H | right; left; exact H].
    - destruct H as [H | [H | [H | []]]];
        [left; exact H | right; left; exact H | right; right; right; right; left; exact H].
  Qed.

  Local Lemma owned_g1 : forall g bi fi bo fo z s b, gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    In b (gz_owned (la_g1z g bi fi bo fo z s)) -> In b (gz_owned g) \/ b = bi \/ b = bo \/ In b (gz_inf_blks s).
  Proof using.
    intros g bi fi bo fo z s b I0 O0 N0 H. unfold la_g1z, gz_owned, gz_blks in *. rewrite I0, O0, N0.
    cbn [gz_set_strm gz_set_avail_in gz_set_next_in gz_set_size gz_set_out gz_set_in gz_self gz_path_blk gz_in gz_out
         gz_msg gz_strm gz_strm_blks] in H |- *.
    destruct (gz_msg g) as [|mb ms]; cbn [app tl In] in H |- *.
    - destruct H as [H | [H | [H | H]]];
        [left; left; exact H | right; left; symmetry; exact H | right; right; left; symmetry; exact H
        | right; right; right; exact H].
    - destruct H as [H | [H | [H | [H | H]]]];
        [left; left; exact H | right; left; symmetry; exact H | right; right; left; symmetry; exact H
        | left; right; left; exact H | right; right; right; exact H].
  Qed.

  Local Lemma perm_g1 : forall g bi fi bo fo z s, gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    Permutation (gz_blks (la_g1z g bi fi bo fo z s)) (gz_blks g ++ bi :: bo :: gz_inf_blks s).
  Proof using.
    intros g bi fi bo fo z s I0 O0 N0. unfold la_g1z, gz_blks. rewrite I0, O0, N0.
    cbn [gz_set_strm gz_set_avail_in gz_set_next_in gz_set_size gz_set_out gz_set_in gz_self gz_path_blk gz_in gz_out
         gz_msg gz_strm gz_strm_blks].
    rewrite !app_nil_l, app_nil_r. rewrite <- !app_assoc. cbn [app].
    apply perm_skip, perm_skip.
    eapply perm_trans; [apply perm_skip; apply Permutation_middle |]. apply Permutation_middle.
  Qed.

   
  Local Lemma buf_whole : forall (m : mem) (L : N -> option block) (b : N) (s : list Z) (a : Z) (j : list byte),
    blk_is L b a (Z.of_nat (length s)) -> rw_cells psegsS m a [CB (length s) j] ->
    buf_ok psegsS m L (Some (b, s)) a 0 0.
  Proof using.
    intros m L b s a j HB C. unfold buf_ok. split; [exact HB |]. split; [lia |]. split; [lia |].
    exists [], j. replace (length s - Z.to_nat 0)%nat with (length s) by lia.
    apply (GzLoadWalkKitP.pf_rw_cells_rebytes psegsS m a _ _ C).
    - pose proof C as ((W & _) & _). cbn [cells_wf cell_wf] in W |- *. destruct W as (Wj & _).
      repeat split; first [reflexivity | exact Wj].
    - cbn [cells_bytes cbytes]. reflexivity.
  Qed.

  

  Local Lemma gzrep_initok : forall (m m' : mem) (L L' : N -> option block) (p : Z) (g : gzst) (bi bo : N)
      (fi fo : Z -> Z) (z : ZIface.zstrm) (s : InflateState.inflate_state)
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
      (ia' oa' no' ao' : Z) (zr1' zr2' ji jo : list byte),
    blk_is L (gz_self g) p 248 ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1' = 12%nat -> length zr2' = 76%nat ->
    gz_ranges g -> gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa -> gz_mode g = GZ_READ -> gz_apart L g p ->
    gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm -> gz_have g = 0 ->
    0 < gz_want g < 2 ^ 30 -> (forall x, fi x = 0) -> (forall x, fo x = 0) ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    DrvAgree.magree psegsS (fun a => gzfp L p g a /\ ~ (p <= a < p + 248)) m m' ->
    rw_cells psegsS m' p
      (gz_cells (la_g1z g bi fi bo fo z s) pa ma ia' oa' nx st jk hw ef rs fn 0 no' ao' pad1 pad2 zr1' zr2') ->
    blk_is L' bi ia' (gz_want g) -> rw_cells psegsS m' ia' [CB (Z.to_nat (gz_want g)) ji] ->
    blk_is L' bo oa' (2 * gz_want g) -> rw_cells psegsS m' oa' [CB (Z.to_nat (2 * gz_want g)) jo] ->
    gz_infrep m' L' (p + 136) z s ->
    (forall b k, b = bi \/ b = bo \/ In b (gz_inf_blks s) -> L' b = Some k ->
       blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k) ->
    gzrep psegsS gz_defrep gz_infrep m' L' p (la_g1z g bi fi bo fo z s).
  Proof using.
    intros m m' L L' p g bi bo fi fo z s pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ia' oa' no' ao'
      zr1' zr2' ji jo Hs L1 L2 L3 L4 Hr Hrest HM Hap EI EO ES HV HW Fi Fo HL MG HC Bi Ci Bo Co HINF HAPN.
    set (g1 := la_g1z g bi fi bo fo z s) in *.
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
    assert (OWN : forall b0 k a, In b0 (gz_owned g) -> L b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                  gzfp L p g a /\ ~ (p <= a < p + 248)).
    { intros b0 k a H0 Hk Hr2. pose proof (Hap b0 k H0 Hk) as HA. split; [| lia]. right. exists b0, k.
      split; [exact (EB b0 H0)|]. split; [exact (owned_not_self L g p b0 Hap Hs H0)|]. split; [exact Hk| exact Hr2]. }
    assert (W2 : (2 * gz_want g) mod 4294967296 = 2 * gz_want g) by (apply Z.mod_small; lia).
    assert (LI : length (GzReadM.init_bytes fi (gz_want g)) = Z.to_nat (gz_want g))
      by (unfold GzReadM.init_bytes; rewrite length_map, length_seq; reflexivity).
    assert (LO : length (GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296)) = Z.to_nat (2 * gz_want g))
      by (unfold GzReadM.init_bytes; rewrite length_map, length_seq, W2; reflexivity).
    exists pa, ma, ia', oa', nx, st, jk, hw, ef, rs, fn, 0, no', ao', pad1, pad2, zr1', zr2'.
    split.
    { destruct Hs as (k & Hk & HA & Hn). exists k. change (gz_self g1) with (gz_self g).
      rewrite (HL _ (or_introl eq_refl)). auto. }
    split; [exact HC |].
    split; [exact L1 |]. split; [exact L2 |]. split; [exact L3 |]. split; [exact L4 |].
    split.
    {  
      destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                      & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & RP).
      assert (BZ : forall (f : Z -> Z) n, (forall x, f x = 0) -> Forall (fun c => 0 <= c < 256) (GzReadM.init_bytes f n)).
      { intros f n Hf. unfold GzReadM.init_bytes. apply Forall_forall. intros c Hc. apply in_map_iff in Hc.
        destruct Hc as (x & <- & _). rewrite Hf. lia. }
      split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 |]. split; [exact R4 |]. split; [exact R6 |].
      split; [exact R6 |]. split; [exact R7 |]. split; [exact R8 |]. split; [exact R9 |]. split; [exact R10 |].
      split; [exact R11 |]. split; [exact R12 |]. split; [exact R13 |]. split; [exact R14 |]. split; [exact R15 |].
      split; [exact R16 |]. split; [exact R17 |]. split; [exact R18 |]. split; [exact R19 |].
      split; [unfold gz_u32; change (gz_avail_in g1) with 0; lia |]. split; [exact R21 |].
      split; [| exact RP].
      split; [exact B1 |]. split; [exact B2 |].
      split; [exact (BZ fi (gz_want g) Fi) | exact (BZ fo ((2 * gz_want g) mod 4294967296) Fo)]. }
    split.
    {  
      destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
      split.
      { destruct Hpb as (k & Hk & HA & Hn). exists k. change (gz_path_blk g1) with (gz_path_blk g).
        change (gz_path g1) with (gz_path g). rewrite (HL _ (EB _ (in_owned_path g))). auto. }
      split.
      { destruct Hpb as (k & Hk & HA & Hn). change (gz_path g1) with (gz_path g).
        apply (DrvAgree.rw_cells_magree psegsS _ m m' pa _ MG Hpc). intros a Hr2.
        apply (OWN _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { unfold msg_ok in *. change (gz_msg g1) with (gz_msg g). change (gz_err g1) with (gz_err g).
        destruct (gz_msg g) as [|b0 s0] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2). split; [exact He|].
        split; [exists k; rewrite (HL _ (EB _ (in_owned_msg g b0 s0 Em))); auto|].
        apply (DrvAgree.rw_cells_magree psegsS _ m m' ma _ MG Hc2). intros a Hr2.
        apply (OWN b0 k a (in_owned_msg g b0 s0 Em) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { intros _. change (gz_in_live g1) with (0, 0).
        assert (OL : gz_out_live g1 = (0, 0)).
        { unfold gz_out_live. change (gz_mode g1) with (gz_mode g). change (gz_have g1) with (gz_have g).
          rewrite HM, HV. reflexivity. }
        rewrite OL. cbn [fst snd]. split.
        - change (gz_in g1) with (Some (bi, GzReadM.init_bytes fi (gz_want g))).
          apply (buf_whole m' L' bi _ ia' ji); [rewrite LI, Z2Nat.id by lia; exact Bi | rewrite LI; exact Ci].
        - change (gz_out g1) with (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296))).
          apply (buf_whole m' L' bo _ oa' jo); [rewrite LO, Z2Nat.id by lia; exact Bo | rewrite LO; exact Co]. }
      { unfold gz_strm_ok. change (gz_strm g1) with (GzInf z s). exact HINF. } }
    split.
    { intros HB. exfalso. unfold gz_bufs in HB. change (gz_size g1) with (gz_want g) in HB. revert HB.
      destruct (Z.eqb_spec (gz_want g) 0) as [E0 | E0]; intros HB; [lia | cbn in HB; discriminate HB]. }
    split; [left; exact HM |].
    intros b0 k H0 Hk.
    destruct (owned_g1 g bi fi bo fo z s b0 EI EO ES H0) as [Ho | Hn].
    - rewrite (HL b0 (EB _ Ho)) in Hk. exact (Hap b0 k Ho Hk).
    - exact (HAPN b0 k Hn Hk).
  Qed.
   
  

   
  Local Definition oom_slack : list byte :=
    match seg_rom psegsS (Mem.wa (AddrPS.a_gz_look_2 + 14)), seg_rom psegsS (Mem.wa (AddrPS.a_gz_look_2 + 15)) with
    | Some b0, Some b1 => [b0; b1]
    | _, _ => []
    end.
  Local Lemma oom_slack_len : Z.of_nat (length oom_slack) = 2.
  Proof using. vm_compute. reflexivity. Qed.
  Local Lemma oom_slack_ro : Mem.ro_bytes psegsS (AddrPS.a_gz_look_2 + 14) oom_slack.
  Proof using. apply GzRoLitP.ro_bytesb_ok. vm_compute. reflexivity. Qed.
  Local Lemma oom_slack_addr : forall x, AddrPS.a_gz_look_2 + 14 <= x < AddrPS.a_gz_look_2 + 16 ->
    Mem.ro_addr psegsS (Z_to_bv 64 x) = true.
  Proof using.
    intros x Hx. apply (GzRoLitP.ro_bytes_addr psegsS _ (AddrPS.a_gz_look_2 + 14) x oom_slack_ro).
    rewrite oom_slack_len. lia.
  Qed.

  Local Lemma oom_msg_ok : forall (m : mem) (LBs : list block) (sp tp : word) (L : N -> option block) (p : Z) (g : gzst),
    mem_inv psegsS m ->
    gzrep psegsS gz_defrep gz_infrep m L p g ->
    (forall b k x, L b = Some k -> blk_addr k <= x < blk_addr k + blk_size k ->
       Mem.ro_addr psegsS (Z_to_bv 64 x) = false) ->
    GzOpenS.cstr psegsS str_out m AddrPS.a_gz_look_2 GzReadM.msg_oom
    /\ 0 < AddrPS.a_gz_look_2 /\ Z.of_nat (length GzReadM.msg_oom) <= 40
    /\ exists slack : list byte, GzOpenS.msg_slack psegsS m AddrPS.a_gz_look_2 GzReadM.msg_oom slack
         /\ GzOpenS.kept_ro psegsS AddrPS.d_fabsent sched_fp rclientS LBs sp tp AddrPS.a_gz_look_2
              (Z.of_nat (length GzReadM.msg_oom) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x L p g AddrPS.a_gz_look_2
              (Z.of_nat (length GzReadM.msg_oom) + 1 + Z.of_nat (length slack))
         /\ AddrPS.a_gz_look_2 + Z.of_nat (length GzReadM.msg_oom) + 1 + Z.of_nat (length slack) <= 2^47.
  Proof using GZ_STR_OUT_RO0.
    intros m LBs sp tp L p g MI REP HL.
    assert (EM : GzReadM.msg_oom = RoLitP.GzMsg.oom) by reflexivity.
    assert (LS : Z.of_nat (length GzReadM.msg_oom) = 13) by reflexivity.
    assert (IN : In (AddrPS.a_gz_look_2, RoLitP.GzMsg.oom) RoLitP.gz_ro_lits)
      by (unfold RoLitP.gz_ro_lits; repeat (first [left; reflexivity | right])).
    destruct (RoLitP.gz_ro_lits_ok _ _ IN) as (RO & BA & CH).
    rewrite <- EM in RO, BA, CH. rewrite LS in RO.
    split.
    { unfold GzOpenS.cstr, GzCallP.cstr_at. split; [exact (BA m MI) |]. split; [exact CH |].
      rewrite LS. apply GZ_STR_OUT_RO0; [lia |]. intros x Hx. exact (RO x ltac:(lia)). }
    split; [lia |]. split; [rewrite LS; lia |].
    exists oom_slack. rewrite LS, oom_slack_len.
    assert (RO16 : forall x, AddrPS.a_gz_look_2 <= x < AddrPS.a_gz_look_2 + 13 + 1 + 2 ->
                     Mem.ro_addr psegsS (Z_to_bv 64 x) = true).
    { intros x Hx. destruct (Z_lt_le_dec x (AddrPS.a_gz_look_2 + 14)) as [H | H];
        [exact (RO x ltac:(lia)) | exact (oom_slack_addr x ltac:(lia))]. }
    split.
    { unfold GzOpenS.msg_slack. rewrite LS.
      replace (AddrPS.a_gz_look_2 + 13 + 1) with (AddrPS.a_gz_look_2 + 14) by lia.
      split.
      - apply Mem.ro_bytes_at; [exact MI | lia | rewrite oom_slack_len; lia | exact oom_slack_ro].
      - rewrite oom_slack_len. vm_compute. intros H. discriminate H. }
    split.
    { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. exact (RO16 x ltac:(lia)). }
    split; [| lia].
    intros x Hx EX. pose proof (RO16 x ltac:(lia)) as R1.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (k & Lk & Ak & Sk) & _).
    unfold GzOpenS.gz_error_x in EX.
    destruct EX as [EX | [EX | (b & _ & (b' & k' & _ & Hk' & Hr))]].
    - rewrite (HL _ k x Lk ltac:(lia)) in R1. discriminate R1.
    - rewrite (HL _ k x Lk ltac:(lia)) in R1. discriminate R1.
    - rewrite (HL b' k' x Hk' Hr) in R1. discriminate R1.
  Qed.

   
  Local Lemma lkeep_trans : forall (d d1 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL LBL1 LBL2 : list block),
    GzCallP.gz_lkeep bmapS d d1 LBL LBL1 -> GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 ->
    GzKeepSeqP.gz_oldkeep d1 d2 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) -> DState.d_alloc_n d <= DState.d_alloc_n d1 ->
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> List.NoDup (map blk_id LBL1) ->
    GzCallP.gz_lkeep bmapS d d2 LBL LBL2.
  Proof using GZ_BMAP_KEEP.
    intros d d1 d2 LBL LBL1 LBL2 K1 K2 OK LT TM R R1 ND1 x e k L0 L2 M0.
    assert (Xlt : Z.of_N x < DState.d_alloc_n d1).
    { pose proof (GzKeepSeqP.lookup_some_mem_k _ x e L0) as Hm. rewrite Forall_forall in LT. pose proof (LT _ Hm) as H.
      cbn in H. lia. }
    pose proof (OK x e Xlt L2) as L1.
    pose proof (K1 x e k L0 L1 M0) as I1.
    assert (M1 : bmapS (DState.d_blocks d1) LBL1 x = Some k).
    { apply (GZ_BMAP_KEEP (DState.d_blocks d) LBL (DState.d_blocks d1) LBL1 x k R R1 ND1 M0); [| exact I1].
      rewrite L0, L1. reflexivity. }
    exact (K2 x e k L1 L2 M1).
  Qed.

   
  Local Lemma set_io_none : forall g, gz_in g = None -> gz_out g = None -> gz_set_out None (gz_set_in None g) = g.
  Proof using. intros [] I0 O0. cbn in I0, O0. subst. reflexivity. Qed.

   
  Local Lemma la_reset0 : forall g bi fi bo fo, gz_in g = None -> gz_out g = None -> gz_size g = 0 ->
    gz_avail_in g = 0 ->
    gz_set_size 0 (gz_set_out None (gz_set_in None (gz_set_avail_in 0 (gz_set_next_in (GpAt 0)
      (gz_set_size (gz_want g) (gz_set_out (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296)))
                                 (gz_set_in (Some (bi, GzReadM.init_bytes fi (gz_want g))) g)))))))
    = gz_set_next_in (GpAt 0) g.
  Proof using. intros [] bi fi bo fo I0 O0 S0 A0. cbn in I0, O0, S0, A0. subst. reflexivity. Qed.

   
  Local Lemma ids_listed_one : forall (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL : list block) (b : N)
      (kb : block),
    ZHooksD.blk_lookup b (DState.d_blocks d) <> None -> bmapS (DState.d_blocks d) LBL b = Some kb -> In kb LBL ->
    GzCloseCalleeS.ids_listed bmapS d LBL [b].
  Proof using.
    intros d LBL b kb HL HM HI. unfold GzCloseCalleeS.ids_listed.
    split.
    - apply (proj2 (NoDup_ListNoDup _)). constructor; [intros [] | constructor].
    - intros b' [<- | []]. split; [exact HL | exists kb; split; assumption].
  Qed.

   
  Local Lemma head_apart : forall (st : PState) (LB LBL : list block) (m : mem) (k2 k : block),
    RHEAP st (LB ++ k2 :: LBL) m -> In k (LB ++ LBL) ->
    blk_addr k + blk_size k <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k.
  Proof using GZ_RHEAP_DISJ GZ_RHEAP_NODUP.
    intros st LB LBL m k2 k HR Ik.
    pose proof (GZ_RHEAP_NODUP st _ m HR) as ND. rewrite map_app in ND. cbn [map] in ND.
    apply (GZ_RHEAP_DISJ st (LB ++ k2 :: LBL) m k k2 HR).
    - apply in_app_or in Ik. destruct Ik as [Ia | Ia]; apply in_or_app; [left; exact Ia | right; right; exact Ia].
    - apply in_or_app. right. left. reflexivity.
    - intros E. apply (NoDup_remove_2 _ _ _ ND). rewrite <- map_app. apply in_map_iff. exists k. split; [exact E | exact Ik].
  Qed.

   
  Local Lemma head_not_in : forall (st : PState) (LB LBL : list block) (m : mem) (k2 k : block),
    RHEAP st (LB ++ k2 :: LBL) m -> In k (LB ++ LBL) -> k <> k2.
  Proof using GZ_RHEAP_NODUP.
    intros st LB LBL m k2 k HR Ik E. subst k.
    pose proof (GZ_RHEAP_NODUP st _ m HR) as ND. rewrite map_app in ND. cbn [map] in ND.
    apply (NoDup_remove_2 _ _ _ ND). rewrite <- map_app. apply in_map. exact Ik.
  Qed.

   
  Local Lemma in_heap_keep : forall (L L' : N -> option block) (g : gzst) (LBx LBx' : list block),
    gz_in_heap L g LBx -> (forall b, In b (gz_blks g) -> L' b = L b) -> (forall k, In k LBx -> In k LBx') ->
    gz_in_heap L' g LBx'.
  Proof using.
    intros L L' g LBx LBx' (ND & HIN & U) HL HK. split; [exact ND |]. split.
    - intros b Hb. destruct (HIN b Hb) as (k & Lk & Ik). exists k. rewrite (HL b Hb). split; [exact Lk | exact (HK k Ik)].
    - intros b1 b2 k1 k2 I1 I2 L1 L2 E. rewrite (HL b1 I1) in L1. rewrite (HL b2 I2) in L2.
      exact (U b1 b2 k1 k2 I1 I2 L1 L2 E).
  Qed.

   
  Local Lemma cpost_restrict : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem)
      (st' : PState) (d' : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (m' : mem) (LBL' : list block) (fc' : bv 32)
      (B : Z),
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m
      st' d' m' LBL' fc' B ->
    (forall a, X a -> rclientS (LB ++ LBL) (bv_unsigned sp) a -> X' a) ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X' lo m
      st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_RESTRICT GZ_RCLIENT_BLK.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RX & RH & LR & RP & SC & EC & SR & KP) & XP) HX.
    refine (conj (conj MI (conj ST (conj RX (conj RH (conj LR (conj _ (conj SC (conj EC (conj SR _))))))))) XP).
    - apply (GZ_RPRES_RESTRICT (LB ++ LBL) (bv_unsigned sp) _ _ m m' RP).
      intros a [H | H] HC; [left; exact (HX a H HC) | right; exact H].
    - intros k Hk. destruct (KP k Hk) as [H | H]; [left; exact H | right; intros a Ha].
      apply HX; [exact (H a Ha) |]. apply GZ_RCLIENT_BLK. exists k. split; [apply in_or_app; right; exact Hk | exact Ha].
  Qed.

  

  Local Lemma gzrep_newcells : forall (m m' : mem) (L L' : N -> option block) (p : Z) (g g' : gzst)
      (pa ma ia oa ia' oa' nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    blk_is L (gz_self g) p 248 ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa -> gz_apart L g p -> gz_ranges g' ->
    gz_self g' = gz_self g -> gz_path_blk g' = gz_path_blk g -> gz_path g' = gz_path g -> gz_msg g' = gz_msg g ->
    gz_err g' = gz_err g -> gz_mode g' = GZ_READ -> gz_size g' = 0 -> gz_in g' = None -> gz_out g' = None ->
    gz_strm g' = GzNoStrm -> gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    DrvAgree.magree psegsS (fun a => gzfp L p g a /\ ~ (p <= a < p + 248)) m m' ->
    rw_cells psegsS m' p (gz_cells g' pa ma ia' oa' nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gzrep psegsS gz_defrep gz_infrep m' L' p g'.
  Proof using.
    intros m m' L L' p g g' pa ma ia oa ia' oa' nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hs L1 L2 L3 L4 Hrest Hap
      Hr ES1 EP1 EP2 EM1 EE1 HM HS0 EI' EO' ES' EI EO ES HL MG HC.
    assert (EBL : gz_blks g' = gz_blks g)
      by (unfold gz_blks; rewrite ES1, EP1, EI', EO', EM1, ES', EI, EO, ES; reflexivity).
    assert (EOW : gz_owned g' = gz_owned g) by (unfold gz_owned; rewrite EBL; reflexivity).
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
    assert (OWN : forall b0 k a, In b0 (gz_owned g) -> L b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                  gzfp L p g a /\ ~ (p <= a < p + 248)).
    { intros b0 k a H0 Hk Hr2. pose proof (Hap b0 k H0 Hk) as HA. split; [| lia]. right. exists b0, k.
      split; [exact (EB b0 H0)|]. split; [exact (owned_not_self L g p b0 Hap Hs H0)|]. split; [exact Hk| exact Hr2]. }
    exists pa, ma, ia', oa', nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split.
    { destruct Hs as (k & Hk & HA & Hn). exists k. rewrite ES1, (HL _ (or_introl eq_refl)). auto. }
    split; [exact HC |].
    split; [exact L1 |]. split; [exact L2 |]. split; [exact L3 |]. split; [exact L4 |].
    split; [exact Hr |].
    split.
    { destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
      split.
      { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite EP1, EP2, (HL _ (EB _ (in_owned_path g))). auto. }
      split.
      { destruct Hpb as (k & Hk & HA & Hn). rewrite EP2.
        apply (DrvAgree.rw_cells_magree psegsS _ m m' pa _ MG Hpc). intros a Hr2.
        apply (OWN _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { unfold msg_ok in *. rewrite EM1, EE1.
        destruct (gz_msg g) as [|b0 s0] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2). split; [exact He|].
        split; [exists k; rewrite (HL _ (EB _ (in_owned_msg g b0 s0 Em))); auto|].
        apply (DrvAgree.rw_cells_magree psegsS _ m m' ma _ MG Hc2). intros a Hr2.
        apply (OWN b0 k a (in_owned_msg g b0 s0 Em) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { intros HB. exfalso. unfold gz_bufs in HB. rewrite HS0 in HB. cbn in HB. discriminate HB. }
      { unfold gz_strm_ok. rewrite ES'. exact I. } }
    split; [intros _; split; [exact EI' | exact EO'] |].
    split; [left; exact HM |].
    intros b0 k H0 Hk. rewrite EOW in H0. rewrite (HL b0 (EB _ H0)) in Hk. exact (Hap b0 k H0 Hk).
  Qed.
  Section Look1.
    Variables (p SP lo B : Z) (r1 r8 r9 gp tp : word) (LB : list block) (g0 : gzst) (m0 : mem) (st0 : PState)
      (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 : list block) (F0 : bvmap 5 word) (fc0 : bv 32)
      (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 : word)
      (k : bool * gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (Z * gzst))
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop).
    Hypothesis HP0 : 0 < p.
    Hypothesis HPB : p + 248 <= ATOP.
    Hypothesis HSPA : ATOP <= SP + -32.
    Hypothesis HSP64 : SP < 2 ^ 64.
    Hypothesis CPRE : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      GZLOOK_D GzReadP.GZLOOK_TICKS_S m0 st0 d0 LB LBL0 r1 (Z_to_bv 64 SP) tp fc0 lo B.
    Hypothesis Hrep : GzReadP.rep psegsS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d0) LBL0) p g0.
    Hypothesis Hheap : gz_in_heap (bmapS (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0).
    Hypothesis Hrh : GzReadM.gz_rhinv g0.
    Hypothesis Hmok : GzReadRun.gz_msgok g0.
    Hypothesis Hwq : GzReadRun.gz_wq g0.
    Hypothesis Hui : GzReadRun.gz_ui g0.
    Hypothesis Hwb : GzReadRun.gz_rdWB g0.
    Hypothesis Hhow : gz_how g0 = LOOK.
    Hypothesis HSZ : gz_size g0 = 0.
    Hypothesis HHV0 : gz_have g0 = 0.
    Hypothesis HLOW0 : GzBoundS.gz_lowU g0.
    Hypothesis HSUM0 : GzBoundS.gz_sum g0 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP.
    Hypothesis Hd : GzReadPW2.rd_f2s g0 d0.
    Hypothesis HFX : forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a.
    Hypothesis HKF : forall g' gh, k (false, g') (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((-1, g'), gh).
    Hypothesis HKL : forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k (true, g1)).
    Hypothesis HKT : forall g1 gh, GzReadRunPf.ilt g1 -> 0 < gz_size g1 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
       exists b gh2, k (true, g1) (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                     /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
    Hypothesis HQ : forall (v : Z) (g3 : gzst) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st3 : PState) (m3 : mem)
            (LBL3 : list block) (F3 : bvmap 5 word) (fc3 : bv 32)
            (w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
       GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         (Z_to_bv 64 SP) tp LB LBL0
         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m3 LBL3 fc3 B ->
       GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3 -> GzKeepSeqP.gz_oldkeep d0 d3 ->
       @GzReadPW2.rd_hpostW2 psegsS gz_defrep gz_infrep _ snd p (v, g3) m3 (bmapS (DState.d_blocks d3) LBL3) ->
       GzReadPW2.blk_mkeep g0 g3 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d3) LBL3) ->
       GzReadRun.gz_msgok g3 -> GzReadRun.gz_rdWB g3 ->
       gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g3 (LB ++ LBL3) ->
       GzReadPW2.rd_f2s g3 d3 ->
       QP ((v, g3), d3) st3
         (MS (mkR r1 (Z_to_bv 64 SP) gp tp w5 w6 w7 r8 r9 (Z_to_bv 64 v) w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8
                  s9 s10 s11 w28 w29 w30 w31) F3 (ret_pc r1) fc3 None m3 (seg_rom psegsS)).
    Hypothesis HK : forall (j : list byte) (m0' : mem) (g1 : gzst) (d1 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
            (st1 : PState) (m1 : mem) (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32)
            (w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
       munch [(SP + -32, SP)] m0 m0' -> wmono psegsS m0 m0' -> mem_inv psegsS m0' ->
       rw_cells psegsS m0' (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
       GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         (Z_to_bv 64 (SP + -32)) tp LB LBL0
         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st1 d1 m1 LBL1 fc1 B ->
       GzCallP.gz_lkeep bmapS d0 d1 LBL0 LBL1 -> GzKeepSeqP.gz_oldkeep d0 d1 ->
       GzReadPW2.blk_mkeep g0 g1 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d1) LBL1) ->
       (forall b, In b (gz_blks g1) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
       incl (gz_blks g0) (gz_blks g1) ->
        
       (forall b k a, In b (gz_blks g1) -> ~ In b (gz_blks g0) -> bmapS (DState.d_blocks d1) LBL1 b = Some k ->
          blk_addr k <= a < blk_addr k + blk_size k -> ~ GzCallP.gz_in_blks (LB ++ LBL0) a) ->
       DState.d_alloc_n d0 <= DState.d_alloc_n d1 ->
       GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
         (GZLOOK_D - 32) 1 m1 st1 d1 LB LBL1 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 (SP + -32)) tp fc1 lo B ->
       GzReadP.rep psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
       gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
       GzReadM.gz_rhinv g1 -> GzReadRun.gz_msgok g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 -> GzReadRun.gz_rdWB g1 ->
       gz_how g1 = LOOK -> 0 < gz_size g1 -> gz_have g1 = 0 ->
       gz_pos g1 = gz_pos g0 -> gz_skip g1 = gz_skip g0 ->
       GzBoundS.gz_lowU g1 -> GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
       GzReadPW2.rd_f2s g1 d1 ->
       rw_cells psegsS m1 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
       implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (true, g1)) d1) st1 QP
         (MS (mkR w1 (Z_to_bv 64 (SP + -32)) gp tp w5 w6 w7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) w10 w11 w12 w13 w14 w15
                  w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31)
             F1 (Z_to_bv 64 GzLookSegP.PC_GLK_TST) fc1 None m1 (seg_rom psegsS)).

     
    Local Definition Q1 : (bool * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop :=
      fun r st1 ms1 => (exists kept, GzReadRunPf.rlaW g0 (fst r) kept) ->
        GzKeepSeqP.gz_oldkeep d0 (snd r) -> DState.d_alloc_n (snd r) <= DState.d_alloc_n d0 + 3 ->
        implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (fst r)) (snd r)) st1 QP ms1.

    

    Local Lemma look1_tail : forall (m0' : mem) (j : list byte) (g : gzst) (m : mem) (st : PState)
        (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL : list block) (F : bvmap 5 word) (fc : bv 32)
        (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      munch [(SP + -32, SP)] m0 m0' -> wmono psegsS m0 m0' ->
      GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN)
        (Z_to_bv 64 (SP + -32)) tp fc0 lo B ->
      GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
        (Z_to_bv 64 (SP + -32)) tp LB LBL0
        (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st d m LBL fc B ->
      GzCallP.gz_lkeep bmapS d0 d LBL0 LBL ->
      DState.d_sched32 d = DState.d_sched32 d0 -> DState.d_cfg d = DState.d_cfg d0 ->
      DState.d_alloc_n d0 <= DState.d_alloc_n d <= DState.d_alloc_n d0 + 3 ->
      fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d)) -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
      - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d) < 2 ^ 31 ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      (forall b, In b (gz_blks g) -> bmapS (DState.d_blocks d) LBL b = bmapS (DState.d_blocks d0) LBL0 b) ->
      gz_blks g = gz_blks g0 -> gz_fd g = gz_fd g0 ->
      GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> gz_in g = None -> gz_strm g = GzNoStrm ->
      rw_cells psegsS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                       (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                    (fun g2 => ZIface.sret (false, g2))) d) st Q1
        (MS (mkR (Z_to_bv 64 GzLookSegP.PC_GLK_ERR) (Z_to_bv 64 (SP + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                 (Z_to_bv 64 (p + 136)) (Z_to_bv 64 p) (Z_to_bv 64 (-4)) (Z_to_bv 64 AddrPS.a_gz_look_2) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)).
    Proof using All.
      intros m0' j g m st d LBL F fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6
        MU1 WM1 CPRE1 CP LK ESC ECF AN RF2 SWd EERR REP IH MK EBL EFD RH MOK EI ES FR.
      pose proof CPRE as CP0.
      destruct CP0 as ((HR & HL0 & ND0 & _ & HSPB0 & (_ & ST0 & HLOD & MI0 & _ & _) & _ & _ & HATOP & _)
                       & (HTP & _ & _ & _ & HB47 & _ & _ & _ & AN0 & BUD0 & _ & IDS0)).
      destruct IDS0 as (LT0 & _).
      unfold GzReadP.GZLOOK_TICKS_S in BUD0.
      pose proof Hd as (Hf2 & HSW & HER0).
      assert (ESP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply ulit; pose proof (@ATOP_lo rc); lia).
      assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32) by (apply ulit; pose proof (@ATOP_lo rc); lia).
      assert (SPX : lo <= SP - 64 /\ SP < 2 ^ 63).
      { rewrite ESP in HLOD, HSPB0. clear - HLOD HSPB0 HB47 HD_LOOK64. lia. }
      pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
      destruct Hrep0 as (pa0 & ma0 & ia0 & oa0 & nx0 & st00 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q10 & q20
                         & z10 & z20 & Hself0 & _).
      pose proof CP as ((MIm & STm & _ & HRm & LRm & RPm & _) & _ & NDm & _).
      pose proof REP as REP'.
      destruct REP' as (pa & ma & ia & oa & nx & st0' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & z1 & z2
                        & HSg & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAPg).
       
      assert (HLro : forall b k x, bmapS (DState.d_blocks d) LBL b = Some k -> blk_addr k <= x < blk_addr k + blk_size k ->
                     Mem.ro_addr psegsS (Z_to_bv 64 x) = false).
      { intros b kb x Hk Hxr. apply (GZ_RHEAP_NOT_RO0 st (LB ++ LBL) m x HRm). exists kb. split; [| exact Hxr].
        apply in_or_app. right. exact (BMAP_IN _ _ _ _ Hk). }
      pose proof CPRE1 as ((HR0' & _) & _).
       
      assert (CPE : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                      D_gzerr GzOpenS.GZERROR_TICKS m st d LB LBL (Z_to_bv 64 GzLookSegP.PC_GLK_ERR)
                      (Z_to_bv 64 (SP + -32)) tp fc lo B).
      { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                 RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                 (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S D_gzerr GzOpenS.GZERROR_TICKS m0' st0 d0 LB LBL0
                 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 GzLookSegP.PC_GLK_ERR) (Z_to_bv 64 (SP + -32)) tp fc0 lo B
                 (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) st d m LBL fc CPRE1 CP).
        - intros a [Ha | []]. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap Hself0 Ha).
        - intros i Hi [Hxi | []].
          apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0' (bv_unsigned tp - 48 + i) HR0'
                   (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap Hself0 Hxi)).
          rewrite HTP. lia.
        - clear - HD_GZERR; lia.
        - vm_compute. reflexivity.
        - exact ESC.
        - exact ECF.
        - lia.
        - unfold GzOpenS.GZERROR_TICKS. lia. }
       
      pose proof (oom_msg_ok m (LB ++ LBL) (Z_to_bv 64 (SP + -32)) tp (bmapS (DState.d_blocks d) LBL) p g MIm REP HLro)
        as HMS.
      pose proof (GzReadRunPf.ilt_of_rhinvE g (conj RH MOK)) as (_ & POg & _).
      eapply (GzErrCallSegP.gz_error_call_segP_next RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                bmapS rclientS str_out gz_defrep gz_infrep D_gzerr GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE BMAP_IN GZ_BMAP_LOOKUP
                HGERR (fun g2 _ => ZIface.sret (false, g2)) ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) 0 0 (fun _ => [])
                (fun _ _ _ => True) 32 m st d LB LBL
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                F fc lo B SP p g [CB 8 j; C8 r9; C8 r8; C8 r1] Q1 CPE).
      - rewrite USP. lia.
      - replace (SP - 32) with (SP + -32) by lia. exact FR.
      - reflexivity.
      - intros a Ha. split; [| apply HFX; lia].
        unfold GzOpenS.gz_error_x. intros [H | [H | (b & _ & (b' & k' & _ & Lk' & Hk'))]]; [lia | lia |].
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k' HRm
                      ltac:(apply in_or_app; right; exact (BMAP_IN _ _ _ _ Lk'))) as (_ & _ & KB).
        lia.
      - apply ulit. pose proof (@ATOP_lo rc). lia.
      - vm_compute. reflexivity.
      - unfold gz_s32, ZIface.Z_MEM_ERROR. lia.
      - cbv beta iota. rewrite (ulit AddrPS.a_gz_look_2) by lia.
        exact HMS.
      - exact POg.
      - exact REP.
      - exact IH.
      - exact MOK.
      - exact SWd.
      - intros g1 kept _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
      - intros g1. apply GzRunFacts.gz_lfr_ret.
      -  
        intros g1 d1 st1 m1 LBL1 F1 fc1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
          (alloc & Eg1) _ CP1 _ LK1 ELK REP1 IH1 FR1 ESC1 ECF1 ALC1 SYS1 ERR1 OK1 _.
        rewrite (ret_pc_even GzLookSegP.PC_GLK_ERR); [| unfold GzLookSegP.PC_GLK_ERR; lia | reflexivity].
        apply (GzLoadWalkKitP.pf_implM_ret _ _ (false, g1) d1 st1 Q1 _); [reflexivity |].
        apply evt_done. unfold Q1. intros _ OKP TB. cbn [fst snd] in OKP, TB |- *.
        apply (GzLoadWalkKitP.pf_implM_ret _ _ (-1, g1) d1 st1 QP _); [apply HKF |].
        pose proof CP1 as ((MI1 & ST1 & _ & HR1 & LR1 & RP1 & _) & _ & ND1' & _).
        rewrite USP in ST1.
        replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32)) by (rewrite ESP; reflexivity).
        eapply evt_cut.
        { eapply (GzLookSegP.glk_after_error p lo).
          - rewrite ESP. replace (SP + -32) with (SP - 32) by lia. exact FR1.
          - rewrite ESP. exact ST1.
          - rewrite ESP. exact (proj1 SPX).
          - rewrite ESP. exact (proj2 SPX).
          - exact MI1. }
        intros ms' Hms'. unfold GzLookSegP.glk_ret in Hms'.
        destruct Hms' as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & m2
                          & Ems & MU2 & WM2 & MI2 & STK2 & _).
        subst ms'.
        apply evt_done.
        assert (FR2 : rw_cells psegsS m2 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
        { replace (SP + -32) with (SP - 32) by lia. exact (cells_munch_nil m1 m2 _ _ FR1 MU2 WM2). }
        assert (SK2 : stk psegsS m2 (SP + -32) SP).
        { pose proof (Frame.stk_of_rw_cells psegsS m2 _ _ FR2) as SK. cbn [cells_size csize Nat.add] in SK.
          replace (SP + -32 + Z.of_nat 32) with SP in SK by lia. exact SK. }
        assert (NDg : List.NoDup (gz_blks g)) by exact (proj1 (NoDup_ListNoDup _) (proj1 IH)).
        assert (ESF : gz_self g = gz_self g0).
        { pose proof (f_equal (@hd_error N) EBL) as E. cbn in E. congruence. }
        pose proof (GZ_RHEAP_NODUP st (LB ++ LBL) m HRm) as NDb. rewrite map_app in NDb.
        pose proof (GZ_RHEAP_NODUP st1 (LB ++ LBL1) m1 HR1) as NDb1. rewrite map_app in NDb1.
        subst g1.
        assert (E3 : gz_error_m g ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) alloc
                     = gz_set_msg GzNoMsg (gz_set_err ZIface.Z_MEM_ERROR g)) by reflexivity.
         
        assert (CPm : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                        (Z_to_bv 64 (SP + -32)) tp LB LBL0
                        (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st1 d1 m1 LBL1
                        fc1 B).
        { eapply cpost_mono; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP CP1) |].
          intros a [H | H]; [exact H | left].
          unfold GzOpenS.gz_error_x in H.
          destruct H as [H | [H | (b & Hb & (b' & k' & Ib' & Lk' & Hk'))]]; [left; lia | left; lia |].
          destruct Ib' as [<- | []].
          unfold gz_msg_freed in Hb. destruct (gz_msg g) as [|bm sm] eqn:Em; [discriminate |].
          match type of Hb with context [if ?c then _ else _] => destruct c end; [discriminate |].
          injection Hb as Eb. subst bm.
          assert (Ob : In b (gz_owned g)) by exact (in_owned_msg g b sm Em).
          assert (Bb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Ob).
          right. exists b, k'. split; [rewrite <- EBL; exact Bb |].
          split; [rewrite <- ESF; exact (owned_not_self _ g p b HAPg HSg Ob) |].
          split; [rewrite <- (MK b Bb); exact Lk' | exact Hk']. }
        apply (HQ (-1) _ d1 st1 m2 LBL1 F1 fc1).
        +  
          eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                    sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                    GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                    _ _ m0 st0 d0 LB LBL0 r1 (Z_to_bv 64 SP) (Z_to_bv 64 (SP + -32)) tp fc0 fc1 lo B m0' m1 m2 _ _ st1 d1
                    LBL1 CPRE);
            [ rewrite ESP, USP; clear - HD_LOOK64; lia | | exact WM1 | exact CPm | | exact WM2 | exact MI2
            | rewrite ESP, USP; exact SK2 | intros a Ha; left; exact Ha ].
          * intros x Hx _. apply MU1. rewrite ESP, USP in Hx. cbn [Frame.outside]. split; [exact Hx | exact I].
          * intros x _ _. apply MU2. cbn [Frame.outside]. exact I.
        + exact (lkeep_trans d0 d d1 LBL0 LBL LBL1 LK LK1 OK1 LT0 ltac:(lia) HL0 LRm (nodup_app_r _ _ NDb)).
        + exact OKP.
        +  
          split; [split |].
          { exact (gzrep_agree psegsS gz_defrep gz_infrep m1 m2 _ _ p _ FDH FIH REP1 WM2 (fun _ _ => eq_refl)
                     (fun a _ => MU2 (wa a) I)). }
          { apply GzReadFacts.rhinv_error_m; [exact RH | right; right; right; right; right; left; reflexivity]. }
          cbn [snd]. rewrite E3. split.
          { unfold GzReadRun.gz_wq. cbn [gz_set_msg gz_set_err gz_strm]. rewrite ES. intros z0 s0 E0. discriminate E0. }
          split.
          { unfold GzReadRun.gz_ui. cbn [gz_set_msg gz_set_err gz_strm]. rewrite ES. intros z0 s0 E0. discriminate E0. }
          intros _. cbn [gz_set_msg gz_set_err gz_avail_in].
          pose proof RH as (_ & _ & HSZ3 & _ & _ & HAI3 & _).
          destruct HSZ3 as [(S0 & _) | (_ & bi & ii & bo & oo & E0 & _)]; [| rewrite EI in E0; discriminate E0].
          lia.
        +  
          intros b0 I0 I3.
          destruct (GzFpKeepP.err0_blks g alloc b0 NDg I3) as (Ib0 & NF).
          destruct IH as (_ & HINi & _).
          destruct (HINi b0 Ib0) as (kb0 & Lkb0 & _).
          assert (LU : ZHooksD.blk_lookup b0 (DState.d_blocks d) = Some (blk_id kb0, blk_size kb0))
            by exact (GZ_BMAP_LOOKUP _ _ b0 kb0 LRm Lkb0).
          assert (LU1 : ZHooksD.blk_lookup b0 (DState.d_blocks d1) = Some (blk_id kb0, blk_size kb0))
            by exact (ELK b0 _ LU NF).
          assert (Ik1 : In kb0 LBL1) by exact (LK1 b0 _ kb0 LU LU1 Lkb0).
          assert (M1 : bmapS (DState.d_blocks d1) LBL1 b0 = Some kb0)
            by exact (GZ_BMAP_KEEP _ _ _ _ b0 kb0 LRm LR1 (nodup_app_r _ _ NDb1) Lkb0
                        ltac:(rewrite LU, LU1; reflexivity) Ik1).
          rewrite M1, <- (MK b0 Ib0), Lkb0. reflexivity.
        + unfold GzReadRun.gz_msgok. rewrite E3. cbn [gz_set_msg gz_set_err gz_msg]. intros _. reflexivity.
        + unfold GzReadRun.gz_rdWB. rewrite E3. cbn [gz_set_msg gz_set_err gz_strm gz_in]. rewrite ES, EI.
          split; [intros z0 s0 E0; discriminate E0 | exact I].
        + exact (in_heap_app _ _ LB LBL1 IH1).
        + split; [| split].
          * unfold GzReadPW2.rd_f2. rewrite E3. cbn [gz_set_msg gz_set_err gz_fd]. rewrite SYS1, EFD.
            exact RF2.
          * rewrite SYS1. exact SWd.
          * exact (ERR1 EERR).
    Qed.
     
    

    Local Lemma look1_after_init :
        forall
        (_ : RHEAP st0 (@app block LB LBL0) m0)
        (_ : lbl_relS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0) LBL0)
        (_ : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0)))
        (_ : Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) SP)) B)
        (_ : stk psegsS m0 lo (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) SP)))
        (_ : Z.le lo (Z.sub (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) SP)) GZLOOK_D))
        (_ : mem_inv psegsS m0)
        (_ : Z.le (@ATOP rc) lo)
        (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) tp (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATPS))
        (_ : Z.le B (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
        (_ : Z.le Z0 (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d0))
        (_ : Z.lt (Z.add (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d0) (Zpos (xO (xO xH)))) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH)))))))
        (_ : @Forall (prod N (prod bptr Z)) (fun x : prod N (prod bptr Z) => Z.lt (Z.of_N (@fst N (prod bptr Z) x)) (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d0)) (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0))
        (_ : @NoDup N (gz_blks g0))
        (_ : forall (b : N)
        (_ : @In N b (gz_blks g0)), @ex block (fun k0 : block => and (@eq (option block) (bmapS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0) LBL0 b) (@Some block k0)) (@In block k0 (@app block LB LBL0))))
        (_ : @List.NoDup N (gz_blks g0))
        (_ : @incl N (gz_blks g0) (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0)))
        (_ : GzReadPW2.rd_f2 g0 d0)
        (_ : SysState.sys_wf (DslZlibS.zt_sys (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d0)))
        (_ : and (Z.le (Z.opp (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))) (DslZlibS.zt_errno (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d0))) (Z.lt (DslZlibS.zt_errno (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d0)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))))
        (_ : GzReadRunPf.ilt g0)
        (_ : GzReadRun.gz_msgok g0)
        (_ : GzPathS.gz_path_ok g0)
        (_ : and (Z.le Z0 (gz_avail_in g0)) (Z.le (gz_avail_in g0) (gz_size g0)))
        (_ : and (Z.le (Zpos (xO (xO (xO xH)))) (gz_want g0)) (Z.le (gz_want g0) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))
        (_ : forall _ : @eq Z (gz_size g0) Z0, and (@eq (option (prod N (list Z))) (gz_in g0) (@None (prod N (list Z)))) (and (@eq (option (prod N (list Z))) (gz_out g0) (@None (prod N (list Z)))) (@eq gzstrm (gz_strm g0) GzNoStrm)))
        (_ : @eq (option (prod N (list Z))) (gz_in g0) (@None (prod N (list Z))))
        (_ : @eq (option (prod N (list Z))) (gz_out g0) (@None (prod N (list Z))))
        (_ : @eq gzstrm (gz_strm g0) GzNoStrm)
        (_ : Z.le (Z.add p (Zpos (xO (xO (xO (xI (xI (xI (xI xH))))))))) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))
        (_ : @eq Z (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) SP)) SP)
        (_ : and (Z.le lo (Z.sub SP (Zpos (xO (xO (xO (xO (xO (xO xH))))))))) (Z.lt SP (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH))))))))) (pa ma ia oa nx stz jk hw ef rs fn ni no ao : Z) (q1 q2 z1 z2 : list (bv (Npos (xO (xO (xO xH))))))
        (_ : blk_is (bmapS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0) LBL0) (gz_self g0) p (Zpos (xO (xO (xO (xI (xI (xI (xI xH)))))))))
        (_ : rw_cells psegsS m0 p (gz_cells g0 pa ma ia oa nx stz jk hw ef rs fn ni no ao q1 q2 z1 z2))
        (_ : @eq nat (@length (bv (Npos (xO (xO (xO xH))))) q1) (S (S (S (S O)))))
        (_ : @eq nat (@length (bv (Npos (xO (xO (xO xH))))) q2) (S (S (S (S O)))))
        (_ : @eq nat (@length (bv (Npos (xO (xO (xO xH))))) z1) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))
        (_ : @eq nat (@length (bv (Npos (xO (xO (xO xH))))) z2) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        (_ : gz_ranges g0)
        (_ : gzrest psegsS gz_defrep gz_infrep m0 (bmapS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0) LBL0) p g0 pa ma ia oa)
        (_ : forall _ : @eq bool (gz_bufs g0) false, and (@eq (option (prod N (list Z))) (gz_in g0) (@None (prod N (list Z)))) (@eq (option (prod N (list Z))) (gz_out g0) (@None (prod N (list Z)))))
        (_ : or (@eq Z (gz_mode g0) GZ_READ) (@eq Z (gz_mode g0) GZ_WRITE))
        (_ : gz_apart (bmapS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0) LBL0) g0 p)
        (_ : rw_cells psegsS m0 p (GzLookSegP.glk_hd (gz_have g0) match gz_next_live g0 return Z with | true => Z.add oa (gz_next g0) | false => nx end (gz_pos g0) (gz_mode g0) (gz_fd g0) pa Z0 (gz_want g0) ia oa (gz_direct g0) (pick (gz_rd g0) (gz_junk g0) jk) (pick (gz_rd g0) (gz_how g0) hw) (gz_again g0) (pick (gz_rd g0) (gz_start g0) stz) (pick (gz_rd g0) (gz_eof g0) ef) (gz_past g0) (gz_level g0) (gz_strategy g0) (pick (negb (gz_rd g0)) (gz_reset g0) rs) (gz_skip g0) (gz_err g0) ma q1 q2 (le4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (pick (negb (gz_rd g0)) (gz_finish g0) fn)))))
        (_ : @eq Z (Z.modulo p (Zpos (xO (xO (xO xH))))) Z0)
        (_ : and (Z.lt Z0 (gz_want g0)) (Z.lt (gz_want g0) (Z.pow (Zpos (xO xH)) (Zpos (xO (xI (xI (xI xH)))))))),
        let CC : M PState (prod (prod bool gzst) (DState.dstate bptr DslZlibS.zt DslZlibS.zobj)) := @ZHooksS.zliftS PState bptr raw_malloc raw_free (prod bool gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @ZIface.sbind ZHooksS.zgS (option (prod Prog.blk (forall _ : Z, Z))) (prod bool gzst) (@ZHooksS.gh_malloc ZHooksS.zgS hk (gz_want g0)) (fun ri : option (prod Prog.blk (forall _ : Z, Z)) => @ZIface.sbind ZHooksS.zgS (option (prod Prog.blk (forall _ : Z, Z))) (prod bool gzst) (@ZHooksS.gh_malloc ZHooksS.zgS hk (Z.modulo (Z.mul (Zpos (xO xH)) (gz_want g0)) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))) (fun ro : option (prod Prog.blk (forall _ : Z, Z)) => la_cases g0 ri ro hk))) d0 in forall
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (m0' : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH)))))) (j : list (bv (Npos (xO (xO (xO xH))))))
        (_ : rw_cells psegsS m0' (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))) (@cons cell (CB (S (S (S (S (S (S (S (S O)))))))) j) (@cons cell (C8 r9) (@cons cell (C8 r8) (@cons cell (C8 r1) (@nil cell))))))
        (_ : stk psegsS m0' lo (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))))
        (_ : rw_cells psegsS m0' p (GzLookSegP.glk_hd (gz_have g0) match gz_next_live g0 return Z with | true => Z.add oa (gz_next g0) | false => nx end (gz_pos g0) (gz_mode g0) (gz_fd g0) pa Z0 (gz_want g0) ia oa (gz_direct g0) (pick (gz_rd g0) (gz_junk g0) jk) (pick (gz_rd g0) (gz_how g0) hw) (gz_again g0) (pick (gz_rd g0) (gz_start g0) stz) (pick (gz_rd g0) (gz_eof g0) ef) (gz_past g0) (gz_level g0) (gz_strategy g0) (pick (negb (gz_rd g0)) (gz_reset g0) rs) (gz_skip g0) (gz_err g0) ma q1 q2 (le4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (pick (negb (gz_rd g0)) (gz_finish g0) fn)))))
        (_ : munch (@cons (prod Z Z) (@pair Z Z (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))) SP) (@nil (prod Z Z))) m0 m0')
        (_ : wmono psegsS m0 m0')
        (_ : mem_inv psegsS m0')
        (_ : @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S (Z.sub GZLOOK_D (Zpos (xO (xO (xO (xO (xO xH))))))) GzReadP.GZLOOK_TICKS_S m0' st0 d0 LB LBL0 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) GzLookSegP.PC_GLK_MIN) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) tp fc0 lo B) (bi : Prog.blk) (fi : forall _ : Z, Z) (es1 : list ZHooksD.zev) (d1 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st1 : PState) (gh1 : ZHooksS.zgS)
        (_ : @eq (Prog.M (prod (option (prod Prog.blk (forall _ : Z, Z))) ZHooksS.zgS)) (@ZHooksS.gh_malloc ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) (gz_want g0) (@ZHooksS.gs0 bptr d0)) (@Prog.MRet (prod (option (prod Prog.blk (forall _ : Z, Z))) ZHooksS.zgS) (@pair (option (prod Prog.blk (forall _ : Z, Z))) ZHooksS.zgS (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bi fi)) gh1)))
        (_ : @eq Z (DslZlibS.zt_errno (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d1)) (ZHooksS.gs_errno gh1))
        (_ : @eq SysState.sysS (DslZlibS.zt_sys (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d1)) (ZHooksS.gs_sys gh1))
        (_ : @eq (list N) (GzRunS.gz_kept (gz_blks g0) es1) (@app N (gz_blks g0) (@cons Prog.blk bi (@nil Prog.blk))))
        (_ : GzRunS.gz_events_ok (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d0) (gz_blks g0) (@nil N) es1)
        (_ : Z.le (Z.of_nat (GzRunS.gz_ntick es1)) (Zpos xH))
        (_ : @eq Z (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d1) (GzRunFacts.gz_tick_end (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d0) es1))
        (_ : @eq Z (@DState.d_sched32 bptr DslZlibS.zt DslZlibS.zobj d1) (@DState.d_sched32 bptr DslZlibS.zt DslZlibS.zobj d0))
        (_ : @eq (list Z) (@DState.d_cfg bptr DslZlibS.zt DslZlibS.zobj d1) (@DState.d_cfg bptr DslZlibS.zt DslZlibS.zobj d0))
        (_ : SysState.sys_wf (DslZlibS.zt_sys (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d1)))
        (_ : GzKeepSeqP.gz_oldkeep d0 d1)
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) (fc1 : bv (Npos (xO (xO (xO (xO (xO xH))))))) (m1 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH)))))) (LBL1 : list block) (inb : Z)
        (_ : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) tp LB LBL0 (fun _ : Z => False) lo m0' st1 d1 m1 LBL1 fc1 B)
        (_ : GzMallocCalleeS.malloc_res psegsS (gz_want g0) d0 LBL0 (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bi fi)) inb d1 LBL1 m1)
        (_ : @eq Z (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))))
        (_ : mem_inv psegsS m1)
        (_ : stk psegsS m1 lo (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))))
        (_ : rauxv_okS m1 B)
        (_ : RHEAP st1 (@app block LB LBL1) m1)
        (_ : lbl_relS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d1) LBL1)
        (_ : rpresS (@app block LB LBL0) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))) (fun a : Z => or False (GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATPS) a)) m0' m1)
        (_ : TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m1 (DslZlibS.zt_sys (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d1)))
        (_ : rw_cells psegsS m1 (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) tp) (Zneg (xO (xO (xI (xO (xO (xI (xO xH))))))))) (@cons cell (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (DslZlibS.zt_errno (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d1)))) (@nil cell)))
        (_ : sched_rep m1 d1)
        (_ : forall (k0 : block)
        (_ : @In block k0 LBL0), or (@In block k0 LBL1) (forall (a : Z)
        (_ : and (Z.le (blk_addr k0) a) (Z.lt a (Z.add (blk_addr k0) (blk_size k0)))), False))
        (_ : GzCallP.gz_xpost fc1 st1)
        (_ : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d1)))
        (_ : GzCallP.gz_ids_ok (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d1) (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d1))
        (_ : RHEAP st0 (@app block LB LBL0) m0')
        (_ : blk_is (bmapS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0) LBL0) (gz_self g0) p (Zpos (xO (xO (xO (xI (xI (xI (xI xH)))))))))
        (_ : forall (a : Z)
        (_ : and (Z.le p a) (Z.lt a (Z.add p (Zpos (xO (xO (xO (xI (xI (xI (xI xH))))))))))), GzCallP.gz_in_blks (@app block LB LBL0) a)
        (_ : rw_cells psegsS m1 p (GzLookSegP.glk_hd (gz_have g0) match gz_next_live g0 return Z with | true => Z.add oa (gz_next g0) | false => nx end (gz_pos g0) (gz_mode g0) (gz_fd g0) pa Z0 (gz_want g0) ia oa (gz_direct g0) (pick (gz_rd g0) (gz_junk g0) jk) (pick (gz_rd g0) (gz_how g0) hw) (gz_again g0) (pick (gz_rd g0) (gz_start g0) stz) (pick (gz_rd g0) (gz_eof g0) ef) (gz_past g0) (gz_level g0) (gz_strategy g0) (pick (negb (gz_rd g0)) (gz_reset g0) rs) (gz_skip g0) (gz_err g0) ma q1 q2 (le4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (pick (negb (gz_rd g0)) (gz_finish g0) fn)))))
        (_ : rw_cells psegsS m1 (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))) (@cons cell (CB (S (S (S (S (S (S (S (S O)))))))) j) (@cons cell (C8 r9) (@cons cell (C8 r8) (@cons cell (C8 r1) (@nil cell))))))
        (_ : and (Z.le Z0 inb) (Z.lt inb (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))),
        let CC1 : M PState (prod (prod bool gzst) (DState.dstate bptr DslZlibS.zt DslZlibS.zobj)) := @ZHooksS.zliftS PState bptr raw_malloc raw_free (prod bool gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @ZIface.sbind ZHooksS.zgS (option (prod Prog.blk (forall _ : Z, Z))) (prod bool gzst) (@ZHooksS.gh_malloc ZHooksS.zgS hk (Z.modulo (Z.mul (Zpos (xO xH)) (gz_want g0)) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))) (fun ro : option (prod Prog.blk (forall _ : Z, Z)) => la_cases g0 (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bi fi)) ro hk)) d1 in forall
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (m2 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
        (_ : stk psegsS m2 lo (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))))
        (_ : rw_cells psegsS m2 p (GzLookSegP.glk_hd (gz_have g0) match gz_next_live g0 return Z with | true => Z.add oa (gz_next g0) | false => nx end (gz_pos g0) (gz_mode g0) (gz_fd g0) pa Z0 (gz_want g0) inb oa (gz_direct g0) (pick (gz_rd g0) (gz_junk g0) jk) (pick (gz_rd g0) (gz_how g0) hw) (gz_again g0) (pick (gz_rd g0) (gz_start g0) stz) (pick (gz_rd g0) (gz_eof g0) ef) (gz_past g0) (gz_level g0) (gz_strategy g0) (pick (negb (gz_rd g0)) (gz_reset g0) rs) (gz_skip g0) (gz_err g0) ma q1 q2 (le4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (pick (negb (gz_rd g0)) (gz_finish g0) fn)))))
        (_ : munch (@cons (prod Z Z) (@pair Z Z p (Z.add p GzLookSegP.GZ_OFF_STRM)) (@nil (prod Z Z))) m1 m2)
        (_ : wmono psegsS m1 m2)
        (_ : mem_inv psegsS m2)
        (_ : @eq Z (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d1) (Z.add (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d0) (Z.of_nat (GzRunS.gz_ntick es1))))
        (_ : forall (a : Z)
        (_ : and (Z.le p a) (Z.lt a (Z.add p (Zpos (xO (xO (xO (xI (xI (xI (xI xH))))))))))), GzCallP.gz_in_blks (@app block LB LBL1) a)
        (_ : rw_cells psegsS m2 (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))) (@cons cell (CB (S (S (S (S (S (S (S (S O)))))))) j) (@cons cell (C8 r9) (@cons cell (C8 r8) (@cons cell (C8 r1) (@nil cell))))))
        (_ : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) tp LB LBL0 (fun a : Z => or (gzfp (bmapS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0) LBL0) p g0 a) (GzReadP.no_buf a)) lo m0' st1 d1 m2 LBL1 fc1 B)
        (_ : @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S TMALLOC_STACK_S (Zpos xH) m2 st1 d1 LB LBL1 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) GzLookSegP.PC_GLK_MOUT) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) tp fc1 lo B)
        (_ : @eq Z (Z.modulo (Z.mul (Zpos (xO xH)) (gz_want g0)) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))) (Z.mul (Zpos (xO xH)) (gz_want g0))) (bo : Prog.blk) (fo : forall _ : Z, Z) (es2 : list ZHooksD.zev) (d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st2 : PState) (gh2 : ZHooksS.zgS)
        (_ : @eq (Prog.M (prod (option (prod Prog.blk (forall _ : Z, Z))) ZHooksS.zgS)) (@ZHooksS.gh_malloc ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) (Z.modulo (Z.mul (Zpos (xO xH)) (gz_want g0)) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))) (@ZHooksS.gs0 bptr d1)) (@Prog.MRet (prod (option (prod Prog.blk (forall _ : Z, Z))) ZHooksS.zgS) (@pair (option (prod Prog.blk (forall _ : Z, Z))) ZHooksS.zgS (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bo fo)) gh2)))
        (_ : @eq Z (DslZlibS.zt_errno (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d2)) (ZHooksS.gs_errno gh2))
        (_ : @eq SysState.sysS (DslZlibS.zt_sys (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d2)) (ZHooksS.gs_sys gh2))
        (_ : True)
        (_ : GzRunS.gz_events_ok (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d1) (@nil N) (@nil N) es2)
        (_ : Z.le (Z.of_nat (GzRunS.gz_ntick es2)) (Zpos xH))
        (_ : @eq Z (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d2) (GzRunFacts.gz_tick_end (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d1) es2))
        (_ : @eq Z (@DState.d_sched32 bptr DslZlibS.zt DslZlibS.zobj d2) (@DState.d_sched32 bptr DslZlibS.zt DslZlibS.zobj d1))
        (_ : @eq (list Z) (@DState.d_cfg bptr DslZlibS.zt DslZlibS.zobj d2) (@DState.d_cfg bptr DslZlibS.zt DslZlibS.zobj d1))
        (_ : SysState.sys_wf (DslZlibS.zt_sys (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d2)))
        (_ : GzKeepSeqP.gz_oldkeep d1 d2) (x0 x1 x2 e1 e2 e3 e4 e5 e6 e7 x3 x4 x5 x6 : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (F2 : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) (fc2 : bv (Npos (xO (xO (xO (xO (xO xH))))))) (m3 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH)))))) (LBL2 : list block) (outb : Z)
        (_ : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) tp LB LBL1 (fun _ : Z => False) lo m2 st2 d2 m3 LBL2 fc2 B)
        (_ : GzMallocCalleeS.malloc_res psegsS (Z.modulo (Z.mul (Zpos (xO xH)) (gz_want g0)) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))) d1 LBL1 (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bo fo)) outb d2 LBL2 m3)
        (_ : mem_inv psegsS m3)
        (_ : stk psegsS m3 lo (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))))
        (_ : rauxv_okS m3 B)
        (_ : RHEAP st2 (@app block LB LBL2) m3)
        (_ : lbl_relS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d2) LBL2)
        (_ : rpresS (@app block LB LBL1) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))) (fun a : Z => or False (GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATPS) a)) m2 m3)
        (_ : TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m3 (DslZlibS.zt_sys (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d2)))
        (_ : rw_cells psegsS m3 (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) tp) (Zneg (xO (xO (xI (xO (xO (xI (xO xH))))))))) (@cons cell (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (DslZlibS.zt_errno (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d2)))) (@nil cell)))
        (_ : sched_rep m3 d2)
        (_ : forall (k0 : block)
        (_ : @In block k0 LBL1), or (@In block k0 LBL2) (forall (a : Z)
        (_ : and (Z.le (blk_addr k0) a) (Z.lt a (Z.add (blk_addr k0) (blk_size k0)))), False))
        (_ : GzCallP.gz_xpost fc2 st2)
        (_ : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d2)))
        (_ : GzCallP.gz_ids_ok (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d2) (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d2))
        (_ : @eq Z (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d2) (Z.add (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d1) (Z.of_nat (GzRunS.gz_ntick es2))))
        (_ : RHEAP st1 (@app block LB LBL1) m2)
        (_ : rw_cells psegsS m3 p (GzLookSegP.glk_hd (gz_have g0) match gz_next_live g0 return Z with | true => Z.add oa (gz_next g0) | false => nx end (gz_pos g0) (gz_mode g0) (gz_fd g0) pa Z0 (gz_want g0) inb oa (gz_direct g0) (pick (gz_rd g0) (gz_junk g0) jk) (pick (gz_rd g0) (gz_how g0) hw) (gz_again g0) (pick (gz_rd g0) (gz_start g0) stz) (pick (gz_rd g0) (gz_eof g0) ef) (gz_past g0) (gz_level g0) (gz_strategy g0) (pick (negb (gz_rd g0)) (gz_reset g0) rs) (gz_skip g0) (gz_err g0) ma q1 q2 (le4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (pick (negb (gz_rd g0)) (gz_finish g0) fn)))))
        (_ : rw_cells psegsS m3 (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))) (@cons cell (CB (S (S (S (S (S (S (S (S O)))))))) j) (@cons cell (C8 r9) (@cons cell (C8 r8) (@cons cell (C8 r1) (@nil cell))))))
        (_ : and (Z.le Z0 outb) (Z.lt outb (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))
        (_ : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) tp LB LBL0 (fun a : Z => or (gzfp (bmapS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0) LBL0) p g0 a) (GzReadP.no_buf a)) lo m0' st2 d2 m3 LBL2 fc2 B)
        (_ : forall _ : or (@eq (option (prod Prog.blk (forall _ : Z, Z))) (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bi fi)) (@None (prod Prog.blk (forall _ : Z, Z)))) (@eq (option (prod Prog.blk (forall _ : Z, Z))) (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bo fo)) (@None (prod Prog.blk (forall _ : Z, Z)))), @implM PState psegsS (prod (prod bool gzst) (DState.dstate bptr DslZlibS.zt DslZlibS.zobj)) (@ZHooksS.zliftS PState bptr raw_malloc raw_free (prod bool gzst) ZHooksD.G0 (la_cases g0 (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bi fi)) (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bo fo))) d2) st2 Q1 (MS (mkR (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) GzLookSegP.PC_GLK_MOUT) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) gp tp x0 x1 x2 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) p) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) outb) e1 e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6) F2 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) GzLookSegP.PC_GLK_MOUT) fc2 (@None (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) m3 (seg_rom psegsS)))
        (_ : rw_cells psegsS m0 (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (@cons cell (c8 match Z.eqb (gz_avail_in g0) Z0 return Z with | true => ni | false => gz_ptr_val ia (gz_next_in g0) end) (@cons cell (c4 (gz_avail_in g0)) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z1) (@cons cell (c8 match gz_has_def g0 return Z with | true => gz_ptr_val oa (gz_next_out g0) | false => no end) (@cons cell (c4 (pick (gz_has_def g0) (gz_avail_out g0) ao)) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) z2) (@nil cell))))))))
        (_ : @eq Z (Z.of_nat (cells_size (@cons cell (c8 match Z.eqb (gz_avail_in g0) Z0 return Z with | true => ni | false => gz_ptr_val ia (gz_next_in g0) end) (@cons cell (c4 (gz_avail_in g0)) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z1) (@cons cell (c8 match gz_has_def g0 return Z with | true => gz_ptr_val oa (gz_next_out g0) | false => no end) (@cons cell (c4 (pick (gz_has_def g0) (gz_avail_out g0) ao)) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) z2) (@nil cell))))))))) (Zpos (xO (xO (xO (xO (xI (xI xH))))))))
        (_ : rw_cells psegsS m3 (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (@cons cell (c8 match Z.eqb (gz_avail_in g0) Z0 return Z with | true => ni | false => gz_ptr_val ia (gz_next_in g0) end) (@cons cell (c4 (gz_avail_in g0)) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) (@app (bv (Npos (xO (xO (xO xH))))) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z1) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z1))) (@cons cell (c8 match gz_has_def g0 return Z with | true => gz_ptr_val oa (gz_next_out g0) | false => no end) (@cons cell (c4 (pick (gz_has_def g0) (gz_avail_out g0) ao)) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@app (bv (Npos (xO (xO (xO xH))))) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z2) (@app (bv (Npos (xO (xO (xO xH))))) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z2)) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2)))) (@nil cell))))))))
        (_ : @eq nat (@length (bv (Npos (xO (xO (xO xH))))) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z1)) (S (S (S (S O)))))
        (_ : @eq nat (@length (bv (Npos (xO (xO (xO xH))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z1)) (S (S (S (S (S (S (S (S O)))))))))
        (_ : @eq nat (@length (bv (Npos (xO (xO (xO xH))))) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z2)) (S (S (S (S O)))))
        (_ : @eq nat (@length (bv (Npos (xO (xO (xO xH))))) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z2))) (S (S (S (S (S (S (S (S O)))))))))
        (_ : @eq nat (@length (bv (Npos (xO (xO (xO xH))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2)) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        (_ : rw_cells psegsS m3 (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (RehostTac.zs_head match Z.eqb (gz_avail_in g0) Z0 return Z with | true => ni | false => gz_ptr_val ia (gz_next_in g0) end (gz_avail_in g0) (bytes_le_to_Z (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z1)) match gz_has_def g0 return Z with | true => gz_ptr_val oa (gz_next_out g0) | false => no end (pick (gz_has_def g0) (gz_avail_out g0) ao) (bytes_le_to_Z (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z2))) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z1) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z2)))
        (_ : rw_cells psegsS m3 (Z.add (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (Zpos (xO (xO (xO (xO (xI xH))))))) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2)) (@nil cell)))
        (_ : rw_cells psegsS m3 (Z.add p (Zpos (xO (xO (xO (xI (xI (xI (xO xH))))))))) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (bytes_le_to_Z (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2))))) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (bytes_le_to_Z (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2)))))) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (bytes_le_to_Z (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2)))))) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (bytes_le_to_Z (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2)))))) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (bytes_le_to_Z (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2)))))) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2))) (@nil cell))))))))
        (_ : Z.lt Z0 inb)
        (_ : Z.lt Z0 outb),
        let CC2 : M PState (prod (prod bool gzst) (DState.dstate bptr DslZlibS.zt DslZlibS.zobj)) := @ZHooksS.zliftS PState bptr raw_malloc raw_free (prod bool gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => la_cases g0 (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bi fi)) (@Some (prod Prog.blk (forall _ : Z, Z)) (@pair Prog.blk (forall _ : Z, Z) bo fo)) hk) d2 in forall
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
        (_ : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (m4 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
        (_ : stk psegsS m4 lo (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))))
        (_ : rw_cells psegsS m4 p (GzLookSegP.glk_hd (gz_have g0) match gz_next_live g0 return Z with | true => Z.add oa (gz_next g0) | false => nx end (gz_pos g0) (gz_mode g0) (gz_fd g0) pa (gz_want g0) (gz_want g0) inb outb (gz_direct g0) (pick (gz_rd g0) (gz_junk g0) jk) (pick (gz_rd g0) (gz_how g0) hw) (gz_again g0) (pick (gz_rd g0) (gz_start g0) stz) (pick (gz_rd g0) (gz_eof g0) ef) (gz_past g0) (gz_level g0) (gz_strategy g0) (pick (negb (gz_rd g0)) (gz_reset g0) rs) (gz_skip g0) (gz_err g0) ma q1 q2 (le4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (pick (negb (gz_rd g0)) (gz_finish g0) fn)))))
        (_ : rw_cells psegsS m4 (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (RehostTac.zs_head Z0 Z0 (bytes_le_to_Z (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z1)) match gz_has_def g0 return Z with | true => gz_ptr_val oa (gz_next_out g0) | false => no end (pick (gz_has_def g0) (gz_avail_out g0) ao) (bytes_le_to_Z (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z2))) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z1) (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S O)))) z2)))
        (_ : rw_cells psegsS m4 (Z.add p (Zpos (xO (xO (xO (xI (xI (xI (xO xH))))))))) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (bytes_le_to_Z (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2))))) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (bytes_le_to_Z (@firstn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2)))))) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) Z0)) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) Z0)) (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) Z0)) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@skipn (bv (Npos (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) z2))) (@nil cell))))))))
        (_ : munch (@cons (prod Z Z) (@pair Z Z p (Z.add p RehostTac.GZ_STATE_SIZE)) (@nil (prod Z Z))) m3 m4)
        (_ : wmono psegsS m3 m4)
        (_ : mem_inv psegsS m4)
        (_ : rw_cells psegsS m4 (Z.add SP (Zneg (xO (xO (xO (xO (xO xH))))))) (@cons cell (CB (S (S (S (S (S (S (S (S O)))))))) j) (@cons cell (C8 r9) (@cons cell (C8 r8) (@cons cell (C8 r1) (@nil cell))))))
        (_ : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) tp LB LBL0 (fun a : Z => or (gzfp (bmapS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d0) LBL0) p g0 a) (GzReadP.no_buf a)) lo m0' st2 d2 m4 LBL2 fc2 B)
        (_ : @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S IINIT2_STACK_S IINIT2_TICKS_S m4 st2 d2 LB LBL2 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) GzLookSegP.PC_GLK_INIT) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) tp fc2 lo B) (ost : option InflateState.inflate_state) (zr : ZIface.ZRet) (es3 : list ZHooksD.zev) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st3 : PState) (ms3 : machine_state) (gh3 : ZHooksS.zgS)
        (_ : @eq (Prog.M (prod (prod (option InflateState.inflate_state) ZIface.ZRet) ZHooksS.zgS)) (@Inflate.inflateInit2_m InflateState.ivar_16 ZHooksS.zgS (@ZHooksS.gh_z ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0)) (ZIface.mkZCall (@nil Z) Z0 ZIface.zstrm0) (Zpos (xI (xI (xI (xI xH))))) (@ZHooksS.gs0 bptr d2)) (@Prog.MRet (prod (prod (option InflateState.inflate_state) ZIface.ZRet) ZHooksS.zgS) (@pair (prod (option InflateState.inflate_state) ZIface.ZRet) ZHooksS.zgS (@pair (option InflateState.inflate_state) ZIface.ZRet ost zr) gh3)))
        (_ : @eq Z (DslZlibS.zt_errno (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d3)) (ZHooksS.gs_errno gh3))
        (_ : @eq SysState.sysS (DslZlibS.zt_sys (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d3)) (ZHooksS.gs_sys gh3))
        (_ : GzReadRunPf.rinit (@nil N) (@pair (option InflateState.inflate_state) ZIface.ZRet ost zr) (GzRunS.gz_kept (@nil N) es3))
        (_ : GzRunS.gz_events_ok (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d2) (@nil N) (@nil N) es3)
        (_ : Z.le (Z.of_nat (GzRunS.gz_ntick es3)) (Zpos xH))
        (_ : @eq Z (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d3) (GzRunFacts.gz_tick_end (@DState.d_alloc_n bptr DslZlibS.zt DslZlibS.zobj d2) es3))
        (_ : @eq Z (@DState.d_sched32 bptr DslZlibS.zt DslZlibS.zobj d3) (@DState.d_sched32 bptr DslZlibS.zt DslZlibS.zobj d2))
        (_ : @eq (list Z) (@DState.d_cfg bptr DslZlibS.zt DslZlibS.zobj d3) (@DState.d_cfg bptr DslZlibS.zt DslZlibS.zobj d2))
        (_ : SysState.sys_wf (DslZlibS.zt_sys (@DState.d_t bptr DslZlibS.zt DslZlibS.zobj d3)))
        (_ : GzKeepSeqP.gz_oldkeep d2 d3)
        (_ : @GzReadCalleeS.callee_postR psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (prod (option InflateState.inflate_state) ZIface.ZRet) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) GzLookSegP.PC_GLK_INIT) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add SP (Zneg (xO (xO (xO (xO (xO xH)))))))) gp tp (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) p) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))))) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL2 lo B m4 (fun a : Z => and (Z.le (Z.add (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (Zpos (xO (xO (xI xH))))) a) (Z.lt a (Z.add (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) GzReadCalleeS.ZSTRM_SIZE_R))) (fun res : prod (option InflateState.inflate_state) ZIface.ZRet => ZIface.zr_rc (@snd (option InflateState.inflate_state) ZIface.ZRet res)) (fun (res : prod (option InflateState.inflate_state) ZIface.ZRet) (d' : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL' : list block) (m' : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH)))))) => match res return Prop with | @pair _ _ os zr0 => @ex (list N) (fun G : list N => and (GzReadCalleeS.granted_post bmapS IINIT2_TICKS_S d2 d' LBL2 LBL' G) (and (and (Z.le (Z.opp (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))) (ZIface.zr_rc zr0)) (Z.lt (ZIface.zr_rc zr0) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH)))))))) match os return Prop with | @Some _ s => and (@eq Z (ZIface.zr_rc zr0) ZIface.Z_OK) (and (@Permutation N G (gz_inf_blks s)) (and (gz_infrep m' (bmapS (@DState.d_blocks bptr DslZlibS.zt DslZlibS.zobj d') LBL') (Z.add p (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (ZIface.zr_strm zr0) s) (@eq Z (InflateState.is_head s) Z0))) | @None _ => and (@eq Z (ZIface.zr_rc zr0) ZIface.Z_MEM_ERROR) (@eq (list N) G (@nil N)) end)) end) (@pair (prod (option InflateState.inflate_state) ZIface.ZRet) (DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (@pair (option InflateState.inflate_state) ZIface.ZRet ost zr) d3) st3 ms3), @implM PState psegsS (prod (prod bool gzst) (DState.dstate bptr DslZlibS.zt DslZlibS.zobj)) (@ZHooksS.zliftS PState bptr raw_malloc raw_free (prod bool gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => match ost return ZIface.SM ZHooksS.zgS (prod bool gzst) with | @Some _ st => @ZIface.sret ZHooksS.zgS (prod bool gzst) (@pair bool gzst true (gz_set_strm (GzInf (ZIface.zr_strm zr) st) (gz_set_avail_in Z0 (gz_set_next_in (GpAt Z0) (gz_set_size (gz_want g0) (gz_set_out (@Some (prod Prog.blk (list Z)) (@pair Prog.blk (list Z) bo (GzReadM.init_bytes fo (Z.modulo (Z.mul (Zpos (xO xH)) (gz_want g0)) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))) (gz_set_in (@Some (prod Prog.blk (list Z)) (@pair Prog.blk (list Z) bi (GzReadM.init_bytes fi (gz_want g0)))) g0))))))) | @None _ => @ZIface.sbind ZHooksS.zgS unit (prod bool gzst) (@ZHooksS.gh_free ZHooksS.zgS hk bo) (fun _ : unit => @ZIface.sbind ZHooksS.zgS unit (prod bool gzst) (@ZHooksS.gh_free ZHooksS.zgS hk bi) (fun _ : unit => @ZIface.sbind ZHooksS.zgS gzst (prod bool gzst) (@GzErrorS.gz_error_h ZHooksS.zgS hk (gz_set_size Z0 (gz_set_out (@None (prod N (list Z))) (gz_set_in (@None (prod N (list Z))) (gz_set_avail_in Z0 (gz_set_next_in (GpAt Z0) (gz_set_size (gz_want g0) (gz_set_out (@Some (prod Prog.blk (list Z)) (@pair Prog.blk (list Z) bo (GzReadM.init_bytes fo (Z.modulo (Z.mul (Zpos (xO xH)) (gz_want g0)) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))) (gz_set_in (@Some (prod Prog.blk (list Z)) (@pair Prog.blk (list Z) bi (GzReadM.init_bytes fi (gz_want g0)))) g0)))))))) ZIface.Z_MEM_ERROR (@Some (list Z) GzqS.gz_oom_bytes)) (fun g2 : gzst => @ZIface.sret ZHooksS.zgS (prod bool gzst) (@pair bool gzst false g2)))) end) d3) st3 Q1 ms3.
    Proof using All.
      intros HR HL0 ND0 HSPB0 ST0 HLOD MI0 HATOP HTP HB47 AN0 BUD0
        LT0 NDg HINg NDown INCLown Hf2 HSW HER0 IL0 MO0 PO0 AI0
        WN0 Z00 I00 O00 N00 HPB64 ESP SPX pa ma ia oa
        nx stz jk hw ef rs fn ni no ao q1 q2
        z1 z2 Hself HCL LQ1 LQ2 LZ1 LZ2 HRG0 HREST0 HBF0 HMD0
        HAP0 GH0 HP8 HWANT CC t0' t1' t2' a1' a2' a3' a4'
        a5' a6' a7' t3' t4' t5' t6' m0' j FR1 STK1 GH1
        MU1 WM1 MI1 CPRE1 bi fi es1 d1 st1 gh1 Erun1 Eerr1
        Esys1 RW1 EVO1 Ent1 Ean1 Esc1 Ecf1 SW1 OK1 hq0 hq1 hq2
        hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10 hq11 hq12 hq13 F1
        fc1 m1 LBL1 inb Hcp1 Hres1 USP MI1' ST1' RX1 HR1 LR1
        RP1 SC1 EC1 SR1 KP1 XP1 ND1 ID1 HR0' SELF0 INB0 GH1m
        FR1m INR CC1 v0' v1' v2' c1 c2 c3 c4 c5 c6
        c7 v3' v4' v5' v6' m2 STK2 GH2 MU2 WM2 MI2 AN1
        INB1 FR2m CP2 CPRE2 W2 bo fo es2 d2 st2 gh2 Erun2
        Eerr2 Esys2 RW2 EVO2 Ent2 Ean2 Esc2 Ecf2 SW2 OK2 x0 x1
        x2 e1 e2 e3 e4 e5 e6 e7 x3 x4 x5 x6
        F2 fc2 m3 LBL2 outb Hcp2 Hres2 MI3 ST3 RX3 HR3 LR3
        RP3 SC3 EC3 SR3 KP3 XP3 ND3 ID3 AN2 HR2m GH3 FR3
        ONR CP3 FAILALL HT0 CST HT3 L1z L2z L3z L4z L5z ZS3
        R643 ZQ3 INP OUTP CC2 y0 y1 y2 f4 f5 f6 f7
        y3 y4 y5 y6 m4 STK4 GH4 ZS4 ZQ4 MU4 WM4 MI4
        FR4 CP4 CPRE3 ost zr es3 d3 st3 ms3 gh3 Erun3 Eerr3
        Esys3 RW3 EVO3 Ent3 Ean3 Esc3 Ecf3 SW3 OK3 HQ3.
                cbv beta iota in HQ3.
                destruct HQ3 as (z0 & zz1 & zz2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & z3 & z4 & z5 & z6 & F3 & fc3 & m5
                                 & LBL3 & Ems3 & Hcp3 & (G & GP & RCR & HOS)).
                subst ms3.
                rewrite (ret_pc_even GzLookSegP.PC_GLK_INIT); [| unfold GzLookSegP.PC_GLK_INIT; lia | reflexivity].
                pose proof Hcp3 as ((MI5 & ST5 & RX5 & HR5 & LR5 & RP5 & SC5 & EC5 & SR5 & KP5) & XP5 & ND5 & ID5).
                rewrite USP, HTP in RP5. rewrite USP in ST5.
                 
                assert (FR5 : rw_cells psegsS m5 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
                { pose proof CP4 as ((_ & _ & _ & HR4 & _) & _).
                  refine (frame_kept LB LBL2 SP _ m4 m5 [CB 8 j; C8 r9; C8 r8; C8 r1] st2 HR4 HSPA ltac:(lia) RP5 _ eq_refl
                            FR4).
                  intros a Ha [Hw | Hxs].
                  - cbv beta in Hw. unfold GzReadCalleeS.ZSTRM_SIZE_R in Hw. lia.
                  - rewrite <- HTP in Hxs. exact (HFX a Ha Hxs). }
                destruct ost as [st5|].
                *  
                  destruct HOS as (ERC & PG & HINF & HHEAD).
                  rewrite ERC.
                  replace (Z_to_bv 64 ZIface.Z_OK) with (Z_to_bv 64 0) by reflexivity.
                  replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                    by (rewrite ESP; reflexivity).
                  cbv beta iota.
                  eapply (GzLoadWalkKitP.pf_implM_ret _ _ _ d3 st3 Q1 _); [reflexivity |].
                  eapply evt_cut.
                  { eapply (GzLookSegP.glk_after_init_ok p lo).
                    - rewrite ESP. exact FR5.
                    - rewrite ESP. exact ST5.
                    - rewrite ESP. exact (proj1 SPX).
                    - rewrite ESP. exact (proj2 SPX).
                    - exact MI5. }
                  intros ms' Hms'. unfold GzLookSegP.glk_tst in Hms'.
                  destruct Hms' as (tq0 & tq1 & tq2 & tq3 & tq4 & tq5 & tq6 & tq7 & tq8 & tq9 & tq10 & tq11 & tq12 & tq13 & tq14 & tq15 & m6
                                    & Ems6 & _ & STK6 & _ & MU6 & WM6 & MI6).
                  subst ms'.
                  apply evt_done. unfold Q1. intros (kept & RLAW) OKP TB. cbn [fst snd] in RLAW, OKP, TB |- *.
                  rewrite ESP.
                   
                  match goal with |- context [k (true, ?G)] => set (g1 := G) in * end.
                  assert (G1E : g1 = la_g1z g0 bi fi bo fo (ZIface.zr_strm zr) st5) by reflexivity.
                  clearbody g1. subst g1.
                  set (g1 := la_g1z g0 bi fi bo fo (ZIface.zr_strm zr) st5) in *.
                  destruct RLAW as (RLA & RH1 & RWB1 & RWQ1 & RUI1).
                  pose proof Hrh as (MR0 & _).
                   
                  cbv beta iota delta [GzMallocCalleeS.malloc_res] in Hres1, Hres2.
                  destruct Hres1 as (Ebi & k1 & junk1 & EL1 & Ak1 & Sk1 & Ed1 & Cin1).
                  destruct Hres2 as (Ebo & k2 & junk2 & EL2 & Ak2 & Sk2 & Ed2 & Cout3).
                  rewrite W2 in Sk2, Cout3.
                  destruct GP as (GND & GAN & GFR & GLK & GLL & GBM & GSC & GCF).
                  pose proof CP4 as ((_ & _ & _ & HR4 & _) & _).
                  pose proof Hself as (k0 & Lk0 & Ak0 & Sk0).
                  assert (IK0 : In k0 LBL0) by exact (BMAP_IN _ _ _ _ Lk0).
                   
                  assert (DB1 : DState.d_blocks d1 = (bi, (blk_id k1, gz_want g0)) :: DState.d_blocks d0)
                    by (rewrite Ed1; reflexivity).
                  assert (DB2 : DState.d_blocks d2
                                = (bo, (blk_id k2, (2 * gz_want g0) mod 4294967296)) :: DState.d_blocks d1)
                    by (rewrite Ed2; reflexivity).
                  assert (ZBI : Z.of_N bi = DState.d_alloc_n d0) by (rewrite Ebi; apply Z2N.id; lia).
                  assert (BIL1 : Z.of_N bi < DState.d_alloc_n d1)
                    by (pose proof (proj1 ID1) as LT1; rewrite DB1 in LT1; exact (Forall_inv LT1)).
                  assert (ZBO : Z.of_N bo = DState.d_alloc_n d1) by (rewrite Ebo; apply Z2N.id; lia).
                  assert (BOL2 : Z.of_N bo < DState.d_alloc_n d2)
                    by (pose proof (proj1 ID3) as LT2; rewrite DB2 in LT2; exact (Forall_inv LT2)).
                  assert (INF : forall b, In b (gz_inf_blks st5) -> In b G)
                    by (intros b Hb; eapply Permutation_in; [apply Permutation_sym; exact PG | exact Hb]).
                  assert (NDG : List.NoDup G) by first [exact GND | exact (proj1 (NoDup_ListNoDup _) GND)].
                  assert (NDinf : List.NoDup (gz_inf_blks st5)) by (eapply Permutation_NoDup; [exact PG | exact NDG]).
                  assert (IDg0 : forall b, In b (gz_blks g0) -> Z.of_N b < DState.d_alloc_n d0).
                  { intros b Hb. pose proof (INCLown b Hb) as Hm. apply in_map_iff in Hm. destruct Hm as (y & <- & Hy).
                    exact (proj1 (Forall_forall _ _) LT0 y Hy). }
                   
                  assert (LL03 : forall kq, In kq LBL0 -> In kq LBL3).
                  { intros kq Hk. apply GLL. rewrite EL2, EL1. right. right. exact Hk. }
                  assert (IK13 : In k1 LBL3) by (apply GLL; rewrite EL2, EL1; right; left; reflexivity).
                  assert (IK23 : In k2 LBL3) by (apply GLL; rewrite EL2; left; reflexivity).
                  assert (ND1L : List.NoDup (map blk_id LBL1)).
                  { pose proof (GZ_RHEAP_NODUP _ _ _ HR1) as H. rewrite map_app in H. exact (nodup_app_r _ _ H). }
                  assert (ND2L : List.NoDup (map blk_id LBL2)).
                  { pose proof (GZ_RHEAP_NODUP _ _ _ HR3) as H. rewrite map_app in H. exact (nodup_app_r _ _ H). }
                  assert (ND3A : List.NoDup (map blk_id LB ++ map blk_id LBL3)).
                  { pose proof (GZ_RHEAP_NODUP _ _ _ HR5) as H. rewrite map_app in H. exact H. }
                  assert (ND3L : List.NoDup (map blk_id LBL3)) by exact (nodup_app_r _ _ ND3A).
                  assert (KP01 : forall xq kx, bmapS (DState.d_blocks d0) LBL0 xq = Some kx ->
                                   bmapS (DState.d_blocks d1) LBL1 xq = Some kx).
                  { intros xq kx M0. pose proof (GZ_BMAP_LOOKUP _ _ xq kx HL0 M0) as LK0.
                    assert (XL : Z.of_N xq < DState.d_alloc_n d0).
                    { pose proof (GzKeepSeqP.lookup_some_in_k _ xq _ LK0) as Hm. apply in_map_iff in Hm.
                      destruct Hm as (y & <- & Hy). exact (proj1 (Forall_forall _ _) LT0 y Hy). }
                    apply (GZ_BMAP_KEEP _ _ _ _ xq kx HL0 LR1 ND1L M0).
                    - rewrite DB1. cbn [ZHooksD.blk_lookup].
                      match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b) end;
                        [exfalso; lia | reflexivity].
                    - rewrite EL1. right. exact (BMAP_IN _ _ _ _ M0). }
                  assert (KP12 : forall xq kx, bmapS (DState.d_blocks d1) LBL1 xq = Some kx ->
                                   bmapS (DState.d_blocks d2) LBL2 xq = Some kx).
                  { intros xq kx M1. pose proof (GZ_BMAP_LOOKUP _ _ xq kx LR1 M1) as LK1.
                    assert (XL : Z.of_N xq < DState.d_alloc_n d1).
                    { pose proof (GzKeepSeqP.lookup_some_in_k _ xq _ LK1) as Hm. apply in_map_iff in Hm.
                      destruct Hm as (y & <- & Hy). exact (proj1 (Forall_forall _ _) (proj1 ID1) y Hy). }
                    apply (GZ_BMAP_KEEP _ _ _ _ xq kx LR1 LR3 ND2L M1).
                    - rewrite DB2. cbn [ZHooksD.blk_lookup].
                      match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b) end;
                        [exfalso; lia | reflexivity].
                    - rewrite EL2. right. exact (BMAP_IN _ _ _ _ M1). }
                  assert (KP03 : forall xq kx, bmapS (DState.d_blocks d0) LBL0 xq = Some kx ->
                                   bmapS (DState.d_blocks d3) LBL3 xq = Some kx)
                    by (intros xq kx M0; exact (GBM xq kx (KP12 xq kx (KP01 xq kx M0)))).
                  assert (MB3i : bmapS (DState.d_blocks d3) LBL3 bi = Some k1).
                  { apply GBM. apply KP12. rewrite DB1, EL1. apply GZ_BMAP_HEAD0. }
                  assert (MB3o : bmapS (DState.d_blocks d3) LBL3 bo = Some k2).
                  { apply GBM. rewrite DB2, EL2. apply GZ_BMAP_HEAD0. }
                   
                  assert (IK1L : In k1 (LB ++ LBL1)) by (apply in_or_app; right; rewrite EL1; left; reflexivity).
                  assert (IK0L1 : In k0 (LB ++ LBL1)) by (apply in_or_app; right; rewrite EL1; right; exact IK0).
                  assert (K1AP : blk_addr k1 + blk_size k1 <= p \/ p + 248 <= blk_addr k1).
                  { assert (NE : blk_id k1 <> blk_id k0).
                    { intros E. pose proof ND1L as N1. rewrite EL1 in N1. cbn [map] in N1. apply List.NoDup_cons_iff in N1.
                      apply (proj1 N1). rewrite E. apply in_map. exact IK0. }
                    destruct (GZ_RHEAP_DISJ st1 (LB ++ LBL1) m1 k1 k0 HR1 IK1L IK0L1 NE) as [D | D]; [left | right]; first [clear - D Ak0 Sk0; lia | lia]. }
                  assert (IK2L : In k2 (LB ++ LBL2)) by (apply in_or_app; right; rewrite EL2; left; reflexivity).
                  assert (IK0L2 : In k0 (LB ++ LBL2)) by (apply in_or_app; right; rewrite EL2, EL1; right; right; exact IK0).
                  assert (K2AP : blk_addr k2 + blk_size k2 <= p \/ p + 248 <= blk_addr k2).
                  { assert (NE : blk_id k2 <> blk_id k0).
                    { intros E. pose proof ND2L as N2. rewrite EL2, EL1 in N2. cbn [map] in N2.
                      apply List.NoDup_cons_iff in N2. apply (proj1 N2). rewrite E. right. apply in_map. exact IK0. }
                    destruct (GZ_RHEAP_DISJ st2 (LB ++ LBL2) m3 k2 k0 HR3 IK2L IK0L2 NE) as [D | D]; [left | right]; first [clear - D Ak0 Sk0; lia | lia]. }
                   
                  assert (NEW3 : forall b, In b (gz_blks g1) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b).
                  { intros b Hb. destruct (blks_g1 g0 bi fi bo fo _ st5 b I00 O00 N00 Hb) as [H | [-> | [-> | H]]].
                    - left. exact H.
                    - right. lia.
                    - right. lia.
                    - right. destruct (GFR b (INF b H)) as ((H1 & _) & _). lia. }
                  assert (INC3 : incl (gz_blks g0) (gz_blks g1))
                    by (intros b Hb; exact (blks_g1_incl g0 bi fi bo fo _ st5 b I00 O00 N00 Hb)).
                  assert (LK3 : GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3)
                    by (intros xq e kx _ _ M0; exact (LL03 kx (BMAP_IN _ _ _ _ M0))).
                  assert (MK3 : GzReadPW2.blk_mkeep g0 g1 (bmapS (DState.d_blocks d0) LBL0)
                                  (bmapS (DState.d_blocks d3) LBL3)).
                  { intros b0 Hb0 _. destruct (HINg b0 Hb0) as (kb & Ekb & _). rewrite Ekb. exact (KP03 _ _ Ekb). }
                  assert (FRESH3 : forall b kb a, In b (gz_blks g1) -> ~ In b (gz_blks g0) ->
                                     bmapS (DState.d_blocks d3) LBL3 b = Some kb ->
                                     blk_addr kb <= a < blk_addr kb + blk_size kb -> ~ GzCallP.gz_in_blks (LB ++ LBL0) a).
                  { intros b kb a Hb Hn Lk Ha (kq & Ikq & Rkq).
                    assert (FRb : DState.d_alloc_n d0 <= Z.of_N b)
                      by (destruct (NEW3 b Hb) as [H | H]; [exfalso; exact (Hn H) | exact H]).
                    assert (IK3 : In kb LBL3) by exact (BMAP_IN _ _ _ _ Lk).
                    assert (NEQ : blk_id kb <> blk_id kq).
                    { intros Eid. apply in_app_or in Ikq. destruct Ikq as [IkB | IkL].
                      - apply (nodup_app_in2 _ _ (blk_id kb) ND3A); [rewrite Eid; apply in_map; exact IkB |].
                        apply in_map. exact IK3.
                      - pose proof (nodup_map_eq blk_id LBL3 kb kq ND3L IK3 (LL03 kq IkL) Eid) as Ekq. subst kq.
                        destruct (GZ_LBL_NAMED0 _ _ kb HL0 ND0 IkL) as (y & My).
                        pose proof (GZ_BMAP_INJ _ _ b y kb LR5 ND5 ND3L Lk (KP03 _ _ My)) as Eby. subst y.
                        pose proof (GZ_BMAP_LOOKUP _ _ b kb HL0 My) as LKy.
                        pose proof (GzKeepSeqP.lookup_some_in_k _ b _ LKy) as Hm. apply in_map_iff in Hm.
                        destruct Hm as (yy & Eyy & Hyy). pose proof (proj1 (Forall_forall _ _) LT0 yy Hyy) as Lyy.
                        cbv beta in Lyy. rewrite Eyy in Lyy. lia. }
                    assert (IKq3 : In kq (LB ++ LBL3)).
                    { apply in_app_or in Ikq. apply in_or_app.
                      destruct Ikq as [Ia | Ia]; [left; exact Ia | right; exact (LL03 kq Ia)]. }
                    destruct (GZ_RHEAP_DISJ st3 (LB ++ LBL3) m5 kb kq HR5 (in_or_app _ _ _ (or_intror IK3)) IKq3 NEQ) as [D | D];
                      first [clear - D Ha Rkq; lia | lia]. }
                  assert (AN03 : DState.d_alloc_n d0 <= DState.d_alloc_n d3) by lia.
                   
                  assert (CP5 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                  rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                                  (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st3
                                  d3 m5 LBL3 fc3 B).
                  { eapply cpost_mono; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 Hcp3) |].
                    intros a [H | H]; [exact H |]. cbv beta in H. unfold GzReadCalleeS.ZSTRM_SIZE_R in H.
                    left. left. lia. }
                  assert (CP6 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                  rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                                  (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st3
                                  d3 m6 LBL3 fc3 B).
                  { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                              sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                              GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                              _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                              (Z_to_bv 64 (SP + -32)) tp fc0 fc3 lo B m0' m5 m6 _ _ st3 d3 LBL3 CPRE1);
                      [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CP5 | | exact WM6
                      | exact MI6 | | intros a Ha; left; exact Ha ].
                    - intros xq _ _. apply MU6. cbn [Frame.outside]. exact I.
                    - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
                   
                  assert (CPRE6 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                    prelro0S (GZLOOK_D - 32) 1 m6 st3 d3 LB LBL3 (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL)
                                    (Z_to_bv 64 (SP + -32)) tp fc3 lo B).
                  { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                             rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                             (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S (GZLOOK_D - 32) 1 m0' st0 d0 LB LBL0
                             (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 GzLookSegP.PC_GLK_AVAIL) (Z_to_bv 64 (SP + -32))
                             tp fc0 lo B
                             (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) st3 d3 m6 LBL3 fc3
                             CPRE1 CP6).
                    - intros a [Ha | []]. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha).
                    - intros i Hi [Hxi | []].
                      apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0' (bv_unsigned tp - 48 + i) HR0'
                               (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0 Hxi)).
                      rewrite HTP. lia.
                    - lia.
                    - vm_compute. reflexivity.
                    - rewrite Esc3, Esc2. exact Esc1.
                    - rewrite Ecf3, Ecf2. exact Ecf1.
                    - exact AN03.
                    - clear - BUD0 TB. lia. }
                  

                  set (P0 := fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a /\ ~ (p <= a < p + 248)).
                  assert (P0B : forall a, P0 a -> GzCallP.gz_in_blks (LB ++ LBL0) a /\ a < ATOP /\ ~ (p <= a < p + 248)).
                  { intros a (Ha & Hn). split; [exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha) |].
                    split; [exact (gzfp_below st0 (LB ++ LBL0) m0 _ p g0 a HR Hheap HPB Ha) | exact Hn]. }
                  assert (SUB01 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL1)).
                  { intros kq Hk. rewrite EL1. apply in_app_or in Hk. apply in_or_app.
                    destruct Hk as [Ia | Ia]; [left; exact Ia | right; right; exact Ia]. }
                  assert (SUB12 : forall kq, In kq (LB ++ LBL1) -> In kq (LB ++ LBL2)).
                  { intros kq Hk. rewrite EL2. apply in_app_or in Hk. apply in_or_app.
                    destruct Hk as [Ia | Ia]; [left; exact Ia | right; right; exact Ia]. }
                  assert (IBM : forall LBa LBb a, (forall kq, In kq LBa -> In kq LBb) -> GzCallP.gz_in_blks LBa a ->
                                  GzCallP.gz_in_blks LBb a)
                    by (intros LBa LBb a HS (kq & Ik & Rk); exists kq; exact (conj (HS kq Ik) Rk)).
                  assert (MGB1 : DrvAgree.magree psegsS (fun a => GzCallP.gz_in_blks (LB ++ LBL1) a /\ ~ (p <= a < p + 248))
                                   m1 m3).
                  { apply (DrvAgree.magree_trans psegsS _ m1 m2 m3).
                    - apply (mg_weak _ _ m1 m2 (DrvAgree.magree_of_munch psegsS _ m1 m2 MU2 WM2)). intros a (_ & Hn).
                      cbn [Frame.outside]. unfold GzLookSegP.GZ_OFF_STRM. split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I].
                    - apply (magree_call (LB ++ LBL1) (SP + -32) _ _ m2 m3 st1 HR2m RP3). intros a (IB & _).
                      split; [exact IB | intros []]. }
                  assert (MGB2 : DrvAgree.magree psegsS (fun a => GzCallP.gz_in_blks (LB ++ LBL2) a /\ ~ (p <= a < p + 248))
                                   m3 m6).
                  { apply (DrvAgree.magree_trans psegsS _ m3 m5 m6).
                    - apply (DrvAgree.magree_trans psegsS _ m3 m4 m5).
                      + apply (mg_weak _ _ m3 m4 (DrvAgree.magree_of_munch psegsS _ m3 m4 MU4 WM4)). intros a (_ & Hn).
                        cbn [Frame.outside]. unfold RehostTac.GZ_STATE_SIZE. split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I].
                      + apply (magree_call (LB ++ LBL2) (SP + -32) _ _ m4 m5 st2 HR4 RP5). intros a (IB & Hn).
                        split; [exact IB |]. cbv beta. unfold GzReadCalleeS.ZSTRM_SIZE_R. lia.
                    - apply (mg_weak _ _ m5 m6 (DrvAgree.magree_of_munch psegsS _ m5 m6 MU6 WM6)). intros a _.
                      cbn [Frame.outside]. exact I. }
                  assert (MG06 : DrvAgree.magree psegsS P0 m0 m6).
                  { apply (DrvAgree.magree_trans psegsS P0 m0 m3 m6).
                    2: { apply (mg_weak _ _ m3 m6 MGB2). intros a Ha. destruct (P0B a Ha) as (IB & _ & Hn).
                         exact (conj (IBM _ _ a SUB12 (IBM _ _ a SUB01 IB)) Hn). }
                    apply (DrvAgree.magree_trans psegsS P0 m0 m1 m3).
                    2: { apply (mg_weak _ _ m1 m3 MGB1). intros a Ha. destruct (P0B a Ha) as (IB & _ & Hn).
                         exact (conj (IBM _ _ a SUB01 IB) Hn). }
                    apply (DrvAgree.magree_trans psegsS P0 m0 m0' m1).
                    2: { apply (magree_call (LB ++ LBL0) (SP + -32) _ P0 m0' m1 st0 HR0' RP1). intros a Ha.
                         destruct (P0B a Ha) as (IB & _ & _). split; [exact IB | intros []]. }
                    apply (mg_weak _ _ m0 m0' (DrvAgree.magree_of_munch psegsS _ m0 m0' MU1 WM1)). intros a Ha.
                    destruct (P0B a Ha) as (_ & AB & _). cbn [Frame.outside]. split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I]. }
                  assert (MGH : DrvAgree.magree psegsS (fun a => p <= a < p + 148) m4 m6).
                  { apply (DrvAgree.magree_trans psegsS _ m4 m5 m6).
                    - apply (magree_call (LB ++ LBL2) (SP + -32) _ _ m4 m5 st2 HR4 RP5). intros a Ha. cbv beta in Ha. split.
                      + exact (IBM _ _ a SUB12 (INB1 a ltac:(first [clear - Ha; lia | lia]))).
                      + cbv beta. unfold GzReadCalleeS.ZSTRM_SIZE_R. lia.
                    - apply (mg_weak _ _ m5 m6 (DrvAgree.magree_of_munch psegsS _ m5 m6 MU6 WM6)). intros a _.
                      cbn [Frame.outside]. exact I. }
                   
                  assert (NL0 : gz_next_live g0 = false) by (unfold gz_next_live, gz_rd; rewrite MR0, HHV0; reflexivity).
                  assert (NL1 : gz_next_live g1 = false).
                  { unfold gz_next_live, gz_rd. change (gz_mode g1) with (gz_mode g0). change (gz_have g1) with (gz_have g0).
                    rewrite MR0, HHV0. reflexivity. }
                  match type of GH4 with rw_cells _ _ _ ?cs =>
                    assert (HDm6 : rw_cells psegsS m6 p cs);
                    [ apply (DrvAgree.rw_cells_magree psegsS _ m4 m6 p _ MGH GH4); intros a Ha;
                      rewrite GzLookSegP.glk_hd_size in Ha by first [exact LQ1 | exact LQ2 | apply RehostTac.le4_length14];
                      cbv beta; lia
                    | ]
                  end.
                  rewrite NL0 in HDm6.
                  assert (Z2 : rw_cells psegsS m4 (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)])
                    by exact (proj1 (GzLoadWalkKitP.pf_rw_cells_firstn psegsS m4 (p + 136) _ 2 ZS4)).
                  assert (ZS12 : rw_cells psegsS m6 (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]).
                  { apply (DrvAgree.rw_cells_magree psegsS _ m4 m6 (p + 136) _ MGH Z2). intros a Ha.
                    cbn [cells_size csize] in Ha. cbv beta. lia. }
                  assert (WR5 : wr_at psegsS m5 (p + 148) 100).
                  { destruct (GZ_INFREP_WR _ _ _ _ _ HINF) as (W0 & W1 & W).
                    split; [lia | split; [lia |]]. intros i Hi.
                    replace (p + 148 + i) with (p + 136 + (12 + i)) by lia. apply W. lia. }
                  destruct (wr_at_cellsP m5 (p + 148) 100 WR5 ltac:(lia)) as (jw & CJW).
                  change (Z.to_nat 100) with 100%nat in CJW.
                  assert (LJW : length jw = 100%nat).
                  { pose proof CJW as ((WJ & _) & _). cbn [cells_wf cell_wf] in WJ. destruct WJ as (WJ & _). exact WJ. }
                  pose proof (cells_munch_nil m5 m6 _ _ (window_cells m5 (p + 148) jw LJW CJW) MU6 WM6) as CW6.
                  set (zr16 := firstn 12 jw) in CW6. set (no6 := bytes_le_to_Z (firstn 8 (skipn 12 jw))) in CW6.
                  set (ao6 := bytes_le_to_Z (firstn 4 (skipn 20 jw))) in CW6. set (zr26 := skipn 24 jw) in CW6.
                  assert (LZ16 : length zr16 = 12%nat) by (unfold zr16; rewrite length_firstn, LJW; reflexivity).
                  assert (LZ26 : length zr26 = 76%nat) by (unfold zr26; rewrite length_skipn, LJW; reflexivity).
                  assert (TL6 : rw_cells psegsS m6 (p + 136)
                                  ([C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
                                   ++ [CB 12 zr16; C8 (Z_to_bv 64 no6); C4 (Z_to_bv 64 ao6); CB 76 zr26])).
                  { apply (GzLoadWalkKitP.pf_rw_cells_join2 psegsS); [exact ZS12 |].
                    replace (p + 136 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)])) with (p + 148)
                      by (cbn [cells_size csize]; lia).
                    exact CW6. }
                  assert (HD6 : rw_cells psegsS m6 p
                                  (firstn 26 (gz_cells g1 pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6 q1 q2 zr16 zr26))).
                  { apply cells_of_glk_hd_l; [exact LQ1 | exact LQ2 |]. rewrite NL1. exact HDm6. }
                  assert (HC6 : rw_cells psegsS m6 p
                                  (gz_cells g1 pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6 q1 q2 zr16 zr26)).
                  { rewrite <- (firstn_skipn 26 (gz_cells g1 pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6 q1 q2 zr16 zr26)).
                    apply (GzLoadWalkKitP.pf_rw_cells_join2 psegsS); [exact HD6 |].
                    change (p + Z.of_nat (cells_size (firstn 26 (gz_cells g1 pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6
                                                                   q1 q2 zr16 zr26)))) with (p + 136).
                    exact TL6. }
                   
                  assert (BKI : blk_is (bmapS (DState.d_blocks d3) LBL3) bi inb (gz_want g0))
                    by (exists k1; split; [exact MB3i | split; [exact Ak1 | lia]]).
                  assert (BKO : blk_is (bmapS (DState.d_blocks d3) LBL3) bo outb (2 * gz_want g0))
                    by (exists k2; split; [exact MB3o | split; [exact Ak2 | lia]]).
                  assert (CI6 : rw_cells psegsS m6 inb [CB (Z.to_nat (gz_want g0)) junk1]).
                  { apply (DrvAgree.rw_cells_magree psegsS _ m3 m6 inb _ MGB2).
                    - apply (DrvAgree.rw_cells_magree psegsS _ m1 m3 inb _ MGB1 Cin1).
                      intros a Ha. cbn [cells_size csize] in Ha. split.
                      + exists k1. split; [exact IK1L | first [clear - Ha Ak1 Sk1 HWANT; lia | lia]].
                      + first [clear - Ha Ak1 Sk1 K1AP HWANT; lia | lia].
                    - intros a Ha. cbn [cells_size csize] in Ha. split.
                      + exists k1. split; [exact (SUB12 _ IK1L) | first [clear - Ha Ak1 Sk1 HWANT; lia | lia]].
                      + first [clear - Ha Ak1 Sk1 K1AP HWANT; lia | lia]. }
                  assert (CO6 : rw_cells psegsS m6 outb [CB (Z.to_nat (2 * gz_want g0)) junk2]).
                  { apply (DrvAgree.rw_cells_magree psegsS _ m3 m6 outb _ MGB2 Cout3).
                    intros a Ha. cbn [cells_size csize] in Ha. split.
                    + exists k2. split; [exact IK2L | first [clear - Ha Ak2 Sk2 HWANT; lia | lia]].
                    + first [clear - Ha Ak2 Sk2 K2AP HWANT; lia | lia]. }
                  assert (HINF6 : gz_infrep m6 (bmapS (DState.d_blocks d3) LBL3) (p + 136) (ZIface.zr_strm zr) st5).
                  { apply (FIH m5 m6 _ _ (p + 136) _ st5 HINF (fun _ _ => eq_refl) WM6). intros a _. apply MU6.
                    cbn [Frame.outside]. exact I. }
                  assert (HAPN6 : forall b kb, b = bi \/ b = bo \/ In b (gz_inf_blks st5) ->
                                    bmapS (DState.d_blocks d3) LBL3 b = Some kb ->
                                    blk_addr kb + blk_size kb <= p \/ p + 248 <= blk_addr kb).
                  { intros b kb Hb Lk. destruct Hb as [-> | [-> | Hb]].
                    - rewrite MB3i in Lk. injection Lk as <-. exact K1AP.
                    - rewrite MB3o in Lk. injection Lk as <-. exact K2AP.
                    - assert (IK3 : In kb LBL3) by exact (BMAP_IN _ _ _ _ Lk).
                      assert (NEQ : blk_id kb <> blk_id k0).
                      { intros Eid. pose proof (nodup_map_eq blk_id LBL3 kb k0 ND3L IK3 (LL03 k0 IK0) Eid) as E.
                        subst kb.
                        pose proof (GZ_BMAP_INJ _ _ b (gz_self g0) k0 LR5 ND5 ND3L Lk (KP03 _ _ Lk0)) as Eb. subst b.
                        destruct (GFR (gz_self g0) (INF _ Hb)) as ((H1 & _) & _).
                        pose proof (IDg0 (gz_self g0) ltac:(unfold gz_blks; left; reflexivity)). lia. }
                      destruct (GZ_RHEAP_DISJ st3 (LB ++ LBL3) m5 kb k0 HR5 (in_or_app _ _ _ (or_intror IK3))
                                  (in_or_app _ _ _ (or_intror (LL03 k0 IK0))) NEQ) as [D | D]; [left | right]; first [clear - D Ak0 Sk0; lia | lia]. }
                  assert (MKL : forall b, In b (gz_blks g0) ->
                                  bmapS (DState.d_blocks d3) LBL3 b = bmapS (DState.d_blocks d0) LBL0 b)
                    by (intros b Hb; exact (MK3 b Hb (INC3 b Hb))).
                  assert (FI0 : forall xq, fi xq = 0) by exact (malloc_fill0 _ _ _ _ _ Erun1).
                  assert (FO0 : forall xq, fo xq = 0) by exact (malloc_fill0 _ _ _ _ _ Erun2).
                  assert (REP6 : GzReadP.rep psegsS gz_defrep gz_infrep m6 (bmapS (DState.d_blocks d3) LBL3) p g1)
                    by exact (gzrep_initok m0 m6 _ _ p g0 bi bo fi fo _ st5 pa ma ia oa nx stz jk hw ef rs fn ni no ao q1 q2
                                z1 z2 inb outb no6 ao6 zr16 zr26 junk1 junk2 Hself LQ1 LQ2 LZ16 LZ26 HRG0 HREST0 MR0 HAP0
                                I00 O00 N00 HHV0 HWANT FI0 FO0 MKL MG06 HC6 BKI CI6 BKO CO6 HINF6 HAPN6).
                   
                  assert (IH6 : gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g1 (LB ++ LBL3)).
                  { split; [| split].
                    - apply (proj2 (NoDup_ListNoDup _)).
                      eapply Permutation_NoDup; [apply Permutation_sym; exact (perm_g1 g0 bi fi bo fo _ st5 I00 O00 N00) |].
                      apply nodup_app_disj; [exact NDown | |].
                      + constructor; [| constructor; [| exact NDinf]].
                        * intros [E | Hin]; [lia |]. destruct (GFR bi (INF bi Hin)) as ((H1 & _) & _). lia.
                        * intros Hin. destruct (GFR bo (INF bo Hin)) as ((H1 & _) & _). lia.
                      + intros b Hb [E | [E | Hin]]; pose proof (IDg0 b Hb) as Hlt.
                        * first [clear - E Hlt ZBI; lia | lia].
                        * first [clear - E Hlt ZBO AN1; lia | lia].
                        * destruct (GFR b (INF b Hin)) as ((H1 & _) & _). lia.
                    - intros b Hb. destruct (blks_g1 g0 bi fi bo fo _ st5 b I00 O00 N00 Hb) as [H | [-> | [-> | H]]].
                      + destruct (HINg b H) as (kb & Ekb & Ikb). exists kb. split; [exact (KP03 _ _ Ekb) |].
                        apply in_app_or in Ikb. apply in_or_app.
                        destruct Ikb as [Ia | Ia]; [left; exact Ia | right; exact (LL03 kb Ia)].
                      + exists k1. split; [exact MB3i | apply in_or_app; right; exact IK13].
                      + exists k2. split; [exact MB3o | apply in_or_app; right; exact IK23].
                      + destruct (GFR b (INF b H)) as (_ & _ & (kb & Ekb & Ikb)). exists kb.
                        split; [exact Ekb | apply in_or_app; right; exact Ikb].
                    - intros b1 b2 kb1 kb2 I1 I2 E1 E2 Eid.
                      pose proof (nodup_map_eq blk_id LBL3 kb1 kb2 ND3L (BMAP_IN _ _ _ _ E1) (BMAP_IN _ _ _ _ E2) Eid) as E.
                      subst kb2. exact (GZ_BMAP_INJ _ _ b1 b2 kb1 LR5 ND5 ND3L E1 E2). }
                   
                  assert (FB1 : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d1))).
                  { rewrite Esys1. exact (fk_malloc (gz_fd g0) ZHooksD.G0 (gz_want g0) (ZHooksS.gs0 d0) _ gh1 Hf2 Erun1). }
                  assert (FB2 : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d2))).
                  { rewrite Esys2.
                    exact (fk_malloc (gz_fd g0) ZHooksD.G0 ((2 * gz_want g0) mod 4294967296) (ZHooksS.gs0 d1) _ gh2 FB1
                             Erun2). }
                  assert (FB3 : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d3))).
                  { rewrite Esys3.
                    exact (init2_fk (gz_fd g0) ZHooksD.G0 (ZIface.mkZCall [] 0 ZIface.zstrm0) 31 (ZHooksS.gs0 d2) _ gh3 FB2
                             Erun3). }
                  assert (ER1 : - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d1) < 2 ^ 31).
                  { rewrite Eerr1. exact (GzRdErrno.ek_malloc ZHooksD.G0 (gz_want g0) (ZHooksS.gs0 d0) _ gh1 HER0 Erun1). }
                  assert (ER2 : - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d2) < 2 ^ 31).
                  { rewrite Eerr2.
                    exact (GzRdErrno.ek_malloc ZHooksD.G0 ((2 * gz_want g0) mod 4294967296) (ZHooksS.gs0 d1) _ gh2 ER1
                             Erun2). }
                  assert (ER3 : - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d3) < 2 ^ 31).
                  { rewrite Eerr3.
                    exact (GzRdErrno.init2_ek ZHooksD.G0 (ZIface.mkZCall [] 0 ZIface.zstrm0) 31 (ZHooksS.gs0 d2) _ gh3 ER2
                             Erun3). }
                  assert (RDF3 : GzReadPW2.rd_f2s g1 d3) by exact (conj FB3 (conj SW3 ER3)).
                  assert (FR6 : rw_cells psegsS m6 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
                    by exact (cells_munch_nil m5 m6 _ _ FR5 MU6 WM6).
                   
                  refine (HK j m0' g1 d3 st3 m6 LBL3 F3 fc3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                            MU1 WM1 MI1 FR1 CP6 LK3 OKP MK3 NEW3 INC3 FRESH3 AN03 CPRE6 REP6 IH6 RH1 Hmok RWQ1 RUI1 RWB1
                            Hhow _ HHV0 eq_refl eq_refl HLOW0 HSUM0 RDF3 FR6).
                  change (gz_size g1) with (gz_want g0). lia.
                *  
                  destruct HOS as (ERC & EG). subst G.
                  rewrite ERC. cbv beta iota.
                  assert (AIZ : gz_avail_in g0 = 0) by (clear - AI0 HSZ; lia).
                  rewrite (la_reset0 g0 bi fi bo fo I00 O00 HSZ AIZ).
                  pose proof Hrh as (MR0 & _).
                  assert (NL0 : gz_next_live g0 = false)
                    by (unfold gz_next_live, gz_rd; rewrite MR0, HHV0; reflexivity).
                  cbv beta iota delta [GzMallocCalleeS.malloc_res] in Hres1, Hres2.
                  destruct Hres1 as (Ebi & k1 & junk1 & EL1 & Ak1 & Sk1 & Ed1 & Cin1).
                  destruct Hres2 as (Ebo & k2 & junk2 & EL2 & Ak2 & Sk2 & Ed2 & Cout3).
                  rewrite W2 in Sk2.
                  destruct GP as (GND & GAN & GFR & GLK & GLL & GBM & GSC & GCF).
                  pose proof CP4 as ((_ & _ & _ & HR4 & _) & _).
                  pose proof Hself as (k0 & Lk0 & Ak0 & Sk0).
                  assert (IK0 : In k0 LBL0) by exact (BMAP_IN _ _ _ _ Lk0).
                   
                  assert (DB1 : DState.d_blocks d1 = (bi, (blk_id k1, gz_want g0)) :: DState.d_blocks d0)
                    by (rewrite Ed1; reflexivity).
                  assert (DB2 : DState.d_blocks d2
                                = (bo, (blk_id k2, (2 * gz_want g0) mod 4294967296)) :: DState.d_blocks d1)
                    by (rewrite Ed2; reflexivity).
                  assert (ZBI : Z.of_N bi = DState.d_alloc_n d0) by (rewrite Ebi; apply Z2N.id; lia).
                  assert (BIL1 : Z.of_N bi < DState.d_alloc_n d1)
                    by (pose proof (proj1 ID1) as LT1; rewrite DB1 in LT1; exact (Forall_inv LT1)).
                  assert (ZBO : Z.of_N bo = DState.d_alloc_n d1) by (rewrite Ebo; apply Z2N.id; lia).
                  assert (NBIO : bi <> bo) by (intros E; rewrite E in BIL1; lia).
                  assert (IDg0 : forall b, In b (gz_blks g0) -> Z.of_N b < DState.d_alloc_n d0).
                  { intros b Hb. pose proof (INCLown b Hb) as Hm. apply in_map_iff in Hm. destruct Hm as (y & <- & Hy).
                    exact (proj1 (Forall_forall _ _) LT0 y Hy). }
                  assert (ND1L : List.NoDup (map blk_id LBL1)).
                  { pose proof (GZ_RHEAP_NODUP _ _ _ HR1) as H. rewrite map_app in H. exact (nodup_app_r _ _ H). }
                  assert (ND2L : List.NoDup (map blk_id LBL2)).
                  { pose proof (GZ_RHEAP_NODUP _ _ _ HR3) as H. rewrite map_app in H. exact (nodup_app_r _ _ H). }
                  assert (KP01 : forall xq kx, bmapS (DState.d_blocks d0) LBL0 xq = Some kx ->
                                   bmapS (DState.d_blocks d1) LBL1 xq = Some kx).
                  { intros xq kx M0. pose proof (GZ_BMAP_LOOKUP _ _ xq kx HL0 M0) as LK0.
                    assert (XL : Z.of_N xq < DState.d_alloc_n d0).
                    { pose proof (GzKeepSeqP.lookup_some_in_k _ xq _ LK0) as Hm. apply in_map_iff in Hm.
                      destruct Hm as (y & <- & Hy). exact (proj1 (Forall_forall _ _) LT0 y Hy). }
                    apply (GZ_BMAP_KEEP _ _ _ _ xq kx HL0 LR1 ND1L M0).
                    - rewrite DB1. cbn [ZHooksD.blk_lookup].
                      match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b) end;
                        [exfalso; lia | reflexivity].
                    - rewrite EL1. right. exact (BMAP_IN _ _ _ _ M0). }
                  assert (KP12 : forall xq kx, bmapS (DState.d_blocks d1) LBL1 xq = Some kx ->
                                   bmapS (DState.d_blocks d2) LBL2 xq = Some kx).
                  { intros xq kx M1. pose proof (GZ_BMAP_LOOKUP _ _ xq kx LR1 M1) as LK1.
                    assert (XL : Z.of_N xq < DState.d_alloc_n d1).
                    { pose proof (GzKeepSeqP.lookup_some_in_k _ xq _ LK1) as Hm. apply in_map_iff in Hm.
                      destruct Hm as (y & <- & Hy). exact (proj1 (Forall_forall _ _) (proj1 ID1) y Hy). }
                    apply (GZ_BMAP_KEEP _ _ _ _ xq kx LR1 LR3 ND2L M1).
                    - rewrite DB2. cbn [ZHooksD.blk_lookup].
                      match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b) end;
                        [exfalso; lia | reflexivity].
                    - rewrite EL2. right. exact (BMAP_IN _ _ _ _ M1). }
                  assert (MB1 : bmapS (DState.d_blocks d1) LBL1 bi = Some k1) by (rewrite DB1, EL1; apply GZ_BMAP_HEAD0).
                  assert (MB2 : bmapS (DState.d_blocks d2) LBL2 bo = Some k2) by (rewrite DB2, EL2; apply GZ_BMAP_HEAD0).
                  assert (MB3i : bmapS (DState.d_blocks d3) LBL3 bi = Some k1) by exact (GBM _ _ (KP12 _ _ MB1)).
                  assert (MB3o : bmapS (DState.d_blocks d3) LBL3 bo = Some k2) by exact (GBM _ _ MB2).
                   
                  assert (IK1L : In k1 (LB ++ LBL1)) by (apply in_or_app; right; rewrite EL1; left; reflexivity).
                  assert (IK0L1 : In k0 (LB ++ LBL1)) by (apply in_or_app; right; rewrite EL1; right; exact IK0).
                  assert (K1AP : blk_addr k1 + blk_size k1 <= p \/ p + 248 <= blk_addr k1).
                  { assert (NE : blk_id k1 <> blk_id k0).
                    { intros E. pose proof ND1L as N1. rewrite EL1 in N1. cbn [map] in N1. apply List.NoDup_cons_iff in N1.
                      apply (proj1 N1). rewrite E. apply in_map. exact IK0. }
                    destruct (GZ_RHEAP_DISJ st1 (LB ++ LBL1) m1 k1 k0 HR1 IK1L IK0L1 NE) as [D | D]; [left | right]; first [clear - D Ak0 Sk0; lia | lia]. }
                  assert (IK2L : In k2 (LB ++ LBL2)) by (apply in_or_app; right; rewrite EL2; left; reflexivity).
                  assert (IK0L2 : In k0 (LB ++ LBL2)) by (apply in_or_app; right; rewrite EL2, EL1; right; right; exact IK0).
                  assert (K2AP : blk_addr k2 + blk_size k2 <= p \/ p + 248 <= blk_addr k2).
                  { assert (NE : blk_id k2 <> blk_id k0).
                    { intros E. pose proof ND2L as N2. rewrite EL2, EL1 in N2. cbn [map] in N2.
                      apply List.NoDup_cons_iff in N2. apply (proj1 N2). rewrite E. right. apply in_map. exact IK0. }
                    destruct (GZ_RHEAP_DISJ st2 (LB ++ LBL2) m3 k2 k0 HR3 IK2L IK0L2 NE) as [D | D]; [left | right]; first [clear - D Ak0 Sk0; lia | lia]. }
                  assert (K1B : blk_addr k1 + blk_size k1 <= ATOP)
                    by exact (proj2 (proj2 (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k1 HR1 IK1L))).
                  assert (K2B : blk_addr k2 + blk_size k2 <= ATOP)
                    by exact (proj2 (proj2 (GZ_RHEAP_BELOW st2 (LB ++ LBL2) m3 k2 HR3 IK2L))).
                  assert (HR1' : RHEAP st1 (LB ++ k1 :: LBL0) m1) by (rewrite <- EL1; exact HR1).
                  assert (HR3' : RHEAP st2 (LB ++ k2 :: LBL1) m3) by (rewrite <- EL2; exact HR3).
                  assert (APART1 : forall a, GzCallP.gz_in_blks (LB ++ LBL0) a ->
                                     ~ (blk_addr k1 <= a < blk_addr k1 + blk_size k1)).
                  { intros a (kq & Ik & Ha) Ha2.
                    destruct (head_apart st1 LB LBL0 m1 k1 kq HR1' Ik) as [Hh | Hh]; clear - Ha Ha2 Hh; lia. }
                  assert (APART2 : forall a, GzCallP.gz_in_blks (LB ++ LBL1) a ->
                                     ~ (blk_addr k2 <= a < blk_addr k2 + blk_size k2)).
                  { intros a (kq & Ik & Ha) Ha2.
                    destruct (head_apart st2 LB LBL1 m3 k2 kq HR3' Ik) as [Hh | Hh]; clear - Ha Ha2 Hh; lia. }
                  assert (SUB01 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL1)).
                  { intros kq Hk. rewrite EL1. apply in_app_or in Hk. apply in_or_app.
                    destruct Hk as [Ia | Ia]; [left; exact Ia | right; right; exact Ia]. }
                  assert (SUB12 : forall kq, In kq (LB ++ LBL1) -> In kq (LB ++ LBL2)).
                  { intros kq Hk. rewrite EL2. apply in_app_or in Hk. apply in_or_app.
                    destruct Hk as [Ia | Ia]; [left; exact Ia | right; right; exact Ia]. }
                  assert (SUB23 : forall kq, In kq (LB ++ LBL2) -> In kq (LB ++ LBL3)).
                  { intros kq Hk. apply in_app_or in Hk. apply in_or_app.
                    destruct Hk as [Ia | Ia]; [left; exact Ia | right; exact (GLL kq Ia)]. }
                  assert (IBM : forall LBa LBb a, (forall kq, In kq LBa -> In kq LBb) -> GzCallP.gz_in_blks LBa a ->
                                  GzCallP.gz_in_blks LBb a)
                    by (intros LBa LBb a HS (kq & Ik & Rk); exists kq; exact (conj (HS kq Ik) Rk)).
                   
                  assert (FB1 : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d1))).
                  { rewrite Esys1. exact (fk_malloc (gz_fd g0) ZHooksD.G0 (gz_want g0) (ZHooksS.gs0 d0) _ gh1 Hf2 Erun1). }
                  assert (FB2 : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d2))).
                  { rewrite Esys2.
                    exact (fk_malloc (gz_fd g0) ZHooksD.G0 ((2 * gz_want g0) mod 4294967296) (ZHooksS.gs0 d1) _ gh2 FB1
                             Erun2). }
                  assert (FB3 : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d3))).
                  { rewrite Esys3.
                    exact (init2_fk (gz_fd g0) ZHooksD.G0 (ZIface.mkZCall [] 0 ZIface.zstrm0) 31 (ZHooksS.gs0 d2) _ gh3 FB2
                             Erun3). }
                  assert (ER1 : - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d1) < 2 ^ 31).
                  { rewrite Eerr1. exact (GzRdErrno.ek_malloc ZHooksD.G0 (gz_want g0) (ZHooksS.gs0 d0) _ gh1 HER0 Erun1). }
                  assert (ER2 : - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d2) < 2 ^ 31).
                  { rewrite Eerr2.
                    exact (GzRdErrno.ek_malloc ZHooksD.G0 ((2 * gz_want g0) mod 4294967296) (ZHooksS.gs0 d1) _ gh2 ER1
                             Erun2). }
                  assert (ER3 : - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d3) < 2 ^ 31).
                  { rewrite Eerr3.
                    exact (GzRdErrno.init2_ek ZHooksD.G0 (ZIface.mkZCall [] 0 ZIface.zstrm0) 31 (ZHooksS.gs0 d2) _ gh3 ER2
                             Erun3). }
                   
                  match type of GH4 with rw_cells _ _ _ ?cs =>
                    assert (GH5 : rw_cells psegsS m5 p cs);
                    [ apply (cells_kept_call (LB ++ LBL2) (SP + -32) _ m4 m5 st2 p cs HR4 RP5); [| exact GH4];
                      intros a Ha; rewrite GzLookSegP.glk_hd_size in Ha
                        by first [exact LQ1 | exact LQ2 | apply RehostTac.le4_length14];
                      split; [exact (IBM _ _ _ SUB12 (INB1 a ltac:(first [clear - Ha; lia | lia]))) |
                              cbv beta; unfold GzReadCalleeS.ZSTRM_SIZE_R; lia]
                    | ]
                  end.
                   
                  assert (CP5i : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                   rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                                   (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st3
                                   d3 m5 LBL3 fc3 B).
                  { eapply cpost_mono; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 Hcp3) |].
                    intros a [H | H]; [exact H |]. cbv beta in H. unfold GzReadCalleeS.ZSTRM_SIZE_R in H.
                    left. left. lia. }
                   
                  replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                    by (rewrite ESP; reflexivity).
                  match goal with |- implM _ ?C _ ?Q _ => set (CI := C) end.
                  apply (implM_evt psegsS CI st3 Q1 (fun ms => implM psegsS CI st3 Q1 ms)); [| intros ms Hm; exact Hm].
                  eapply evt_cut.
                  { eapply (GzLookSegP.glk_init_fail_to_free_out p lo).
                    - rewrite ESP. exact FR5.
                    - rewrite ESP. exact ST5.
                    - rewrite ESP. exact (proj1 SPX).
                    - rewrite ESP. exact (proj2 SPX).
                    - exact GH5.
                    - unfold ZIface.Z_MEM_ERROR. lia.
                    - unfold ZIface.Z_MEM_ERROR. lia.
                    - exact MI5. }
                  intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
                  destruct Hms' as (sw0 & sw1 & sw2 & y7 & sw4 & sw5 & sw6 & sw7 & sw8 & sw9 & sw10 & sw11 & sw12 & sw13 & sw14 & m6
                                    & Ems6 & HA6 & _ & STK6 & GH6 & MU6 & WM6 & MI6).
                  cbv beta in HA6, GH6. subst ms' y7.
                  apply evt_done. unfold CI. rewrite ESP. rewrite ESP in STK6.
                  assert (FR6 : rw_cells psegsS m6 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
                    by exact (cells_munch_nil m5 m6 _ _ FR5 MU6 WM6).
                  assert (CP6 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                  rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                                  (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st3 d3
                                  m6 LBL3 fc3 B).
                  { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                              sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                              GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                              _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                              (Z_to_bv 64 (SP + -32)) tp fc0 fc3 lo B m0' m5 m6 _ _ st3 d3 LBL3 CPRE1);
                      [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CP5i | | exact WM6
                      | exact MI6 | | intros a Ha; left; exact Ha ].
                    - intros xq _ _. apply MU6. cbn [Frame.outside]. exact I.
                    - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
                  assert (CPREF1 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                     prelro0S FREE_STACK_S 0 m6 st3 d3 LB LBL3 (Z_to_bv 64 GzLookSegP.PC_GLK_IOUT)
                                     (Z_to_bv 64 (SP + -32)) tp fc3 lo B).
                  { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                             rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                             (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S FREE_STACK_S 0 m0' st0 d0 LB LBL0
                             (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 GzLookSegP.PC_GLK_IOUT) (Z_to_bv 64 (SP + -32))
                             tp fc0 lo B
                             (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) st3 d3 m6 LBL3 fc3
                             CPRE1 CP6).
                    - intros a [Ha | []]. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha).
                    - intros i Hi [Hxi | []].
                      apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0' (bv_unsigned tp - 48 + i) HR0'
                               (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0 Hxi)).
                      rewrite HTP. lia.
                    - clear - HD_FREE; lia.
                    - vm_compute. reflexivity.
                    - rewrite Esc3, Esc2. exact Esc1.
                    - rewrite Ecf3, Ecf2. exact Ecf1.
                    - clear - AN1 AN2 GAN. lia.
                    - clear - BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2. lia. }
                   
                  assert (RUNF1 : GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => ZHooksS.gh_free hk bo) [bo] (fun _ _ => True))
                    by (apply GzRunFacts.gz_runL_free; [left; reflexivity | exact I]).
                  assert (LU3bo : ZHooksD.blk_lookup bo (DState.d_blocks d3) = ZHooksD.blk_lookup bo (DState.d_blocks d2))
                    by exact (GLK bo ltac:(intros [])).
                  assert (IK23 : In k2 LBL3) by (apply GLL; rewrite EL2; left; reflexivity).
                  eapply (callee_seq_keU psegsS (fun hk => ZHooksS.gh_free hk bo)
                            (fun _ hk => ZIface.sbind (ZHooksS.gh_free hk bi) (fun _ =>
                               ZIface.sbind (GzErrorS.gz_error_h hk (gz_set_next_in (GpAt 0) g0) ZIface.Z_MEM_ERROR
                                               (Some GzReadM.msg_oom)) (fun g2 => ZIface.sret (false, g2))))
                            (fun _ => 0) 0 0 [bo] (fun _ _ => True) d3 st3 _ Q1 _
                            (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RUNF1) ltac:(intros a; lia)).
                  { intros u. apply GzReadLfrS.lfr_of_lf.
                    apply GzReadLfrS.lf_bind; [apply GzReadLfrS.lf_free | intros u'].
                    apply GzReadLfrS.lf_bind; [apply GzReadLfrS.error_h_lf | intros g2]. apply GzReadLfrS.lf_ret. }
                  { intros u kept gh _ SWg.
                    destruct (tot_bind _ _ (tot_free bi)
                                (fun _ => tot_bind _ _ (tot_error_mem (gz_set_next_in (GpAt 0) g0) (Some GzReadM.msg_oom) MO0)
                                            (fun g2 => tot_ret (false, g2))) gh SWg) as (b & gh4 & E & Sx4 & Cx4 & _).
                    exists b, gh4. exact (conj E (conj Sx4 Cx4)). }
                  { exact SW3. }
                  { constructor; [intros [] | constructor]. }
                  { intros xq [<- | []]. apply (GzKeepSeqP.lookup_some_in_k _ bo (blk_id k2, (2 * gz_want g0) mod 4294967296)).
                    rewrite LU3bo, DB2. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. reflexivity. }
                  { exact ND5. }
                  { exact (proj1 ID5). }
                  { first [clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 EA3; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2; lia | lia]. }
                  { first [clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 EA3; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2; lia | lia]. }
                  { eapply HFREE; [| exact MB3o | rewrite Ak2; apply ulit; lia | exact CPREF1].
                    apply (ids_listed_one d3 LBL3 bo k2); [| exact MB3o | exact IK23].
                    rewrite LU3bo, DB2. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate. }
                   
                  intros u es4 d4 st4 ms4 gh4 Erun4 Eerr4 Esys4 RW4 EVO4 Ent4 Ean4 Esc4 Ecf4 SW4 OK4 HQ4.
                  unfold GzCloseCalleeS.callee_post in HQ4. cbv beta iota in HQ4.
                  destruct HQ4 as (fa0 & fa1 & fa2 & fa3 & fa4 & fa5 & fa6 & fa7 & fa8 & fa9 & fa10 & fa11 & fa12 & fa13 & fa14
                                   & F4 & fc4 & m7 & LBL4 & Ems4 & Hcpf1 & Hfreed1 & _).
                  subst ms4.
                  rewrite (ret_pc_even GzLookSegP.PC_GLK_IOUT); [| unfold GzLookSegP.PC_GLK_IOUT; lia | reflexivity].
                  pose proof Hcpf1 as ((MI7 & ST7 & _ & HR7 & LR7 & RPf1 & _) & _ & ND7 & ID7).
                  rewrite USP, HTP in RPf1. rewrite USP in ST7.
                  destruct Hfreed1 as (ED4 & LK4 & KL4 & BM4).
                  pose proof CPREF1 as ((HR6 & _) & _).
                  assert (EA4 : DState.d_alloc_n d4 = DState.d_alloc_n d3) by (rewrite ED4; reflexivity).
                  assert (FRESH2 : forall a, gz_blks_fp (bmapS (DState.d_blocks d3) LBL3) [bo] a ->
                                     blk_addr k2 <= a < blk_addr k2 + blk_size k2).
                  { intros a (b & kq & [<- | []] & Lk & Ha). rewrite MB3o in Lk. injection Lk as <-. exact Ha. }
                  assert (KEEP4' : forall kq, In kq LBL0 -> In kq LBL4).
                  { intros kq Ik. apply KL4; [apply GLL; rewrite EL2, EL1; right; right; exact Ik |].
                    intros b [<- | []]. rewrite MB3o. intros E. injection E as E.
                    exact (head_not_in st2 LB LBL1 m3 k2 kq HR3' (SUB01 kq (in_or_app _ _ _ (or_intror Ik))) (eq_sym E)). }
                  assert (IK14 : In k1 LBL4).
                  { apply KL4; [apply GLL; rewrite EL2, EL1; right; left; reflexivity |].
                    intros b [<- | []]. rewrite MB3o. intros E. injection E as E.
                    exact (head_not_in st2 LB LBL1 m3 k2 k1 HR3' IK1L (eq_sym E)). }
                  match type of GH6 with rw_cells _ _ _ ?cs =>
                    assert (GH7 : rw_cells psegsS m7 p cs);
                    [ apply (cells_kept_call (LB ++ LBL3) (SP + -32) _ m6 m7 st3 p cs HR6 RPf1); [| exact GH6];
                      intros a Ha; rewrite GzLookSegP.glk_hd_size in Ha
                        by first [exact LQ1 | exact LQ2 | apply RehostTac.le4_length14];
                      split; [exact (IBM _ _ _ SUB23 (IBM _ _ _ SUB12 (INB1 a ltac:(first [clear - Ha; lia | lia])))) |
                              intros Hf; pose proof (FRESH2 a Hf) as HFa; first [clear - Ha HFa K2AP; lia | lia]]
                    | ]
                  end.
                  assert (FR7 : rw_cells psegsS m7 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
                  { refine (frame_kept LB LBL3 SP _ m6 m7 [CB 8 j; C8 r9; C8 r8; C8 r1] st3 HR6 HSPA ltac:(lia) RPf1 _ eq_refl
                              FR6).
                    intros a Ha [Hf | Hxs]; [| rewrite <- HTP in Hxs; exact (HFX a Ha Hxs)].
                    pose proof (FRESH2 a Hf) as HFa. first [clear - Ha HFa HSPA K2B; lia | lia]. }
                  assert (CP7 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                  rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                                  (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st4 d4
                                  m7 LBL4 fc4 B).
                  { eapply cpost_restrict; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP6 Hcpf1) |].
                    intros a [Ha | Hf] HC; [exact Ha |]. exfalso.
                    apply (GZ_RCLIENT_FRESH st2 (LB ++ LBL0) (LB ++ LBL2) m3 (bv_unsigned (Z_to_bv 64 (SP + -32))) a HR3);
                      [| | | exact HC].
                    + exists k2. split; [exact IK2L | exact (FRESH2 a Hf)].
                    + intros IB. exact (APART2 a (IBM _ _ _ SUB01 IB) (FRESH2 a Hf)).
                    + rewrite USP. pose proof (FRESH2 a Hf) as HFa. first [clear - HFa HSPA K2B; lia | lia]. }
                   
                  match goal with |- implM _ ?C _ ?Q _ => set (CI2 := C) end.
                  apply (implM_evt psegsS CI2 st4 Q1 (fun ms => implM psegsS CI2 st4 Q1 ms)); [| intros ms Hm; exact Hm].
                  replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                    by (rewrite ESP; reflexivity).
                  eapply evt_cut.
                  { eapply (GzLookSegP.glk_init_fail_to_free_in p lo).
                    - rewrite ESP. exact FR7.
                    - rewrite ESP. exact ST7.
                    - rewrite ESP. exact (proj1 SPX).
                    - rewrite ESP. exact (proj2 SPX).
                    - exact GH7.
                    - exact MI7. }
                  intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
                  destruct Hms' as (sv0 & sv1 & sv2 & e0' & sv4 & sv5 & sv6 & sv7 & sv8 & sv9 & sv10 & sv11 & sv12 & sv13 & sv14 & m8
                                    & Ems8 & HA8 & _ & STK8 & GH8 & MU8 & WM8 & MI8).
                  cbv beta in HA8, GH8. subst ms' e0'.
                  apply evt_done. unfold CI2. rewrite ESP. rewrite ESP in STK8.
                  assert (FR8 : rw_cells psegsS m8 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
                    by exact (cells_munch_nil m7 m8 _ _ FR7 MU8 WM8).
                  assert (CP8 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                  rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                                  (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st4 d4
                                  m8 LBL4 fc4 B).
                  { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                              sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                              GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                              _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                              (Z_to_bv 64 (SP + -32)) tp fc0 fc4 lo B m0' m7 m8 _ _ st4 d4 LBL4 CPRE1);
                      [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CP7 | | exact WM8
                      | exact MI8 | | intros a Ha; left; exact Ha ].
                    - intros xq _ _. apply MU8. cbn [Frame.outside]. exact I.
                    - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
                  assert (CPREF2 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                     prelro0S FREE_STACK_S 0 m8 st4 d4 LB LBL4 (Z_to_bv 64 GzLookSegP.PC_GLK_IIN)
                                     (Z_to_bv 64 (SP + -32)) tp fc4 lo B).
                  { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                             rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                             (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S FREE_STACK_S 0 m0' st0 d0 LB LBL0
                             (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 GzLookSegP.PC_GLK_IIN) (Z_to_bv 64 (SP + -32))
                             tp fc0 lo B
                             (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) st4 d4 m8 LBL4 fc4
                             CPRE1 CP8).
                    - intros a [Ha | []]. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha).
                    - intros i Hi [Hxi | []].
                      apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0' (bv_unsigned tp - 48 + i) HR0'
                               (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0 Hxi)).
                      rewrite HTP. lia.
                    - clear - HD_FREE; lia.
                    - vm_compute. reflexivity.
                    - rewrite Esc4, Esc3, Esc2. exact Esc1.
                    - rewrite Ecf4, Ecf3, Ecf2. exact Ecf1.
                    - clear - AN1 AN2 GAN EA4. lia.
                    - clear - BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4. lia. }
                   
                  assert (LU4bi : ZHooksD.blk_lookup bi (DState.d_blocks d4) = Some (blk_id k1, gz_want g0)).
                  { rewrite LK4. cbn [existsb].
                    match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b) as [E | _] end;
                      [exfalso; apply NBIO; congruence |]. cbn [orb].
                    rewrite (GLK bi ltac:(intros [])), DB2. cbn [ZHooksD.blk_lookup].
                    match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b) as [E | _] end;
                      [exfalso; apply NBIO; congruence |].
                    rewrite DB1. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. reflexivity. }
                  assert (MB4 : bmapS (DState.d_blocks d4) LBL4 bi = Some k1)
                    by exact (BM4 bi k1 ltac:(intros [E | []]; exact (NBIO (eq_sym E))) MB3i).
                  assert (RUNF2 : GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => ZHooksS.gh_free hk bi) [bi] (fun _ _ => True))
                    by (apply GzRunFacts.gz_runL_free; [left; reflexivity | exact I]).
                  eapply (callee_seq_keU psegsS (fun hk => ZHooksS.gh_free hk bi)
                            (fun _ hk => ZIface.sbind (GzErrorS.gz_error_h hk (gz_set_next_in (GpAt 0) g0) ZIface.Z_MEM_ERROR
                                                         (Some GzReadM.msg_oom)) (fun g2 => ZIface.sret (false, g2)))
                            (fun _ => 0) 0 0 [bi] (fun _ _ => True) d4 st4 _ Q1 _
                            (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RUNF2) ltac:(intros a; lia)).
                  { intros uu. apply GzReadLfrS.lfr_of_lf.
                    apply GzReadLfrS.lf_bind; [apply GzReadLfrS.error_h_lf | intros g2]. apply GzReadLfrS.lf_ret. }
                  { intros uu kept gh _ SWg.
                    destruct (tot_bind _ _ (tot_error_mem (gz_set_next_in (GpAt 0) g0) (Some GzReadM.msg_oom) MO0)
                                (fun g2 => tot_ret (false, g2)) gh SWg) as (b & gh5 & E & Sx5 & Cx5 & _).
                    exists b, gh5. exact (conj E (conj Sx5 Cx5)). }
                  { exact SW4. }
                  { constructor; [intros [] | constructor]. }
                  { intros xq [<- | []]. exact (GzKeepSeqP.lookup_some_in_k _ bi _ LU4bi). }
                  { exact ND7. }
                  { exact (proj1 ID7). }
                  { first [clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 EA3; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2; lia | lia]. }
                  { first [clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 EA3; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2; lia | lia]. }
                  { eapply HFREE; [| exact MB4 | rewrite Ak1; apply ulit; lia | exact CPREF2].
                    apply (ids_listed_one d4 LBL4 bi k1); [| exact MB4 | exact IK14].
                    rewrite LU4bi. discriminate. }
                   
                  intros uv es5 d5 st5 ms5 gh5 Erun5 Eerr5 Esys5 RW5 EVO5 Ent5 Ean5 Esc5 Ecf5 SW5 OK5 HQ5.
                  unfold GzCloseCalleeS.callee_post in HQ5. cbv beta iota in HQ5.
                  destruct HQ5 as (fb0 & fb1 & fb2 & fb3 & fb4 & fb5 & fb6 & fb7 & fb8 & fb9 & fb10 & fb11 & fb12 & fb13 & fb14
                                   & F5 & fc5 & m9 & LBL5 & Ems5 & Hcpf2 & Hfreed2 & _).
                  subst ms5.
                  rewrite (ret_pc_even GzLookSegP.PC_GLK_IIN); [| unfold GzLookSegP.PC_GLK_IIN; lia | reflexivity].
                  pose proof Hcpf2 as ((MI9 & ST9 & _ & HR9 & LR9 & RPf2 & _) & _ & ND9 & ID9).
                  rewrite USP, HTP in RPf2. rewrite USP in ST9.
                  destruct Hfreed2 as (ED5 & LK5 & KL5 & BM5).
                  pose proof CPREF2 as ((HR8 & _) & _).
                  assert (EA5 : DState.d_alloc_n d5 = DState.d_alloc_n d4) by (rewrite ED5; reflexivity).
                  assert (FRESH1 : forall a, gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [bi] a ->
                                     blk_addr k1 <= a < blk_addr k1 + blk_size k1).
                  { intros a (b & kq & [<- | []] & Lk & Ha). rewrite MB4 in Lk. injection Lk as <-. exact Ha. }
                  assert (KEEP5' : forall kq, In kq LBL0 -> In kq LBL5).
                  { intros kq Ik. apply KL5; [exact (KEEP4' kq Ik) |].
                    intros b [<- | []]. rewrite MB4. intros E. injection E as E.
                    exact (head_not_in st1 LB LBL0 m1 k1 kq HR1' (in_or_app _ _ _ (or_intror Ik)) (eq_sym E)). }
                  assert (KEEP5 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL5)).
                  { intros kq Ik. apply in_app_or in Ik. apply in_or_app.
                    destruct Ik as [Ia | Ia]; [left; exact Ia | right; exact (KEEP5' kq Ia)]. }
                  assert (KEEP4 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL4)).
                  { intros kq Ik. apply in_app_or in Ik. apply in_or_app.
                    destruct Ik as [Ia | Ia]; [left; exact Ia | right; exact (KEEP4' kq Ia)]. }
                  match type of GH8 with rw_cells _ _ _ ?cs =>
                    assert (GH9 : rw_cells psegsS m9 p cs);
                    [ apply (cells_kept_call (LB ++ LBL4) (SP + -32) _ m8 m9 st4 p cs HR8 RPf2); [| exact GH8];
                      intros a Ha; rewrite GzLookSegP.glk_hd_size in Ha
                        by first [exact LQ1 | exact LQ2 | apply RehostTac.le4_length14];
                      split; [exact (IBM _ _ _ KEEP4 (INB0 a ltac:(first [clear - Ha; lia | lia]))) | intros Hf; pose proof (FRESH1 a Hf) as HFa; first [clear - Ha HFa K1AP; lia | lia]]
                    | ]
                  end.
                  assert (FR9 : rw_cells psegsS m9 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
                  { refine (frame_kept LB LBL4 SP _ m8 m9 [CB 8 j; C8 r9; C8 r8; C8 r1] st4 HR8 HSPA ltac:(lia) RPf2 _ eq_refl
                              FR8).
                    intros a Ha [Hf | Hxs]; [| rewrite <- HTP in Hxs; exact (HFX a Ha Hxs)].
                    pose proof (FRESH1 a Hf) as HFa. first [clear - Ha HFa HSPA K1B; lia | lia]. }
                  assert (CP9 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                  rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                                  (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st5 d5
                                  m9 LBL5 fc5 B).
                  { eapply cpost_restrict; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP8 Hcpf2) |].
                    intros a [Ha | Hf] HC; [exact Ha |]. exfalso.
                    apply (GZ_RCLIENT_FRESH st1 (LB ++ LBL0) (LB ++ LBL1) m1 (bv_unsigned (Z_to_bv 64 (SP + -32))) a HR1);
                      [| | | exact HC].
                    + exists k1. split; [exact IK1L | exact (FRESH1 a Hf)].
                    + intros IB. exact (APART1 a IB (FRESH1 a Hf)).
                    + rewrite USP. pose proof (FRESH1 a Hf) as HFa. first [clear - HFa HSPA K1B; lia | lia]. }
                   
                  match goal with |- implM _ ?C _ ?Q _ => set (CI3 := C) end.
                  apply (implM_evt psegsS CI3 st5 Q1 (fun ms => implM psegsS CI3 st5 Q1 ms)); [| intros ms Hm; exact Hm].
                  replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                    by (rewrite ESP; reflexivity).
                  eapply evt_cut.
                  { eapply (GzLookSegP.glk_init_fail_to_error p lo).
                    - unfold RehostTac.GZ_STATE_SIZE. first [clear - HPB HATOP; lia | clear - HP0 HPB HSPA SPX; lia | lia].
                    - rewrite ESP. exact FR9.
                    - rewrite ESP. exact ST9.
                    - rewrite ESP. exact (proj1 SPX).
                    - rewrite ESP. exact (proj2 SPX).
                    - exact GH9.
                    - exact MI9. }
                  intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
                  destruct Hms' as (w0' & w1' & w2' & f0' & f1' & f2' & f3' & f4' & f5' & f6' & f7' & w3' & w4' & w5' & w6' & m10
                                    & Ems10 & HA10 & _ & STK10 & GH10 & MU10 & WM10 & MI10).
                  cbv beta in HA10, GH10. destruct HA10 as (E0 & E1 & E2). subst ms' f0' f1' f2'.
                  apply evt_done. unfold CI3. rewrite ESP. rewrite ESP in STK10.
                  assert (FR10 : rw_cells psegsS m10 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
                    by exact (cells_munch_above m9 m10 (SP + -32) _ p (p + GzLookSegP.GZ_OFF_STRM) FR9 MU10 WM10
                                ltac:(unfold GzLookSegP.GZ_OFF_STRM; first [clear - HPB HSPA SPX; lia | lia])).
                  assert (INB5 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL5) a)
                    by (intros a Ha; exact (IBM _ _ _ KEEP5 (INB0 a Ha))).
                  assert (CP10 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                   rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                                   (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st5 d5
                                   m10 LBL5 fc5 B).
                  { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                              sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                              GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                              _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                              (Z_to_bv 64 (SP + -32)) tp fc0 fc5 lo B m0' m9 m10 _ _ st5 d5 LBL5 CPRE1);
                      [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CP9 | | exact WM10
                      | exact MI10 | | intros a Ha; left; exact Ha ].
                    - intros xq _ Hn. apply MU10. cbn [Frame.outside]. split; [| exact I]. intros Hxw. apply Hn.
                      unfold GzLookSegP.GZ_OFF_STRM in Hxw.
                      split; [left; left; lia | apply INB5; lia].
                    - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
                  pose proof CP10 as ((_ & _ & _ & HR10 & _) & _).
                  

                  set (P0 := fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a /\ ~ (p <= a < p + 248)).
                  set (R2 := fun a => GzCallP.gz_in_blks (LB ++ LBL0) a /\ ~ (p <= a < p + 136)
                                      /\ ~ (p + 148 <= a < p + 248)).
                  assert (MGA : DrvAgree.magree psegsS P0 m0 m4).
                  { apply (DrvAgree.magree_trans psegsS P0 m0 m3 m4).
                    2: { apply (mg_weak _ _ m3 m4 (DrvAgree.magree_of_munch psegsS _ m3 m4 MU4 WM4)). intros a (_ & Hn).
                         cbn [Frame.outside]. unfold RehostTac.GZ_STATE_SIZE. split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I]. }
                    apply (DrvAgree.magree_trans psegsS P0 m0 m2 m3).
                    2: { apply (magree_call (LB ++ LBL1) (SP + -32) _ P0 m2 m3 st1 HR2m RP3). intros a (Ha & _).
                         split; [exact (IBM _ _ _ SUB01 (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha)) | intros []]. }
                    apply (DrvAgree.magree_trans psegsS P0 m0 m1 m2).
                    2: { apply (mg_weak _ _ m1 m2 (DrvAgree.magree_of_munch psegsS _ m1 m2 MU2 WM2)). intros a (_ & Hn).
                         cbn [Frame.outside]. unfold GzLookSegP.GZ_OFF_STRM. split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I]. }
                    apply (DrvAgree.magree_trans psegsS P0 m0 m0' m1).
                    2: { apply (magree_call (LB ++ LBL0) (SP + -32) _ P0 m0' m1 st0 HR0' RP1). intros a (Ha & _).
                         split; [exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha) | intros []]. }
                    apply (mg_weak _ _ m0 m0' (DrvAgree.magree_of_munch psegsS _ m0 m0' MU1 WM1)). intros a (Ha & _).
                    pose proof (gzfp_below st0 (LB ++ LBL0) m0 _ p g0 a HR Hheap HPB Ha) as GB. cbn [Frame.outside].
                    split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I]. }
                  assert (MGR : DrvAgree.magree psegsS R2 m4 m10).
                  { apply (DrvAgree.magree_trans psegsS R2 m4 m9 m10).
                    2: { apply (mg_weak _ _ m9 m10 (DrvAgree.magree_of_munch psegsS _ m9 m10 MU10 WM10)).
                         intros a (_ & Hn & _). cbn [Frame.outside]. unfold GzLookSegP.GZ_OFF_STRM. split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I]. }
                    apply (DrvAgree.magree_trans psegsS R2 m4 m8 m9).
                    2: { apply (magree_call (LB ++ LBL4) (SP + -32) _ R2 m8 m9 st4 HR8 RPf2). intros a (IB & _ & _).
                         split; [exact (IBM _ _ _ KEEP4 IB) | intros Hf; exact (APART1 a IB (FRESH1 a Hf))]. }
                    apply (DrvAgree.magree_trans psegsS R2 m4 m7 m8).
                    2: { apply (mg_weak _ _ m7 m8 (DrvAgree.magree_of_munch psegsS _ m7 m8 MU8 WM8)). intros a _.
                         cbn [Frame.outside]. exact I. }
                    apply (DrvAgree.magree_trans psegsS R2 m4 m6 m7).
                    2: { apply (magree_call (LB ++ LBL3) (SP + -32) _ R2 m6 m7 st3 HR6 RPf1). intros a (IB & _ & _).
                         split; [exact (IBM _ _ _ SUB23 (IBM _ _ _ SUB12 (IBM _ _ _ SUB01 IB))) |].
                         intros Hf. exact (APART2 a (IBM _ _ _ SUB01 IB) (FRESH2 a Hf)). }
                    apply (DrvAgree.magree_trans psegsS R2 m4 m5 m6).
                    2: { apply (mg_weak _ _ m5 m6 (DrvAgree.magree_of_munch psegsS _ m5 m6 MU6 WM6)). intros a _.
                         cbn [Frame.outside]. exact I. }
                    apply (magree_call (LB ++ LBL2) (SP + -32) _ R2 m4 m5 st2 HR4 RP5). intros a (IB & _ & Hw).
                    split; [exact (IBM _ _ _ SUB12 (IBM _ _ _ SUB01 IB)) |].
                    cbv beta. unfold GzReadCalleeS.ZSTRM_SIZE_R. lia. }
                  assert (MG10 : DrvAgree.magree psegsS P0 m0 m10).
                  { apply (DrvAgree.magree_trans psegsS P0 m0 m4 m10 MGA).
                    apply (mg_weak _ _ m4 m10 MGR). intros a (Ha & Hn).
                    split; [exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha) | split; lia]. }
                   
                  assert (Z2 : rw_cells psegsS m4 (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)])
                    by exact (proj1 (GzLoadWalkKitP.pf_rw_cells_firstn psegsS m4 (p + 136) _ 2 ZS4)).
                  assert (ZS10 : rw_cells psegsS m10 (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]).
                  { apply (DrvAgree.rw_cells_magree psegsS _ m4 m10 (p + 136) _ MGR Z2). intros a Ha.
                    cbn [cells_size csize] in Ha. split; [exact (INB0 a ltac:(first [clear - Ha; lia | lia])) | split; lia]. }
                  assert (WR10 : wr_at psegsS m10 (p + 148) 100).
                  { split; [lia | split; [lia |]]. intros i Hi.
                    apply (GZ_RHEAP_WR st5 (LB ++ LBL5) m10 (p + 148 + i) HR10). apply INB5. lia. }
                  destruct (wr_at_cellsP m10 (p + 148) 100 WR10 ltac:(lia)) as (jw & CJW).
                  change (Z.to_nat 100) with 100%nat in CJW.
                  assert (LJW : length jw = 100%nat).
                  { pose proof CJW as ((WJ & _) & _). cbn [cells_wf cell_wf] in WJ. destruct WJ as (WJ & _). exact WJ. }
                  pose proof (window_cells m10 (p + 148) jw LJW CJW) as CW10.
                  set (zr16 := firstn 12 jw) in CW10. set (no6 := bytes_le_to_Z (firstn 8 (skipn 12 jw))) in CW10.
                  set (ao6 := bytes_le_to_Z (firstn 4 (skipn 20 jw))) in CW10. set (zr26 := skipn 24 jw) in CW10.
                  assert (LZ16 : length zr16 = 12%nat) by (unfold zr16; rewrite length_firstn, LJW; reflexivity).
                  assert (LZ26 : length zr26 = 76%nat) by (unfold zr26; rewrite length_skipn, LJW; reflexivity).
                  set (g1f := gz_set_next_in (GpAt 0) g0).
                  assert (TL10 : rw_cells psegsS m10 (p + 136)
                                   (skipn 26 (gz_cells g1f pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6 q1 q2 zr16 zr26))).
                  { change (skipn 26 (gz_cells g1f pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6 q1 q2 zr16 zr26))
                      with [C8 (Z_to_bv 64 (if gz_avail_in g0 =? 0 then 0 else gz_ptr_val inb (GpAt 0)));
                            C4 (Z_to_bv 64 (gz_avail_in g0)); CB 12 zr16;
                            C8 (Z_to_bv 64 (if gz_has_def g0 then gz_ptr_val outb (gz_next_out g0) else no6));
                            C4 (Z_to_bv 64 (pick (gz_has_def g0) (gz_avail_out g0) ao6)); CB 76 zr26].
                    unfold gz_has_def. rewrite AIZ, N00. cbn [Z.eqb pick].
                    apply (GzLoadWalkKitP.pf_rw_cells_join2 psegsS m10 (p + 136)
                             [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
                             [CB 12 zr16; C8 (Z_to_bv 64 no6); C4 (Z_to_bv 64 ao6); CB 76 zr26] ZS10).
                    replace (p + 136 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)])) with (p + 148)
                      by (cbn [cells_size csize]; lia).
                    exact CW10. }
                  assert (HD10 : rw_cells psegsS m10 p
                                   (firstn 26 (gz_cells g1f pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6 q1 q2 zr16 zr26))).
                  { apply cells_of_glk_hd_l; [exact LQ1 | exact LQ2 |].
                    change (gz_next_live g1f) with (gz_next_live g0). change (gz_size g1f) with (gz_size g0).
                    rewrite NL0, HSZ. rewrite NL0 in GH10. exact GH10. }
                  assert (HC10 : rw_cells psegsS m10 p
                                   (gz_cells g1f pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6 q1 q2 zr16 zr26)).
                  { rewrite <- (firstn_skipn 26 (gz_cells g1f pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6 q1 q2 zr16 zr26)).
                    apply (GzLoadWalkKitP.pf_rw_cells_join2 psegsS); [exact HD10 |].
                    change (p + Z.of_nat (cells_size (firstn 26 (gz_cells g1f pa ma inb outb nx stz jk hw ef rs fn 0 no6 ao6
                                                                   q1 q2 zr16 zr26)))) with (p + 136).
                    exact TL10. }
                   
                  assert (MK5 : forall b, In b (gz_blks g0) ->
                                  bmapS (DState.d_blocks d5) LBL5 b = bmapS (DState.d_blocks d0) LBL0 b).
                  { intros b Ib. destruct (HINg b Ib) as (kq & Lk & _). rewrite Lk.
                    pose proof (IDg0 b Ib) as Hlt.
                    apply (BM5 b kq); [intros [E | []]; subst b; first [clear - Hlt ZBI ZBO AN1; lia | lia] |].
                    apply (BM4 b kq); [intros [E | []]; subst b; first [clear - Hlt ZBI ZBO AN1; lia | lia] |].
                    exact (GBM _ _ (KP12 _ _ (KP01 _ _ Lk))). }
                  assert (REP10 : gzrep psegsS gz_defrep gz_infrep m10 (bmapS (DState.d_blocks d5) LBL5) p g1f).
                  { apply (gzrep_newcells m0 m10 _ _ p g0 g1f pa ma ia oa inb outb nx stz jk hw ef rs fn 0 no6 ao6 q1 q2
                             zr16 zr26 Hself LQ1 LQ2 LZ16 LZ26 HREST0 HAP0 HRG0 eq_refl eq_refl eq_refl eq_refl eq_refl MR0 HSZ
                             I00 O00 N00 I00 O00 N00 MK5 MG10 HC10). }
                  assert (IH10 : gz_in_heap (bmapS (DState.d_blocks d5) LBL5) g1f (LB ++ LBL5))
                    by exact (in_heap_keep _ _ g0 (LB ++ LBL0) (LB ++ LBL5) Hheap MK5 KEEP5).
                  assert (RH10 : GzReadM.gz_rhinv g1f).
                  { apply (GzReadRunPf.rhinv_empty3 g0 _ Hrh HSZ); try reflexivity; [exact HSZ | exact I00 | exact O00 | exact AIZ]. }
                  assert (ESD5 : DslZlibS.zt_sys (DState.d_t d5) = DslZlibS.zt_sys (DState.d_t d3))
                    by (rewrite ED5, ED4; reflexivity).
                  assert (EED5 : DslZlibS.zt_errno (DState.d_t d5) = DslZlibS.zt_errno (DState.d_t d3))
                    by (rewrite ED5, ED4; reflexivity).
                  exact (look1_tail m0' j g1f m10 st5 d5 LBL5 F5 fc5 _ _ _ _ _ _ _ _ _ _ _ _ MU1 WM1 CPRE1 CP10
                           (fun xq e kq _ _ Mk => KEEP5' kq (BMAP_IN _ _ _ _ Mk))
                           ltac:(rewrite Esc5, Esc4, Esc3, Esc2; exact Esc1)
                           ltac:(rewrite Ecf5, Ecf4, Ecf3, Ecf2; exact Ecf1)
                           ltac:(clear - AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4 EA5; lia)
                           ltac:(rewrite ESD5; exact FB3)
                           ltac:(rewrite ESD5; exact SW3)
                           ltac:(rewrite EED5; exact ER3)
                           REP10 IH10 MK5 eq_refl eq_refl RH10 Hmok I00 N00 FR10).
    Qed.

    Lemma look1_inner : implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                                         (fun hk => GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g0) d0) st0 Q1
      (MS (mkR r1 (Z_to_bv 64 SP) gp tp v5 v6 v7 r8 r9 (Z_to_bv 64 p) v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 v28 v29 v30 v31)
          F0 (Z_to_bv 64 GzLookSegP.GZ_LOOK) fc0 None m0 (seg_rom psegsS)).
    Proof using All.
       
      pose proof CPRE as CP0.
      destruct CP0 as ((HR & HL0 & ND0 & _ & HSPB0 & (_ & ST0 & HLOD & MI0 & _ & _) & _ & _ & HATOP & _)
                       & (HTP & _ & _ & _ & HB47 & _ & _ & _ & AN0 & BUD0 & _ & IDS0)).
      destruct IDS0 as (LT0 & _).
      pose proof Hheap as (NDg & HINg & _).
      assert (NDown : List.NoDup (gz_blks g0)) by exact (proj1 (NoDup_ListNoDup _) NDg).
      assert (INCLown : incl (gz_blks g0) (map fst (DState.d_blocks d0))).
      { intros b0 Ib0. destruct (HINg b0 Ib0) as (k0 & Ek & _).
        exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (GZ_BMAP_LOOKUP _ _ b0 k0 HL0 Ek)). }
      pose proof Hd as (Hf2 & HSW & HER0).
      assert (IL0 : GzReadRunPf.ilt g0) by exact (GzReadRunPf.ilt_of_rhinvE g0 (conj Hrh Hmok)).
      pose proof IL0 as (MO0 & PO0 & AI0 & WN0 & Z00).
      destruct (Z00 HSZ) as (I00 & O00 & N00).
      unfold GzReadP.GZLOOK_TICKS_S in BUD0.
      assert (HPB64 : p + 248 <= 2 ^ 64) by (pose proof (@ATOP_lo rc); lia).
      assert (ESP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply ulit; pose proof (@ATOP_lo rc); lia).
      assert (SPX : lo <= SP - 64 /\ SP < 2 ^ 63).
      { rewrite ESP in HLOD, HSPB0. clear - HLOD HSPB0 HB47 HD_LOOK64. lia. }
      pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
      destruct Hrep0 as (pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & z1 & z2
                         & Hself & HCL & LQ1 & LQ2 & LZ1 & LZ2 & HRG0 & HREST0 & HBF0 & HMD0 & HAP0).
      pose proof (glk_hd_of_cells_l m0 p g0 pa ma ia oa nx stz jk hw ef rs fn ni no ao q1 q2 z1 z2 LQ1 LQ2 HCL) as GH0.
      rewrite HSZ in GH0.
       
      assert (HP8 : p mod 8 = 0).
      { destruct Hself as (ks & Lks & Aks & Sks). rewrite <- Aks.
        apply (GZ_RHEAP_ALIGN8 st0 (LB ++ LBL0) m0 ks HR). apply in_or_app. right. exact (BMAP_IN _ _ _ _ Lks). }
      assert (HWANT : 0 < gz_want g0 < 2 ^ 30) by (clear - WN0; lia).
       
      apply (zliftS_run_eqP _
               (fun hk => ZIface.sbind (ZHooksS.gh_malloc hk (gz_want g0))
                            (fun ri => ZIface.sbind (ZHooksS.gh_malloc hk ((2 * gz_want g0) mod 4294967296))
                                         (fun ro => la_cases g0 ri ro hk))));
        [exact (la_split0 g0 _ HSZ) |].
       
      match goal with |- implM _ ?C _ ?Q _ => set (CC := C) end.
      apply (implM_evt psegsS CC st0 Q1 (fun ms1 => implM psegsS CC st0 Q1 ms1)); [| intros ms1 Hm; exact Hm].
      eapply evt_cut.
      { eapply (GzLookSegP.glk_to_malloc_in p lo).
        - unfold RehostTac.GZ_STATE_SIZE. first [clear - HPB HATOP; lia | clear - HP0 HPB HSPA SPX; lia | lia].
        - exact HWANT.
        - exact ST0.
        - rewrite ESP. exact (proj1 SPX).
        - rewrite ESP. exact (proj2 SPX).
        - exact GH0.
        - exact MI0. }
      intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
      destruct Hms' as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m0'
                        & Ems & HA0 & (j & FR1) & STK1 & GH1 & MU1 & WM1 & MI1).
      cbv beta in HA0. subst ms' a0'.
      apply evt_done. unfold CC.
       
      assert (CPRE1 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                        (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN)
                        (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32)) tp fc0 lo B).
      { exact (GzDpostSeqP.gz_call_pre_push psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
                 prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_TLS_BELOW
                 _ _ (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S m0 m0' st0 d0 LB LBL0 r1 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN)
                 (Z_to_bv 64 SP) tp fc0 (bv_unsigned (Z_to_bv 64 SP) + -32) lo B CPRE
                 ltac:(clear - HD_LOOK64; lia) ltac:(lia) ltac:(lia) ltac:(rewrite ESP; clear - SPX; lia)
                 ltac:(replace (bv_unsigned (Z_to_bv 64 SP) - (bv_unsigned (Z_to_bv 64 SP) + -32)) with 32 by lia;
                       reflexivity)
                 ltac:(apply Z.le_refl) ltac:(vm_compute; reflexivity) MU1 WM1 MI1 STK1). }
      rewrite ESP in CPRE1, FR1, STK1, MU1. rewrite ESP.
       
      eapply (callee_seq_keU psegsS (fun hk => ZHooksS.gh_malloc hk (gz_want g0))
                (fun ri hk => ZIface.sbind (ZHooksS.gh_malloc hk ((2 * gz_want g0) mod 4294967296))
                                (fun ro => la_cases g0 ri ro hk))
                (fun _ => 1) 1 1 (gz_blks g0)
                (fun r kept => match r with None => kept = gz_blks g0 | Some (bi, _) => kept = gz_blks g0 ++ [bi] end)
                d0 st0 _ Q1 _
                (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _
                   (GzRunFacts.gz_runL_malloc ZHooksD.G0 (gz_want g0) (gz_blks g0) _
                      ltac:(intros b; apply GzReadRunPf.req_ok_le; lia) eq_refl (fun t => eq_refl)))
                ltac:(intros a; lia)).
      - intros ri. apply GzReadLfrS.lfr_of_lf. apply GzReadLfrS.lf_bind; [apply GzReadLfrS.lf_malloc | intros ro].
        apply la_cases_lf.
      - intros ri kept gh _ SWg.
        destruct (tot_bind _ _ (tot_malloc ((2 * gz_want g0) mod 4294967296) ltac:(rewrite Z.mod_small; lia))
                    (fun ro => la_cases_tot g0 ri ro MO0) gh SWg) as (b & gh2 & E & S2 & C2 & _).
        exists b, gh2. exact (conj E (conj S2 C2)).
      - exact HSW.
      - exact NDown.
      - exact INCLown.
      - exact ND0.
      - exact LT0.
      - exact AN0.
      - clear - BUD0; lia.
      -  
        eapply HMALLOC.
        + apply ulit. lia.
        + lia.
        + exact (cpre_weaken _ _ TMALLOC_STACK_S 1 m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN)
                   (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32)) tp fc0 lo B CPRE1
                   ltac:(clear - HD_MALLOC; lia) ltac:(unfold GzReadP.GZLOOK_TICKS_S; lia) ltac:(vm_compute; reflexivity)).
      -  
        intros ri es1 d1 st1 ms1 gh1 Erun1 Eerr1 Esys1 RW1 EVO1 Ent1 Ean1 Esc1 Ecf1 SW1 OK1 HQ1.
        cbv beta iota in HQ1.
        destruct HQ1 as (hq0 & hq1 & hq2 & hq3 & hq4 & hq5 & hq6 & hq7 & hq8 & hq9 & hq10 & hq11 & hq12 & hq13 & F1 & fc1 & m1
                         & LBL1 & inb & Ems1 & Hcp1 & Hres1).
        subst ms1.
        rewrite (ret_pc_even GzLookSegP.PC_GLK_MIN); [| unfold GzLookSegP.PC_GLK_MIN; lia | reflexivity].
        assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32) by (apply ulit; pose proof (@ATOP_lo rc); lia).
        pose proof Hcp1 as ((MI1' & ST1' & RX1 & HR1 & LR1 & RP1 & SC1 & EC1 & SR1 & KP1) & XP1 & ND1 & ID1).
        rewrite USP, HTP in RP1. rewrite USP in ST1'.
        pose proof CPRE1 as ((HR0' & _) & _).
        assert (SELF0 : blk_is (bmapS (DState.d_blocks d0) LBL0) (gz_self g0) p 248) by exact Hself.
        assert (INB0 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL0) a).
        { intros a Ha. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 (or_introl Ha)). }
        cbv beta in GH1.
         
        match type of GH1 with rw_cells _ _ _ ?cs1 =>
          assert (GH1m : rw_cells psegsS m1 p cs1);
          [ apply (cells_kept_call (LB ++ LBL0) (SP + -32) (fun _ => False) m0' m1 st0 p cs1 HR0' RP1);
            [ intros a Ha; rewrite GzLookSegP.glk_hd_size in Ha
                by first [exact LQ1 | exact LQ2 | apply RehostTac.le4_length14];
              split; [apply INB0; lia | intros []]
            | exact GH1 ]
          | ]
        end.
        assert (FR1m : rw_cells psegsS m1 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
        { refine (frame_kept LB LBL0 SP _ m0' m1 [CB 8 j; C8 r9; C8 r8; C8 r1] st0 HR0' HSPA ltac:(lia) RP1 _ eq_refl FR1).
          intros a Ha [[] | Hxs]. rewrite <- HTP in Hxs. exact (HFX a Ha Hxs). }
         
        assert (INR : 0 <= inb < 2 ^ 64).
        { pose proof (@ATOP_hi rc) as AH. destruct ri as [[bi fi]|]; cbn in Hres1.
          - destruct Hres1 as (_ & k1 & junk1 & EL1 & Ak1 & Sk1 & _ & _).
            assert (IK1 : In k1 (LB ++ LBL1)) by (rewrite EL1; apply in_or_app; right; left; reflexivity).
            pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k1 HR1 IK1) as (B1 & B2 & B3). lia.
          - destruct Hres1 as (-> & _). lia. }
         
        replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32)) by (rewrite ESP; reflexivity).
        match goal with |- implM _ ?C _ ?Q _ => set (CC1 := C) end.
        apply (implM_evt psegsS CC1 st1 Q1 (fun ms => implM psegsS CC1 st1 Q1 ms)); [| intros ms Hm; exact Hm].
        eapply evt_cut.
        { eapply (GzLookSegP.glk_after_malloc_in p lo).
          - unfold RehostTac.GZ_STATE_SIZE. first [clear - HPB HATOP; lia | clear - HP0 HPB HSPA SPX; lia | lia].
          - exact HWANT.
          - rewrite ESP. exact FR1m.
          - rewrite ESP. exact ST1'.
          - rewrite ESP. exact (proj1 SPX).
          - rewrite ESP. exact (proj2 SPX).
          - exact GH1m.
          - exact INR.
          - exact MI1'. }
        intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
        destruct Hms' as (v0' & v1' & v2' & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3' & v4' & v5' & v6' & m2
                          & Ems2 & HA2 & _ & STK2 & GH2 & MU2 & WM2 & MI2).
        cbv beta in HA2, GH2. subst ms' c0.
        apply evt_done. unfold CC1. cbv beta. rewrite ESP. rewrite ESP in STK2.
         
        cbv beta in Ent1.
        assert (AN1 : DState.d_alloc_n d1 = DState.d_alloc_n d0 + Z.of_nat (GzRunS.gz_ntick es1))
          by (rewrite Ean1; unfold GzRunFacts.gz_tick_end; apply ZLiftFacts.ticks_eq; lia).
         
        assert (INB1 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL1) a).
        { intros a Ha. destruct (INB0 a Ha) as (k0 & Ik0 & Rk0). exists k0. split; [| exact Rk0].
          destruct ri as [[bi fi]|]; cbn in Hres1.
          - destruct Hres1 as (_ & k1 & junk1 & EL1 & _). rewrite EL1.
            apply in_app_or in Ik0. destruct Ik0 as [I | I]; apply in_or_app; [left; exact I | right; right; exact I].
          - destruct Hres1 as (_ & EL1 & _). rewrite EL1. exact Ik0. }
         
        assert (FR2m : rw_cells psegsS m2 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
          by exact (cells_munch_above m1 m2 (SP + -32) _ p (p + GzLookSegP.GZ_OFF_STRM) FR1m MU2 WM2
                      ltac:(unfold GzLookSegP.GZ_OFF_STRM; first [clear - HPB HSPA SPX; lia | lia])).
         
        assert (CP2 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                        (Z_to_bv 64 (SP + -32)) tp LB LBL0
                        (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st1 d1 m2 LBL1
                        fc1 B).
        { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                    rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                    GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                    _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                    (Z_to_bv 64 (SP + -32)) tp fc0 fc1 lo B m0' m1 m2 _ _ st1 d1 LBL1 CPRE1);
            [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact Hcp1 | | exact WM2
            | exact MI2 | | intros a [] ].
          - intros x _ Hn. apply MU2. cbn [Frame.outside]. split; [| exact I]. intros Hxw. apply Hn.
            unfold GzLookSegP.GZ_OFF_STRM in Hxw.
            split; [left; left; lia | apply INB1; lia].
          - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
         
        assert (CPRE2 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                          TMALLOC_STACK_S 1 m2 st1 d1 LB LBL1 (Z_to_bv 64 GzLookSegP.PC_GLK_MOUT) (Z_to_bv 64 (SP + -32))
                          tp fc1 lo B).
        { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                   RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                   (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S TMALLOC_STACK_S 1 m0' st0 d0 LB LBL0
                   (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 GzLookSegP.PC_GLK_MOUT) (Z_to_bv 64 (SP + -32)) tp fc0 lo B
                   (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) st1 d1 m2 LBL1 fc1 CPRE1 CP2).
          - intros a [Ha | []]. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha).
          - intros i Hi [Hxi | []].
            apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0' (bv_unsigned tp - 48 + i) HR0'
                     (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0 Hxi)).
            rewrite HTP. lia.
          - clear - HD_MALLOC; lia.
          - vm_compute. reflexivity.
          - exact Esc1.
          - exact Ecf1.
          - lia.
          - lia. }
         
        assert (W2 : (2 * gz_want g0) mod 4294967296 = 2 * gz_want g0) by (apply Z.mod_small; lia).
        eapply (callee_seq_keU psegsS (fun hk => ZHooksS.gh_malloc hk ((2 * gz_want g0) mod 4294967296))
                  (fun ro hk => la_cases g0 ri ro hk) (fun _ => 1) 1 1 [] (fun _ _ => True) d1 st1 _ Q1 _
                  (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _
                     (GzRunFacts.gz_runL_malloc ZHooksD.G0 ((2 * gz_want g0) mod 4294967296) [] (fun _ _ => True)
                        ltac:(intros b; apply GzReadRunPf.req_ok_le; rewrite W2; lia) I (fun t => I)))
                  ltac:(intros a; lia)).
        + intros ro. apply GzReadLfrS.lfr_of_lf. apply la_cases_lf.
        + intros ro kept gh _ SWg. destruct (la_cases_tot g0 ri ro MO0 gh SWg) as (b & gh2 & E & S2 & C2 & _).
          exists b, gh2. exact (conj E (conj S2 C2)).
        + exact SW1.
        + constructor.
        + intros x [].
        + exact ND1.
        + exact (proj1 ID1).
        + lia.
        + lia.
        +  
          eapply HMALLOC; [rewrite W2; apply ulit; lia | lia | exact CPRE2].
        +  
          intros ro es2 d2 st2 ms2 gh2 Erun2 Eerr2 Esys2 RW2 EVO2 Ent2 Ean2 Esc2 Ecf2 SW2 OK2 HQ2.
          cbv beta iota in HQ2.
          destruct HQ2 as (x0 & x1 & x2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & x3 & x4 & x5 & x6 & F2 & fc2 & m3
                           & LBL2 & outb & Ems2 & Hcp2 & Hres2).
          subst ms2.
          rewrite (ret_pc_even GzLookSegP.PC_GLK_MOUT); [| unfold GzLookSegP.PC_GLK_MOUT; lia | reflexivity].
          pose proof Hcp2 as ((MI3 & ST3 & RX3 & HR3 & LR3 & RP3 & SC3 & EC3 & SR3 & KP3) & XP3 & ND3 & ID3).
          rewrite USP, HTP in RP3. rewrite USP in ST3.
          cbv beta in Ent2.
          assert (AN2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick es2))
            by (rewrite Ean2; unfold GzRunFacts.gz_tick_end; apply ZLiftFacts.ticks_eq; lia).
          pose proof CP2 as ((_ & _ & _ & HR2m & _) & _).
           
          match type of GH2 with rw_cells _ _ _ ?cs2 =>
            assert (GH3 : rw_cells psegsS m3 p cs2);
            [ apply (cells_kept_call (LB ++ LBL1) (SP + -32) (fun _ => False) m2 m3 st1 p cs2 HR2m RP3);
              [ intros a Ha; rewrite GzLookSegP.glk_hd_size in Ha
                  by first [exact LQ1 | exact LQ2 | apply RehostTac.le4_length14];
                split; [apply INB1; lia | intros []]
              | exact GH2 ]
            | ]
          end.
          assert (FR3 : rw_cells psegsS m3 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
          { refine (frame_kept LB LBL1 SP _ m2 m3 [CB 8 j; C8 r9; C8 r8; C8 r1] st1 HR2m HSPA ltac:(lia) RP3 _ eq_refl
                      FR2m).
            intros a Ha [[] | Hxs]. rewrite <- HTP in Hxs. exact (HFX a Ha Hxs). }
           
          assert (ONR : 0 <= outb < 2 ^ 64).
          { pose proof (@ATOP_hi rc) as AH. destruct ro as [[bo fo]|]; cbn in Hres2.
            - destruct Hres2 as (_ & k2 & junk2 & EL2 & Ak2 & Sk2 & _ & _).
              assert (IK2 : In k2 (LB ++ LBL2)) by (rewrite EL2; apply in_or_app; right; left; reflexivity).
              pose proof (GZ_RHEAP_BELOW st2 (LB ++ LBL2) m3 k2 HR3 IK2) as (B1 & B2 & B3). lia.
            - destruct Hres2 as (-> & _). lia. }
           
          assert (CP3 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                          (Z_to_bv 64 (SP + -32)) tp LB LBL0
                          (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st2 d2 m3
                          LBL2 fc2 B).
          { eapply cpost_mono; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 Hcp2) |].
            intros a [H | []]; exact H. }
           
          match goal with |- implM ?S (ZHooksS.zliftS ?a ?b ?c _ ?dd) ?sst ?QQ ?ms =>
            assert (FAILALL : ri = None \/ ro = None ->
                              implM S (ZHooksS.zliftS a b c (la_cases g0 ri ro) dd) sst QQ ms)
          end.
          { intros HN.
            assert (HNULL : inb = 0 \/ outb = 0).
            { destruct HN as [-> | ->]; cbv beta iota delta [GzMallocCalleeS.malloc_res] in Hres1, Hres2;
                [left; exact (proj1 Hres1) | right; exact (proj1 Hres2)]. }
            assert (NL0 : gz_next_live g0 = false)
              by (unfold gz_next_live, gz_rd; rewrite (proj1 Hrh), HHV0; reflexivity).
            assert (AIZ : gz_avail_in g0 = 0) by (clear - AI0 HSZ; lia).
            assert (ET : forall X Y, skipn 26 (gz_cells g0 pa ma X Y nx stz jk hw ef rs fn ni no ao q1 q2 z1 z2)
                                     = [C8 (Z_to_bv 64 ni); C4 (Z_to_bv 64 0); CB 12 z1; C8 (Z_to_bv 64 no);
                                        C4 (Z_to_bv 64 ao); CB 76 z2]).
            { intros X Y. unfold gz_cells, gz_has_def. rewrite AIZ, N00. reflexivity. }
             
            replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
              by (rewrite ESP; reflexivity).
            match goal with |- implM _ ?C _ ?Q _ => set (CA := C) end.
            apply (implM_evt psegsS CA st2 Q1 (fun ms => implM psegsS CA st2 Q1 ms)); [| intros ms Hm; exact Hm].
            eapply evt_cut.
            { eapply (GzLookSegP.glk_fail_to_free_out p lo).
              - unfold RehostTac.GZ_STATE_SIZE. first [clear - HPB HATOP; lia | clear - HP0 HPB HSPA SPX; lia | lia].
              - rewrite ESP. exact FR3.
              - rewrite ESP. exact ST3.
              - rewrite ESP. exact (proj1 SPX).
              - rewrite ESP. exact (proj2 SPX).
              - exact GH3.
              - exact INR.
              - exact ONR.
              - exact HNULL.
              - exact MI3. }
            intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
            destruct Hms' as (y0 & y1 & y2 & y7 & b1' & b2' & b3' & b4' & b5' & b6' & b7' & y3 & y4 & y5 & y6 & m4
                              & Ems4 & HA4 & _ & STK4 & GH4 & MU4 & WM4 & MI4).
            cbv beta in HA4, GH4. subst ms' y7.
            rewrite ESP in STK4.
             
            assert (FR4 : rw_cells psegsS m4 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
              by exact (cells_munch_above m3 m4 (SP + -32) _ p (p + GzLookSegP.GZ_OFF_STRM) FR3 MU4 WM4
                          ltac:(unfold GzLookSegP.GZ_OFF_STRM; first [clear - HPB HSPA SPX; lia | lia])).
            assert (SUB01 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL1)).
            { intros kq Hk. destruct ri as [[bi0 fi0]|]; cbv beta iota delta [GzMallocCalleeS.malloc_res] in Hres1.
              - destruct Hres1 as (_ & k1' & _ & EL1' & _). rewrite EL1'. apply in_app_or in Hk. apply in_or_app.
                destruct Hk as [Ia | Ia]; [left; exact Ia | right; right; exact Ia].
              - destruct Hres1 as (_ & EL1' & _). rewrite EL1'. exact Hk. }
            assert (SUB12 : forall kq, In kq (LB ++ LBL1) -> In kq (LB ++ LBL2)).
            { intros kq Hk. destruct ro as [[bo0 fo0]|]; cbv beta iota delta [GzMallocCalleeS.malloc_res] in Hres2.
              - destruct Hres2 as (_ & k2' & _ & EL2' & _). rewrite EL2'. apply in_app_or in Hk. apply in_or_app.
                destruct Hk as [Ia | Ia]; [left; exact Ia | right; right; exact Ia].
              - destruct Hres2 as (_ & EL2' & _). rewrite EL2'. exact Hk. }
            assert (IBM : forall LBa LBb a, (forall kq, In kq LBa -> In kq LBb) -> GzCallP.gz_in_blks LBa a ->
                            GzCallP.gz_in_blks LBb a)
              by (intros LBa LBb a HS (kq & Ik & Rk); exists kq; exact (conj (HS kq Ik) Rk)).
            assert (CP4f : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                             (Z_to_bv 64 (SP + -32)) tp LB LBL0
                             (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st2 d2 m4
                             LBL2 fc2 B).
            { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                        sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                        GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                        _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                        (Z_to_bv 64 (SP + -32)) tp fc0 fc2 lo B m0' m3 m4 _ _ st2 d2 LBL2 CPRE1);
                [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CP3 | | exact WM4
                | exact MI4 | | intros a Ha; left; exact Ha ].
              - intros x _ Hn. apply MU4. cbn [Frame.outside]. split; [| exact I]. intros Hxw. apply Hn.
                unfold GzLookSegP.GZ_OFF_STRM in Hxw.
                split; [left; left; lia | eapply (IBM _ _ _ SUB12); apply INB1; lia].
              - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
            set (R0 := fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a /\ ~ (p <= a < p + 136)).
            assert (R0B : forall a, R0 a -> GzCallP.gz_in_blks (LB ++ LBL0) a /\ a < ATOP /\ ~ (p <= a < p + 136)).
            { intros a (Ha & Hn). split; [exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha) |].
              split; [exact (gzfp_below st0 (LB ++ LBL0) m0 _ p g0 a HR Hheap HPB Ha) | exact Hn]. }
            assert (MG4 : DrvAgree.magree psegsS R0 m0 m4).
            { apply (DrvAgree.magree_trans psegsS R0 m0 m3 m4).
              2: { apply (mg_weak _ _ m3 m4 (DrvAgree.magree_of_munch psegsS _ m3 m4 MU4 WM4)). intros a Ha.
                   destruct (R0B a Ha) as (_ & _ & Hn). cbn [Frame.outside]. unfold GzLookSegP.GZ_OFF_STRM.
                   split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I]. }
              apply (DrvAgree.magree_trans psegsS R0 m0 m2 m3).
              2: { apply (magree_call (LB ++ LBL1) (SP + -32) _ R0 m2 m3 st1 HR2m RP3). intros a Ha.
                   destruct (R0B a Ha) as (IB & _ & _). split; [exact (IBM _ _ _ SUB01 IB) | intros []]. }
              apply (DrvAgree.magree_trans psegsS R0 m0 m1 m2).
              2: { apply (mg_weak _ _ m1 m2 (DrvAgree.magree_of_munch psegsS _ m1 m2 MU2 WM2)). intros a Ha.
                   destruct (R0B a Ha) as (_ & _ & Hn). cbn [Frame.outside]. unfold GzLookSegP.GZ_OFF_STRM.
                   split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I]. }
              apply (DrvAgree.magree_trans psegsS R0 m0 m0' m1).
              2: { apply (magree_call (LB ++ LBL0) (SP + -32) _ R0 m0' m1 st0 HR0' RP1). intros a Ha.
                   destruct (R0B a Ha) as (IB & _ & _). split; [exact IB | intros []]. }
              apply (mg_weak _ _ m0 m0' (DrvAgree.magree_of_munch psegsS _ m0 m0' MU1 WM1)). intros a Ha.
              destruct (R0B a Ha) as (_ & AB & _). cbn [Frame.outside]. split; [first [clear - Hn; lia | clear - AB HSPA; lia | clear - GB HSPA; lia | lia] | exact I]. }
             
            match type of GH4 with rw_cells _ _ _ ?HDc =>
            assert (REST : forall (m : mem) (st : PState) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
                             (LBL : list block) (F : bvmap 5 word) (fc : bv 32)
                             (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 : word),
              GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                (Z_to_bv 64 (SP + -32)) tp LB LBL0
                (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st d m LBL fc B ->
              GzCallP.gz_lkeep bmapS d0 d LBL0 LBL ->
              DState.d_sched32 d = DState.d_sched32 d0 -> DState.d_cfg d = DState.d_cfg d0 ->
              DState.d_alloc_n d0 <= DState.d_alloc_n d <= DState.d_alloc_n d0 + 2 ->
              DslZlibS.zt_sys (DState.d_t d) = DslZlibS.zt_sys (DState.d_t d0) ->
              - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d) < 2 ^ 31 ->
              DrvAgree.magree psegsS R0 m0 m ->
              rw_cells psegsS m p HDc ->
              rw_cells psegsS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
              stk psegsS m lo (SP + -32) -> mem_inv psegsS m ->
              (forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL)) ->
              (forall b, In b (gz_blks g0) -> bmapS (DState.d_blocks d) LBL b = bmapS (DState.d_blocks d0) LBL0 b) ->
              implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                              (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                           (fun g2 => ZIface.sret (false, g2))) d) st Q1
                (MS (mkR (Z_to_bv 64 GzLookSegP.PC_GLK_FIN) (Z_to_bv 64 (SP + -32)) gp tp u0 u1 u2
                         (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) u3 u4 u5 u6 u7 u8 u9 u10 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         u11 u12 u13 u14)
                    F (Z_to_bv 64 GzLookSegP.PC_GLK_FIN) fc None m (seg_rom psegsS)))
            end.
            { intros m st d LBL F fc ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?
                CPx LKx ESCx ECFx ANx ESYx ERRx MGx HDx FRx STx MIx KPx MKx.
              match goal with |- implM _ ?C _ ?Q _ => set (CR := C) end.
              apply (implM_evt psegsS CR st Q1 (fun ms => implM psegsS CR st Q1 ms)); [| intros ms Hm; exact Hm].
              replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                by (rewrite ESP; reflexivity).
              eapply evt_cut.
              { eapply (GzLookSegP.glk_fail_to_error p lo).
                - rewrite ESP. exact FRx.
                - rewrite ESP. exact STx.
                - rewrite ESP. exact (proj1 SPX).
                - rewrite ESP. exact (proj2 SPX).
                - exact HDx.
                - exact MIx. }
              intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
              destruct Hms' as (w0' & w1' & w2' & f0' & f1' & f2' & f3' & f4' & f5' & f6' & f7' & w3' & w4' & w5' & w6' & m'
                                & Ems' & HA' & _ & STK' & HD' & MU' & WM' & MI').
              cbv beta in HA', HD'. destruct HA' as (E0 & E1 & E2). subst ms' f0' f1' f2'.
              apply evt_done. unfold CR. rewrite ESP. rewrite ESP in STK'.
              assert (FR' : rw_cells psegsS m' (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
                by exact (cells_munch_nil m m' _ _ FRx MU' WM').
              assert (CP' : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                              (Z_to_bv 64 (SP + -32)) tp LB LBL0
                              (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st d m'
                              LBL fc B).
              { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                          sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                          GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                          _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                          (Z_to_bv 64 (SP + -32)) tp fc0 fc lo B m0' m m' _ _ st d LBL CPRE1);
                  [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CPx | | exact WM'
                  | exact MI' | | intros a Ha; left; exact Ha ].
                - intros x _ _. apply MU'. cbn [Frame.outside]. exact I.
                - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
              assert (MG' : DrvAgree.magree psegsS R0 m0 m').
              { apply (DrvAgree.magree_trans psegsS R0 m0 m m' MGx).
                apply (mg_weak _ _ m m' (DrvAgree.magree_of_munch psegsS _ m m' MU' WM')). intros a _.
                cbn [Frame.outside]. exact I. }
               
              assert (HC' : rw_cells psegsS m' p (gz_cells g0 pa ma inb outb nx stz jk hw ef rs fn ni no ao q1 q2 z1 z2)).
              { rewrite <- (firstn_skipn 26 (gz_cells g0 pa ma inb outb nx stz jk hw ef rs fn ni no ao q1 q2 z1 z2)).
                apply (GzLoadWalkKitP.pf_rw_cells_join2 psegsS).
                - apply cells_of_glk_hd_l; [exact LQ1 | exact LQ2 |]. rewrite NL0, HSZ. rewrite NL0 in HD'. exact HD'.
                - change (p + Z.of_nat (cells_size (firstn 26 (gz_cells g0 pa ma inb outb nx stz jk hw ef rs fn ni no ao q1
                                                                   q2 z1 z2)))) with (p + 136).
                  rewrite (ET inb outb).
                  pose proof (proj2 (GzLoadWalkKitP.pf_rw_cells_firstn psegsS m0 p _ 26 HCL)) as T0.
                  change (p + Z.of_nat (cells_size (firstn 26 (gz_cells g0 pa ma ia oa nx stz jk hw ef rs fn ni no ao q1 q2
                                                                 z1 z2)))) with (p + 136) in T0.
                  rewrite (ET ia oa) in T0.
                  apply (DrvAgree.rw_cells_magree psegsS _ m0 m' (p + 136) _ MG' T0). intros a Ha.
                  cbn [cells_size csize] in Ha. split; [left; lia | lia]. }
              assert (REP' : gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d) LBL) p g0).
              { apply (gzrep_newcells m0 m' _ _ p g0 g0 pa ma ia oa inb outb nx stz jk hw ef rs fn ni no ao q1 q2 z1 z2
                         Hself LQ1 LQ2 LZ1 LZ2 HREST0 HAP0 HRG0 eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 Hrh) HSZ
                         I00 O00 N00 I00 O00 N00 MKx).
                - apply (mg_weak _ _ m0 m' MG'). intros a (Ha & Hn). split; [exact Ha | lia].
                - exact HC'. }
              assert (IH' : gz_in_heap (bmapS (DState.d_blocks d) LBL) g0 (LB ++ LBL))
                by exact (in_heap_keep _ _ g0 (LB ++ LBL0) (LB ++ LBL) Hheap MKx KPx).
              assert (FBx : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d))) by (unfold fb_ok; rewrite ESYx; exact Hf2).
              assert (SWx : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))) by (rewrite ESYx; exact HSW).
              exact (look1_tail m0' j g0 m' st d LBL F fc _ _ _ _ _ _ _ _ _ _ _ _ MU1 WM1 CPRE1 CP' LKx ESCx ECFx
                       ltac:(lia) FBx SWx ERRx REP' IH' MKx eq_refl eq_refl Hrh Hmok I00 N00 FR'). }
            destruct ri as [[bi fi]|], ro as [[bo fo]|].
            - destruct HN as [E | E]; discriminate E.
            -  
              cbv beta iota delta [GzMallocCalleeS.malloc_res] in Hres1, Hres2.
              destruct Hres1 as (Ebi & k1 & junk1 & EL1 & Ak1 & Sk1 & ED1 & CJ1).
              destruct Hres2 as (Eoutb & ELB2 & ED2). subst outb LBL2.
              assert (EB1 : DState.d_blocks d1 = (bi, (blk_id k1, gz_want g0)) :: DState.d_blocks d0)
                by (rewrite ED1; reflexivity).
              assert (EB2 : DState.d_blocks d2 = DState.d_blocks d1) by (rewrite ED2; reflexivity).
              assert (ES2 : DslZlibS.zt_sys (DState.d_t d2) = DslZlibS.zt_sys (DState.d_t d0))
                by (transitivity (DslZlibS.zt_sys (DState.d_t d1)); [rewrite ED2; reflexivity | rewrite ED1; reflexivity]).
              assert (EE2 : DslZlibS.zt_errno (DState.d_t d2) = DslZlibS.ENOMEM) by (rewrite ED2; reflexivity).
              assert (MB1 : bmapS (DState.d_blocks d2) LBL1 bi = Some k1) by (rewrite EB2, EB1, EL1; apply GZ_BMAP_HEAD0).
              assert (HR1' : RHEAP st1 (LB ++ k1 :: LBL0) m1) by (rewrite <- EL1; exact HR1).
              assert (IK1 : In k1 (LB ++ LBL1)) by (rewrite EL1; apply in_or_app; right; left; reflexivity).
              assert (K1B : blk_addr k1 + blk_size k1 <= ATOP)
                by exact (proj2 (proj2 (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k1 HR1 IK1))).
              assert (FRESH1 : forall a, gz_blks_fp (bmapS (DState.d_blocks d2) LBL1) [bi] a ->
                                 blk_addr k1 <= a < blk_addr k1 + blk_size k1).
              { intros a (b & kq & [<- | []] & Lk & Ha). rewrite MB1 in Lk. injection Lk as <-. exact Ha. }
              assert (APART1 : forall a, GzCallP.gz_in_blks (LB ++ LBL0) a ->
                                 ~ (blk_addr k1 <= a < blk_addr k1 + blk_size k1)).
              { intros a (kq & Ik & Ha) Ha2.
                destruct (head_apart st1 LB LBL0 m1 k1 kq HR1' Ik) as [Hh | Hh]; clear - Ha Ha2 Hh; lia. }
               
              eapply evt_cut;
                [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rfree_null_spec; reflexivity |].
              intros ms' ->.
              rewrite (ret_pc_even GzLookSegP.PC_GLK_FOUT); [| unfold GzLookSegP.PC_GLK_FOUT; lia | reflexivity].
              eapply evt_cut.
              { eapply (GzLookSegP.glk_fail_to_free_in p lo).
                - rewrite ESP. exact FR4.
                - rewrite ESP. exact STK4.
                - rewrite ESP. exact (proj1 SPX).
                - rewrite ESP. exact (proj2 SPX).
                - exact GH4.
                - exact MI4. }
              intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
              destruct Hms' as (z0' & z1' & z2' & h0' & h1' & h2' & h3' & h4' & h5' & h6' & h7' & z3' & z4' & z5' & z6' & m5
                                & Ems5 & HA5 & _ & STK5 & GH5 & MU5 & WM5 & MI5).
              cbv beta in HA5, GH5. subst ms' h0'.
              apply evt_done. unfold CA. rewrite ESP. rewrite ESP in STK5.
              assert (FR5 : rw_cells psegsS m5 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
                by exact (cells_munch_nil m4 m5 _ _ FR4 MU5 WM5).
              assert (CP5f : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                               rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                               (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st2 d2
                               m5 LBL1 fc2 B).
              { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                          sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                          GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                          _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                          (Z_to_bv 64 (SP + -32)) tp fc0 fc2 lo B m0' m4 m5 _ _ st2 d2 LBL1 CPRE1);
                  [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CP4f | | exact WM5
                  | exact MI5 | | intros a Ha; left; exact Ha ].
                - intros x _ _. apply MU5. cbn [Frame.outside]. exact I.
                - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
              assert (CPREF : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                prelro0S FREE_STACK_S 0 m5 st2 d2 LB LBL1 (Z_to_bv 64 GzLookSegP.PC_GLK_FIN)
                                (Z_to_bv 64 (SP + -32)) tp fc2 lo B).
              { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                         (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S FREE_STACK_S 0 m0' st0 d0 LB LBL0
                         (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 GzLookSegP.PC_GLK_FIN) (Z_to_bv 64 (SP + -32))
                         tp fc0 lo B
                         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) st2 d2 m5 LBL1 fc2
                         CPRE1 CP5f).
                - intros a [Ha | []]. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha).
                - intros i Hi [Hxi | []].
                  apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0' (bv_unsigned tp - 48 + i) HR0'
                           (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0 Hxi)).
                  rewrite HTP. lia.
                - clear - HD_FREE; lia.
                - vm_compute. reflexivity.
                - rewrite Esc2. exact Esc1.
                - rewrite Ecf2. exact Ecf1.
                - lia.
                - clear - BUD0 AN1 AN2 Ent1 Ent2. lia. }
               
              unfold la_cases. cbv beta iota zeta. rewrite (set_io_none g0 I00 O00).
              apply (zliftS_run_eqP _
                       (fun hk => ZIface.sbind (ZHooksS.gh_free hk bi) (fun _ =>
                          ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                            (fun g2 => ZIface.sret (false, g2))))); [reflexivity |].
              assert (RUNF : GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => ZHooksS.gh_free hk bi) [bi] (fun _ _ => True))
                by (apply GzRunFacts.gz_runL_free; [left; reflexivity | exact I]).
              eapply (callee_seq_keU psegsS (fun hk => ZHooksS.gh_free hk bi)
                        (fun _ hk => ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                       (fun g2 => ZIface.sret (false, g2)))
                        (fun _ => 0) 0 0 [bi] (fun _ _ => True) d2 st2 _ Q1 _
                        (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RUNF) ltac:(intros a; lia)).
              { intros u. apply GzReadLfrS.lfr_of_lf.
                apply GzReadLfrS.lf_bind; [apply GzReadLfrS.error_h_lf | intros g2]. apply GzReadLfrS.lf_ret. }
              { intros u kept gh _ SWg.
                destruct (tot_bind _ _ (tot_error_mem g0 (Some GzReadM.msg_oom) MO0) (fun g2 => tot_ret (false, g2)) gh SWg)
                  as (b & gh3 & E & S3 & C3 & _).
                exists b, gh3. exact (conj E (conj S3 C3)). }
              { exact SW2. }
              { constructor; [intros [] | constructor]. }
              { intros x [<- | []]. rewrite EB2, EB1. left. reflexivity. }
              { exact ND3. }
              { exact (proj1 ID3). }
              { first [clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 EA3; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2; lia | lia]. }
              { first [clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 EA3; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2; lia | lia]. }
              {  
                eapply HFREE; [| exact MB1 | rewrite Ak1; apply ulit; lia | exact CPREF].
                apply (ids_listed_one d2 LBL1 bi k1); [| exact MB1 | rewrite EL1; left; reflexivity].
                rewrite EB2, EB1. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate. }
               
              intros u es3 d3 st3 ms3 gh3 Erun3 Eerr3 Esys3 RW3 EVO3 Ent3 Ean3 Esc3 Ecf3 SW3 OK3 HQ3.
              unfold GzCloseCalleeS.callee_post in HQ3. cbv beta iota in HQ3.
              destruct HQ3 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & F3 & fc3 & m6
                               & LBL3 & Ems3 & Hcpf & Hfreed & _).
              subst ms3.
              rewrite (ret_pc_even GzLookSegP.PC_GLK_FIN); [| unfold GzLookSegP.PC_GLK_FIN; lia | reflexivity].
              pose proof Hcpf as ((MI6 & ST6 & _ & HR6 & LR6 & RPf & _) & _ & ND6 & ID6).
              rewrite USP, HTP in RPf. rewrite USP in ST6.
              destruct Hfreed as (ED3 & LK3 & KL3 & BM3).
              pose proof CPREF as ((HR5 & _) & _).
              assert (ES3 : DslZlibS.zt_sys (DState.d_t d3) = DslZlibS.zt_sys (DState.d_t d2)) by (rewrite ED3; reflexivity).
              assert (EE3 : DslZlibS.zt_errno (DState.d_t d3) = DslZlibS.zt_errno (DState.d_t d2))
                by (rewrite ED3; reflexivity).
              assert (EA3 : DState.d_alloc_n d3 = DState.d_alloc_n d2) by (rewrite ED3; reflexivity).
              assert (ESC3 : DState.d_sched32 d3 = DState.d_sched32 d2) by (rewrite ED3; reflexivity).
              assert (ECF3 : DState.d_cfg d3 = DState.d_cfg d2) by (rewrite ED3; reflexivity).
              assert (KEEP3' : forall kq, In kq LBL0 -> In kq LBL3).
              { intros kq Ik. apply KL3; [rewrite EL1; right; exact Ik |].
                intros b [<- | []]. rewrite MB1. intros E. injection E as E.
                exact (head_not_in st1 LB LBL0 m1 k1 kq HR1' (in_or_app _ _ _ (or_intror Ik)) (eq_sym E)). }
              assert (KEEP3 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL3)).
              { intros kq Ik. apply in_app_or in Ik. apply in_or_app.
                destruct Ik as [Ia | Ia]; [left; exact Ia | right; exact (KEEP3' kq Ia)]. }
              assert (MK3 : forall b, In b (gz_blks g0) ->
                              bmapS (DState.d_blocks d3) LBL3 b = bmapS (DState.d_blocks d0) LBL0 b).
              { intros b Ib. destruct (HINg b Ib) as (kq & Lk & _).
                assert (LU0 : ZHooksD.blk_lookup b (DState.d_blocks d0) = Some (blk_id kq, blk_size kq))
                  by exact (GZ_BMAP_LOOKUP _ _ b kq HL0 Lk).
                assert (NB : b <> bi).
                { intros ->. pose proof (GzKeepSeqP.lookup_some_mem_k _ bi _ LU0) as Hm.
                  pose proof (proj1 (Forall_forall _ _) LT0 _ Hm) as H. cbn in H.
                  rewrite Ebi in H. rewrite Z2N.id in H by lia. lia. }
                assert (LU1 : ZHooksD.blk_lookup b (DState.d_blocks d1) = ZHooksD.blk_lookup b (DState.d_blocks d0)).
                { rewrite EB1. cbn [ZHooksD.blk_lookup].
                  match goal with |- context [N.eqb ?a ?b'] => destruct (N.eqb_spec a b') end;
                    [exfalso; apply NB; congruence | reflexivity]. }
                pose proof (GZ_RHEAP_NODUP st1 _ m1 HR1) as NDb1. rewrite map_app in NDb1.
                assert (Lk1 : bmapS (DState.d_blocks d1) LBL1 b = Some kq).
                { apply (GZ_BMAP_KEEP _ _ _ _ b kq HL0 LR1 (nodup_app_r _ _ NDb1) Lk LU1).
                  rewrite EL1. right. exact (BMAP_IN _ _ _ _ Lk). }
                assert (Lk2 : bmapS (DState.d_blocks d2) LBL1 b = Some kq) by (rewrite EB2; exact Lk1).
                rewrite (BM3 b kq ltac:(intros [E | []]; exact (NB (eq_sym E))) Lk2). exact (eq_sym Lk). }
              assert (MG6 : DrvAgree.magree psegsS R0 m0 m6).
              { apply (DrvAgree.magree_trans psegsS R0 m0 m5 m6).
                - apply (DrvAgree.magree_trans psegsS R0 m0 m4 m5 MG4).
                  apply (mg_weak _ _ m4 m5 (DrvAgree.magree_of_munch psegsS _ m4 m5 MU5 WM5)). intros a _.
                  cbn [Frame.outside]. exact I.
                - apply (magree_call (LB ++ LBL1) (SP + -32) _ R0 m5 m6 st2 HR5 RPf). intros a Ha.
                  destruct (R0B a Ha) as (IB & _ & _). split; [exact (IBM _ _ _ SUB01 IB) |].
                  intros Hf. exact (APART1 a IB (FRESH1 a Hf)). }
              match type of GH5 with rw_cells _ _ _ ?cs =>
                assert (GH6 : rw_cells psegsS m6 p cs);
                [ apply (cells_kept_call (LB ++ LBL1) (SP + -32) _ m5 m6 st2 p cs HR5 RPf); [| exact GH5];
                  intros a Ha; rewrite GzLookSegP.glk_hd_size in Ha
                    by first [exact LQ1 | exact LQ2 | apply RehostTac.le4_length14];
                  split; [apply INB1; lia | intros Hf; exact (APART1 a (INB0 a ltac:(first [clear - Ha; lia | lia])) (FRESH1 a Hf))]
                | ]
              end.
              assert (FR6 : rw_cells psegsS m6 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
              { refine (frame_kept LB LBL1 SP _ m5 m6 [CB 8 j; C8 r9; C8 r8; C8 r1] st2 HR5 HSPA ltac:(lia) RPf _ eq_refl
                          FR5).
                intros a Ha [Hf | Hxs]; [| rewrite <- HTP in Hxs; exact (HFX a Ha Hxs)].
                pose proof (FRESH1 a Hf) as HFa. first [clear - Ha HFa HSPA K1B; lia | lia]. }
              assert (CP6 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                              (Z_to_bv 64 (SP + -32)) tp LB LBL0
                              (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st3 d3 m6
                              LBL3 fc3 B).
              { eapply cpost_restrict; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP5f Hcpf) |].
                intros a [Ha | Hf] HC; [exact Ha |]. exfalso.
                apply (GZ_RCLIENT_FRESH st1 (LB ++ LBL0) (LB ++ LBL1) m1 (bv_unsigned (Z_to_bv 64 (SP + -32))) a HR1);
                  [| | | exact HC].
                + exists k1. split; [exact IK1 | exact (FRESH1 a Hf)].
                + intros IB. exact (APART1 a IB (FRESH1 a Hf)).
                + rewrite USP. pose proof (FRESH1 a Hf) as HFa. first [clear - HFa HSPA K1B; lia | lia]. }
              apply (REST m6 st3 d3 LBL3 F3 fc3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP6).
              + intros x e kq _ _ Mk. exact (KEEP3' kq (BMAP_IN _ _ _ _ Mk)).
              + rewrite ESC3, Esc2. exact Esc1.
              + rewrite ECF3, Ecf2. exact Ecf1.
              + clear - EA3 AN1 AN2 Ent1 Ent2. lia.
              + rewrite ES3. exact ES2.
              + rewrite EE3, EE2. unfold DslZlibS.ENOMEM. lia.
              + exact MG6.
              + exact GH6.
              + exact FR6.
              + exact ST6.
              + exact MI6.
              + exact KEEP3.
              + exact MK3.
            -  
              cbv beta iota delta [GzMallocCalleeS.malloc_res] in Hres1, Hres2.
              destruct Hres1 as (Einb & ELB1 & ED1). subst inb LBL1.
              destruct Hres2 as (Ebo & k2 & junk2 & EL2 & Ak2 & Sk2 & ED2 & CJ2).
              assert (EB1 : DState.d_blocks d1 = DState.d_blocks d0) by (rewrite ED1; reflexivity).
              assert (EB2 : DState.d_blocks d2 = (bo, (blk_id k2, (2 * gz_want g0) mod 4294967296)) :: DState.d_blocks d1)
                by (rewrite ED2; reflexivity).
              assert (ES2 : DslZlibS.zt_sys (DState.d_t d2) = DslZlibS.zt_sys (DState.d_t d0))
                by (transitivity (DslZlibS.zt_sys (DState.d_t d1)); [rewrite ED2; reflexivity | rewrite ED1; reflexivity]).
              assert (EE2 : DslZlibS.zt_errno (DState.d_t d2) = DslZlibS.ENOMEM)
                by (transitivity (DslZlibS.zt_errno (DState.d_t d1)); [rewrite ED2; reflexivity | rewrite ED1; reflexivity]).
              assert (MB2 : bmapS (DState.d_blocks d2) LBL2 bo = Some k2) by (rewrite EB2, EL2; apply GZ_BMAP_HEAD0).
              assert (HR3' : RHEAP st2 (LB ++ k2 :: LBL0) m3) by (rewrite <- EL2; exact HR3).
              assert (IK2 : In k2 (LB ++ LBL2)) by (rewrite EL2; apply in_or_app; right; left; reflexivity).
              assert (K2B : blk_addr k2 + blk_size k2 <= ATOP)
                by exact (proj2 (proj2 (GZ_RHEAP_BELOW st2 (LB ++ LBL2) m3 k2 HR3 IK2))).
              assert (FRESH2 : forall a, gz_blks_fp (bmapS (DState.d_blocks d2) LBL2) [bo] a ->
                                 blk_addr k2 <= a < blk_addr k2 + blk_size k2).
              { intros a (b & kq & [<- | []] & Lk & Ha). rewrite MB2 in Lk. injection Lk as <-. exact Ha. }
              assert (APART2 : forall a, GzCallP.gz_in_blks (LB ++ LBL0) a ->
                                 ~ (blk_addr k2 <= a < blk_addr k2 + blk_size k2)).
              { intros a (kq & Ik & Ha) Ha2.
                destruct (head_apart st2 LB LBL0 m3 k2 kq HR3' Ik) as [Hh | Hh]; clear - Ha Ha2 Hh; lia. }
              apply evt_done. unfold CA. rewrite ESP.
              assert (CPREF : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                prelro0S FREE_STACK_S 0 m4 st2 d2 LB LBL2 (Z_to_bv 64 GzLookSegP.PC_GLK_FOUT)
                                (Z_to_bv 64 (SP + -32)) tp fc2 lo B).
              { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                         (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S FREE_STACK_S 0 m0' st0 d0 LB LBL0
                         (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 GzLookSegP.PC_GLK_FOUT) (Z_to_bv 64 (SP + -32))
                         tp fc0 lo B
                         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) st2 d2 m4 LBL2 fc2
                         CPRE1 CP4f).
                - intros a [Ha | []]. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha).
                - intros i Hi [Hxi | []].
                  apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0' (bv_unsigned tp - 48 + i) HR0'
                           (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0 Hxi)).
                  rewrite HTP. lia.
                - clear - HD_FREE; lia.
                - vm_compute. reflexivity.
                - rewrite Esc2. exact Esc1.
                - rewrite Ecf2. exact Ecf1.
                - lia.
                - clear - BUD0 AN1 AN2 Ent1 Ent2. lia. }
               
              unfold la_cases. cbv beta iota zeta. rewrite (set_io_none g0 I00 O00).
              apply (zliftS_run_eqP _
                       (fun hk => ZIface.sbind (ZHooksS.gh_free hk bo) (fun _ =>
                          ZIface.sbind (GzReadM.gz_free_opt hk None) (fun _ =>
                            ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                              (fun g2 => ZIface.sret (false, g2)))))); [reflexivity |].
              assert (RUNF : GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => ZHooksS.gh_free hk bo) [bo] (fun _ _ => True))
                by (apply GzRunFacts.gz_runL_free; [left; reflexivity | exact I]).
              eapply (callee_seq_keU psegsS (fun hk => ZHooksS.gh_free hk bo)
                        (fun _ hk => ZIface.sbind (GzReadM.gz_free_opt hk None) (fun _ =>
                           ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                             (fun g2 => ZIface.sret (false, g2))))
                        (fun _ => 0) 0 0 [bo] (fun _ _ => True) d2 st2 _ Q1 _
                        (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RUNF) ltac:(intros a; lia)).
              { intros u. apply GzReadLfrS.lfr_of_lf.
                apply GzReadLfrS.lf_bind; [apply GzReadLfrS.free_opt_lf | intros u'].
                apply GzReadLfrS.lf_bind; [apply GzReadLfrS.error_h_lf | intros g2]. apply GzReadLfrS.lf_ret. }
              { intros u kept gh _ SWg.
                destruct (tot_bind _ _ (tot_free_opt None)
                            (fun _ => tot_bind _ _ (tot_error_mem g0 (Some GzReadM.msg_oom) MO0)
                                        (fun g2 => tot_ret (false, g2))) gh SWg) as (b & gh3 & E & S3 & C3 & _).
                exists b, gh3. exact (conj E (conj S3 C3)). }
              { exact SW2. }
              { constructor; [intros [] | constructor]. }
              { intros x [<- | []]. rewrite EB2. left. reflexivity. }
              { exact ND3. }
              { exact (proj1 ID3). }
              { first [clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 EA3; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2; lia | lia]. }
              { first [clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2 EA4; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 EA3; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2 GAN HT_IINIT2; lia | clear - AN0 BUD0 AN1 AN2 Ent1 Ent2; lia | lia]. }
              {  
                eapply HFREE; [| exact MB2 | rewrite Ak2; apply ulit; lia | exact CPREF].
                apply (ids_listed_one d2 LBL2 bo k2); [| exact MB2 | rewrite EL2; left; reflexivity].
                rewrite EB2. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate. }
               
              intros u es3 d3 st3 ms3 gh3 Erun3 Eerr3 Esys3 RW3 EVO3 Ent3 Ean3 Esc3 Ecf3 SW3 OK3 HQ3.
              unfold GzCloseCalleeS.callee_post in HQ3. cbv beta iota in HQ3.
              destruct HQ3 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & F3 & fc3 & m5
                               & LBL3 & Ems3 & Hcpf & Hfreed & _).
              subst ms3.
              rewrite (ret_pc_even GzLookSegP.PC_GLK_FOUT); [| unfold GzLookSegP.PC_GLK_FOUT; lia | reflexivity].
              pose proof Hcpf as ((MI5 & ST5 & _ & HR5' & LR5 & RPf & _) & _ & ND5 & ID5).
              rewrite USP, HTP in RPf. rewrite USP in ST5.
              destruct Hfreed as (ED3 & LK3 & KL3 & BM3).
              pose proof CPREF as ((HR4 & _) & _).
              assert (ES3 : DslZlibS.zt_sys (DState.d_t d3) = DslZlibS.zt_sys (DState.d_t d2)) by (rewrite ED3; reflexivity).
              assert (EE3 : DslZlibS.zt_errno (DState.d_t d3) = DslZlibS.zt_errno (DState.d_t d2))
                by (rewrite ED3; reflexivity).
              assert (EA3 : DState.d_alloc_n d3 = DState.d_alloc_n d2) by (rewrite ED3; reflexivity).
              assert (ESC3 : DState.d_sched32 d3 = DState.d_sched32 d2) by (rewrite ED3; reflexivity).
              assert (ECF3 : DState.d_cfg d3 = DState.d_cfg d2) by (rewrite ED3; reflexivity).
              assert (KEEP3' : forall kq, In kq LBL0 -> In kq LBL3).
              { intros kq Ik. apply KL3; [rewrite EL2; right; exact Ik |].
                intros b [<- | []]. rewrite MB2. intros E. injection E as E.
                exact (head_not_in st2 LB LBL0 m3 k2 kq HR3' (in_or_app _ _ _ (or_intror Ik)) (eq_sym E)). }
              assert (KEEP3 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL3)).
              { intros kq Ik. apply in_app_or in Ik. apply in_or_app.
                destruct Ik as [Ia | Ia]; [left; exact Ia | right; exact (KEEP3' kq Ia)]. }
              assert (MK3 : forall b, In b (gz_blks g0) ->
                              bmapS (DState.d_blocks d3) LBL3 b = bmapS (DState.d_blocks d0) LBL0 b).
              { intros b Ib. destruct (HINg b Ib) as (kq & Lk & _).
                assert (LU0 : ZHooksD.blk_lookup b (DState.d_blocks d0) = Some (blk_id kq, blk_size kq))
                  by exact (GZ_BMAP_LOOKUP _ _ b kq HL0 Lk).
                assert (NB : b <> bo).
                { intros ->. pose proof (GzKeepSeqP.lookup_some_mem_k _ bo _ LU0) as Hm.
                  pose proof (proj1 (Forall_forall _ _) LT0 _ Hm) as H. cbn in H.
                  rewrite Ebo in H. rewrite Z2N.id in H by lia. lia. }
                assert (LU2 : ZHooksD.blk_lookup b (DState.d_blocks d2) = ZHooksD.blk_lookup b (DState.d_blocks d0)).
                { rewrite EB2, EB1. cbn [ZHooksD.blk_lookup].
                  match goal with |- context [N.eqb ?a ?b'] => destruct (N.eqb_spec a b') end;
                    [exfalso; apply NB; congruence | reflexivity]. }
                pose proof (GZ_RHEAP_NODUP st2 _ m3 HR3) as NDb2. rewrite map_app in NDb2.
                assert (Lk2 : bmapS (DState.d_blocks d2) LBL2 b = Some kq).
                { apply (GZ_BMAP_KEEP _ _ _ _ b kq HL0 LR3 (nodup_app_r _ _ NDb2) Lk LU2).
                  rewrite EL2. right. exact (BMAP_IN _ _ _ _ Lk). }
                rewrite (BM3 b kq ltac:(intros [E | []]; exact (NB (eq_sym E))) Lk2). exact (eq_sym Lk). }
              assert (MG5 : DrvAgree.magree psegsS R0 m0 m5).
              { apply (DrvAgree.magree_trans psegsS R0 m0 m4 m5 MG4).
                apply (magree_call (LB ++ LBL2) (SP + -32) _ R0 m4 m5 st2 HR4 RPf). intros a Ha.
                destruct (R0B a Ha) as (IB & _ & _). split; [exact (IBM _ _ _ SUB12 (IBM _ _ _ SUB01 IB)) |].
                intros Hf. exact (APART2 a IB (FRESH2 a Hf)). }
              match type of GH4 with rw_cells _ _ _ ?cs =>
                assert (GH5 : rw_cells psegsS m5 p cs);
                [ apply (cells_kept_call (LB ++ LBL2) (SP + -32) _ m4 m5 st2 p cs HR4 RPf); [| exact GH4];
                  intros a Ha; rewrite GzLookSegP.glk_hd_size in Ha
                    by first [exact LQ1 | exact LQ2 | apply RehostTac.le4_length14];
                  split; [exact (IBM _ _ _ SUB12 (INB1 a ltac:(first [clear - Ha; lia | lia]))) |
                          intros Hf; exact (APART2 a (INB0 a ltac:(first [clear - Ha; lia | lia])) (FRESH2 a Hf))]
                | ]
              end.
              assert (FR5 : rw_cells psegsS m5 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
              { refine (frame_kept LB LBL2 SP _ m4 m5 [CB 8 j; C8 r9; C8 r8; C8 r1] st2 HR4 HSPA ltac:(lia) RPf _ eq_refl
                          FR4).
                intros a Ha [Hf | Hxs]; [| rewrite <- HTP in Hxs; exact (HFX a Ha Hxs)].
                pose proof (FRESH2 a Hf) as HFa. first [clear - Ha HFa HSPA K2B; lia | lia]. }
              assert (CP5 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                              (Z_to_bv 64 (SP + -32)) tp LB LBL0
                              (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st3 d3 m5
                              LBL3 fc3 B).
              { eapply cpost_restrict; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4f Hcpf) |].
                intros a [Ha | Hf] HC; [exact Ha |]. exfalso.
                apply (GZ_RCLIENT_FRESH st2 (LB ++ LBL0) (LB ++ LBL2) m3 (bv_unsigned (Z_to_bv 64 (SP + -32))) a HR3);
                  [| | | exact HC].
                + exists k2. split; [exact IK2 | exact (FRESH2 a Hf)].
                + intros IB. exact (APART2 a IB (FRESH2 a Hf)).
                + rewrite USP. pose proof (FRESH2 a Hf) as HFa. first [clear - HFa HSPA K2B; lia | lia]. }
               
              match goal with |- implM _ ?C _ ?Q _ => set (CB2 := C) end.
              apply (implM_evt psegsS CB2 st3 Q1 (fun ms => implM psegsS CB2 st3 Q1 ms)); [| intros ms Hm; exact Hm].
              replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                by (rewrite ESP; reflexivity).
              eapply evt_cut.
              { eapply (GzLookSegP.glk_fail_to_free_in p lo).
                - rewrite ESP. exact FR5.
                - rewrite ESP. exact ST5.
                - rewrite ESP. exact (proj1 SPX).
                - rewrite ESP. exact (proj2 SPX).
                - exact GH5.
                - exact MI5. }
              intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
              destruct Hms' as (z0' & z1' & z2' & h0' & h1' & h2' & h3' & h4' & h5' & h6' & h7' & z3' & z4' & z5' & z6' & m6
                                & Ems6 & HA6 & _ & STK6 & GH6 & MU6 & WM6 & MI6).
              cbv beta in HA6, GH6. subst ms' h0'.
              eapply evt_cut;
                [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rfree_null_spec; reflexivity |].
              intros ms' ->.
              rewrite (ret_pc_even GzLookSegP.PC_GLK_FIN); [| unfold GzLookSegP.PC_GLK_FIN; lia | reflexivity].
              apply evt_done. unfold CB2. rewrite ESP. rewrite ESP in STK6.
              apply (zliftS_run_eqP _
                       (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                    (fun g2 => ZIface.sret (false, g2)))); [reflexivity |].
              assert (CP6 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                              (Z_to_bv 64 (SP + -32)) tp LB LBL0
                              (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st3 d3 m6
                              LBL3 fc3 B).
              { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                          sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                          GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                          _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                          (Z_to_bv 64 (SP + -32)) tp fc0 fc3 lo B m0' m5 m6 _ _ st3 d3 LBL3 CPRE1);
                  [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CP5 | | exact WM6
                  | exact MI6 | | intros a Ha; left; exact Ha ].
                - intros x _ _. apply MU6. cbn [Frame.outside]. exact I.
                - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
              apply (REST m6 st3 d3 LBL3 F3 fc3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP6).
              + intros x e kq _ _ Mk. exact (KEEP3' kq (BMAP_IN _ _ _ _ Mk)).
              + rewrite ESC3, Esc2. exact Esc1.
              + rewrite ECF3, Ecf2. exact Ecf1.
              + clear - EA3 AN1 AN2 Ent1 Ent2. lia.
              + rewrite ES3. exact ES2.
              + rewrite EE3, EE2. unfold DslZlibS.ENOMEM. lia.
              + apply (DrvAgree.magree_trans psegsS R0 m0 m5 m6 MG5).
                apply (mg_weak _ _ m5 m6 (DrvAgree.magree_of_munch psegsS _ m5 m6 MU6 WM6)). intros a _.
                cbn [Frame.outside]. exact I.
              + exact GH6.
              + exact (cells_munch_nil m5 m6 _ _ FR5 MU6 WM6).
              + exact STK6.
              + exact MI6.
              + exact KEEP3.
              + exact MK3.
            -  
              cbv beta iota delta [GzMallocCalleeS.malloc_res] in Hres1, Hres2.
              destruct Hres1 as (Einb & ELB1 & ED1). destruct Hres2 as (Eoutb & ELB2 & ED2). subst inb outb LBL1 LBL2.
              assert (EB2 : DState.d_blocks d2 = DState.d_blocks d0)
                by (transitivity (DState.d_blocks d1); [rewrite ED2; reflexivity | rewrite ED1; reflexivity]).
              assert (ES2 : DslZlibS.zt_sys (DState.d_t d2) = DslZlibS.zt_sys (DState.d_t d0))
                by (transitivity (DslZlibS.zt_sys (DState.d_t d1)); [rewrite ED2; reflexivity | rewrite ED1; reflexivity]).
              assert (EE2 : DslZlibS.zt_errno (DState.d_t d2) = DslZlibS.ENOMEM) by (rewrite ED2; reflexivity).
              eapply evt_cut;
                [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rfree_null_spec; reflexivity |].
              intros ms' ->.
              rewrite (ret_pc_even GzLookSegP.PC_GLK_FOUT); [| unfold GzLookSegP.PC_GLK_FOUT; lia | reflexivity].
              eapply evt_cut.
              { eapply (GzLookSegP.glk_fail_to_free_in p lo).
                - rewrite ESP. exact FR4.
                - rewrite ESP. exact STK4.
                - rewrite ESP. exact (proj1 SPX).
                - rewrite ESP. exact (proj2 SPX).
                - exact GH4.
                - exact MI4. }
              intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
              destruct Hms' as (z0' & z1' & z2' & h0' & h1' & h2' & h3' & h4' & h5' & h6' & h7' & z3' & z4' & z5' & z6' & m5
                                & Ems5 & HA5 & _ & STK5 & GH5 & MU5 & WM5 & MI5).
              cbv beta in HA5, GH5. subst ms' h0'.
              eapply evt_cut;
                [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rfree_null_spec; reflexivity |].
              intros ms' ->.
              rewrite (ret_pc_even GzLookSegP.PC_GLK_FIN); [| unfold GzLookSegP.PC_GLK_FIN; lia | reflexivity].
              apply evt_done. unfold CA. rewrite ESP. rewrite ESP in STK5.
              unfold la_cases. cbv beta iota zeta. rewrite (set_io_none g0 I00 O00).
              apply (zliftS_run_eqP _
                       (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                    (fun g2 => ZIface.sret (false, g2)))); [reflexivity |].
              assert (CP5 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                              (Z_to_bv 64 (SP + -32)) tp LB LBL0
                              (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st2 d2 m5
                              LBL0 fc2 B).
              { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                          sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                          GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                          _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                          (Z_to_bv 64 (SP + -32)) tp fc0 fc2 lo B m0' m4 m5 _ _ st2 d2 LBL0 CPRE1);
                  [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CP4f | | exact WM5
                  | exact MI5 | | intros a Ha; left; exact Ha ].
                - intros x _ _. apply MU5. cbn [Frame.outside]. exact I.
                - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
              apply (REST m5 st2 d2 LBL0 F2 fc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP5).
              + intros x e kq _ _ Mk. exact (BMAP_IN _ _ _ _ Mk).
              + rewrite Esc2. exact Esc1.
              + rewrite Ecf2. exact Ecf1.
              + clear - AN1 AN2 Ent1 Ent2. lia.
              + exact ES2.
              + rewrite EE2. unfold DslZlibS.ENOMEM. lia.
              + apply (DrvAgree.magree_trans psegsS R0 m0 m4 m5 MG4).
                apply (mg_weak _ _ m4 m5 (DrvAgree.magree_of_munch psegsS _ m4 m5 MU5 WM5)). intros a _.
                cbn [Frame.outside]. exact I.
              + exact GH5.
              + exact (cells_munch_nil m4 m5 _ _ FR4 MU5 WM5).
              + exact STK5.
              + exact MI5.
              + intros kq Ik. exact Ik.
              + intros b _. rewrite EB2. reflexivity. }
          destruct ri as [[bi fi]|].
          { destruct ro as [[bo fo]|].
            -  
              destruct (GzLoadWalkKitP.pf_rw_cells_firstn psegsS m0 p _ 26 HCL) as [_ HT0].
              unfold gz_cells in HT0. cbn [firstn skipn] in HT0.
              change (p + Z.of_nat (cells_size _)) with (p + 136) in HT0.
              match type of HT0 with rw_cells _ _ _ ?cst =>
                assert (CST : Z.of_nat (cells_size cst) = 112) by reflexivity;
                assert (HT3 : rw_cells psegsS m3 (p + 136) cst);
                [ assert (HTa : rw_cells psegsS m0' (p + 136) cst)
                    by exact (cells_munch_below m0 m0' (p + 136) cst (SP + -32) SP HT0 MU1 WM1
                                ltac:(rewrite CST; lia));
                  assert (HTb : rw_cells psegsS m1 (p + 136) cst)
                    by (apply (cells_kept_call (LB ++ LBL0) (SP + -32) (fun _ => False) m0' m1 st0 (p + 136) cst HR0'
                                 RP1);
                        [ intros a Ha; rewrite CST in Ha; split; [apply INB0; lia | intros []]
                        | exact HTa ]);
                  assert (HTc : rw_cells psegsS m2 (p + 136) cst)
                    by exact (cells_munch_above m1 m2 (p + 136) cst p (p + GzLookSegP.GZ_OFF_STRM) HTb MU2 WM2
                                ltac:(unfold GzLookSegP.GZ_OFF_STRM; first [clear - HPB HSPA SPX; lia | lia]));
                  apply (cells_kept_call (LB ++ LBL1) (SP + -32) (fun _ => False) m2 m3 st1 (p + 136) cst HR2m RP3);
                  [ intros a Ha; rewrite CST in Ha; split; [apply INB1; lia | intros []]
                  | exact HTc ]
                | ]
              end.
              assert (L1z : length (firstn 4 z1) = 4%nat) by (rewrite length_firstn; clear - LZ1; lia).
              assert (L2z : length (skipn 4 z1) = 8%nat) by (rewrite length_skipn; clear - LZ1; lia).
              assert (L3z : length (firstn 4 z2) = 4%nat) by (rewrite length_firstn; clear - LZ2; lia).
              assert (L4z : length (firstn 8 (skipn 4 z2)) = 8%nat)
                by (rewrite length_firstn, length_skipn; clear - LZ2; lia).
              assert (L5z : length (skipn 12 z2) = 64%nat) by (rewrite length_skipn; clear - LZ2; lia).
              rewrite <- (firstn_skipn 4 z1) in HT3. rewrite (GzLoadWalkKitP.pf_split3 z2) in HT3.
              destruct (GzLoadWalkKitP.pf_zs_of_cells psegsS m3 (p + 136) _ _ _ _ _ _ _ _ _ L1z L2z L3z L4z L5z HT3)
                as [ZS3 R643].
              pose proof (cb64_words psegsS m3 (p + 136 + 48) _ L5z R643) as ZQ3.
              replace (p + 136 + 48) with (p + 184) in ZQ3 by lia.
               
              assert (INP : 0 < inb).
              { cbn in Hres1. destruct Hres1 as (_ & k1 & junk1 & EL1 & Ak1 & Sk1 & _ & _).
                assert (IK1 : In k1 (LB ++ LBL1)) by (rewrite EL1; apply in_or_app; right; left; reflexivity).
                pose proof (GZ_RHEAP_POS st1 (LB ++ LBL1) m1 k1 HR1 IK1). lia. }
              assert (OUTP : 0 < outb).
              { cbn in Hres2. destruct Hres2 as (_ & k2 & junk2 & EL2 & Ak2 & Sk2 & _ & _).
                assert (IK2 : In k2 (LB ++ LBL2)) by (rewrite EL2; apply in_or_app; right; left; reflexivity).
                pose proof (GZ_RHEAP_POS st2 (LB ++ LBL2) m3 k2 HR3 IK2). lia. }
               
              replace (Z_to_bv 64 (SP + -32)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 SP) + -32))
                by (rewrite ESP; reflexivity).
              match goal with |- implM _ ?C _ ?Q _ => set (CC2 := C) end.
              apply (implM_evt psegsS CC2 st2 Q1 (fun ms => implM psegsS CC2 st2 Q1 ms)); [| intros ms Hm; exact Hm].
              eapply evt_cut.
              { eapply (GzLookSegP.glk_after_malloc_out p lo).
                - unfold RehostTac.GZ_STATE_SIZE. first [clear - HPB HATOP; lia | clear - HP0 HPB HSPA SPX; lia | lia].
                - exact HWANT.
                - rewrite ESP. exact FR3.
                - rewrite ESP. exact ST3.
                - rewrite ESP. exact (proj1 SPX).
                - rewrite ESP. exact (proj2 SPX).
                - exact GH3.
                - exact ZS3.
                - exact ZQ3.
                - lia.
                - lia.
                - exact MI3. }
              intros ms' Hms'. unfold GzLookSegP.glk_at in Hms'.
              destruct Hms' as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & m4
                                & Ems4 & HA4 & _ & STK4 & HP4 & MU4 & WM4 & MI4).
              cbv beta in HA4, HP4. destruct HA4 as (EA0 & EA1 & EA2 & EA3). subst ms' f0 f1 f2 f3.
              destruct HP4 as (GH4 & ZS4 & ZQ4).
              apply evt_done. unfold CC2. cbv beta. rewrite ESP. rewrite ESP in STK4.
               
              assert (FR4 : rw_cells psegsS m4 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
                by exact (cells_munch_above m3 m4 (SP + -32) _ p (p + RehostTac.GZ_STATE_SIZE) FR3 MU4 WM4
                            ltac:(unfold RehostTac.GZ_STATE_SIZE; lia)).
               
              assert (CP4 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                              rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                              (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0' st2 d2
                              m4 LBL2 fc2 B).
              { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                          sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                          GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                          _ _ m0' st0 d0 LB LBL0 (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 (SP + -32))
                          (Z_to_bv 64 (SP + -32)) tp fc0 fc2 lo B m0' m3 m4 _ _ st2 d2 LBL2 CPRE1);
                  [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsS m0') | exact CP3 | | exact WM4
                  | exact MI4 | | intros a Ha; left; exact Ha ].
                - intros x _ Hn. apply MU4. cbn [Frame.outside]. split; [| exact I]. intros Hxw. apply Hn.
                  unfold RehostTac.GZ_STATE_SIZE in Hxw.
                  assert (INB2 : GzCallP.gz_in_blks (LB ++ LBL2) (bv_unsigned x)).
                  { cbn in Hres1, Hres2.
                    destruct Hres1 as (_ & k1 & junk1 & EL1 & _). destruct Hres2 as (_ & k2 & junk2 & EL2 & _).
                    destruct (INB0 (bv_unsigned x) ltac:(lia)) as (k0 & Ik0 & Rk0). exists k0. split; [| exact Rk0].
                    try apply app_inv_head in EL1. try apply app_inv_head in EL2.
                    rewrite EL2. apply in_app_or in Ik0. destruct Ik0 as [I | I]; apply in_or_app; [left; exact I |].
                    right. rewrite EL1. right. right. exact I. }
                  split; [left; left; lia | exact INB2].
                - rewrite USP. first [ clear - HP0 HPB HSPA SPX ESP; split; [lia | split; [lia | intros a Ha; lia]] | split; [lia | split; [lia | intros a Ha; lia]] ]. }
               
              cbv beta in Ent2.
              assert (CPRE3 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                prelro0S IINIT2_STACK_S IINIT2_TICKS_S m4 st2 d2 LB LBL2
                                (Z_to_bv 64 GzLookSegP.PC_GLK_INIT) (Z_to_bv 64 (SP + -32)) tp fc2 lo B).
              { apply (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                         (GZLOOK_D - 32) GzReadP.GZLOOK_TICKS_S IINIT2_STACK_S IINIT2_TICKS_S m0' st0 d0 LB LBL0
                         (Z_to_bv 64 GzLookSegP.PC_GLK_MIN) (Z_to_bv 64 GzLookSegP.PC_GLK_INIT) (Z_to_bv 64 (SP + -32))
                         tp fc0 lo B
                         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) st2 d2 m4 LBL2 fc2
                         CPRE1 CP4).
                - intros a [Ha | []]. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha).
                - intros i Hi [Hxi | []].
                  apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0' (bv_unsigned tp - 48 + i) HR0'
                           (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0 Hxi)).
                  rewrite HTP. lia.
                - clear - HD_IINIT2; lia.
                - vm_compute. reflexivity.
                - rewrite Esc2. exact Esc1.
                - rewrite Ecf2. exact Ecf1.
                - lia.
                - clear - BUD0 AN1 AN2 Ent1 Ent2 HT_IINIT2. lia. }
               
              unfold la_cases. cbv beta iota zeta.
              eapply (callee_seq_keU psegsS
                        (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk)
                                     (ZIface.mkZCall [] 0 ZIface.zstrm0) 31)
                        _ (fun _ => 1) 1 1 [] _ d2 st2 _ Q1 _
                        (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (GzReadRunPf.init2_runL ZHooksD.G0 _ _ []))
                        ltac:(intros a; lia)).
              + intros [[st'|] zr]; apply GzReadLfrS.lfr_of_lf;
                  repeat first [ apply GzReadLfrS.error_h_lf | apply GzReadLfrS.lf_free | apply GzReadLfrS.lf_ret
                               | apply GzReadLfrS.lf_bind | intros ].
              + intros [[st'|] zr] kept gh _ SWg; cbv beta iota.
                * eexists. eexists. split; [reflexivity | split; reflexivity].
                * match goal with |- exists b gh2, ?X gh = _ /\ _ =>
                    assert (TX : tot X)
                      by (repeat first [ apply tot_error_mem; unfold GzReadRun.gz_msgok in *; cbn; exact MO0
                                       | apply tot_free | apply tot_ret | apply tot_bind | intros ])
                  end.
                  destruct (TX gh SWg) as (b & ghx & Ex & Sx & Cx & _). exists b, ghx. exact (conj Ex (conj Sx Cx)).
              + exact SW2.
              + constructor.
              + intros x [].
              + exact ND3.
              + exact (proj1 ID3).
              + lia.
              + clear - BUD0 AN1 AN2 Ent1 Ent2. lia.
              +  
                assert (SELFL : exists k0, In k0 LBL2 /\ blk_addr k0 = p /\ 248 <= blk_size k0).
                { destruct Hself as (k0 & Lk0 & Ak0 & Sk0). exists k0.
                  split; [| split; [exact Ak0 | exact Sk0]].
                  pose proof (BMAP_IN _ _ _ _ Lk0) as IK0.
                  cbn in Hres1, Hres2.
                  destruct Hres1 as (_ & k1 & junk1 & EL1 & _). destruct Hres2 as (_ & k2 & junk2 & EL2 & _).
                  try apply app_inv_head in EL1. try apply app_inv_head in EL2.
                  rewrite EL2, EL1. right. right. exact IK0. }
                destruct SELFL as (k0 & IK0 & AK0 & SK0).
                eapply HIINIT2.
                * apply ulit. lia.
                * vm_compute. reflexivity.
                * vm_compute. reflexivity.
                * vm_compute. reflexivity.
                * eapply init2_strm_cells; [exact L1z | exact L3z | | exact ZS4 |
                    replace (p + 136 + 48) with (p + 184) by lia; exact ZQ4].
                  rewrite !length_skipn, LZ2. reflexivity.
                * rewrite Z.add_mod by lia. rewrite HP8. reflexivity.
                * unfold GzReadCalleeS.strm_in_listed. exists k0. split; [exact IK0 |]. split; [lia |].
                  split; [unfold GzReadCalleeS.ZSTRM_SIZE_R; lia | intros b []].
                * exact CPRE3.
              +  
                intros [ost zr] es3 d3 st3 ms3 gh3 Erun3 Eerr3 Esys3 RW3 EVO3 Ent3 Ean3 Esc3 Ecf3 SW3 OK3 HQ3.
                repeat (lazymatch goal with H : _ |- _ => tryif constr_eq H HK then fail else revert H end).
                exact look1_after_init.
            -  
              exact (FAILALL (or_intror eq_refl)). }
           
          exact (FAILALL (or_introl eq_refl)).
    Qed.
  End Look1.

  Lemma look1_allocP : look1_alloc_stmtP.
  Proof.
    unfold look1_alloc_stmtP.
    intros p SP lo B r1 r8 r9 gp tp LB g0 m0 st0 d0 LBL0 F0 fc0
      v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 k QP
      HP0 HPB HSPA HSP64 CPRE Hrep Hheap Hrh Hmok Hwq Hui Hwb Hhow HSZ HHV0 HLOW0 HSUM0 Hd HFX HKF HKL HKT HQ HK.
     
    pose proof CPRE as CP0.
    destruct CP0 as ((HR & HL0 & ND0 & _ & _ & (_ & ST0 & HLOD & MI0 & _ & _) & _ & _ & HATOP & _)
                     & (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & BUD0 & _ & IDS0)).
    destruct IDS0 as (LT0 & _).
    pose proof Hheap as (NDg & HINg & _).
    assert (NDown : List.NoDup (gz_blks g0)) by exact (proj1 (NoDup_ListNoDup _) NDg).
    assert (INCLown : incl (gz_blks g0) (map fst (DState.d_blocks d0))).
    { intros b0 Ib0. destruct (HINg b0 Ib0) as (k0 & Ek & _).
      exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (GZ_BMAP_LOOKUP _ _ b0 k0 HL0 Ek)). }
    pose proof Hd as (Hf2 & HSW & HER0).
    assert (IL0 : GzReadRunPf.ilt g0) by exact (GzReadRunPf.ilt_of_rhinvE g0 (conj Hrh Hmok)).
    unfold GzReadP.GZLOOK_TICKS_S in BUD0.
     
    eapply (callee_seq_keU psegsS
              (fun hk => GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g0) k
              (fun _ => 3) 3 3 (gz_blks g0) (GzReadRunPf.rlaW g0) d0 st0
              (fun r st1 ms1 => (exists kept, GzReadRunPf.rlaW g0 (fst r) kept) ->
                 GzKeepSeqP.gz_oldkeep d0 (snd r) -> DState.d_alloc_n (snd r) <= DState.d_alloc_n d0 + 3 ->
                 implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (fst r)) (snd r)) st1 QP ms1)
              QP _
              (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _
                 (GzReadRunPf.gz_look_alloc_runW GzReadUiPf.gz_init2_ui ZHooksD.G0 g0
                    ltac:(intros xq y; unfold ZHooksD.G0; lia) IL0 Hrh (conj Hwb (conj Hwq Hui))))
              ltac:(intros a; lia)).
    -  
      intros [[|] g1].
      + exact (HKL g1).
      + intros gh a gh' E l. rewrite HKF in E. injection E as <- <-. apply HKF.
    -  
      intros [[|] g1] kept gh HRa SWg.
      + destruct HRa as ((_ & ILg1 & _ & _ & _ & _ & _ & _ & SZg1) & _ & _). cbn [fst snd] in ILg1, SZg1.
        exact (HKT g1 gh ILg1 (SZg1 eq_refl) SWg).
      + exists ((-1, g1)), gh. rewrite HKF. split; [reflexivity | split; reflexivity].
    - exact HSW.
    - exact NDown.
    - exact INCLown.
    - exact ND0.
    - exact LT0.
    - exact AN0.
    - clear - BUD0; lia.
    -  
      exact (look1_inner p SP lo B r1 r8 r9 gp tp LB g0 m0 st0 d0 LBL0 F0 fc0 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4
               s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 k QP HP0 HPB HSPA HSP64 CPRE Hrep Hheap Hrh Hmok Hwq Hui Hwb Hhow
               HSZ HHV0 HLOW0 HSUM0 Hd HFX HKF HKL HKT HQ HK).
    -  
      intros a es d1 st1 ms1 gh1 _ _ _ RWa _ Ent Ean _ _ _ OKP HQ1.
      apply HQ1; [exists (GzRunS.gz_kept (gz_blks g0) es); exact RWa | exact OKP |].
      cbv beta in Ent.
      assert (AN1 : DState.d_alloc_n d1 = DState.d_alloc_n d0 + Z.of_nat (GzRunS.gz_ntick es))
        by (rewrite Ean; unfold GzRunFacts.gz_tick_end; apply ZLiftFacts.ticks_eq; lia).
      cbn [snd]. lia.
  Qed.
End GzLookAllocP.

 
Section GzRheapAlign8P.
  Context {rc : runConstT}.
  Lemma gz_rheap_align8_P : forall (st : PState) (LB : list block) (m : mem) (k : block),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP st LB m -> In k LB -> blk_addr k mod 8 = 0.
  Proof.
    intros st LB m k H I.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ H I)
      as (_ & A16 & _).
    Z.div_mod_to_equations. lia.
  Qed.
End GzRheapAlign8P.
