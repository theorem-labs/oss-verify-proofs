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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun GzBoundS
  GzRdSFuel GzRunFacts GzErrorRun GzReadRunPf GzRunS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzKeepSeqP ZliftSeqDP GzFpKeepP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzAvailPfU GzErrCallSegU GzLookWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadLfrS GzRdErrno GzReadCarS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorNullU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCstoreP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateSync InflateCarReq.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_STR_OUT_RO_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBmapHead.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RoLitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRoLitP GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadUiPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadFrameHU.
#[local] Abbreviation mem := (word -> option byte).

Section GzLookAllocU.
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
  

  Variables GZLOOK_DEPTH_SU GZAVAIL_DEPTH_SU D_gzerr TMALLOC_STACK_S FREE_STACK_S IINIT2_STACK_S IINIT2_TICKS_S
            IRESET_STACK_S MEMCPY_STACK_S : Z.
   
  Hypothesis HD_MALLOC : 0 <= TMALLOC_STACK_S /\ 32 + TMALLOC_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_FREE : 0 <= FREE_STACK_S /\ 32 + FREE_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_IINIT2 : 0 <= IINIT2_STACK_S /\ 32 + IINIT2_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_IRESET : 0 <= IRESET_STACK_S /\ 32 + IRESET_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_MEMCPY : 0 <= MEMCPY_STACK_S /\ 32 + MEMCPY_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_AVAIL : 0 <= GZAVAIL_DEPTH_SU /\ 32 + GZAVAIL_DEPTH_SU <= GZLOOK_DEPTH_SU.
  Hypothesis HD_GZERR : 0 <= D_gzerr /\ 32 + D_gzerr <= GZLOOK_DEPTH_SU.
  

  Hypothesis HT_IINIT2 : 0 <= IINIT2_TICKS_S <= 1.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis GZ_TLS_BELOW : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_SHIFT : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RCLIENT_MONO : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
   
  Hypothesis GZ_RHEAP_DISJ : @GzCallP.GZ_RHEAP_DISJ RHEAP.
   
  Hypothesis GZ_RCLIENT_BLK : GzCstoreP.GZ_RCLIENT_BLK rclientS.
   
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
   
  Hypothesis GZ_INFREP_WR : forall m L pv z s, gz_infrep m L pv z s -> wr_at psegsUS m pv 112.
   
  Hypothesis HMALLOC : @GzMallocCalleeS.malloc_spec_zS_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                         sched_fp rauxv_okS RATPS prelro0S AddrUS.f_tramp_malloc TMALLOC_STACK_S.
  Hypothesis HIINIT2 : @GzReadCalleeS.iinit2_gz_spec_zS_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                         sched_fp rauxv_okS RATPS prelro0S bmapS gz_infrep AddrUS.f_inflateInit2_ AddrUS.a_gz_look_1
                         IINIT2_STACK_S IINIT2_TICKS_S.
  Hypothesis HFREE : @GzCloseCalleeS.free_spec_zS_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS RATPS prelro0S bmapS AddrUS.f_free FREE_STACK_S.
  Hypothesis HGERR : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep D_gzerr.
   
  Hypothesis GZ_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis GZ_RCLIENT_FRESH : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
   
  Hypothesis GZ_BMAP_HEAD0 : GzBmapHead.GZ_BMAP_HEAD bmapS.
   
  Hypothesis GZ_STR_OUT_RO0 : GZ_STR_OUT_RO_lawSU.GZ_STR_OUT_RO str_out.
  Hypothesis GZ_RHEAP_NOT_RO0 : GzRheapRoP.GZ_RHEAP_NOT_RO psegsUS RHEAP.
   
  Hypothesis GZ_BMAP_INJ : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x y : N) (k : block),
    lbl_relS bl LBL -> List.NoDup (map fst bl) -> List.NoDup (map blk_id LBL) ->
    bmapS bl LBL x = Some k -> bmapS bl LBL y = Some k -> x = y.
   
  Hypothesis GZ_RHEAP_WR : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GzCallP.gz_in_blks LB a -> wview psegsUS m (wa a) <> None.
   
  Hypothesis GZ_LBL_NAMED0 : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.

  

  Definition look1_alloc_stmt : Prop :=
    forall (p SP lo B : Z) (r1 r8 r9 gp tp : word) (j : list byte) (LB : list block) (g0 : gzst)
      (m0 : mem) (st0 : PState) (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 : list block)
      (F0 : bvmap 5 word) (fc0 : bv 32)
      (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 : word)
      (k : bool * gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (Z * gzst))
      (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop),
    0 < p -> p mod 8 = 0 -> p + 248 <= ATOP -> ATOP <= SP + -32 -> SP < 2 ^ 64 ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      (GZLOOK_DEPTH_SU - 32) GzReadP.GZLOOK_TICKS_S m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookWalkU.GL_d0)
      (Z_to_bv 64 (SP + -32)) tp fc0 lo B ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d0) LBL0) p g0 ->
    gz_in_heap (bmapS (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0) ->
    GzReadM.gz_rhinv g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_wq g0 -> GzReadRun.gz_ui g0 -> GzReadRun.gz_rdWB g0 ->
    gz_how g0 = LOOK -> gz_size g0 = 0 -> gz_have g0 = 0 ->
    GzReadPW2.rd_f2s g0 d0 -> errno_addr tp mod 4 = 0 ->
    (forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) ->
    rw_cells psegsUS m0 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
     
    (forall g' gh, k (false, g') (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((-1, g'), gh)) ->
     
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k (true, g1))) ->
    (forall g1 gh, GzReadRunPf.ilt g1 -> 0 < gz_size g1 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
       exists b gh2, k (true, g1) (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                     /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
     
    (forall (v : Z) (g3 : gzst) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st3 : PState) (m2 m3 : mem)
            (LBL3 : list block) (F3 : bvmap 5 word) (fc3 : bv 32)
            (w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
       GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         (Z_to_bv 64 (SP + -32)) tp LB LBL0
         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m2 LBL3 fc3 B ->
       (forall x : word, ~ (SP + -32 <= bv_unsigned x < SP) ->
          ~ ((gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 (bv_unsigned x) \/ GzReadP.no_buf (bv_unsigned x))
             /\ GzCallP.gz_in_blks (LB ++ LBL3) (bv_unsigned x)) ->
          m3 x = m2 x) ->
       wmono psegsUS m2 m3 -> mem_inv psegsUS m3 -> stk psegsUS m3 (SP + -32) SP ->
       GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3 -> GzKeepSeqP.gz_oldkeep d0 d3 ->
       @GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep _ snd p (v, g3) m3 (bmapS (DState.d_blocks d3) LBL3) ->
       GzReadPW2.blk_mkeep g0 g3 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d3) LBL3) ->
       GzReadRun.gz_msgok g3 -> GzReadRun.gz_rdWB g3 ->
       gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g3 (LB ++ LBL3) ->
       GzReadPW2.rd_f2s g3 d3 ->
       QP ((v, g3), d3) st3
         (MS (mkR r1 (Z_to_bv 64 SP) gp tp w5 w6 w7 r8 r9 (Z_to_bv 64 v) w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8
                  s9 s10 s11 w28 w29 w30 w31) F3 (ret_pc r1) fc3 None m3 (seg_rom psegsUS))) ->
     
    (forall (g1 : gzst) (d1 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st1 : PState) (m1 : mem)
            (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32)
            (w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
        
       GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         (Z_to_bv 64 (SP + -32)) tp LB LBL0
         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st1 d1 m1 LBL1 fc1 B ->
       GzCallP.gz_lkeep bmapS d0 d1 LBL0 LBL1 -> GzKeepSeqP.gz_oldkeep d0 d1 ->
       GzReadPW2.blk_mkeep g0 g1 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d1) LBL1) ->
       (forall b, In b (gz_blks g1) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
       incl (gz_blks g0) (gz_blks g1) ->
        
       (forall b k a, In b (gz_blks g1) -> ~ In b (gz_blks g0) -> bmapS (DState.d_blocks d1) LBL1 b = Some k ->
          blk_addr k <= a < blk_addr k + blk_size k -> ~ GzCallP.gz_in_blks (LB ++ LBL0) a) ->
       DState.d_alloc_n d0 <= DState.d_alloc_n d1 ->
        
       GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
         (GZLOOK_DEPTH_SU - 32) 1 m1 st1 d1 LB LBL1 (Z_to_bv 64 GzLookWalkU.GL_44) (Z_to_bv 64 (SP + -32)) tp fc1 lo B ->
        
       GzReadP.rep psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
       gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
       GzReadM.gz_rhinv g1 -> GzReadRun.gz_msgok g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 -> GzReadRun.gz_rdWB g1 ->
       gz_how g1 = LOOK -> 0 < gz_size g1 -> gz_have g1 = 0 ->
       gz_pos g1 = gz_pos g0 -> gz_skip g1 = gz_skip g0 ->
       GzReadPW2.rd_f2s g1 d1 ->
        
       rw_cells psegsUS m1 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (true, g1)) d1) st1 QP
         (MS (mkR w1 (Z_to_bv 64 (SP + -32)) gp tp w5 w6 w7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) w10 w11 w12 w13 w14 w15
                  w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31)
             F1 (Z_to_bv 64 GzLookWalkU.GL_28) fc1 None m1 (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                   (fun hk => ZIface.sbind (GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g0) (fun r => k r hk)) d0)
      st0 QP
      (MS (mkR r1 (Z_to_bv 64 (SP + -32)) gp tp v5 v6 v7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) (Z_to_bv 64 0) v11 v12
               v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31)
          F0 (Z_to_bv 64 GzLookWalkU.GL_24) fc0 None m0 (seg_rom psegsUS)).

   
   
   

   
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


   
  Local Lemma cells_field : forall m A cs n, rw_cells psegsUS m A cs ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size (firstn n cs))) (firstn 1 (skipn n cs)).
Proof.
  intros m A cs n H. rewrite <- (firstn_skipn n cs) in H.
  destruct (GzAvailPfU.rw_cells_split2 m A _ _ H) as [_ H2].
  rewrite <- (firstn_skipn 1 (skipn n cs)) in H2.
  destruct (GzAvailPfU.rw_cells_split2 m _ _ _ H2) as [H3 _]. exact H3.
Qed.

  Local Lemma cpre_weaken : forall (D T D' T' : Z) (m : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (ra ra' sp tp : word) (fc : bv 32)
      (lo B : Z),
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m st d LB LBL
      ra sp tp fc lo B ->
    D' <= D -> T' <= T -> bv_unsigned ra' mod 2 = 0 ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D' T' m st d LB LBL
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


  Local Lemma mg_weak : forall (P P' : Z -> Prop) m m', DrvAgree.magree psegsUS P m m' -> (forall a, P' a -> P a) ->
    DrvAgree.magree psegsUS P' m m'.
  Proof using. intros P P' m m' MG HP a Ha Hp. exact (MG a Ha (HP a Hp)). Qed.

   
  Local Lemma cpost_mono : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m
      st' d' m' LBL' fc' B ->
    (forall a, X a -> X' a) ->
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X' lo m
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
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X1 lo m
      st1 d1 m1 LBL1 fc1 B ->
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL1 X2 lo m1
      st2 d2 m2 LBL2 fc2 B ->
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
      (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST.
    intros sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 (DP1 & XP1 & ND1 & ID1) (DP2 & XP2 & ND2 & ID2).
    refine (conj _ (conj XP2 (conj ND2 ID2))).
    apply (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 DP1 DP2).
    destruct DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1). exact KP1.
  Qed.

   
  Local Lemma cells_kept_call : forall (LBx : list block) (sp : Z) (X : Z -> Prop) (m m' : mem) (st : PState) (A : Z)
      (cs : list cell),
    RHEAP st LBx m ->
    rpresS LBx sp (fun a => X a \/ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a) m m' ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks LBx a /\ ~ X a) ->
    rw_cells psegsUS m A cs -> rw_cells psegsUS m' A cs.
  Proof using GZ_RPRES_CLIENT GZ_RCLIENT_BLK GZ_HEAP_APART_XSYS.
    intros LBx sp X m m' st A cs HR RP HIN C.
    assert (MG : DrvAgree.magree psegsUS (fun a => A <= a < A + Z.of_nat (cells_size cs)) m m').
    { intros a Ha Hpa. destruct (HIN a Hpa) as (IB & NX).
      apply (GZ_RPRES_CLIENT LBx sp _ m m' a RP Ha); [apply GZ_RCLIENT_BLK; exact IB |].
      intros [Hx | Hx]; [exact (NX Hx) | exact (GZ_HEAP_APART_XSYS st LBx m a HR IB Hx)]. }
    apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG C). intros a Ha. exact Ha.
  Qed.


  Local Lemma cells_munch_below : forall m m' A cs q h, rw_cells psegsUS m A cs -> munch [(q, h)] m m' -> wmono psegsUS m m' ->
  A + Z.of_nat (cells_size cs) <= q -> rw_cells psegsUS m' A cs.
Proof.
  intros m m' A cs q h C MU WM HA.
  apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ (DrvAgree.magree_of_munch psegsUS _ m m' MU WM) C).
  intros a Ha. cbn [Frame.outside]. split; [lia | exact I].
Qed.

  Local Lemma cells_munch_above : forall m m' A cs q h, rw_cells psegsUS m A cs -> munch [(q, h)] m m' -> wmono psegsUS m m' ->
    h <= A -> rw_cells psegsUS m' A cs.
  Proof.
    intros m m' A cs q h C MU WM HA.
    apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ (DrvAgree.magree_of_munch psegsUS _ m m' MU WM) C).
    intros a Ha. cbn [Frame.outside]. split; [lia | exact I].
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

  

  Local Lemma gzrep_recell_io : forall (m m' : mem) (L L' : N -> option block) (p : Z) (g : gzst) (ia' oa' : Z),
    gzrep psegsUS gz_defrep gz_infrep m L p g ->
    gz_in g = None -> gz_out g = None -> gz_next_live g = false -> gz_avail_in g = 0 -> gz_strm g = GzNoStrm ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    DrvAgree.magree psegsUS (fun a => gzfp L p g a /\ ~ (p + 48 <= a < p + 64)) m m' ->
    rw_cells psegsUS m' (p + 48) [C8 (Z_to_bv 64 ia'); C8 (Z_to_bv 64 oa')] ->
    gzrep psegsUS gz_defrep gz_infrep m' L' p g.
  Proof using.
    intros m m' L L' p g ia' oa'
      (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) EI EO NL AI ES HL MG C48.
    assert (HD : gz_has_def g = false) by (unfold gz_has_def; rewrite ES; reflexivity).
    pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
    assert (OWN : forall b0 k a, In b0 (gz_owned g) -> L b0 = Some k ->
                  blk_addr k <= a < blk_addr k + blk_size k -> gzfp L p g a /\ ~ (p + 48 <= a < p + 64)).
    { intros b0 k a H0 Hk Hr2. pose proof (Hap b0 k H0 Hk) as HA. split; [| lia]. right. exists b0, k.
      split; [exact (EB b0 H0)|]. split; [exact (owned_not_self L g p b0 Hap Hs H0)|]. split; [exact Hk| exact Hr2]. }
    exists pa, ma, ia', oa', nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split.
    { destruct Hs as (k & Hk & HA & Hn). exists k. rewrite (HL _ (or_introl eq_refl)). auto. }
    split.
    {  
      set (cs := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
      assert (E : gz_cells g pa ma ia' oa' nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  = firstn 9 cs ++ [C8 (Z_to_bv 64 ia'); C8 (Z_to_bv 64 oa')] ++ skipn 11 cs)
        by (subst cs; unfold gz_cells; rewrite NL, AI, HD; reflexivity).
      assert (S9 : Z.of_nat (cells_size (firstn 9 cs)) = 48) by (subst cs; reflexivity).
      assert (S11 : Z.of_nat (cells_size (skipn 11 cs)) = 184) by (subst cs; reflexivity).
      assert (E2 : cs = firstn 9 cs ++ firstn 2 (skipn 9 cs) ++ skipn 11 cs) by (subst cs; reflexivity).
      rewrite E2 in Hc.
      destruct (GzAvailPfU.rw_cells_split2 m p _ _ Hc) as [C1 C23].
      destruct (GzAvailPfU.rw_cells_split2 m _ _ _ C23) as [_ C3].
      rewrite S9 in C23, C3.
      assert (S2 : Z.of_nat (cells_size (firstn 2 (skipn 9 cs))) = 16) by (subst cs; reflexivity).
      rewrite S2 in C3.
      rewrite E.
      apply GzAvailPfU.rw_cells_join2.
      - apply (DrvAgree.rw_cells_magree psegsUS _ m m' p _ MG C1). intros a Hr2. rewrite S9 in Hr2.
        split; [left; lia | lia].
      - rewrite S9. apply GzAvailPfU.rw_cells_join2; [exact C48|].
        assert (S2' : Z.of_nat (cells_size [C8 (Z_to_bv 64 ia'); C8 (Z_to_bv 64 oa')]) = 16) by reflexivity.
        rewrite S2'.
        apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG C3). intros a Hr2. rewrite S11 in Hr2.
        split; [left; lia | lia]. }
    do 4 (split; [assumption|]). split; [exact Hr|].
    split.
    { destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
      split.
      { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite (HL _ (EB _ (in_owned_path g))). auto. }
      split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (DrvAgree.rw_cells_magree psegsUS _ m m' pa _ MG Hpc). intros a Hr2.
        apply (OWN _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { unfold msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2). split; [exact He|].
        split; [exists k; rewrite (HL _ (EB _ (in_owned_msg g b s Em))); auto|].
        apply (DrvAgree.rw_cells_magree psegsUS _ m m' ma _ MG Hc2). intros a Hr2.
        apply (OWN b k a (in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { intros _. rewrite EI, EO. split; exact I. }
      { unfold gz_strm_ok. rewrite ES. exact I. } }
    split; [exact Hb|]. split; [exact Hm|].
    intros b0 k H0 Hk. rewrite (HL b0 (EB _ H0)) in Hk. exact (Hap b0 k H0 Hk).
  Qed.

   
  Local Lemma magree_call : forall (LBx : list block) (sp : Z) (X P : Z -> Prop) (m m' : mem) (st : PState),
    RHEAP st LBx m ->
    rpresS LBx sp (fun a => X a \/ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a) m m' ->
    (forall a, P a -> GzCallP.gz_in_blks LBx a /\ ~ X a) ->
    DrvAgree.magree psegsUS P m m'.
  Proof using GZ_RPRES_CLIENT GZ_RCLIENT_BLK GZ_HEAP_APART_XSYS.
    intros LBx sp X P m m' st HR RP HIN a Ha Hpa. destruct (HIN a Hpa) as (IB & NX).
    apply (GZ_RPRES_CLIENT LBx sp _ m m' a RP Ha); [apply GZ_RCLIENT_BLK; exact IB |].
    intros [Hx | Hx]; [exact (NX Hx) | exact (GZ_HEAP_APART_XSYS st LBx m a HR IB Hx)].
  Qed.

   
  Local Lemma cpost_restrict : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem)
      (st' : PState) (d' : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (m' : mem) (LBL' : list block) (fc' : bv 32)
      (B : Z),
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m
      st' d' m' LBL' fc' B ->
    (forall a, X a -> rclientS (LB ++ LBL) (bv_unsigned sp) a -> X' a) ->
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X' lo m
      st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_RESTRICT GZ_RCLIENT_BLK.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RX & RH & LR & RP & SC & EC & SR & KP) & XP) HX.
    refine (conj (conj MI (conj ST (conj RX (conj RH (conj LR (conj _ (conj SC (conj EC (conj SR _))))))))) XP).
    - apply (GZ_RPRES_RESTRICT (LB ++ LBL) (bv_unsigned sp) _ _ m m' RP).
      intros a [H | H] HC; [left; exact (HX a H HC) | right; exact H].
    - intros k Hk. destruct (KP k Hk) as [H | H]; [left; exact H | right; intros a Ha].
      apply HX; [exact (H a Ha) |]. apply GZ_RCLIENT_BLK. exists k. split; [apply in_or_app; right; exact Hk | exact Ha].
  Qed.

  

  Local Lemma gl_e4okG : forall (Q : machine_state -> Prop) (p want inb outb : Z) (w40 w56 w136 w144 w200 w208 w216 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 -> 0 < inb < 2^64 -> 0 < outb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 44) [C4 (Z_to_bv 64 want)] -> rw_cells psegsUS m (p + 48) [C8 (Z_to_bv 64 inb)] ->
    rw_cells psegsUS m (p + 56) [C8 w56] -> rw_cells psegsUS m (p + 136) [C8 w136] ->
    rw_cells psegsUS m (p + 144) [C4 w144] -> rw_cells psegsUS m (p + 200) [C8 w200] ->
    rw_cells psegsUS m (p + 208) [C8 w208] -> rw_cells psegsUS m (p + 40) [C4 w40] ->
    rw_cells psegsUS m (p + 216) [C8 w216] ->
    (forall (m' : word -> option byte),
       munch [(p + 56, p + 64); (p + 136, p + 144); (p + 144, p + 148); (p + 200, p + 208); (p + 208, p + 216);
              (p + 40, p + 44); (p + 216, p + 224)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 56) [C8 (Z_to_bv 64 outb)] -> rw_cells psegsUS m' (p + 136) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsUS m' (p + 144) [C4 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (p + 200) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsUS m' (p + 208) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (p + 40) [C4 (Z_to_bv 64 want)] ->
       rw_cells psegsUS m' (p + 216) [C8 (Z_to_bv 64 0)] ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 GzLookWalkU.GL_128) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136))
                             (Z_to_bv 64 (p + 136)) (Z_to_bv 64 31) (Z_to_bv 64 AddrUS.a_gz_look_1) (Z_to_bv 64 112)
                             x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 AddrUS.f_inflateInit2_) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) (Z_to_bv 64 outb) x11 x12 x13
                          x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 GzLookWalkU.GL_e4) fc None m (seg_rom psegsUS)).
  Proof using.
    intros until x31. intros P0 PB WR IR OR MI C44 C48 C56 C136 C144 C200 C208 C40 C216 K.
    unfold GzLookWalkU.GL_e4, GzLookWalkU.GL_128 in *.
    pose proof (munch_refl [(p + 56, p + 64); (p + 136, p + 144); (p + 144, p + 148); (p + 200, p + 208);
                            (p + 208, p + 216); (p + 40, p + 44); (p + 216, p + 224)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small want ltac:(lia)).
    do 6 zstep.
    do 6 zstep.
    eapply K; eassumption.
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

   
  Local Lemma cells_piece : forall m A cs i n, rw_cells psegsUS m A cs ->
    rw_cells psegsUS m (A + Z.of_nat (cells_size (firstn i cs))) (firstn n (skipn i cs)).
  Proof using.
    intros m A cs i n H. rewrite <- (firstn_skipn i cs) in H.
    destruct (GzAvailPfU.rw_cells_split2 m A _ _ H) as [_ H2].
    rewrite <- (firstn_skipn n (skipn i cs)) in H2.
    destruct (GzAvailPfU.rw_cells_split2 m _ _ _ H2) as [H3 _]. exact H3.
  Qed.

   
  Local Lemma join_at : forall m A B cs1 cs2, rw_cells psegsUS m A cs1 -> B = A + Z.of_nat (cells_size cs1) ->
    rw_cells psegsUS m B cs2 -> rw_cells psegsUS m A (cs1 ++ cs2).
  Proof using. intros m A B cs1 cs2 H1 -> H2. exact (GzAvailPfU.rw_cells_join2 m A cs1 cs2 H1 H2). Qed.

   
  Local Lemma cb8_c8 : forall (m : mem) (A : Z) (bs : list byte), length bs = 8%nat ->
    rw_cells psegsUS m A [CB 8 bs] -> rw_cells psegsUS m A [C8 (le_bytes_to_word bs)].
  Proof using.
    intros m A bs Hl C. apply (GzAvailPfU.rw_cells_rebytes m A _ _ C); [cbn [cells_wf cell_wf]; repeat split |].
    cbn [cells_bytes cbytes]. rewrite (GzAvailPfU.avail_le8_inv bs Hl). reflexivity.
  Qed.

   
  Local Lemma cb76_cut : forall (m : mem) (A : Z) (bs : list byte), length bs = 76%nat ->
    rw_cells psegsUS m A [CB 76 bs] ->
    rw_cells psegsUS m A [CB 28 (firstn 28 bs); CB 8 (firstn 8 (skipn 28 bs)); CB 8 (firstn 8 (skipn 36 bs));
                          CB 8 (firstn 8 (skipn 44 bs)); CB 24 (skipn 52 bs)].
  Proof using.
    intros m A bs Hl C. apply (GzAvailPfU.rw_cells_rebytes m A _ _ C).
    - cbn [cells_wf cell_wf]. rewrite !length_firstn, !length_skipn, Hl. cbn. repeat split.
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r.
      replace (skipn 52 bs) with (skipn 8 (skipn 44 bs)) by (rewrite skipn_skipn; reflexivity).
      rewrite firstn_skipn.
      replace (skipn 44 bs) with (skipn 8 (skipn 36 bs)) by (rewrite skipn_skipn; reflexivity).
      rewrite firstn_skipn.
      replace (skipn 36 bs) with (skipn 8 (skipn 28 bs)) by (rewrite skipn_skipn; reflexivity).
      rewrite firstn_skipn. apply firstn_skipn.
  Qed.

   
  Local Definition la_g1 (g : gzst) (bi : N) (fi : Z -> Z) (bo : N) (fo : Z -> Z) : gzst :=
    gz_set_avail_in 0 (gz_set_next_in (GpAt 0)
      (gz_set_size (gz_want g) (gz_set_out (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296)))
                                 (gz_set_in (Some (bi, GzReadM.init_bytes fi (gz_want g))) g)))).

   
  Local Lemma nodup_id_eq : forall (l : list block) (x y : block), List.NoDup (map blk_id l) -> In x l -> In y l ->
    blk_id x = blk_id y -> x = y.
  Proof using.
    induction l as [|z l IH]; intros x y ND Ix Iy E; [destruct Ix |].
    cbn [map] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
    destruct Ix as [<- | Ix]; destruct Iy as [<- | Iy]; [reflexivity | | | exact (IH x y ND' Ix Iy E)].
    - exfalso. apply NI. rewrite E. apply in_map. exact Iy.
    - exfalso. apply NI. rewrite <- E. apply in_map. exact Ix.
  Qed.

   
  Local Lemma stk_empty : forall m a, 0 <= a -> a <= 2^64 -> stk psegsUS m a a.
  Proof using. intros m a H0 H1. split; [exact H0 |]. split; [exact H1 |]. intros x Hx. lia. Qed.

   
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

   
  Local Lemma set_io_none : forall g, gz_in g = None -> gz_out g = None -> gz_set_out None (gz_set_in None g) = g.
  Proof using. intros [] I O. cbn in I, O. subst. reflexivity. Qed.

   
  Local Lemma head_apart : forall (st : PState) (LB LBL : list block) (m : mem) (k2 k : block),
    RHEAP st (LB ++ k2 :: LBL) m -> In k (LB ++ LBL) ->
    blk_addr k + blk_size k <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k.
  Proof using GZ_RHEAP_DISJ GZ_RHEAP_NODUP.
    intros st LB LBL m k2 k HR Ik.
    pose proof (GZ_RHEAP_NODUP st _ m HR) as ND. rewrite map_app in ND. cbn [map] in ND.
    apply (GZ_RHEAP_DISJ st (LB ++ k2 :: LBL) m k k2 HR).
    - apply in_app_or in Ik. destruct Ik as [I | I]; apply in_or_app; [left; exact I | right; right; exact I].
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
    - intros b1 b2 k1 k2 I1 I2 L1 L2 E. rewrite (HL b1 I1) in L1. rewrite (HL b2 I2) in L2. exact (U b1 b2 k1 k2 I1 I2 L1 L2 E).
  Qed.

   
  Local Lemma frame_kept : forall (LB LBL : list block) (SP : Z) (X : Z -> Prop) (m m' : mem) (cs : list cell) (st : PState),
    RHEAP st (LB ++ LBL) m -> ATOP <= SP + -32 -> SP <= 2 ^ 64 ->
    rpresS (LB ++ LBL) (SP + -32) X m m' ->
    (forall a, SP + -32 <= a < SP -> ~ X a) ->
    Z.of_nat (cells_size cs) = 32 ->
    rw_cells psegsUS m (SP + -32) cs -> rw_cells psegsUS m' (SP + -32) cs.
  Proof using GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE.
    intros LB LBL SP X m m' cs st HR HA HS RP HX HC C.
    assert (MG : DrvAgree.magree psegsUS (fun a => SP + -32 <= a < SP) m m').
    { intros a Ha Hpa.
      apply (GZ_RPRES_CLIENT (LB ++ LBL) (SP + -32) X m m' a RP Ha); [apply GZ_RCLIENT_ABOVE; lia | exact (HX a Hpa)]. }
    apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG C). intros a Ha. lia.
  Qed.

   
  Local Lemma wr_at_cellsUS : forall (m : mem) a n, wr_at psegsUS m a n -> 0 <= n ->
    exists jw, rw_cells psegsUS m a [CB (Z.to_nat n) jw].
  Proof using.
    intros m a n (W0 & W1 & W) N0.
    set (f := fun i : nat => match mrd psegsUS m (wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
    exists (map f (seq 0 (Z.to_nat n))).
    assert (LJ : length (map f (seq 0 (Z.to_nat n))) = Z.to_nat n) by (rewrite length_map, length_seq; reflexivity).
    split; [split |].
    - cbn [cells_wf cell_wf]. split; [exact LJ | exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact W0 |]. split; [rewrite LJ; lia |].
      intros i Hi. rewrite LJ in Hi.
      assert (E : nth_error (seq 0 (Z.to_nat n)) i = Some i).
      { rewrite (nth_error_nth' _ O) by (rewrite length_seq; exact Hi). rewrite seq_nth by exact Hi. reflexivity. }
      rewrite nth_error_map, E. cbn [option_map]. unfold f.
      destruct (mrd psegsUS m (wa (a + Z.of_nat i))) eqn:EM; [reflexivity |].
      exfalso. apply (GzReadFrameHU.grfh_wv_mrd m (wa (a + Z.of_nat i))); [apply W; lia | exact EM].
    - cbn [cells_size csize]. replace (Z.of_nat (Z.to_nat n + 0)) with n by lia.
      split; [exact W0 | split; [exact W1 | exact W]].
  Qed.

   
  Local Lemma la_g1_reset : forall g bi fi bo fo, gz_in g = None -> gz_out g = None -> gz_size g = 0 ->
    gz_avail_in g = 0 ->
    gz_set_size 0 (gz_set_out None (gz_set_in None (la_g1 g bi fi bo fo))) = gz_set_next_in (GpAt 0) g.
  Proof using. intros [] bi fi bo fo I O S A. cbn in I, O, S, A. subst. reflexivity. Qed.

  

  Local Lemma gzrep_initfail : forall (m m' : mem) (L L' : N -> option block) (p : Z) (g : gzst) (ia' oa' : Z)
      (jw : list byte),
    gzrep psegsUS gz_defrep gz_infrep m L p g ->
    gz_in g = None -> gz_out g = None -> gz_next_live g = false -> gz_avail_in g = 0 -> gz_size g = 0 ->
    gz_strm g = GzNoStrm ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    DrvAgree.magree psegsUS (fun a => gzfp L p g a /\ ~ (p + 40 <= a < p + 44) /\ ~ (p + 48 <= a < p + 64)
                                      /\ ~ (p + 136 <= a < p + 248)) m m' ->
    rw_cells psegsUS m' (p + 40) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsUS m' (p + 48) [C8 (Z_to_bv 64 ia'); C8 (Z_to_bv 64 oa')] ->
    rw_cells psegsUS m' (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 100 jw] ->
    gzrep psegsUS gz_defrep gz_infrep m' L' p (gz_set_next_in (GpAt 0) g).
  Proof using.
    intros m m' L L' p g ia' oa' jw
      (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) EI EO NL AI SZ ES HL MG C40 C48 C136.
    assert (HD : gz_has_def g = false) by (unfold gz_has_def; rewrite ES; reflexivity).
    pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
    assert (OWN : forall b0 k a, In b0 (gz_owned g) -> L b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                  gzfp L p g a /\ ~ (p + 40 <= a < p + 44) /\ ~ (p + 48 <= a < p + 64) /\ ~ (p + 136 <= a < p + 248)).
    { intros b0 k a H0 Hk Hr2. pose proof (Hap b0 k H0 Hk) as HA. split; [| lia]. right. exists b0, k.
      split; [exact (EB b0 H0)|]. split; [exact (owned_not_self L g p b0 Hap Hs H0)|]. split; [exact Hk| exact Hr2]. }
     
    destruct (GzAvailPfU.rw_cells_split2 m' (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] [CB 100 jw] C136)
      as [C136a CW].
    cbn [cells_size csize Nat.add] in CW. replace (p + 136 + Z.of_nat 12) with (p + 148) in CW by lia.
    pose proof CW as [[CWw _] _]. cbn [cells_wf cell_wf] in CWw. destruct CWw as (LJW & _).
    set (zr1' := firstn 12 jw). set (b8 := firstn 8 (skipn 12 jw)). set (b4 := firstn 4 (skipn 20 jw)).
    set (zr2' := skipn 24 jw).
    assert (LB8 : length b8 = 8%nat) by (unfold b8; rewrite length_firstn, length_skipn; lia).
    assert (LB4 : length b4 = 4%nat) by (unfold b4; rewrite length_firstn, length_skipn; lia).
    assert (CW2 : rw_cells psegsUS m' (p + 148) [CB 12 zr1'; CB 8 b8; CB 4 b4; CB 76 zr2']).
    { apply (GzAvailPfU.rw_cells_rebytes m' _ _ _ CW).
      - cbn [cells_wf cell_wf]. unfold zr1', zr2'. rewrite length_firstn, length_skipn.
        split; [lia | split; [exact LB8 | split; [exact LB4 | split; [lia | exact I]]]].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold zr1', b8, b4, zr2'.
        replace (skipn 24 jw) with (skipn 4 (skipn 20 jw)) by (rewrite skipn_skipn; reflexivity).
        rewrite firstn_skipn.
        replace (skipn 20 jw) with (skipn 8 (skipn 12 jw)) by (rewrite skipn_skipn; reflexivity).
        rewrite firstn_skipn. apply firstn_skipn. }
    set (no' := bv_unsigned (le_bytes_to_word b8)). set (ao' := bytes_le_to_Z b4).
    assert (CWN : rw_cells psegsUS m' (p + 148) [CB 12 zr1'; c8 no'; c4 ao'; CB 76 zr2']).
    { destruct (GzAvailPfU.rw_cells_split2 m' _ [CB 12 zr1'] _ CW2) as [Q0 Q1]. cbn [cells_size csize] in Q1.
      destruct (GzAvailPfU.rw_cells_split2 m' _ [CB 8 b8] _ Q1) as [Q2 Q3]. cbn [cells_size csize] in Q3.
      destruct (GzAvailPfU.rw_cells_split2 m' _ [CB 4 b4] _ Q3) as [Q4 Q5]. cbn [cells_size csize] in Q5.
      assert (Q2' : rw_cells psegsUS m' (p + 148 + Z.of_nat (12 + 0)) [c8 no']).
      { apply (GzAvailPfU.rw_cells_rebytes m' _ _ _ Q2); [cbn [cells_wf cell_wf c8]; repeat split |].
        cbn [cells_bytes cbytes c8]. unfold no'. rewrite Z_to_bv_bv_unsigned.
        rewrite (GzAvailPfU.avail_le8_inv b8 LB8). reflexivity. }
      pose proof (GzAvailPfU.avail_cb4_c4 m' _ b4 LB4 Q4) as Q4'.
      refine (join_at _ _ _ [CB 12 zr1'] _ Q0 eq_refl _).
      refine (join_at _ _ (p + 148 + Z.of_nat (12 + 0) + Z.of_nat (8 + 0)) [c8 no'] _ Q2' ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 148 + Z.of_nat (12 + 0) + Z.of_nat (8 + 0) + Z.of_nat (4 + 0)) [c4 ao'] _ Q4'
                ltac:(cbn; lia) _).
      exact Q5. }
    assert (LZ1 : length zr1' = 12%nat) by (unfold zr1'; rewrite length_firstn; lia).
    assert (LZ2 : length zr2' = 76%nat) by (unfold zr2'; rewrite length_skipn; lia).
     
    set (OLD := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    assert (ENEW : gz_cells (gz_set_next_in (GpAt 0) g) pa ma ia' oa' nx st jk hw ef rs fn 0 no' ao' pad1 pad2 zr1' zr2'
                   = firstn 7 OLD ++ [c4 (gz_size g); c4 (gz_want g)] ++ [c8 ia'; c8 oa'] ++ firstn 15 (skipn 11 OLD)
                     ++ [c8 0; c4 (gz_avail_in g)] ++ [CB 12 zr1'; c8 no'; c4 ao'; CB 76 zr2']).
    { assert (NLn : gz_next_live (gz_set_next_in (GpAt 0) g) = false) by exact NL.
      assert (AIn : gz_avail_in (gz_set_next_in (GpAt 0) g) = 0) by exact AI.
      assert (HDn : gz_has_def (gz_set_next_in (GpAt 0) g) = false) by exact HD.
      subst OLD. unfold gz_cells. rewrite NLn, NL, AIn, AI, HDn, HD. reflexivity. }
    assert (P0 : rw_cells psegsUS m' p (firstn 7 OLD)).
    { pose proof (cells_piece m p OLD 0 7 Hc) as Q. change (Z.of_nat (cells_size (firstn 0 OLD))) with 0 in Q.
      rewrite Z.add_0_r in Q. apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG Q). subst OLD. cbn.
      intros a Ha. split; [left; lia | lia]. }
    assert (P1 : rw_cells psegsUS m' (p + 40) [c4 (gz_size g); c4 (gz_want g)]).
    { apply (GzAvailPfU.rw_cells_join2 m' (p + 40) [c4 (gz_size g)] [c4 (gz_want g)]).
      - rewrite SZ. exact C40.
      - pose proof (cells_piece m p OLD 8 1 Hc) as Q.
        replace (p + Z.of_nat (cells_size (firstn 8 OLD))) with (p + 44) in Q by (subst OLD; reflexivity).
        replace (p + 40 + Z.of_nat (cells_size [c4 (gz_size g)])) with (p + 44) by (cbn; lia).
        apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG Q). subst OLD. cbn.
        intros a Ha. split; [left; lia | lia]. }
    assert (P3 : rw_cells psegsUS m' (p + 64) (firstn 15 (skipn 11 OLD))).
    { pose proof (cells_piece m p OLD 11 15 Hc) as Q.
      replace (p + Z.of_nat (cells_size (firstn 11 OLD))) with (p + 64) in Q by (subst OLD; reflexivity).
      apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG Q). subst OLD. cbn.
      intros a Ha. split; [left; lia | lia]. }
    assert (P4 : rw_cells psegsUS m' (p + 136) [c8 0; c4 (gz_avail_in g)]) by (rewrite AI; exact C136a).
    assert (CNEW : rw_cells psegsUS m' p
                     (gz_cells (gz_set_next_in (GpAt 0) g) pa ma ia' oa' nx st jk hw ef rs fn 0 no' ao' pad1 pad2 zr1' zr2')).
    { rewrite ENEW.
      refine (join_at _ _ (p + 40) _ _ P0 ltac:(subst OLD; cbn; lia) _).
      refine (join_at _ _ (p + 48) _ _ P1 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 64) _ _ C48 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 136) _ _ P3 ltac:(subst OLD; cbn; lia) _).
      exact (join_at _ _ (p + 148) _ _ P4 ltac:(cbn; lia) CWN). }
    exists pa, ma, ia', oa', nx, st, jk, hw, ef, rs, fn, 0, no', ao', pad1, pad2, zr1', zr2'.
    split.
    { destruct Hs as (k & Hk & HA & Hn). exists k. cbn [gz_set_next_in gz_self]. rewrite (HL _ (or_introl eq_refl)).
      auto. }
    split; [exact CNEW |].
    split; [exact L1 |]. split; [exact L2 |]. split; [exact LZ1 |]. split; [exact LZ2 |].
    split; [exact Hr |].
    split.
    { destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
      split.
      { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite (HL _ (EB _ (in_owned_path g))). auto. }
      split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (DrvAgree.rw_cells_magree psegsUS _ m m' pa _ MG Hpc). intros a Hr2.
        apply (OWN _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { unfold msg_ok in *. cbn [gz_set_next_in gz_msg gz_err]. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2). split; [exact He|].
        split; [exists k; rewrite (HL _ (EB _ (in_owned_msg g b s Em))); auto|].
        apply (DrvAgree.rw_cells_magree psegsUS _ m m' ma _ MG Hc2). intros a Hr2.
        apply (OWN b k a (in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { intros HB'. unfold gz_bufs in HB'. cbn [gz_set_next_in gz_size] in HB'. rewrite SZ in HB'. discriminate HB'. }
      { unfold gz_strm_ok. cbn [gz_set_next_in gz_strm]. rewrite ES. exact I. } }
    split; [intros _; split; [exact EI | exact EO] |]. split; [exact Hm |].
    intros b0 k H0 Hk. rewrite (HL b0 (EB _ H0)) in Hk. exact (Hap b0 k H0 Hk).
  Qed.

   
  Local Definition msg_blks (g : gzst) : list N := match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end.

   
  Local Lemma la_g1_own : forall g bi fi bo fo sm, gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    gz_owned (gz_set_strm sm (la_g1 g bi fi bo fo)) = gz_path_blk g :: bi :: bo :: (msg_blks g ++ gz_strm_blks sm)
    /\ gz_owned g = gz_path_blk g :: (msg_blks g ++ []).
  Proof using. intros [] bi fi bo fo sm I O T. cbn in I, O, T. subst. split; reflexivity. Qed.

  Local Lemma la_g1_mem : forall g bi fi bo fo sm, gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    forall b, In b (gz_owned (gz_set_strm sm (la_g1 g bi fi bo fo))) <->
              In b (gz_owned g) \/ bi = b \/ bo = b \/ In b (gz_strm_blks sm).
  Proof using.
    intros g bi fi bo fo sm I O T b. destruct (la_g1_own g bi fi bo fo sm I O T) as [E1 E0]. rewrite E1, E0.
    cbn [In]. rewrite !in_app_iff. cbn [In].
    split.
    - intros [H | [H | [H | [H | H]]]]; [left; left; exact H | right; left; exact H | right; right; left; exact H
                                        | left; right; left; exact H | right; right; right; exact H].
    - intros [[H | [H | []]] | [H | [H | H]]]; [left; exact H | right; right; right; left; exact H | right; left; exact H
                                                | right; right; left; exact H | right; right; right; right; exact H].
  Qed.

  Local Lemma la_g1_perm : forall g bi fi bo fo sm, gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    Permutation (gz_blks (gz_set_strm sm (la_g1 g bi fi bo fo))) (gz_blks g ++ bi :: bo :: gz_strm_blks sm).
  Proof using.
    intros g bi fi bo fo sm I O T. destruct (la_g1_own g bi fi bo fo sm I O T) as [E1 E0].
    change (gz_blks (gz_set_strm sm (la_g1 g bi fi bo fo)))
      with (gz_self g :: gz_owned (gz_set_strm sm (la_g1 g bi fi bo fo))).
    change (gz_blks g) with (gz_self g :: gz_owned g).
    rewrite E1, E0. cbn [app]. rewrite app_nil_r. apply perm_skip. apply perm_skip.
    transitivity (bi :: msg_blks g ++ bo :: gz_strm_blks sm).
    - apply perm_skip. apply Permutation_middle.
    - apply Permutation_middle.
  Qed.

  Local Lemma nodup_app_mk : forall {A : Type} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 ->
    (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
  Proof using.
    intros A l1 l2 N1 N2 D. induction l1 as [|y l1 IH]; [exact N2 |].
    apply List.NoDup_cons_iff in N1. destruct N1 as [NI N1'].
    cbn [app]. constructor.
    - intros Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy]; [exact (NI Hy) | exact (D y (or_introl eq_refl) Hy)].
    - apply IH; [exact N1' |]. intros x Hx. exact (D x (or_intror Hx)).
  Qed.

  Local Lemma nodup_app_both : forall {A : Type} (l1 l2 : list A) (x : A), List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 ->
    False.
  Proof using.
    intros A l1 l2 x. induction l1 as [|y l1 IH]; intros ND I1 I2; [destruct I1 |].
    cbn [app] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
    destruct I1 as [<- | I1]; [apply NI; apply in_or_app; right; exact I2 | exact (IH ND' I1 I2)].
  Qed.

   
  Local Lemma ranges_la_g1 : forall g bi fi bo fo sm, gz_ranges g -> (forall x, 0 <= fi x < 256) ->
    (forall x, 0 <= fo x < 256) -> 8 <= gz_want g <= 65536 -> gz_ranges (gz_set_strm sm (la_g1 g bi fi bo fo)).
  Proof using.
    intros g bi fi bo fo sm (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17
      & R18 & R19 & R20 & R21 & (BP & BM & BI & BO) & PB) FI FO W.
    assert (FB : forall f n, (forall x, 0 <= f x < 256) -> Forall (fun c => 0 <= c < 256) (GzReadM.init_bytes f n)).
    { intros f n Hf. unfold GzReadM.init_bytes. apply Forall_forall. intros c Hc. apply in_map_iff in Hc.
      destruct Hc as (x & <- & _). apply Hf. }
     
    set (g1 := gz_set_strm sm (la_g1 g bi fi bo fo)).
    assert (ES : gz_size g1 = gz_want g) by reflexivity.
    assert (EA : gz_avail_in g1 = 0) by reflexivity.
    assert (EI : gz_in g1 = Some (bi, GzReadM.init_bytes fi (gz_want g))) by reflexivity.
    assert (EO : gz_out g1 = Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296))) by reflexivity.
    unfold gz_ranges, gz_bytes_ok. rewrite ES, EA, EI, EO.
    split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 |]. split; [exact R4 |].
    split; [unfold gz_u32; clear - W; lia |].
    split; [exact R6 |]. split; [exact R7 |]. split; [exact R8 |]. split; [exact R9 |]. split; [exact R10 |].
    split; [exact R11 |]. split; [exact R12 |]. split; [exact R13 |]. split; [exact R14 |]. split; [exact R15 |].
    split; [exact R16 |]. split; [exact R17 |]. split; [exact R18 |]. split; [exact R19 |].
    split; [unfold gz_u32; clear; lia |]. split; [exact R21 |].
    split; [| exact PB].
    split; [exact BP |]. split; [exact BM |].
    split; [exact (FB fi (gz_want g) FI) | exact (FB fo ((2 * gz_want g) mod 4294967296) FO)].
  Qed.

  

  Local Lemma gzrep_initok : forall (m m' : mem) (L L' : N -> option block) (p : Z) (g : gzst) (ia' oa' : Z)
      (jw ji jo : list byte) (bi bo : N) (fi fo : Z -> Z) (sm : gzstrm),
    gzrep psegsUS gz_defrep gz_infrep m L p g ->
    gz_in g = None -> gz_out g = None -> gz_avail_in g = 0 -> gz_strm g = GzNoStrm -> gz_mode g = GZ_READ ->
    gz_have g = 0 -> 0 < gz_want g < 2 ^ 31 ->
    gz_ranges (gz_set_strm sm (la_g1 g bi fi bo fo)) ->
    gz_has_def (gz_set_strm sm (la_g1 g bi fi bo fo)) = false ->
    gz_strm_ok gz_defrep gz_infrep m' L' p (gz_set_strm sm (la_g1 g bi fi bo fo)) ->
    gz_apart L' (gz_set_strm sm (la_g1 g bi fi bo fo)) p ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    DrvAgree.magree psegsUS (fun a => gzfp L p g a /\ ~ (p + 40 <= a < p + 44) /\ ~ (p + 48 <= a < p + 64)
                                      /\ ~ (p + 136 <= a < p + 248)) m m' ->
    rw_cells psegsUS m' (p + 40) [C4 (Z_to_bv 64 (gz_want g))] ->
    rw_cells psegsUS m' (p + 48) [C8 (Z_to_bv 64 ia'); C8 (Z_to_bv 64 oa')] ->
    rw_cells psegsUS m' (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 100 jw] ->
    blk_is L' bi ia' (gz_want g) -> rw_cells psegsUS m' ia' [CB (Z.to_nat (gz_want g)) ji] ->
    blk_is L' bo oa' (2 * gz_want g) -> rw_cells psegsUS m' oa' [CB (Z.to_nat (2 * gz_want g)) jo] ->
    gzrep psegsUS gz_defrep gz_infrep m' L' p (gz_set_strm sm (la_g1 g bi fi bo fo)).
  Proof using.
    intros m m' L L' p g ia' oa' jw ji jo bi bo fi fo sm
      (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) EI EO AI ES MODE HV WP RG1 HD1 SOK AP1 HL MG C40 C48
      C136 BIi CIi BIo CIo.
    set (g1 := gz_set_strm sm (la_g1 g bi fi bo fo)) in *.
    assert (HD : gz_has_def g = false) by (unfold gz_has_def; rewrite ES; reflexivity).
    assert (NL : gz_next_live g = false) by (unfold gz_next_live, gz_rd; rewrite MODE, HV; reflexivity).
    assert (NL1 : gz_next_live g1 = false).
    { unfold gz_next_live, gz_rd. change (gz_mode g1) with (gz_mode g). change (gz_have g1) with (gz_have g).
      rewrite MODE, HV. reflexivity. }
    assert (AI1 : gz_avail_in g1 = 0) by reflexivity.
    pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
    assert (OWN : forall b0 k a, In b0 (gz_owned g) -> L b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                  gzfp L p g a /\ ~ (p + 40 <= a < p + 44) /\ ~ (p + 48 <= a < p + 64) /\ ~ (p + 136 <= a < p + 248)).
    { intros b0 k a H0 Hk Hr2. pose proof (Hap b0 k H0 Hk) as HA. split; [| lia]. right. exists b0, k.
      split; [exact (EB b0 H0)|]. split; [exact (owned_not_self L g p b0 Hap Hs H0)|]. split; [exact Hk| exact Hr2]. }
     
    destruct (GzAvailPfU.rw_cells_split2 m' (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] [CB 100 jw] C136)
      as [C136a CW].
    cbn [cells_size csize Nat.add] in CW. replace (p + 136 + Z.of_nat 12) with (p + 148) in CW by lia.
    pose proof CW as [[CWw _] _]. cbn [cells_wf cell_wf] in CWw. destruct CWw as (LJW & _).
    set (zr1' := firstn 12 jw). set (b8 := firstn 8 (skipn 12 jw)). set (b4 := firstn 4 (skipn 20 jw)).
    set (zr2' := skipn 24 jw).
    assert (LB8 : length b8 = 8%nat) by (unfold b8; rewrite length_firstn, length_skipn; lia).
    assert (LB4 : length b4 = 4%nat) by (unfold b4; rewrite length_firstn, length_skipn; lia).
    assert (CW2 : rw_cells psegsUS m' (p + 148) [CB 12 zr1'; CB 8 b8; CB 4 b4; CB 76 zr2']).
    { apply (GzAvailPfU.rw_cells_rebytes m' _ _ _ CW).
      - cbn [cells_wf cell_wf]. unfold zr1', zr2'. rewrite length_firstn, length_skipn.
        split; [lia | split; [exact LB8 | split; [exact LB4 | split; [lia | exact I]]]].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold zr1', b8, b4, zr2'.
        replace (skipn 24 jw) with (skipn 4 (skipn 20 jw)) by (rewrite skipn_skipn; reflexivity).
        rewrite firstn_skipn.
        replace (skipn 20 jw) with (skipn 8 (skipn 12 jw)) by (rewrite skipn_skipn; reflexivity).
        rewrite firstn_skipn. apply firstn_skipn. }
    set (no' := bv_unsigned (le_bytes_to_word b8)). set (ao' := bytes_le_to_Z b4).
    assert (CWN : rw_cells psegsUS m' (p + 148) [CB 12 zr1'; c8 no'; c4 ao'; CB 76 zr2']).
    { destruct (GzAvailPfU.rw_cells_split2 m' _ [CB 12 zr1'] _ CW2) as [Q0 Q1]. cbn [cells_size csize] in Q1.
      destruct (GzAvailPfU.rw_cells_split2 m' _ [CB 8 b8] _ Q1) as [Q2 Q3]. cbn [cells_size csize] in Q3.
      destruct (GzAvailPfU.rw_cells_split2 m' _ [CB 4 b4] _ Q3) as [Q4 Q5]. cbn [cells_size csize] in Q5.
      assert (Q2' : rw_cells psegsUS m' (p + 148 + Z.of_nat (12 + 0)) [c8 no']).
      { apply (GzAvailPfU.rw_cells_rebytes m' _ _ _ Q2); [cbn [cells_wf cell_wf c8]; repeat split |].
        cbn [cells_bytes cbytes c8]. unfold no'. rewrite Z_to_bv_bv_unsigned.
        rewrite (GzAvailPfU.avail_le8_inv b8 LB8). reflexivity. }
      pose proof (GzAvailPfU.avail_cb4_c4 m' _ b4 LB4 Q4) as Q4'.
      refine (join_at _ _ _ [CB 12 zr1'] _ Q0 eq_refl _).
      refine (join_at _ _ (p + 148 + Z.of_nat (12 + 0) + Z.of_nat (8 + 0)) [c8 no'] _ Q2' ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 148 + Z.of_nat (12 + 0) + Z.of_nat (8 + 0) + Z.of_nat (4 + 0)) [c4 ao'] _ Q4'
                ltac:(cbn; lia) _).
      exact Q5. }
    assert (LZ1 : length zr1' = 12%nat) by (unfold zr1'; rewrite length_firstn; lia).
    assert (LZ2 : length zr2' = 76%nat) by (unfold zr2'; rewrite length_skipn; lia).
     
    set (OLD := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    assert (ENEW : gz_cells g1 pa ma ia' oa' nx st jk hw ef rs fn 0 no' ao' pad1 pad2 zr1' zr2'
                   = firstn 7 OLD ++ [c4 (gz_want g); c4 (gz_want g)] ++ [c8 ia'; c8 oa'] ++ firstn 15 (skipn 11 OLD)
                     ++ [c8 0; c4 0] ++ [CB 12 zr1'; c8 no'; c4 ao'; CB 76 zr2']).
    { subst OLD. unfold gz_cells. rewrite NL1, NL, AI1, AI, HD1, HD. reflexivity. }
    assert (P0 : rw_cells psegsUS m' p (firstn 7 OLD)).
    { pose proof (cells_piece m p OLD 0 7 Hc) as Q. change (Z.of_nat (cells_size (firstn 0 OLD))) with 0 in Q.
      rewrite Z.add_0_r in Q. apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG Q). subst OLD. cbn.
      intros a Ha. split; [left; lia | lia]. }
    assert (P1 : rw_cells psegsUS m' (p + 40) [c4 (gz_want g); c4 (gz_want g)]).
    { apply (GzAvailPfU.rw_cells_join2 m' (p + 40) [c4 (gz_want g)] [c4 (gz_want g)]).
      - exact C40.
      - pose proof (cells_piece m p OLD 8 1 Hc) as Q.
        replace (p + Z.of_nat (cells_size (firstn 8 OLD))) with (p + 44) in Q by (subst OLD; reflexivity).
        replace (p + 40 + Z.of_nat (cells_size [c4 (gz_want g)])) with (p + 44) by (cbn; lia).
        apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG Q). subst OLD. cbn.
        intros a Ha. split; [left; lia | lia]. }
    assert (P3 : rw_cells psegsUS m' (p + 64) (firstn 15 (skipn 11 OLD))).
    { pose proof (cells_piece m p OLD 11 15 Hc) as Q.
      replace (p + Z.of_nat (cells_size (firstn 11 OLD))) with (p + 64) in Q by (subst OLD; reflexivity).
      apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG Q). subst OLD. cbn.
      intros a Ha. split; [left; lia | lia]. }
    assert (P4 : rw_cells psegsUS m' (p + 136) [c8 0; c4 0]) by exact C136a.
    assert (CNEW : rw_cells psegsUS m' p (gz_cells g1 pa ma ia' oa' nx st jk hw ef rs fn 0 no' ao' pad1 pad2 zr1' zr2')).
    { rewrite ENEW.
      refine (join_at _ _ (p + 40) _ _ P0 ltac:(subst OLD; cbn; lia) _).
      refine (join_at _ _ (p + 48) _ _ P1 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 64) _ _ C48 ltac:(cbn; lia) _).
      refine (join_at _ _ (p + 136) _ _ P3 ltac:(subst OLD; cbn; lia) _).
      exact (join_at _ _ (p + 148) _ _ P4 ltac:(cbn; lia) CWN). }
     
    assert (LI : forall f n, 0 <= n -> Z.of_nat (length (GzReadM.init_bytes f n)) = n).
    { intros f n Hn. unfold GzReadM.init_bytes. rewrite length_map, length_seq. lia. }
    assert (BUF : forall (b : N) (f : Z -> Z) (n a : Z) (jb : list byte), 0 <= n -> blk_is L' b a n ->
                    rw_cells psegsUS m' a [CB (Z.to_nat n) jb] ->
                    buf_ok psegsUS m' L' (Some (b, GzReadM.init_bytes f n)) a 0 0).
    { intros b f n a jb Hn BI CI. unfold buf_ok. rewrite (LI f n Hn). split; [exact BI |]. split; [lia |].
      split; [lia |]. exists [], jb.
      pose proof CI as [[WI _] _]. cbn [cells_wf cell_wf] in WI. destruct WI as (LJB & _).
      apply (GzAvailPfU.rw_cells_rebytes m' _ _ _ CI).
      - cbn [cells_wf cell_wf]. split; [reflexivity |]. split; [reflexivity |]. split; [| exact I].
        rewrite LJB. unfold GzReadM.init_bytes. rewrite length_map, length_seq. lia.
      - reflexivity. }
    exists pa, ma, ia', oa', nx, st, jk, hw, ef, rs, fn, 0, no', ao', pad1, pad2, zr1', zr2'.
    split.
    { destruct Hs as (k & Hk & HA & Hn). exists k. change (gz_self g1) with (gz_self g).
      rewrite (HL _ (or_introl eq_refl)). auto. }
    split; [exact CNEW |].
    split; [exact L1 |]. split; [exact L2 |]. split; [exact LZ1 |]. split; [exact LZ2 |].
    split; [exact RG1 |].
    split.
    { destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
      split.
      { destruct Hpb as (k & Hk & HA & Hn). exists k. change (gz_path_blk g1) with (gz_path_blk g).
        change (gz_path g1) with (gz_path g). rewrite (HL _ (EB _ (in_owned_path g))). auto. }
      split.
      { change (gz_path g1) with (gz_path g). destruct Hpb as (k & Hk & HA & Hn).
        apply (DrvAgree.rw_cells_magree psegsUS _ m m' pa _ MG Hpc). intros a Hr2.
        apply (OWN _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { unfold msg_ok in *. change (gz_msg g1) with (gz_msg g). change (gz_err g1) with (gz_err g).
        destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2). split; [exact He|].
        split; [exists k; rewrite (HL _ (EB _ (in_owned_msg g b s Em))); auto|].
        apply (DrvAgree.rw_cells_magree psegsUS _ m m' ma _ MG Hc2). intros a Hr2.
        apply (OWN b k a (in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { intros _.
        assert (IL1 : gz_in_live g1 = (0, 0)) by reflexivity.
        assert (OL1 : gz_out_live g1 = (0, 0)).
        { unfold gz_out_live. change (gz_mode g1) with (gz_mode g). change (gz_have g1) with (gz_have g).
          rewrite MODE, HV. reflexivity. }
        rewrite IL1, OL1. cbn [fst snd].
        assert (W2 : (2 * gz_want g) mod 4294967296 = 2 * gz_want g) by (apply Z.mod_small; lia).
        change (gz_in g1) with (Some (bi, GzReadM.init_bytes fi (gz_want g))).
        change (gz_out g1) with (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296))).
        rewrite W2.
        split; [exact (BUF bi fi (gz_want g) ia' ji ltac:(lia) BIi CIi) |].
        exact (BUF bo fo (2 * gz_want g) oa' jo ltac:(lia) BIo CIo). }
      exact SOK. }
    split.
    { intros HB'. exfalso. unfold gz_bufs in HB'. change (gz_size g1) with (gz_want g) in HB'.
      destruct (Z.eqb_spec (gz_want g) 0) as [E | _]; [lia | cbn in HB'; discriminate HB']. }
    split; [exact Hm |]. exact AP1.
  Qed.

  

  Local Lemma oom_msg_ok : forall (m : mem) (LBs : list block) (sp tp : word) (L : N -> option block) (p : Z) (g : gzst),
    mem_inv psegsUS m ->
    gzrep psegsUS gz_defrep gz_infrep m L p g ->
    (forall b k x, L b = Some k -> blk_addr k <= x < blk_addr k + blk_size k ->
       Mem.ro_addr psegsUS (Z_to_bv 64 x) = false) ->
    GzOpenS.cstr psegsUS str_out m AddrUS.a_gz_look_2 GzReadM.msg_oom
    /\ 0 < AddrUS.a_gz_look_2 /\ Z.of_nat (length GzReadM.msg_oom) <= 40
    /\ exists slack : list byte, GzOpenS.msg_slack psegsUS m AddrUS.a_gz_look_2 GzReadM.msg_oom slack
         /\ GzOpenS.kept_ro psegsUS AddrUS.d_fabsent sched_fp rclientS LBs sp tp AddrUS.a_gz_look_2
              (Z.of_nat (length GzReadM.msg_oom) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x L p g AddrUS.a_gz_look_2
              (Z.of_nat (length GzReadM.msg_oom) + 1 + Z.of_nat (length slack))
         /\ AddrUS.a_gz_look_2 + Z.of_nat (length GzReadM.msg_oom) + 1 + Z.of_nat (length slack) <= 2^47.
  Proof using GZ_STR_OUT_RO0.
    intros m LBs sp tp L p g MI REP HL.
    assert (EM : GzReadM.msg_oom = RoLitU.GzMsg.oom) by reflexivity.
    assert (LS : Z.of_nat (length GzReadM.msg_oom) = 13) by reflexivity.
    assert (IN : In (AddrUS.a_gz_look_2, RoLitU.GzMsg.oom) RoLitU.gz_ro_lits)
      by (unfold RoLitU.gz_ro_lits; repeat (first [left; reflexivity | right])).
    destruct (RoLitU.gz_ro_lits_ok _ _ IN) as (RO & BA & CH).
    rewrite <- EM in RO, BA, CH. rewrite LS in RO.
    split.
    { unfold GzOpenS.cstr, GzCallP.cstr_at. split; [exact (BA m MI) |]. split; [exact CH |].
      rewrite LS. apply GZ_STR_OUT_RO0; [lia |]. intros x Hx. exact (RO x ltac:(lia)). }
    split; [lia |]. split; [rewrite LS; lia |].
    exists []. rewrite LS. cbn [length Z.of_nat].
    split.
    { unfold GzOpenS.msg_slack. rewrite LS. cbn [length Z.of_nat]. split.
      - unfold Mem.bytes_at. cbn [length Z.of_nat]. split; [lia |]. split; [lia |]. intros i Hi. lia.
      - vm_compute. intros H. discriminate H. }
    split.
    { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. exact (RO x ltac:(lia)). }
    split; [| lia].
    intros x Hx EX. pose proof (RO x ltac:(lia)) as R1.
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

   
  Section Look1.
    Variables (p SP lo B : Z) (r1 r8 r9 gp tp : word) (j : list byte) (LB : list block) (g0 : gzst) (m0 : mem) (st0 : PState) (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL0 : list block) (F0 : bvmap 5 word) (fc0 : bv 32) (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 : word) (k : bool * gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (Z * gzst)) (QP : (Z * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop).
    Hypothesis HP0 : 0 < p.
    Hypothesis HP8 : p mod 8 = 0.
    Hypothesis HPB : p + 248 <= ATOP.
    Hypothesis HSPA : ATOP <= SP + -32.
    Hypothesis HSP64 : SP < 2 ^ 64.
    Hypothesis CPRE : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S (GZLOOK_DEPTH_SU - 32) GzReadP.GZLOOK_TICKS_S m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 (SP + -32)) tp fc0 lo B.
    Hypothesis Hrep : GzReadP.rep psegsUS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d0) LBL0) p g0.
    Hypothesis Hheap : gz_in_heap (bmapS (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0).
    Hypothesis Hrh : GzReadM.gz_rhinv g0.
    Hypothesis Hmok : GzReadRun.gz_msgok g0.
    Hypothesis Hwq : GzReadRun.gz_wq g0.
    Hypothesis Hui : GzReadRun.gz_ui g0.
    Hypothesis Hwb : GzReadRun.gz_rdWB g0.
    Hypothesis Hhow : gz_how g0 = LOOK.
    Hypothesis HSZ : gz_size g0 = 0.
    Hypothesis HHV0 : gz_have g0 = 0.
    Hypothesis Hd : GzReadPW2.rd_f2s g0 d0.
    Hypothesis Hx : errno_addr tp mod 4 = 0.
    Hypothesis HFX : (forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a).
    Hypothesis FR0 : rw_cells psegsUS m0 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1].
    Hypothesis HKF :   (forall g' gh, k (false, g') (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((-1, g'), gh)).
    Hypothesis HKL :   (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k (true, g1))).
    Hypothesis HKT : (forall g1 gh, GzReadRunPf.ilt g1 -> 0 < gz_size g1 -> SysState.sys_wf (ZHooksS.gs_sys gh) -> exists b gh2, k (true, g1) (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2) /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh).
    Hypothesis HQ :   (forall (v : Z) (g3 : gzst) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st3 : PState) (m2 m3 : mem) (LBL3 : list block) (F3 : bvmap 5 word) (fc3 : bv 32) (w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word), GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m2 LBL3 fc3 B -> (forall x : word, ~ (SP + -32 <= bv_unsigned x < SP) -> ~ ((gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 (bv_unsigned x) \/ GzReadP.no_buf (bv_unsigned x)) /\ GzCallP.gz_in_blks (LB ++ LBL3) (bv_unsigned x)) -> m3 x = m2 x) -> wmono psegsUS m2 m3 -> mem_inv psegsUS m3 -> stk psegsUS m3 (SP + -32) SP -> GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3 -> GzKeepSeqP.gz_oldkeep d0 d3 -> @GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep _ snd p (v, g3) m3 (bmapS (DState.d_blocks d3) LBL3) -> GzReadPW2.blk_mkeep g0 g3 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d3) LBL3) -> GzReadRun.gz_msgok g3 -> GzReadRun.gz_rdWB g3 -> gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g3 (LB ++ LBL3) -> GzReadPW2.rd_f2s g3 d3 -> QP ((v, g3), d3) st3 (MS (mkR r1 (Z_to_bv 64 SP) gp tp w5 w6 w7 r8 r9 (Z_to_bv 64 v) w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31) F3 (ret_pc r1) fc3 None m3 (seg_rom psegsUS))).
    Hypothesis HK :   (forall (g1 : gzst) (d1 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st1 : PState) (m1 : mem) (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32) (w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),   GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st1 d1 m1 LBL1 fc1 B -> GzCallP.gz_lkeep bmapS d0 d1 LBL0 LBL1 -> GzKeepSeqP.gz_oldkeep d0 d1 -> GzReadPW2.blk_mkeep g0 g1 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d1) LBL1) -> (forall b, In b (gz_blks g1) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) -> incl (gz_blks g0) (gz_blks g1) ->   (forall b k a, In b (gz_blks g1) -> ~ In b (gz_blks g0) -> bmapS (DState.d_blocks d1) LBL1 b = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> ~ GzCallP.gz_in_blks (LB ++ LBL0) a) -> DState.d_alloc_n d0 <= DState.d_alloc_n d1 ->   GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S (GZLOOK_DEPTH_SU - 32) 1 m1 st1 d1 LB LBL1 (Z_to_bv 64 GzLookWalkU.GL_44) (Z_to_bv 64 (SP + -32)) tp fc1 lo B ->   GzReadP.rep psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 -> gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) -> GzReadM.gz_rhinv g1 -> GzReadRun.gz_msgok g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 -> GzReadRun.gz_rdWB g1 -> gz_how g1 = LOOK -> 0 < gz_size g1 -> gz_have g1 = 0 -> gz_pos g1 = gz_pos g0 -> gz_skip g1 = gz_skip g0 -> GzReadPW2.rd_f2s g1 d1 ->   rw_cells psegsUS m1 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] -> implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (true, g1)) d1) st1 QP (MS (mkR w1 (Z_to_bv 64 (SP + -32)) gp tp w5 w6 w7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) w10 w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w28 w29 w30 w31) F1 (Z_to_bv 64 GzLookWalkU.GL_28) fc1 None m1 (seg_rom psegsUS))).
     
    Local Definition Q1 : (bool * gzst) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop :=
      fun r st1 ms1 => (exists kept, GzReadRunPf.rlaW g0 (fst r) kept) ->
        GzKeepSeqP.gz_oldkeep d0 (snd r) -> DState.d_alloc_n (snd r) <= DState.d_alloc_n d0 + 3 ->
        implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (fst r)) (snd r)) st1 QP ms1.
     
    Local Ltac lzp := cbn; clear - HP0; lia.

    

    Local Lemma look1_tail : forall (g : gzst) (m : mem) (st : PState) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
        (LBL : list block) (F : bvmap 5 word) (fc : bv 32)
        (x5 x6 x7 x9 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
      GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
        (Z_to_bv 64 (SP + -32)) tp LB LBL0
        (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st d m LBL fc B ->
      GzCallP.gz_lkeep bmapS d0 d LBL0 LBL ->
      DState.d_sched32 d = DState.d_sched32 d0 -> DState.d_cfg d = DState.d_cfg d0 ->
      DState.d_alloc_n d0 <= DState.d_alloc_n d <= DState.d_alloc_n d0 + 3 ->
      fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d)) -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
      - 2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31 ->
      gzrep psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      (forall b, In b (gz_blks g) -> bmapS (DState.d_blocks d) LBL b = bmapS (DState.d_blocks d0) LBL0 b) ->
      gz_blks g = gz_blks g0 -> gz_fd g = gz_fd g0 ->
      GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> gz_in g = None -> gz_strm g = GzNoStrm ->
      rw_cells psegsUS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                       (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                    (fun g2 => ZIface.sret (false, g2))) d) st Q1
        (MS (mkR (Z_to_bv 64 GzLookWalkU.GL_16c) (Z_to_bv 64 (SP + -32)) gp tp x5 x6 x7 (Z_to_bv 64 p) x9
                 (Z_to_bv 64 p) (Z_to_bv 64 (-4)) (Z_to_bv 64 AddrUS.a_gz_look_2) x13 x14 x15 x16 x17
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
            F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
    Proof using All.
      intros g m st d LBL F fc x5 x6 x7 x9 x13 x14 x15 x16 x17 x28 x29 x30 x31
        CP LK ESC ECF AN RF2 SWd EERR REP IH MK EBL EFD RH MOK EI ES FR.
      pose proof CPRE as CP0.
      destruct CP0 as ((HR & HL0 & ND0 & _ & _ & (_ & ST0 & HLOD & MI0 & _ & _) & _ & _ & HATOP & _)
                       & (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & BUD0 & _ & IDS0)).
      destruct IDS0 as (LT0 & _).
      unfold GzReadP.GZLOOK_TICKS_S in BUD0.
      pose proof Hd as (Hf2 & HSW & HER0).
      assert (TP : tp = Z_to_bv 64 RATPS) by exact (proj1 (proj2 CPRE)).
      assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32) by (apply ulit; pose proof (@ATOP_lo rc); lia).
      pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
      destruct Hrep0 as (pa0 & ma0 & ia0 & oa0 & nx0 & st00 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q10 & q20
                         & z10 & z20 & Hself0 & _).
      pose proof CP as ((MIm & STm & _ & HRm & LRm & RPm & _) & _ & NDm & _).
      pose proof REP as REP'.
      destruct REP' as (pa & ma & ia & oa & nx & st0' & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & z1 & z2
                        & HSg & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAPg).
       
      assert (HLro : forall b k x, bmapS (DState.d_blocks d) LBL b = Some k -> blk_addr k <= x < blk_addr k + blk_size k ->
                     Mem.ro_addr psegsUS (Z_to_bv 64 x) = false).
      { intros b kb x Hk Hxr. apply (GZ_RHEAP_NOT_RO0 st (LB ++ LBL) m x HRm). exists kb. split; [| exact Hxr].
        apply in_or_app. right. exact (BMAP_IN _ _ _ _ Hk). }
       
      assert (CPE : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                      D_gzerr GzOpenS.GZERROR_TICKS m st d LB LBL (Z_to_bv 64 GzLookWalkU.GL_16c)
                      (Z_to_bv 64 (SP + -32)) tp fc lo B).
      { apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                 RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                 (GZLOOK_DEPTH_SU - 32) GzReadP.GZLOOK_TICKS_S D_gzerr GzOpenS.GZERROR_TICKS m0 st0 d0 LB LBL0
                 (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 GzLookWalkU.GL_16c) (Z_to_bv 64 (SP + -32)) tp fc0 lo B
                 (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) st d m LBL fc CPRE CP).
        - intros a [Ha | []]. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap Hself0 Ha).
        - intros i Hi [Hxi | []].
          apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0 (bv_unsigned tp - 48 + i) HR
                   (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap Hself0 Hxi)).
          rewrite TP. lia.
        - clear - HD_GZERR; lia.
        - vm_compute. reflexivity.
        - exact ESC.
        - exact ECF.
        - unfold GzOpenS.GZERROR_TICKS, GzReadP.GZLOOK_TICKS_S. lia.
        - unfold GzOpenS.GZERROR_TICKS, GzReadP.GZLOOK_TICKS_S. lia. }
       
      pose proof (oom_msg_ok m (LB ++ LBL) (Z_to_bv 64 (SP + -32)) tp (bmapS (DState.d_blocks d) LBL) p g MIm REP HLro)
        as HMS.
      pose proof (GzReadRunPf.ilt_of_rhinvE g (conj RH MOK)) as (_ & POg & _).
      eapply (GzErrCallSegU.gz_error_call_segU_next RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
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
      - apply ulit. lia.
      - exact (conj HP0 HP8).
      - vm_compute. reflexivity.
      - unfold gz_s32, ZIface.Z_MEM_ERROR. lia.
      - cbv beta iota. rewrite (ulit AddrUS.a_gz_look_2) by lia. exact HMS.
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
        rewrite (ret_pc_even GzLookWalkU.GL_16c); [| unfold GzLookWalkU.GL_16c; lia | reflexivity].
        apply (GzAvailPfU.avail_implMU _ _ (false, g1) d1 st1 Q1 _); [reflexivity |].
        apply evt_done. unfold Q1. intros _ OKP TB. cbn [fst snd] in OKP, TB |- *.
        apply (GzAvailPfU.avail_implMU _ _ (-1, g1) d1 st1 QP _); [apply HKF |].
        pose proof CP1 as ((MI1 & ST1 & _ & HR1 & LR1 & RP1 & _) & _ & ND1' & _).
        assert (FR1' : rw_cells psegsUS m1 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
          by (replace (SP + -32) with (SP - 32) by lia; exact FR1).
        eapply (GzLookWalkU.gl_16c _ SP lo j r1 r8 r9 m1 F1 fc1);
          [exact MI1 | rewrite USP in ST1; exact ST1 | lia | exact FR1' |].
        intros _. apply evt_done.
        assert (SK1 : stk psegsUS m1 (SP + -32) SP).
        { pose proof (Frame.stk_of_rw_cells psegsUS m1 _ _ FR1') as SK. cbn [cells_size csize Nat.add] in SK.
          replace (SP + -32 + Z.of_nat 32) with SP in SK by lia. exact SK. }
        assert (NDg : List.NoDup (gz_blks g)) by exact (proj1 (NoDup_ListNoDup _) (proj1 IH)).
        assert (ESF : gz_self g = gz_self g0).
        { pose proof (f_equal (@hd_error N) EBL) as E. cbn in E. congruence. }
        pose proof (GZ_RHEAP_NODUP st (LB ++ LBL) m HRm) as NDb. rewrite map_app in NDb.
        pose proof (GZ_RHEAP_NODUP st1 (LB ++ LBL1) m1 HR1) as NDb1. rewrite map_app in NDb1.
        subst g1.
        assert (E3 : gz_error_m g ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) alloc
                     = gz_set_msg GzNoMsg (gz_set_err ZIface.Z_MEM_ERROR g)) by reflexivity.
        apply (HQ (-1) _ d1 st1 m1 m1 LBL1 F1 fc1).
        +  
          eapply cpost_mono; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP CP1) |].
          intros a [H | H]; [exact H | left].
          unfold GzOpenS.gz_error_x in H.
          destruct H as [H | [H | (b & Hb & (b' & k' & Ib' & Lk' & Hk'))]]; [left; lia | left; lia |].
          destruct Ib' as [<- | []].
          unfold gz_msg_freed in Hb. destruct (gz_msg g) as [|bm sm] eqn:Em; [discriminate |].
          destruct (gz_err g =? Z_MEM_ERROR); [discriminate |]. injection Hb as Eb. subst bm.
          assert (Ob : In b (gz_owned g)) by exact (in_owned_msg g b sm Em).
          assert (Bb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Ob).
          right. exists b, k'. split; [rewrite <- EBL; exact Bb |].
          split; [rewrite <- ESF; exact (owned_not_self _ g p b HAPg HSg Ob) |].
          split; [rewrite <- (MK b Bb); exact Lk' | exact Hk'].
        + intros; reflexivity.
        + exact (wmono_refl psegsUS m1).
        + exact MI1.
        + exact SK1.
        + exact (lkeep_trans d0 d d1 LBL0 LBL LBL1 LK LK1 OK1 LT0 ltac:(lia) HL0 LRm (NoDup_app_remove_l _ _ NDb)).
        + exact OKP.
        +  
          split; [split; [exact REP1 |] |].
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
          destruct (HINi b0 Ib0) as (k0 & Lk0 & _).
          assert (LU : ZHooksD.blk_lookup b0 (DState.d_blocks d) = Some (blk_id k0, blk_size k0))
            by exact (GZ_BMAP_LOOKUP _ _ b0 k0 LRm Lk0).
          assert (LU1 : ZHooksD.blk_lookup b0 (DState.d_blocks d1) = Some (blk_id k0, blk_size k0))
            by exact (ELK b0 _ LU NF).
          assert (Ik1 : In k0 LBL1) by exact (LK1 b0 _ k0 LU LU1 Lk0).
          assert (M1 : bmapS (DState.d_blocks d1) LBL1 b0 = Some k0)
            by exact (GZ_BMAP_KEEP _ _ _ _ b0 k0 LRm LR1 (NoDup_app_remove_l _ _ NDb1) Lk0
                        ltac:(rewrite LU, LU1; reflexivity) Ik1).
          rewrite M1, <- (MK b0 Ib0), Lk0. reflexivity.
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

     
    Lemma look1_inner : implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g0) d0) st0 Q1 (MS (mkR r1 (Z_to_bv 64 (SP + -32)) gp tp v5 v6 v7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136)) (Z_to_bv 64 0) v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31) F0 (Z_to_bv 64 GzLookWalkU.GL_24) fc0 None m0 (seg_rom psegsUS)).
    Proof using All.
       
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
      pose proof IL0 as (MO0 & PO0 & AI0 & WN0 & Z00).
      destruct (Z00 HSZ) as (I00 & O00 & N00).
      unfold GzReadP.GZLOOK_TICKS_S in BUD0.
      assert (HPB64 : p + 248 <= 2 ^ 64) by (pose proof (@ATOP_lo rc); lia).
      pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
      destruct Hrep0 as (pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & z1 & z2
                         & Hself & HCL & LQ1 & LQ2 & LZ1 & LZ2 & _ & _ & _ & _ & HAP0).
      assert (CWANT : rw_cells psegsUS m0 (p + 44) [C4 (Z_to_bv 64 (gz_want g0))]) by exact (cells_field m0 p _ 8 HCL).
       
      apply (GzErrorNullU.zliftS_run_eq _
               (fun hk => ZIface.sbind (ZHooksS.gh_malloc hk (gz_want g0))
                            (fun ri => ZIface.sbind (ZHooksS.gh_malloc hk ((2 * gz_want g0) mod 4294967296))
                                         (fun ro => la_cases g0 ri ro hk))));
        [exact (la_split0 g0 _ HSZ) |].
       
      match goal with |- implM _ ?C _ ?Q _ => set (CC := C) end.
      apply (implM_evt psegsUS CC st0 Q1 (fun ms1 => implM psegsUS CC st0 Q1 ms1)); [| intros ms1 Hm; exact Hm].
      eapply (GzLookWalkU.gl_sz0 _ p (gz_want g0) m0 F0 fc0); [exact HP0 | exact HPB64 | lia | exact CWANT |].
      apply evt_done. unfold CC.
       
      eapply (callee_seq_keU psegsUS (fun hk => ZHooksS.gh_malloc hk (gz_want g0))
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
        + exact (cpre_weaken _ _ TMALLOC_STACK_S 1 m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 GzLookWalkU.GL_d0)
                   (Z_to_bv 64 (SP + -32)) tp fc0 lo B CPRE
                   ltac:(clear - HD_MALLOC; lia) ltac:(unfold GzReadP.GZLOOK_TICKS_S; lia) ltac:(vm_compute; reflexivity)).
      -  
        intros ri es1 d1 st1 ms1 gh1 Erun1 Eerr1 Esys1 RW1 EVO1 Ent1 Ean1 Esc1 Ecf1 SW1 OK1 HQ1.
        cbv beta iota in HQ1.
        destruct HQ1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F1 & fc1 & m1
                         & LBL1 & inb & Ems1 & Hcp1 & Hres1).
        subst ms1.
        rewrite (ret_pc_even GzLookWalkU.GL_d0); [| unfold GzLookWalkU.GL_d0; lia | reflexivity].
        assert (TP : tp = Z_to_bv 64 RATPS) by exact (proj1 (proj2 CPRE)).
        assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP + -32) by (apply ulit; pose proof (@ATOP_lo rc); lia).
        assert (SPB : 0 <= SP + -32 /\ SP + -32 <= 2^64) by (pose proof (@ATOP_lo rc); lia).
        pose proof Hcp1 as ((MI1 & ST1 & RX1 & HR1 & LR1 & RP1 & SC1 & EC1 & SR1 & KP1) & XP1 & ND1 & ID1).
        rewrite USP, TP in RP1.
        assert (SELF0 : blk_is (bmapS (DState.d_blocks d0) LBL0) (gz_self g0) p 248) by exact Hself.
        assert (INB0 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL0) a).
        { intros a Ha. exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 (or_introl Ha)). }
        assert (CW1 : rw_cells psegsUS m1 (p + 44) [C4 (Z_to_bv 64 (gz_want g0))]).
        { apply (cells_kept_call (LB ++ LBL0) (SP + -32) (fun _ => False) m0 m1 st0 (p + 44) _ HR RP1); [| exact CWANT].
          intros a Ha. cbn in Ha. split; [apply INB0; lia | intros []]. }
        assert (C48 : rw_cells psegsUS m0 (p + 48) [C8 (Z_to_bv 64 ia)]) by exact (cells_field m0 p _ 9 HCL).
        assert (C48a : rw_cells psegsUS m1 (p + 48) [C8 (Z_to_bv 64 ia)]).
        { apply (cells_kept_call (LB ++ LBL0) (SP + -32) (fun _ => False) m0 m1 st0 (p + 48) _ HR RP1); [| exact C48].
          intros a Ha. cbn in Ha. split; [apply INB0; lia | intros []]. }
         
        assert (INR : 0 <= inb < 2 ^ 64).
        { pose proof (@ATOP_hi rc) as AH. destruct ri as [[bi fi]|]; cbn in Hres1.
          - destruct Hres1 as (_ & k1 & junk1 & EL1 & Ak1 & Sk1 & _ & _).
            assert (IK1 : In k1 (LB ++ LBL1)) by (rewrite EL1; apply in_or_app; right; left; reflexivity).
            pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k1 HR1 IK1) as (B1 & B2 & B3). lia.
          - destruct Hres1 as (-> & _). lia. }
         
        match goal with |- implM _ ?C _ ?Q _ => set (CC1 := C) end.
        apply (implM_evt psegsUS CC1 st1 Q1 (fun ms => implM psegsUS CC1 st1 Q1 ms)); [| intros ms Hm; exact Hm].
        eapply (GzLookWalkU.gl_d0 _ p (gz_want g0) inb (Z_to_bv 64 ia) m1 F1 fc1);
          [exact HP0 | exact HPB64 | lia | exact INR | exact MI1 | exact CW1 | exact C48a |].
        intros m2 MU2 WM2 MI2 C48b.
        apply evt_done. unfold CC1. cbv beta.
         
        cbv beta in Ent1.
        assert (AN1 : DState.d_alloc_n d1 = DState.d_alloc_n d0 + Z.of_nat (GzRunS.gz_ntick es1))
          by (rewrite Ean1; unfold GzRunFacts.gz_tick_end; apply ZLiftFacts.ticks_eq; lia).
         
        assert (INB1 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL1) a).
        { intros a Ha. destruct (INB0 a Ha) as (k0 & Ik0 & Rk0). exists k0. split; [| exact Rk0].
          destruct ri as [[bi fi]|]; cbn in Hres1.
          - destruct Hres1 as (_ & k1 & junk1 & EL1 & _). rewrite EL1.
            apply in_app_or in Ik0. destruct Ik0 as [I | I]; apply in_or_app; [left; exact I | right; right; exact I].
          - destruct Hres1 as (_ & EL1 & _). rewrite EL1. exact Ik0. }
         
        assert (CP2 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                        (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => p + 48 <= a < p + 56) lo m0 st1 d1 m2 LBL1
                        fc1 B).
        { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                    rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                    GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                    _ _ m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 (SP + -32))
                    (Z_to_bv 64 (SP + -32)) tp fc0 fc1 lo B m0 m1 m2 _ _ st1 d1 LBL1 CPRE);
            [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsUS m0) | exact Hcp1 | | exact WM2
            | exact MI2 | | intros a [] ].
          - intros x _ Hn. apply MU2. cbn [Frame.outside]. split; [| exact I]. intros Hxw. apply Hn.
            split; [lia | apply INB1; lia].
          - rewrite USP. exact (stk_empty _ _ (proj1 SPB) (proj2 SPB)). }
         
        assert (CPRE2 : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                          TMALLOC_STACK_S 1 m2 st1 d1 LB LBL1 (Z_to_bv 64 GzLookWalkU.GL_e4) (Z_to_bv 64 (SP + -32)) tp
                          fc1 lo B).
        { apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                   RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                   (GZLOOK_DEPTH_SU - 32) GzReadP.GZLOOK_TICKS_S TMALLOC_STACK_S 1 m0 st0 d0 LB LBL0
                   (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 GzLookWalkU.GL_e4) (Z_to_bv 64 (SP + -32)) tp fc0 lo B
                   (fun a => p + 48 <= a < p + 56) st1 d1 m2 LBL1 fc1 CPRE CP2).
          - intros a Ha. apply (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0). left. cbv beta in Ha. lia.
          - intros i Hi Hxi.
            assert (IB : GzCallP.gz_in_blks (LB ++ LBL0) (bv_unsigned tp - 48 + i)).
            { apply (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0). left. cbv beta in Hxi. lia. }
            apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0 (bv_unsigned tp - 48 + i) HR IB).
            rewrite TP. lia.
          - clear - HD_MALLOC; lia.
          - vm_compute. reflexivity.
          - exact Esc1.
          - exact Ecf1.
          - lia.
          - lia. }
         
        assert (W2 : (2 * gz_want g0) mod 4294967296 = 2 * gz_want g0) by (apply Z.mod_small; lia).
        eapply (callee_seq_keU psegsUS (fun hk => ZHooksS.gh_malloc hk ((2 * gz_want g0) mod 4294967296))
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
          destruct HQ2 as (u0 & u1 & u2 & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3 & u4 & u5 & u6 & F2 & fc2 & m3
                           & LBL2 & outb & Ems2 & Hcp2 & Hres2).
          subst ms2.
          rewrite (ret_pc_even GzLookWalkU.GL_e4); [| unfold GzLookWalkU.GL_e4; lia | reflexivity].
          pose proof Hcp2 as ((MI3 & ST3 & RX3 & HR3 & LR3 & RP3 & SC3 & EC3 & SR3 & KP3) & XP3 & ND3 & ID3).
          rewrite USP, TP in RP3.
          cbv beta in Ent2.
          assert (AN2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick es2))
            by (rewrite Ean2; unfold GzRunFacts.gz_tick_end; apply ZLiftFacts.ticks_eq; lia).
          pose proof CP2 as ((_ & _ & _ & HR2m & _) & _).
           
          assert (C48c : rw_cells psegsUS m3 (p + 48) [C8 (Z_to_bv 64 inb)]).
          { apply (cells_kept_call (LB ++ LBL1) (SP + -32) (fun _ => False) m2 m3 st1 (p + 48) _ HR2m RP3); [| exact C48b].
            intros a Ha. cbn in Ha. split; [apply INB1; lia | intros []]. }
          assert (C56a : rw_cells psegsUS m0 (p + 56) [C8 (Z_to_bv 64 oa)]) by exact (cells_field m0 p _ 10 HCL).
          assert (C56b : rw_cells psegsUS m1 (p + 56) [C8 (Z_to_bv 64 oa)]).
          { apply (cells_kept_call (LB ++ LBL0) (SP + -32) (fun _ => False) m0 m1 st0 (p + 56) _ HR RP1); [| exact C56a].
            intros a Ha. cbn in Ha. split; [apply INB0; lia | intros []]. }
          assert (C56c : rw_cells psegsUS m2 (p + 56) [C8 (Z_to_bv 64 oa)])
            by exact (cells_munch_above m1 m2 (p + 56) _ (p + 48) (p + 56) C56b MU2 WM2 ltac:(lia)).
          assert (C56d : rw_cells psegsUS m3 (p + 56) [C8 (Z_to_bv 64 oa)]).
          { apply (cells_kept_call (LB ++ LBL1) (SP + -32) (fun _ => False) m2 m3 st1 (p + 56) _ HR2m RP3); [| exact C56c].
            intros a Ha. cbn in Ha. split; [apply INB1; lia | intros []]. }
           
          assert (ONR : 0 <= outb < 2 ^ 64).
          { pose proof (@ATOP_hi rc) as AH. destruct ro as [[bo fo]|]; cbn in Hres2.
            - destruct Hres2 as (_ & k2 & junk2 & EL2 & Ak2 & Sk2 & _ & _).
              assert (IK2 : In k2 (LB ++ LBL2)) by (rewrite EL2; apply in_or_app; right; left; reflexivity).
              pose proof (GZ_RHEAP_BELOW st2 (LB ++ LBL2) m3 k2 HR3 IK2) as (B1 & B2 & B3). lia.
            - destruct Hres2 as (-> & _). lia. }
           
          assert (CP3 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                          (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => p + 48 <= a < p + 56) lo m0 st2 d2 m3 LBL2
                          fc2 B).
          { eapply cpost_mono; [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 Hcp2) |].
            intros a [H | []]; exact H. }
           
          assert (HFX' : forall a, SP + -32 <= a < SP -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a)
            by (rewrite <- TP; exact HFX).
          pose proof Hrh as (MODE0 & _ & _ & _ & _ & AIR0 & _).
          assert (AIZ : gz_avail_in g0 = 0) by lia.
          assert (NL0 : gz_next_live g0 = false)
            by (unfold gz_next_live, gz_rd; rewrite MODE0, HHV0; reflexivity).
          assert (INCL1 : forall k, In k (LB ++ LBL0) -> In k (LB ++ LBL1)).
          { intros k0 Ik0. destruct ri as [[bi fi]|]; cbn in Hres1.
            - destruct Hres1 as (_ & k1 & junk1 & EL1 & _). rewrite EL1.
              apply in_app_or in Ik0. destruct Ik0 as [I | I]; apply in_or_app; [left; exact I | right; right; exact I].
            - destruct Hres1 as (_ & EL1 & _). rewrite EL1. exact Ik0. }
          assert (INCL2 : forall k, In k (LB ++ LBL1) -> In k (LB ++ LBL2)).
          { intros k0 Ik0. destruct ro as [[bo fo]|]; cbn in Hres2.
            - destruct Hres2 as (_ & k2 & junk2 & EL2 & _). rewrite EL2.
              apply in_app_or in Ik0. destruct Ik0 as [I | I]; apply in_or_app; [left; exact I | right; right; exact I].
            - destruct Hres2 as (_ & EL2 & _). rewrite EL2. exact Ik0. }
          assert (INB2 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL2) a).
          { intros a Ha. destruct (INB1 a Ha) as (k0 & Ik0 & Rk0). exists k0. exact (conj (INCL2 k0 Ik0) Rk0). }
          set (P := fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a /\ ~ (p + 48 <= a < p + 64)).
          assert (PIN : forall a, P a -> GzCallP.gz_in_blks (LB ++ LBL0) a).
          { intros a (Ha & _). exact (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0 Ha). }
          assert (INBL : forall LBx, (forall k, In k (LB ++ LBL0) -> In k LBx) -> forall a, P a -> GzCallP.gz_in_blks LBx a).
          { intros LBx HX a Ha. destruct (PIN a Ha) as (k0 & Ik0 & Rk0). exists k0. exact (conj (HX k0 Ik0) Rk0). }
          assert (MG3 : DrvAgree.magree psegsUS P m0 m3).
          { apply (DrvAgree.magree_trans psegsUS P m0 m1 m3).
            { apply (magree_call (LB ++ LBL0) (SP + -32) (fun _ => False) P m0 m1 st0 HR RP1).
              intros a Ha. split; [exact (PIN a Ha) | intros []]. }
            apply (DrvAgree.magree_trans psegsUS P m1 m2 m3).
            { apply (mg_weak _ P m1 m2 (DrvAgree.magree_of_munch psegsUS _ m1 m2 MU2 WM2)).
              intros a (_ & Ha). cbn [Frame.outside]. split; [lia | exact I]. }
            apply (magree_call (LB ++ LBL1) (SP + -32) (fun _ => False) P m2 m3 st1 HR2m RP3).
            intros a Ha. split; [exact (INBL _ INCL1 a Ha) | intros []]. }
          assert (FR3 : rw_cells psegsUS m3 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
          { assert (FR1 : rw_cells psegsUS m1 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
            { refine (frame_kept LB LBL0 SP _ m0 m1 [CB 8 j; C8 r9; C8 r8; C8 r1] st0 HR HSPA ltac:(lia) RP1 _ eq_refl FR0).
              intros a Ha [[] | Hxs]. exact (HFX' a Ha Hxs). }
            assert (FR2 : rw_cells psegsUS m2 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
              by exact (cells_munch_above m1 m2 (SP + -32) _ (p + 48) (p + 56) FR1 MU2 WM2 ltac:(lia)).
            refine (frame_kept LB LBL1 SP _ m2 m3 [CB 8 j; C8 r9; C8 r8; C8 r1] st1 HR2m HSPA ltac:(lia) RP3 _ eq_refl FR2).
            intros a Ha [[] | Hxs]. exact (HFX' a Ha Hxs). }
          destruct ri as [[bi fi]|].
          { destruct ro as [[bo fo]|].
            -  
              cbn [GzMallocCalleeS.malloc_res] in Hres1, Hres2.
              destruct Hres1 as (Ebi & k1 & junk1 & EL1 & Ak1 & Sk1 & ED1 & CJ1).
              destruct Hres2 as (Ebo & k2 & junk2 & EL2 & Ak2 & Sk2 & ED2 & CJ2).
              assert (EB1 : DState.d_blocks d1 = (bi, (blk_id k1, gz_want g0)) :: DState.d_blocks d0)
                by (rewrite ED1; reflexivity).
              assert (EB2 : DState.d_blocks d2 = (bo, (blk_id k2, (2 * gz_want g0) mod 4294967296)) :: DState.d_blocks d1)
                by (rewrite ED2; reflexivity).
              assert (IK1 : In k1 (LB ++ LBL1)) by (rewrite EL1; apply in_or_app; right; left; reflexivity).
              assert (IK2 : In k2 (LB ++ LBL2)) by (rewrite EL2; apply in_or_app; right; left; reflexivity).
              assert (K1B : 0 < blk_addr k1 /\ blk_addr k1 + blk_size k1 <= ATOP).
              { pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k1 HR1 IK1) as (B1 & B2 & B3).
                pose proof (GZ_RHEAP_POS st1 (LB ++ LBL1) m1 k1 HR1 IK1). lia. }
              assert (K2B : 0 < blk_addr k2 /\ blk_addr k2 + blk_size k2 <= ATOP).
              { pose proof (GZ_RHEAP_BELOW st2 (LB ++ LBL2) m3 k2 HR3 IK2) as (B1 & B2 & B3).
                pose proof (GZ_RHEAP_POS st2 (LB ++ LBL2) m3 k2 HR3 IK2). lia. }
               
              assert (MGS3 : forall A cs, rw_cells psegsUS m0 A cs -> p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 ->
                               (A + Z.of_nat (cells_size cs) <= p + 48 \/ p + 64 <= A) -> rw_cells psegsUS m3 A cs).
              { intros A cs C HA1 HA2 HA3. apply (DrvAgree.rw_cells_magree psegsUS P m0 m3 A cs MG3 C).
                intros a Ha. split; [left |]; clear - Ha HA1 HA2 HA3; lia. }
              set (CS0 := gz_cells g0 pa ma ia oa nx stz jk hw ef rs fn ni no ao q1 q2 z1 z2) in *.
              assert (C40 : rw_cells psegsUS m3 (p + 40) [C4 (Z_to_bv 64 (gz_size g0))])
                by (apply (MGS3 (p + 40)); [exact (cells_field m0 p _ 7 HCL) | lia | cbn; lia | cbn; lia]).
              assert (C44 : rw_cells psegsUS m3 (p + 44) [C4 (Z_to_bv 64 (gz_want g0))])
                by (apply (MGS3 (p + 44)); [exact CWANT | lia | cbn; lia | cbn; lia]).
              assert (C136 : rw_cells psegsUS m3 (p + 136) (firstn 1 (skipn 26 CS0)))
                by (apply (MGS3 (p + 136)); [exact (cells_field m0 p _ 26 HCL) | lia | subst CS0; cbn; lia |
                                             subst CS0; cbn; lia]).
              assert (C144 : rw_cells psegsUS m3 (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g0))])
                by (apply (MGS3 (p + 144)); [exact (cells_field m0 p _ 27 HCL) | lia | cbn; lia | cbn; lia]).
              assert (C148 : rw_cells psegsUS m3 (p + 148) (skipn 28 CS0))
                by (apply (MGS3 (p + 148)); [exact (cells_piece m0 p _ 28 4 HCL) | lia | subst CS0; cbn; lia |
                                             subst CS0; cbn; lia]).
              assert (E31 : skipn 28 CS0 = firstn 3 (skipn 28 CS0) ++ [CB 76 z2]) by (subst CS0; reflexivity).
              rewrite E31 in C148.
              destruct (GzAvailPfU.rw_cells_split2 m3 _ _ _ C148) as [C148a C172].
              replace (p + 148 + Z.of_nat (cells_size (firstn 3 (skipn 28 CS0)))) with (p + 172) in C172
                by (subst CS0; cbn; lia).
              pose proof (cb76_cut m3 (p + 172) z2 LZ2 C172) as C172c.
              destruct (GzAvailPfU.rw_cells_split2 m3 _ [CB 28 (firstn 28 z2)] _ C172c) as [C172a C200r].
              cbn [cells_size csize] in C200r.
              destruct (GzAvailPfU.rw_cells_split2 m3 _ [CB 8 (firstn 8 (skipn 28 z2))] _ C200r) as [C200b C208r].
              cbn [cells_size csize] in C208r.
              destruct (GzAvailPfU.rw_cells_split2 m3 _ [CB 8 (firstn 8 (skipn 36 z2))] _ C208r) as [C208b C216r].
              cbn [cells_size csize] in C216r.
              destruct (GzAvailPfU.rw_cells_split2 m3 _ [CB 8 (firstn 8 (skipn 44 z2))] _ C216r) as [C216b C224].
              cbn [cells_size csize] in C224.
              assert (L8 : forall n, (n + 8 <= 76)%nat -> length (firstn 8 (skipn n z2)) = 8%nat).
              { intros n Hn. rewrite length_firstn, length_skipn, LZ2. clear - Hn. lia. }
              pose proof (cb8_c8 m3 _ _ (L8 28%nat ltac:(lia)) C200b) as C200.
              pose proof (cb8_c8 m3 _ _ (L8 36%nat ltac:(lia)) C208b) as C208.
              pose proof (cb8_c8 m3 _ _ (L8 44%nat ltac:(lia)) C216b) as C216.
              replace (p + 172 + Z.of_nat (28 + 0)) with (p + 200) in C200 by lia.
              replace (p + 172 + Z.of_nat (28 + 0) + Z.of_nat (8 + 0)) with (p + 208) in C208 by lia.
              replace (p + 172 + Z.of_nat (28 + 0) + Z.of_nat (8 + 0) + Z.of_nat (8 + 0)) with (p + 216) in C216 by lia.
               
              unfold la_cases. cbv beta iota zeta.
              pose (KI := fun r (hk : ZHooksS.gzhooks ZHooksS.zgS) =>
                            let '(ost, zr) := r in
                            match ost with
                            | Some st => ZIface.sret (true, gz_set_strm (GzInf (ZIface.zr_strm zr) st) (la_g1 g0 bi fi bo fo))
                            | None =>
                                ZIface.sbind (ZHooksS.gh_free hk bo) (fun _ =>
                                ZIface.sbind (ZHooksS.gh_free hk bi) (fun _ =>
                                ZIface.sbind (GzErrorS.gz_error_h hk (gz_set_size 0 (gz_set_out None (gz_set_in None
                                                (la_g1 g0 bi fi bo fo)))) ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                  (fun g2 => ZIface.sret (false, g2))))
                            end).
              apply (GzErrorNullU.zliftS_run_eq _
                       (fun hk => ZIface.sbind (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk)
                                                  (ZIface.mkZCall [] 0 ZIface.zstrm0) 31) (fun r => KI r hk)));
                [reflexivity |].
               
              match goal with |- implM _ ?C _ ?Q _ => set (CI := C) end.
              apply (implM_evt psegsUS CI st2 Q1 (fun ms => implM psegsUS CI st2 Q1 ms)); [| intros ms Hm; exact Hm].
              eapply (gl_e4okG _ p (gz_want g0) inb outb _ (Z_to_bv 64 oa) _ _ _ _ _ m3 F2 fc2);
                [exact HP0 | exact HPB64 | lia | lia | lia | exact MI3 | exact C44 | exact C48c | exact C56d | exact C136
                | exact C144 | exact C200 | exact C208 | exact C40 | exact C216 |].
              intros m4 MU4 WM4 MI4 C56e C136e C144e C200e C208e C40e C216e.
              apply evt_done. unfold CI.
               
              assert (CP4 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                              (Z_to_bv 64 (SP + -32)) tp LB LBL0
                              (fun a => p + 40 <= a < p + 44 \/ p + 48 <= a < p + 64 \/ p + 136 <= a < p + 148
                                        \/ p + 200 <= a < p + 224) lo m0 st2 d2 m4 LBL2 fc2 B).
              { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                          rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                          GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                          _ _ m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 (SP + -32))
                          (Z_to_bv 64 (SP + -32)) tp fc0 fc2 lo B m0 m3 m4 _ _ st2 d2 LBL2 CPRE);
                  [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsUS m0) | exact CP3 | | exact WM4
                  | exact MI4 | | intros a Ha; left; cbv beta in Ha |- *; lia ].
                - intros x _ Hn.
                  assert (NX : ~ (p + 40 <= bv_unsigned x < p + 44 \/ p + 48 <= bv_unsigned x < p + 64
                                  \/ p + 136 <= bv_unsigned x < p + 148 \/ p + 200 <= bv_unsigned x < p + 224)).
                  { intros HX. apply Hn. split; [exact HX | apply INB2; clear - HX; lia]. }
                  apply MU4. cbn [Frame.outside]. clear - NX. repeat split; intros Hxw; apply NX; lia.
                - rewrite USP. exact (stk_empty _ _ (proj1 SPB) (proj2 SPB)). }
               
              assert (CPREI : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                                IINIT2_STACK_S IINIT2_TICKS_S m4 st2 d2 LB LBL2 (Z_to_bv 64 GzLookWalkU.GL_128)
                                (Z_to_bv 64 (SP + -32)) tp fc2 lo B).
              { apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                         (GZLOOK_DEPTH_SU - 32) GzReadP.GZLOOK_TICKS_S IINIT2_STACK_S IINIT2_TICKS_S m0 st0 d0 LB LBL0
                         (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 GzLookWalkU.GL_128) (Z_to_bv 64 (SP + -32)) tp fc0 lo B
                         (fun a => p + 40 <= a < p + 44 \/ p + 48 <= a < p + 64 \/ p + 136 <= a < p + 148
                                   \/ p + 200 <= a < p + 224) st2 d2 m4 LBL2 fc2 CPRE CP4).
                - intros a Ha. apply (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0). left. cbv beta in Ha. clear - Ha. lia.
                - intros i Hi Hxi.
                  assert (IB : GzCallP.gz_in_blks (LB ++ LBL0) (bv_unsigned tp - 48 + i)).
                  { apply (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0). left. cbv beta in Hxi. clear - Hxi. lia. }
                  apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0 (bv_unsigned tp - 48 + i) HR IB). rewrite TP. first [clear - Hi; lia | lia].
                - clear - HD_IINIT2; lia.
                - vm_compute. reflexivity.
                - congruence.
                - congruence.
                - first [clear - AN0 AN1 AN2 BUD0 Ent1 Ent2 HT_IINIT2; lia | lia].
                - first [clear - AN0 AN1 AN2 BUD0 Ent1 Ent2 HT_IINIT2; lia | lia]. }
               
              pose proof (DrvAgree.magree_of_munch psegsUS _ m3 m4 MU4 WM4) as MGU4.
              assert (J52 : rw_cells psegsUS m4 (p + 148)
                              [CB 52 (cells_bytes (firstn 3 (skipn 28 CS0) ++ [CB 28 (firstn 28 z2)]))]).
              { assert (C148m : rw_cells psegsUS m4 (p + 148) (firstn 3 (skipn 28 CS0) ++ [CB 28 (firstn 28 z2)])).
                { apply (join_at _ _ (p + 172) _ _); [| subst CS0; cbn; lia |].
                  - apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ MGU4 C148a). intros a Ha. subst CS0.
                    cbn in Ha |- *. clear - Ha. repeat split; lia.
                  - apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ MGU4 C172a). intros a Ha.
                    cbn in Ha |- *. clear - Ha. repeat split; lia. }
                apply (GzAvailPfU.rw_cells_rebytes m4 _ _ _ C148m);
                  [| cbn [cells_bytes cbytes]; rewrite app_nil_r; reflexivity].
                cbn [cells_wf cell_wf]. split; [| exact I].
                destruct C148m as [[W _] _]. rewrite (cells_bytes_length _ W). subst CS0. reflexivity. }
              assert (C224m : rw_cells psegsUS m4 (p + 224) [CB 24 (skipn 52 z2)]).
              { replace (p + 172 + Z.of_nat (28 + 0) + Z.of_nat (8 + 0) + Z.of_nat (8 + 0) + Z.of_nat (8 + 0))
                  with (p + 224) in C224 by lia.
                apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ MGU4 C224). intros a Ha.
                cbn in Ha |- *. clear - Ha. repeat split; lia. }
              assert (ZLAY : rw_cells psegsUS m4 (p + 136)
                               [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                                CB 52 (cells_bytes (firstn 3 (skipn 28 CS0) ++ [CB 28 (firstn 28 z2)]));
                                C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 (skipn 52 z2)]).
              { refine (join_at _ _ (p + 144) [C8 (Z_to_bv 64 0)] _ C136e ltac:(cbn; lia) _).
                refine (join_at _ _ (p + 148) [C4 (Z_to_bv 64 0)] _ C144e ltac:(cbn; lia) _).
                refine (join_at _ _ (p + 200) [CB 52 _] _ J52 ltac:(cbn; lia) _).
                refine (join_at _ _ (p + 208) [C8 (Z_to_bv 64 0)] _ C200e ltac:(cbn; lia) _).
                refine (join_at _ _ (p + 216) [C8 (Z_to_bv 64 0)] _ C208e ltac:(cbn; lia) _).
                exact (join_at _ _ (p + 224) [C8 (Z_to_bv 64 0)] _ C216e ltac:(cbn; lia) C224m). }
              assert (SIL : GzReadCalleeS.strm_in_listed bmapS d2 LBL2 (p + 136) []).
              { destruct SELF0 as (ks & Eks & Aks & Sks). exists ks.
                split; [rewrite EL2, EL1; right; right; exact (BMAP_IN _ _ _ _ Eks) |].
                unfold GzReadCalleeS.ZSTRM_SIZE_R. split; [clear - Aks Sks; lia |]. split; [clear - Aks Sks; lia | intros b []]. }
               
              eapply (callee_seq_keU psegsUS
                        (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk)
                                     (ZIface.mkZCall [] 0 ZIface.zstrm0) 31)
                        KI (fun _ => 1) 1 1 [] (GzReadRunPf.rinit []) d2 st2 _ Q1 _
                        (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (GzReadRunPf.init2_runL ZHooksD.G0 _ _ []))
                        ltac:(intros a; lia)).
              { intros [[st|] zr]; unfold KI; cbv beta iota; apply GzReadLfrS.lfr_of_lf;
                  repeat first [ apply GzReadLfrS.error_h_lf | apply GzReadLfrS.lf_free | apply GzReadLfrS.lf_ret
                               | apply GzReadLfrS.lf_bind | intros ]. }
              { intros [[st|] zr] kept gh _ SWg; unfold KI; cbv beta iota.
                - destruct (tot_ret (true, gz_set_strm (GzInf (ZIface.zr_strm zr) st) (la_g1 g0 bi fi bo fo)) gh SWg)
                    as (b & gh3 & E & S3 & C3 & _).
                  exists b, gh3. exact (conj E (conj S3 C3)).
                - assert (TX : tot (ZIface.sbind (ZHooksS.gh_free (ZHooksS.hooksS ZHooksD.G0) bo) (fun _ =>
                                 ZIface.sbind (ZHooksS.gh_free (ZHooksS.hooksS ZHooksD.G0) bi) (fun _ =>
                                 ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)
                                                 (gz_set_size 0 (gz_set_out None (gz_set_in None (la_g1 g0 bi fi bo fo))))
                                                 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                   (fun g2 => ZIface.sret (false, g2)))))).
                  { apply tot_bind; [apply tot_free | intros _]. apply tot_bind; [apply tot_free | intros _].
                    apply tot_bind; [| intros g2; apply tot_ret].
                    apply tot_error_mem. unfold GzReadRun.gz_msgok in *. cbn. exact MO0. }
                  destruct (TX gh SWg) as (b & gh3 & E & S3 & C3 & _). exists b, gh3. exact (conj E (conj S3 C3)). }
              { exact SW2. }
              { constructor. }
              { intros x []. }
              { exact ND3. }
              { exact (proj1 ID3). }
              { first [clear - AN0 AN1 AN2 Ent1 Ent2 BUD0; lia | lia]. }
              { first [clear - AN0 AN1 AN2 Ent1 Ent2 BUD0; lia | lia]. }
              {  
                eapply HIINIT2; [apply ulit; lia | vm_compute; reflexivity | apply ulit; lia | vm_compute; reflexivity
                                | exact ZLAY | | exact SIL | exact CPREI].
                replace (p + 136) with (p + 17 * 8) by lia. rewrite Z_mod_plus_full. exact HP8. }
               
              intros [ost zr] es3 d3 st3 ms3 gh3 Erun3 Eerr3 Esys3 RW3 EVO3 Ent3 Ean3 Esc3 Ecf3 SW3 OK3 HQ3.
              unfold GzReadCalleeS.callee_postR in HQ3. cbv beta iota in HQ3.
              destruct HQ3 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & F3 & fc3 & m5
                               & LBL3 & Ems3 & Hcpi & RI).
              subst ms3.
              rewrite (ret_pc_even GzLookWalkU.GL_128); [| unfold GzLookWalkU.GL_128; lia | reflexivity].
              destruct RI as (GI & GP & RCR & RIx).
               
              destruct GP as (GND & GAL & GGR & GLK & GLL & GBK & GSC & GCF).
              pose proof Hcpi as ((MI5 & ST5 & _ & HR5 & LR5 & RP5 & _) & _ & ND5 & ID5).
              rewrite USP, TP in RP5.
              pose proof CPREI as ((HR4 & LR4 & _) & _).
               
              assert (MB1 : bmapS (DState.d_blocks d1) LBL1 bi = Some k1) by (rewrite EB1, EL1; apply GZ_BMAP_HEAD0).
              assert (MB2 : bmapS (DState.d_blocks d2) LBL2 bo = Some k2) by (rewrite EB2, EL2; apply GZ_BMAP_HEAD0).
              assert (HR3' : RHEAP st2 (LB ++ k2 :: LBL1) m3) by (rewrite <- EL2; exact HR3).
              assert (HR1' : RHEAP st1 (LB ++ k1 :: LBL0) m1) by (rewrite <- EL1; exact HR1).
              assert (NBIO : bi <> bo).
              { intros E. pose proof (proj1 ID1) as LT1. rewrite Forall_forall in LT1.
                assert (Hm : In (bi, (blk_id k1, gz_want g0)) (DState.d_blocks d1)) by (rewrite EB1; left; reflexivity).
                pose proof (LT1 _ Hm) as H. cbn [fst] in H. rewrite E, Ebo in H. rewrite Z2N.id in H by (first [clear - AN0 AN1; lia | lia]). clear - H. lia. }
              assert (LU2bi : ZHooksD.blk_lookup bi (DState.d_blocks d2) = ZHooksD.blk_lookup bi (DState.d_blocks d1)).
              { rewrite EB2. cbn [ZHooksD.blk_lookup].
                destruct (N.eqb_spec bo bi) as [E | _]; [exfalso; exact (NBIO (eq_sym E)) | reflexivity]. }
              pose proof (GZ_RHEAP_NODUP st2 _ m3 HR3) as NDb2. rewrite map_app in NDb2.
              assert (MB12 : bmapS (DState.d_blocks d2) LBL2 bi = Some k1).
              { apply (GZ_BMAP_KEEP _ _ _ _ bi k1 LR1 LR3 (NoDup_app_remove_l _ _ NDb2) MB1 LU2bi).
                rewrite EL2. right. exact (BMAP_IN _ _ _ _ MB1). }
              assert (ESD2 : DslZlibS.zt_sys (DState.d_t d2) = DslZlibS.zt_sys (DState.d_t d0))
                by (transitivity (DslZlibS.zt_sys (DState.d_t d1)); [rewrite ED2; reflexivity | rewrite ED1; reflexivity]).
              assert (EED2 : DslZlibS.zt_errno (DState.d_t d2) = DslZlibS.zt_errno (DState.d_t d0))
                by (transitivity (DslZlibS.zt_errno (DState.d_t d1)); [rewrite ED2; reflexivity | rewrite ED1; reflexivity]).
              assert (RF23 : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d3))).
              { assert (RFd2 : fb_ok (gz_fd g0) (ZHooksS.gs_sys (ZHooksS.gs0 d2))).
                { cbn [ZHooksS.gs0 ZHooksS.gs_sys]. unfold fb_ok. rewrite ESD2. exact Hf2. }
                rewrite Esys3. exact (init2_fk (gz_fd g0) ZHooksD.G0 _ _ (ZHooksS.gs0 d2) _ gh3 RFd2 Erun3). }
              assert (ER3 : - 2^31 <= DslZlibS.zt_errno (DState.d_t d3) < 2^31).
              { assert (ERd2 : GzRdErrno.erange (ZHooksS.gs_errno (ZHooksS.gs0 d2))).
                { cbn [ZHooksS.gs0 ZHooksS.gs_errno]. unfold GzRdErrno.erange. rewrite EED2. exact HER0. }
                rewrite Eerr3. exact (GzRdErrno.init2_ek ZHooksD.G0 _ _ (ZHooksS.gs0 d2) _ gh3 ERd2 Erun3). }
               
              assert (FR4 : rw_cells psegsUS m4 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
              { apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ MGU4 FR3). intros a Ha. cbn in Ha |- *.
                clear - Ha HPB HSPA. repeat split; lia. }
              assert (KP45 : forall A cs, rw_cells psegsUS m4 A cs -> p <= A -> A + Z.of_nat (cells_size cs) <= p + 148 ->
                               rw_cells psegsUS m5 A cs).
              { intros A cs C HA1 HA2.
                apply (cells_kept_call (LB ++ LBL2) (SP + -32) _ m4 m5 st2 A cs HR4 RP5); [| exact C].
                intros a Ha. split; [apply INB2; clear - Ha HA1 HA2; lia |]. unfold GzReadCalleeS.ZSTRM_SIZE_R.
                clear - Ha HA2; lia. }
              assert (C48m4 : rw_cells psegsUS m4 (p + 48) [C8 (Z_to_bv 64 inb)]).
              { apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ MGU4 C48c). intros a Ha. cbn in Ha |- *.
                clear - Ha. repeat split; lia. }
              assert (C56m5 := KP45 _ _ C56e ltac:(lzp) ltac:(lzp)).
              assert (C48m5 := KP45 _ _ C48m4 ltac:(lzp) ltac:(lzp)).
              assert (C40m5 := KP45 _ _ C40e ltac:(lzp) ltac:(lzp)).
              assert (C136m5 := KP45 _ _ C136e ltac:(lzp) ltac:(lzp)).
              assert (C144m5 := KP45 _ _ C144e ltac:(lzp) ltac:(lzp)).
              assert (FR5 : rw_cells psegsUS m5 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
              { refine (frame_kept LB LBL2 SP _ m4 m5 [CB 8 j; C8 r9; C8 r8; C8 r1] st2 HR4 HSPA ltac:(lia) RP5 _ eq_refl
                          FR4).
                intros a Ha [Hw | Hxs]; [| exact (HFX' a Ha Hxs)]. unfold GzReadCalleeS.ZSTRM_SIZE_R in Hw. clear - Ha Hw HPB HSPA. lia. }
               
              assert (INCL3 : forall kq, In kq (LB ++ LBL2) -> In kq (LB ++ LBL3)).
              { intros kq Ik. apply in_app_or in Ik. destruct Ik as [I | I]; apply in_or_app; [left; exact I | right].
                exact (GLL kq I). }
              assert (INCL03 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL3))
                by (intros kq Ik; exact (INCL3 kq (INCL2 kq (INCL1 kq Ik)))).
              assert (MKX : forall b kq, bmapS (DState.d_blocks d0) LBL0 b = Some kq ->
                              bmapS (DState.d_blocks d3) LBL3 b = Some kq /\ b <> bi /\ b <> bo).
              { intros b kq Lk.
                assert (LU0 : ZHooksD.blk_lookup b (DState.d_blocks d0) = Some (blk_id kq, blk_size kq))
                  by exact (GZ_BMAP_LOOKUP _ _ b kq HL0 Lk).
                assert (NBi : b <> bi).
                { intros ->. pose proof (GzKeepSeqP.lookup_some_mem_k _ bi _ LU0) as Hm.
                  pose proof LT0 as LT0'. rewrite Forall_forall in LT0'. pose proof (LT0' _ Hm) as H. cbn in H.
                  rewrite Ebi in H. rewrite Z2N.id in H by (first [clear - AN0; lia | lia]). clear - H. lia. }
                assert (LU1 : ZHooksD.blk_lookup b (DState.d_blocks d1) = ZHooksD.blk_lookup b (DState.d_blocks d0)).
                { rewrite EB1. cbn [ZHooksD.blk_lookup].
                  destruct (N.eqb_spec bi b) as [E | _]; [exfalso; exact (NBi (eq_sym E)) | reflexivity]. }
                assert (NBo : b <> bo).
                { intros ->. rewrite LU0 in LU1. pose proof (GzKeepSeqP.lookup_some_mem_k _ bo _ LU1) as Hm.
                  pose proof (proj1 ID1) as LT1. rewrite Forall_forall in LT1. pose proof (LT1 _ Hm) as H. cbn in H.
                  rewrite Ebo in H. rewrite Z2N.id in H by (first [clear - AN0 AN1; lia | lia]). clear - H. lia. }
                assert (LU2 : ZHooksD.blk_lookup b (DState.d_blocks d2) = ZHooksD.blk_lookup b (DState.d_blocks d1)).
                { rewrite EB2. cbn [ZHooksD.blk_lookup].
                  destruct (N.eqb_spec bo b) as [E | _]; [exfalso; exact (NBo (eq_sym E)) | reflexivity]. }
                pose proof (GZ_RHEAP_NODUP st1 _ m1 HR1) as NDb1. rewrite map_app in NDb1.
                assert (Lk1 : bmapS (DState.d_blocks d1) LBL1 b = Some kq).
                { apply (GZ_BMAP_KEEP _ _ _ _ b kq HL0 LR1 (NoDup_app_remove_l _ _ NDb1) Lk LU1).
                  rewrite EL1. right. exact (BMAP_IN _ _ _ _ Lk). }
                assert (Lk2 : bmapS (DState.d_blocks d2) LBL2 b = Some kq).
                { apply (GZ_BMAP_KEEP _ _ _ _ b kq LR1 LR3 (NoDup_app_remove_l _ _ NDb2) Lk1 LU2).
                  rewrite EL2. right. exact (BMAP_IN _ _ _ _ Lk1). }
                exact (conj (GBK b kq Lk2) (conj NBi NBo)). }
              assert (MK3 : forall b, In b (gz_blks g0) ->
                              bmapS (DState.d_blocks d3) LBL3 b = bmapS (DState.d_blocks d0) LBL0 b
                              /\ b <> bi /\ b <> bo).
              { intros b Ib. destruct (HINg b Ib) as (kq & Lk & _). destruct (MKX b kq Lk) as (E & N1 & N2).
                rewrite E, Lk. exact (conj eq_refl (conj N1 N2)). }
               
              set (W5 := fun a => (p + 40 <= a < p + 44 \/ p + 48 <= a < p + 64 \/ p + 136 <= a < p + 148
                                   \/ p + 200 <= a < p + 224) \/ (p + 136 + 12 <= a < p + 136 + GzReadCalleeS.ZSTRM_SIZE_R)).
              assert (W5IN : forall a, W5 a -> p <= a < p + 248)
                by (intros a Ha; unfold W5, GzReadCalleeS.ZSTRM_SIZE_R in Ha; lia).
              assert (CP5 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                              rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0 W5 lo m0 st3 d3 m5 LBL3 fc3 B)
                by exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 Hcpi).
              assert (CPNX : forall D T m' st' d' LBL' fc' (ra' : word),
                        GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                          (Z_to_bv 64 (SP + -32)) tp LB LBL0 W5 lo m0 st' d' m' LBL' fc' B ->
                        0 <= D -> D <= GZLOOK_DEPTH_SU - 32 -> bv_unsigned ra' mod 2 = 0 ->
                        DState.d_sched32 d' = DState.d_sched32 d0 -> DState.d_cfg d' = DState.d_cfg d0 ->
                        0 <= T -> DState.d_alloc_n d' + T <= DState.d_alloc_n d0 + 4 ->
                        DState.d_alloc_n d0 <= DState.d_alloc_n d' ->
                        GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                          D T m' st' d' LB LBL' ra' (Z_to_bv 64 (SP + -32)) tp fc' lo B).
              { intros D T m' st' d' LBL' fc' ra' CPx D0 D1 RA2 ESx ECx T0 T1 T2.
                apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                         (GZLOOK_DEPTH_SU - 32) GzReadP.GZLOOK_TICKS_S D T m0 st0 d0 LB LBL0
                         (Z_to_bv 64 GzLookWalkU.GL_d0) ra' (Z_to_bv 64 (SP + -32)) tp fc0 lo B W5 st' d' m' LBL' fc'
                         CPRE CPx).
                - intros a Ha. apply (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0). left. exact (W5IN a Ha).
                - intros i Hi Hxi.
                  assert (IB : GzCallP.gz_in_blks (LB ++ LBL0) (bv_unsigned tp - 48 + i)).
                  { apply (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0). left. exact (W5IN _ Hxi). }
                  apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0 (bv_unsigned tp - 48 + i) HR IB). rewrite TP. first [clear - Hi; lia | lia].
                - first [clear - D0 D1; lia | lia].
                - exact RA2.
                - exact ESx.
                - exact ECx.
                - unfold GzReadP.GZLOOK_TICKS_S. first [clear - T0 T1 T2 BUD0 AN0; lia | lia].
                - unfold GzReadP.GZLOOK_TICKS_S. first [clear - T0 T1 T2 BUD0 AN0; lia | lia]. }
              assert (AN3 : DState.d_alloc_n d0 <= DState.d_alloc_n d3 <= DState.d_alloc_n d0 + 3) by lia.
              assert (SCd3 : DState.d_sched32 d3 = DState.d_sched32 d0) by congruence.
              assert (CFd3 : DState.d_cfg d3 = DState.d_cfg d0) by congruence.
               
              set (P2 := fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a /\ ~ (p + 40 <= a < p + 44)
                                  /\ ~ (p + 48 <= a < p + 64) /\ ~ (p + 136 <= a < p + 248)).
              assert (MG5 : DrvAgree.magree psegsUS P2 m0 m5).
              { apply (DrvAgree.magree_trans psegsUS P2 m0 m3 m5).
                { apply (mg_weak P P2 m0 m3 MG3). intros a (Ha & _ & H48 & _). split; [exact Ha | exact H48]. }
                apply (DrvAgree.magree_trans psegsUS P2 m3 m4 m5).
                { apply (mg_weak _ P2 m3 m4 MGU4). intros a (_ & H40 & H48 & H136). cbn. clear - H40 H48 H136.
                  repeat split; lia. }
                apply (magree_call (LB ++ LBL2) (SP + -32) _ P2 m4 m5 st2 HR4 RP5).
                intros a Ha. split; [exact (INBL _ (fun kq Ik => INCL2 kq (INCL1 kq Ik)) a
                                              (conj (proj1 Ha) (proj1 (proj2 (proj2 Ha))))) |].
                destruct Ha as (Hf & _ & _ & H136). unfold GzReadCalleeS.ZSTRM_SIZE_R. intros Hw.
                destruct Hf as [Hf | (b & kq & Ib & Nb & Lk & Hr)]; [clear - H136 Hw; lia |].
                assert (Io : In b (gz_owned g0)).
                { change (gz_blks g0) with (gz_self g0 :: gz_owned g0) in Ib. destruct Ib as [E | Io]; [congruence | exact Io]. }
                pose proof (HAP0 b kq Io Lk) as HA2. clear - Hw Hr HA2. lia. }
              destruct ost as [s|].
              2:{  
                destruct RIx as (ERC & EGI). subst GI.
                unfold KI. cbv beta iota.
                rewrite (la_g1_reset g0 bi fi bo fo I00 O00 HSZ AIZ).
                 
                rewrite ERC.
                match goal with |- implM _ ?C _ ?Q _ => set (CF := C) end.
                apply (implM_evt psegsUS CF st3 Q1 (fun ms => implM psegsUS CF st3 Q1 ms)); [| intros ms Hm; exact Hm].
                eapply (GzLookWalkU.gl_128f _ p ZIface.Z_MEM_ERROR outb m5 F3 fc3);
                  [exact HP0 | exact HPB64 | unfold ZIface.Z_MEM_ERROR; lia | unfold ZIface.Z_MEM_ERROR; lia | exact C56m5 |].
                apply evt_done. unfold CF.
                assert (CPREF1 := CPNX FREE_STACK_S 0 m5 st3 d3 LBL3 fc3 (Z_to_bv 64 GzLookWalkU.GL_134) CP5
                                   ltac:(clear - HD_FREE; lia) ltac:(clear - HD_FREE; lia) ltac:(vm_compute; reflexivity)
                                   SCd3 CFd3 (Z.le_refl 0) ltac:(clear - AN3; lia) ltac:(clear - AN3; lia)).
                assert (MB3 : bmapS (DState.d_blocks d3) LBL3 bo = Some k2) by exact (GBK bo k2 MB2).
                assert (IK23 : In k2 LBL3) by (apply GLL; rewrite EL2; left; reflexivity).
                assert (LU3bo : ZHooksD.blk_lookup bo (DState.d_blocks d3) = ZHooksD.blk_lookup bo (DState.d_blocks d2))
                  by exact (GLK bo ltac:(intros [])).
                assert (RUNF1 : GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => ZHooksS.gh_free hk bo) [bo] (fun _ _ => True))
                  by (apply GzRunFacts.gz_runL_free; [left; reflexivity | exact I]).
                eapply (callee_seq_keU psegsUS (fun hk => ZHooksS.gh_free hk bo)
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
                                          (fun g2 => tot_ret (false, g2))) gh SWg) as (b & gh4 & E & S4 & C4 & _).
                  exists b, gh4. exact (conj E (conj S4 C4)). }
                { exact SW3. }
                { constructor; [intros [] | constructor]. }
                { intros x [<- | []]. apply (GzKeepSeqP.lookup_some_in_k _ bo (blk_id k2, (2 * gz_want g0) mod 4294967296)).
                  rewrite LU3bo, EB2. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. reflexivity. }
                { exact ND5. }
                { exact (proj1 ID5). }
                { first [clear - AN0 AN3 BUD0; lia | lia]. }
                { first [clear - AN0 AN3 BUD0; lia | lia]. }
                { eapply HFREE; [| exact MB3 | rewrite Ak2; apply ulit; lia | exact CPREF1].
                  apply (ids_listed_one d3 LBL3 bo k2); [| exact MB3 | exact IK23].
                  rewrite LU3bo, EB2. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate. }
                 
                intros u es4 d4 st4 ms4 gh4 Erun4 Eerr4 Esys4 RW4 EVO4 Ent4 Ean4 Esc4 Ecf4 SW4 OK4 HQ4.
                unfold GzCloseCalleeS.callee_post in HQ4. cbv beta iota in HQ4.
                destruct HQ4 as (fa0 & fa1 & fa2 & fa3 & fa4 & fa5 & fa6 & fa7 & fa8 & fa9 & fa10 & fa11 & fa12 & fa13 & fa14
                                 & F4 & fc4 & m6 & LBL4 & Ems4 & Hcpf1 & Hfreed1 & _).
                subst ms4.
                rewrite (ret_pc_even GzLookWalkU.GL_134); [| unfold GzLookWalkU.GL_134; lia | reflexivity].
                pose proof Hcpf1 as ((MI6 & _ & _ & HR6 & LR6 & RPf1 & _) & _ & ND6 & ID6).
                rewrite USP, TP in RPf1.
                destruct Hfreed1 as (ED4 & LK4 & KL4 & BM4).
                pose proof CPREF1 as ((HR5' & _) & _).
                assert (FRESH2 : forall a, gz_blks_fp (bmapS (DState.d_blocks d3) LBL3) [bo] a ->
                                   blk_addr k2 <= a < blk_addr k2 + blk_size k2).
                { intros a (b & kq & [<- | []] & Lk & Ha). rewrite MB3 in Lk. injection Lk as <-. exact Ha. }
                assert (APART2 : forall a, GzCallP.gz_in_blks (LB ++ LBL1) a ->
                                   ~ (blk_addr k2 <= a < blk_addr k2 + blk_size k2)).
                { intros a (kq & Ik & Ha) Ha2.
                  destruct (head_apart st2 LB LBL1 m3 k2 kq HR3' Ik) as [Hh | Hh]; clear - Ha Ha2 Hh; lia. }
                assert (KP56 : forall A cs, rw_cells psegsUS m5 A cs -> p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 ->
                                 rw_cells psegsUS m6 A cs).
                { intros A cs C HA1 HA2.
                  apply (cells_kept_call (LB ++ LBL3) (SP + -32) _ m5 m6 st3 A cs HR5' RPf1); [| exact C].
                  intros a Ha. split.
                  - destruct (INB0 a ltac:(clear - Ha HA1 HA2; lia)) as (kq & Ik & Rk). exists kq.
                    exact (conj (INCL03 kq Ik) Rk).
                  - intros Hf. exact (APART2 a (INB1 a ltac:(clear - Ha HA1 HA2; lia)) (FRESH2 a Hf)). }
                assert (FR6 : rw_cells psegsUS m6 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
                { refine (frame_kept LB LBL3 SP _ m5 m6 [CB 8 j; C8 r9; C8 r8; C8 r1] st3 HR5' HSPA ltac:(lia) RPf1 _ eq_refl
                            FR5).
                  intros a Ha [Hf | Hxs]; [| exact (HFX' a Ha Hxs)]. pose proof (FRESH2 a Hf) as HF2. clear - Ha HF2 K2B HSPA. lia. }
                assert (MG6 : DrvAgree.magree psegsUS P2 m0 m6).
                { apply (DrvAgree.magree_trans psegsUS P2 m0 m5 m6 MG5).
                  apply (magree_call (LB ++ LBL3) (SP + -32) _ P2 m5 m6 st3 HR5' RPf1).
                  intros a Ha. split; [exact (INBL _ INCL03 a (conj (proj1 Ha) (proj1 (proj2 (proj2 Ha))))) |].
                  intros Hf.
                  exact (APART2 a (INBL _ INCL1 a (conj (proj1 Ha) (proj1 (proj2 (proj2 Ha))))) (FRESH2 a Hf)). }
                 
                assert (CP6 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0 W5 lo m0 st4 d4 m6 LBL4 fc4 B).
                { eapply (cpost_restrict _ _ _ _
                            (fun a => W5 a \/ gz_blks_fp (bmapS (DState.d_blocks d3) LBL3) [bo] a));
                    [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP5 Hcpf1) |].
                  intros a [Ha | Hf] HC; [exact Ha |]. exfalso.
                  apply (GZ_RCLIENT_FRESH st2 (LB ++ LBL0) (LB ++ LBL2) m3 (bv_unsigned (Z_to_bv 64 (SP + -32))) a HR3);
                    [| | | exact HC].
                  + exists k2. split; [exact IK2 | exact (FRESH2 a Hf)].
                  + intros (kq & Ik & Rk). exact (APART2 a (ex_intro _ kq (conj (INCL1 kq Ik) Rk)) (FRESH2 a Hf)).
                  + rewrite USP. pose proof (FRESH2 a Hf) as HF2. first [clear - HF2 K2B HSPA; lia | lia]. }
                 
                match goal with |- implM _ ?C _ ?Q _ => set (CF2 := C) end.
                apply (implM_evt psegsUS CF2 st4 Q1 (fun ms => implM psegsUS CF2 st4 Q1 ms)); [| intros ms Hm; exact Hm].
                eapply (GzLookWalkU.gl_134 _ p inb m6 F4 fc4);
                  [exact HP0 | exact HPB64 | exact (KP56 _ _ C48m5 ltac:(lzp) ltac:(lzp)) |].
                apply evt_done. unfold CF2.
                 
                assert (EA4 : DState.d_alloc_n d4 = DState.d_alloc_n d3) by (rewrite ED4; reflexivity).
                assert (AN4 : DState.d_alloc_n d0 <= DState.d_alloc_n d4 <= DState.d_alloc_n d0 + 3)
                  by (rewrite EA4; exact AN3).
                assert (SCd4 : DState.d_sched32 d4 = DState.d_sched32 d0) by (rewrite ED4; exact SCd3).
                assert (CFd4 : DState.d_cfg d4 = DState.d_cfg d0) by (rewrite ED4; exact CFd3).
                assert (CPREF2 := CPNX FREE_STACK_S 0 m6 st4 d4 LBL4 fc4 (Z_to_bv 64 GzLookWalkU.GL_13c) CP6
                                   ltac:(clear - HD_FREE; lia) ltac:(clear - HD_FREE; lia) ltac:(vm_compute; reflexivity)
                                   SCd4 CFd4 (Z.le_refl 0) ltac:(clear - AN4; lia) ltac:(clear - AN4; lia)).
                assert (LU4bi : ZHooksD.blk_lookup bi (DState.d_blocks d4) = ZHooksD.blk_lookup bi (DState.d_blocks d1)).
                { rewrite LK4. cbn [existsb]. rewrite (proj2 (N.eqb_neq bi bo) NBIO). cbn [orb].
                  rewrite (GLK bi ltac:(intros [])), LU2bi. reflexivity. }
                assert (MB4 : bmapS (DState.d_blocks d4) LBL4 bi = Some k1)
                  by exact (BM4 bi k1 ltac:(intros [E | []]; exact (NBIO (eq_sym E))) (GBK bi k1 MB12)).
                assert (IK14 : In k1 LBL4).
                { apply KL4; [apply GLL; rewrite EL2; right; rewrite EL1; left; reflexivity |].
                  intros b [<- | []]. rewrite MB3. intros E. injection E as E.
                  exact (head_not_in st2 LB LBL1 m3 k2 k1 HR3' ltac:(rewrite EL1; apply in_or_app; right; left; reflexivity)
                           (eq_sym E)). }
                assert (RUNF2 : GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => ZHooksS.gh_free hk bi) [bi] (fun _ _ => True))
                  by (apply GzRunFacts.gz_runL_free; [left; reflexivity | exact I]).
                eapply (callee_seq_keU psegsUS (fun hk => ZHooksS.gh_free hk bi)
                          (fun _ hk => ZIface.sbind (GzErrorS.gz_error_h hk (gz_set_next_in (GpAt 0) g0) ZIface.Z_MEM_ERROR
                                                       (Some GzReadM.msg_oom)) (fun g2 => ZIface.sret (false, g2)))
                          (fun _ => 0) 0 0 [bi] (fun _ _ => True) d4 st4 _ Q1 _
                          (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RUNF2) ltac:(intros a; lia)).
                { intros uu. apply GzReadLfrS.lfr_of_lf.
                  apply GzReadLfrS.lf_bind; [apply GzReadLfrS.error_h_lf | intros g2]. apply GzReadLfrS.lf_ret. }
                { intros uu kept gh _ SWg.
                  destruct (tot_bind _ _ (tot_error_mem (gz_set_next_in (GpAt 0) g0) (Some GzReadM.msg_oom) MO0)
                              (fun g2 => tot_ret (false, g2)) gh SWg) as (b & gh5 & E & S5 & C5 & _).
                  exists b, gh5. exact (conj E (conj S5 C5)). }
                { exact SW4. }
                { constructor; [intros [] | constructor]. }
                { intros x [<- | []]. apply (GzKeepSeqP.lookup_some_in_k _ bi (blk_id k1, gz_want g0)).
                  rewrite LU4bi, EB1. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. reflexivity. }
                { exact ND6. }
                { exact (proj1 ID6). }
                { first [clear - AN0 AN4 BUD0; lia | lia]. }
                { first [clear - AN0 AN4 BUD0; lia | lia]. }
                { eapply HFREE; [| exact MB4 | rewrite Ak1; apply ulit; lia | exact CPREF2].
                  apply (ids_listed_one d4 LBL4 bi k1); [| exact MB4 | exact IK14].
                  rewrite LU4bi, EB1. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate. }
                 
                intros uv5 es5 d5 st5 ms5 gh5 Erun5 Eerr5 Esys5 RW5 EVO5 Ent5 Ean5 Esc5 Ecf5 SW5 OK5 HQ5.
                unfold GzCloseCalleeS.callee_post in HQ5. cbv beta iota in HQ5.
                destruct HQ5 as (fb0 & fb1 & fb2 & fb3 & fb4 & fb5 & fb6 & fb7 & fb8 & fb9 & fb10 & fb11 & fb12 & fb13 & fb14
                                 & F5 & fc5 & m7 & LBL5 & Ems5 & Hcpf2 & Hfreed2 & _).
                subst ms5.
                rewrite (ret_pc_even GzLookWalkU.GL_13c); [| unfold GzLookWalkU.GL_13c; lia | reflexivity].
                pose proof Hcpf2 as ((MI7 & _ & _ & HR7 & LR7 & RPf2 & _) & _ & ND7 & ID7).
                rewrite USP, TP in RPf2.
                destruct Hfreed2 as (ED5 & LK5 & KL5 & BM5).
                pose proof CPREF2 as ((HR6' & _) & _).
                assert (EA5 : DState.d_alloc_n d5 = DState.d_alloc_n d4) by (rewrite ED5; reflexivity).
                assert (FRESH1 : forall a, gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [bi] a ->
                                   blk_addr k1 <= a < blk_addr k1 + blk_size k1).
                { intros a (b & kq & [<- | []] & Lk & Ha). rewrite MB4 in Lk. injection Lk as <-. exact Ha. }
                assert (APART1 : forall a, GzCallP.gz_in_blks (LB ++ LBL0) a ->
                                   ~ (blk_addr k1 <= a < blk_addr k1 + blk_size k1)).
                { intros a (kq & Ik & Ha) Ha2.
                  destruct (head_apart st1 LB LBL0 m1 k1 kq HR1' Ik) as [Hh | Hh]; clear - Ha Ha2 Hh; lia. }
                assert (KEEP4' : forall kq, In kq LBL0 -> In kq LBL4).
                { intros kq I. apply KL4; [apply GLL; rewrite EL2; right; rewrite EL1; right; exact I |].
                  intros b [<- | []]. rewrite MB3. intros E. injection E as E.
                  exact (head_not_in st2 LB LBL1 m3 k2 kq HR3' ltac:(rewrite EL1; apply in_or_app; right; right; exact I)
                           (eq_sym E)). }
                assert (KEEP5' : forall kq, In kq LBL0 -> In kq LBL5).
                { intros kq I. apply KL5; [exact (KEEP4' kq I) |].
                  intros b [<- | []]. rewrite MB4. intros E. injection E as E.
                  exact (head_not_in st1 LB LBL0 m1 k1 kq HR1' (in_or_app _ _ _ (or_intror I)) (eq_sym E)). }
                assert (KEEP5 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL5)).
                { intros kq Ik. apply in_app_or in Ik. destruct Ik as [I | I]; apply in_or_app; [left; exact I | right].
                  exact (KEEP5' kq I). }
                assert (INCL04 : forall kq, In kq (LB ++ LBL0) -> In kq (LB ++ LBL4)).
                { intros kq Ik. apply in_app_or in Ik. destruct Ik as [I | I]; apply in_or_app; [left; exact I | right].
                  exact (KEEP4' kq I). }
                assert (KP67 : forall A cs, rw_cells psegsUS m6 A cs -> p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 ->
                                 rw_cells psegsUS m7 A cs).
                { intros A cs C HA1 HA2.
                  apply (cells_kept_call (LB ++ LBL4) (SP + -32) _ m6 m7 st4 A cs HR6' RPf2); [| exact C].
                  intros a Ha. split.
                  - destruct (INB0 a ltac:(clear - Ha HA1 HA2; lia)) as (kq & Ik & Rk). exists kq.
                    exact (conj (INCL04 kq Ik) Rk).
                  - intros Hf. exact (APART1 a (INB0 a ltac:(clear - Ha HA1 HA2; lia)) (FRESH1 a Hf)). }
                assert (FR7 : rw_cells psegsUS m7 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
                { refine (frame_kept LB LBL4 SP _ m6 m7 [CB 8 j; C8 r9; C8 r8; C8 r1] st4 HR6' HSPA ltac:(lia) RPf2 _ eq_refl
                            FR6).
                  intros a Ha [Hf | Hxs]; [| exact (HFX' a Ha Hxs)]. pose proof (FRESH1 a Hf) as HF1. clear - Ha HF1 K1B HSPA. lia. }
                assert (MG7 : DrvAgree.magree psegsUS P2 m0 m7).
                { apply (DrvAgree.magree_trans psegsUS P2 m0 m6 m7 MG6).
                  apply (magree_call (LB ++ LBL4) (SP + -32) _ P2 m6 m7 st4 HR6' RPf2).
                  intros a Ha. split; [exact (INBL _ INCL04 a (conj (proj1 Ha) (proj1 (proj2 (proj2 Ha))))) |].
                  intros Hf. exact (APART1 a (PIN a (conj (proj1 Ha) (proj1 (proj2 (proj2 Ha))))) (FRESH1 a Hf)). }
                assert (CP7 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0 W5 lo m0 st5 d5 m7 LBL5 fc5 B).
                { eapply (cpost_restrict _ _ _ _
                            (fun a => W5 a \/ gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [bi] a));
                    [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP6 Hcpf2) |].
                  intros a [Ha | Hf] HC; [exact Ha |]. exfalso.
                  apply (GZ_RCLIENT_FRESH st1 (LB ++ LBL0) (LB ++ LBL1) m1 (bv_unsigned (Z_to_bv 64 (SP + -32))) a HR1);
                    [| | | exact HC].
                  + exists k1. split; [exact IK1 | exact (FRESH1 a Hf)].
                  + intros IB. exact (APART1 a IB (FRESH1 a Hf)).
                  + rewrite USP. pose proof (FRESH1 a Hf) as HF1. first [clear - HF1 K1B HSPA; lia | lia]. }
                 
                match goal with |- implM _ ?C _ ?Q _ => set (CF3 := C) end.
                apply (implM_evt psegsUS CF3 st5 Q1 (fun ms => implM psegsUS CF3 st5 Q1 ms)); [| intros ms Hm; exact Hm].
                assert (C40m7 := KP67 _ _ (KP56 _ _ C40m5 ltac:(lzp) ltac:(lzp)) ltac:(lzp) ltac:(lzp)).
                eapply (GzLookWalkU.gl_13c _ p _ m7 F5 fc5); [exact HP0 | exact HPB64 | exact MI7 | exact C40m7 |].
                intros m8 MU8 WM8 MI8 C40f.
                apply evt_done. unfold CF3.
                 
                assert (INB5 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL5) a).
                { intros a Ha. destruct (INB0 a Ha) as (kq & Ik & Rk). exists kq. exact (conj (KEEP5 kq Ik) Rk). }
                assert (CP8 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS (Z_to_bv 64 (SP + -32)) tp LB LBL0
                                (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st5 d5 m8
                                LBL5 fc5 B).
                { eapply (cpost_mono _ _ _ _ W5); [| intros a Ha; left; left; exact (W5IN a Ha)].
                  eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                            sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                            GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                            _ _ m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 (SP + -32))
                            (Z_to_bv 64 (SP + -32)) tp fc0 fc5 lo B m0 m7 m8 _ _ st5 d5 LBL5 CPRE);
                    [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsUS m0) | exact CP7 | | exact WM8
                    | exact MI8 | | intros a Ha; left; exact Ha ].
                  - intros x _ Hn. apply MU8. cbn [Frame.outside]. split; [| exact I]. intros Hxw. apply Hn.
                    split; [unfold W5; left; left; exact Hxw | apply INB5; lia].
                  - rewrite USP. exact (stk_empty _ _ (proj1 SPB) (proj2 SPB)). }
                pose proof CP8 as ((_ & _ & _ & HR8 & _) & _).
                 
                assert (WR8 : wr_at psegsUS m8 (p + 148) 100).
                { split; [clear - HP0 HPB64; lia | split; [clear - HP0 HPB64; lia |]]. intros i Hi.
                  apply (GZ_RHEAP_WR st5 (LB ++ LBL5) m8 (p + 148 + i) HR8). apply INB5. clear - Hi. lia. }
                destruct (wr_at_cellsUS m8 (p + 148) 100 WR8 ltac:(lia)) as (jw & CJW).
                assert (C136f : rw_cells psegsUS m8 (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 100 jw]).
                { assert (Q1' : rw_cells psegsUS m8 (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]).
                  { apply (cells_munch_above m7 m8 _ _ (p + 40) (p + 44)); [| exact MU8 | exact WM8 | lia].
                    apply KP67; [apply KP56 | lzp | lzp]; [| lzp | lzp].
                    exact (GzAvailPfU.rw_cells_join2 m5 (p + 136) [C8 (Z_to_bv 64 0)] [C4 (Z_to_bv 64 0)] C136m5
                             ltac:(replace (p + 136 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0)])) with (p + 144) by (cbn; lia);
                                   exact C144m5)). }
                  refine (join_at _ _ (p + 148) _ _ Q1' ltac:(cbn; lia) _). exact CJW. }
                assert (C4856f : rw_cells psegsUS m8 (p + 48) [C8 (Z_to_bv 64 inb); C8 (Z_to_bv 64 outb)]).
                { apply (cells_munch_above m7 m8 _ _ (p + 40) (p + 44)); [| exact MU8 | exact WM8 | lia].
                  apply KP67; [apply KP56 | lzp | lzp]; [| lzp | lzp]. apply KP45; [| lzp | lzp].
                  apply (GzAvailPfU.rw_cells_join2 m4 (p + 48) [C8 (Z_to_bv 64 inb)] [C8 (Z_to_bv 64 outb)] C48m4).
                  replace (p + 48 + Z.of_nat (cells_size [C8 (Z_to_bv 64 inb)])) with (p + 56) by (cbn; lia). exact C56e. }
                assert (MG8 : DrvAgree.magree psegsUS P2 m0 m8).
                { apply (DrvAgree.magree_trans psegsUS P2 m0 m7 m8 MG7).
                  apply (mg_weak _ P2 m7 m8 (DrvAgree.magree_of_munch psegsUS _ m7 m8 MU8 WM8)).
                  intros a (_ & H40 & _). cbn [Frame.outside]. split; [clear - H40; lia | exact I]. }
                assert (MK5 : forall b, In b (gz_blks g0) ->
                                bmapS (DState.d_blocks d5) LBL5 b = bmapS (DState.d_blocks d0) LBL0 b).
                { intros b Ib. destruct (MK3 b Ib) as (E3 & NBi & NBo). destruct (HINg b Ib) as (kq & Lk & _).
                  rewrite <- E3 in Lk.
                  rewrite (BM5 b kq ltac:(intros [E | []]; exact (NBi (eq_sym E)))
                             (BM4 b kq ltac:(intros [E | []]; exact (NBo (eq_sym E))) Lk)).
                  rewrite <- E3. exact (eq_sym Lk). }
                assert (REP8 := gzrep_initfail m0 m8 _ _ p g0 inb outb jw Hrep I00 O00 NL0 AIZ HSZ N00 MK5 MG8 C40f C4856f
                                  C136f).
                assert (IH8 : gz_in_heap (bmapS (DState.d_blocks d5) LBL5) (gz_set_next_in (GpAt 0) g0) (LB ++ LBL5))
                  by exact (in_heap_keep _ _ g0 (LB ++ LBL0) (LB ++ LBL5) Hheap MK5 KEEP5).
                assert (RH8 : GzReadM.gz_rhinv (gz_set_next_in (GpAt 0) g0)).
                { apply (GzReadRunPf.rhinv_empty3 g0 _ Hrh HSZ); try reflexivity; [exact HSZ | exact I00 | exact O00 | exact AIZ]. }
                assert (FR8 : rw_cells psegsUS m8 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
                  by exact (cells_munch_above m7 m8 (SP + -32) _ (p + 40) (p + 44) FR7 MU8 WM8 ltac:(lia)).
                assert (ESD5 : DslZlibS.zt_sys (DState.d_t d5) = DslZlibS.zt_sys (DState.d_t d3))
                  by (rewrite ED5, ED4; reflexivity).
                assert (EED5 : DslZlibS.zt_errno (DState.d_t d5) = DslZlibS.zt_errno (DState.d_t d3))
                  by (rewrite ED5, ED4; reflexivity).
                exact (look1_tail (gz_set_next_in (GpAt 0) g0) m8 st5 d5 LBL5 F5 fc5 _ _ _ _ _ _ _ _ _ _ _ _ _ CP8
                         (fun x e kq _ _ Mk => KEEP5' kq (BMAP_IN _ _ _ _ Mk))
                         ltac:(rewrite ED5, ED4; cbn [DState.d_sched32 DState.sd_blocks]; congruence)
                         ltac:(rewrite ED5, ED4; cbn [DState.d_cfg DState.sd_blocks]; congruence)
                         ltac:(lia)
                         ltac:(rewrite ESD5; exact RF23)
                         ltac:(rewrite ESD5; exact SW3)
                         ltac:(rewrite EED5; exact ER3)
                         REP8 IH8 MK5 eq_refl eq_refl RH8 Hmok I00 N00 FR8). }
               
              destruct RIx as (ERC & PGI & IREP & IHD).
              unfold KI. cbv beta iota.
              set (g1 := gz_set_strm (GzInf (ZIface.zr_strm zr) s) (la_g1 g0 bi fi bo fo)).
               
              pose proof SELF0 as (ks & Lks & Aks & Sks).
              assert (IKS : In ks (LB ++ LBL0)).
              { destruct (HINg (gz_self g0) (or_introl eq_refl)) as (ks' & Lks' & I').
                rewrite Lks in Lks'. injection Lks' as <-. exact I'. }
              assert (NDL3 : List.NoDup (map blk_id (LB ++ LBL3))) by exact (GZ_RHEAP_NODUP st3 _ m5 HR5).
              assert (NDLBL3 : List.NoDup (map blk_id LBL3)).
              { pose proof NDL3 as H. rewrite map_app in H. exact (NoDup_app_remove_l _ _ H). }
              assert (OLD0 : forall x, In x (gz_blks g0) -> Z.of_N x < DState.d_alloc_n d0).
              { intros x Ix. destruct (HINg x Ix) as (kx & Lx & _).
                pose proof (GzKeepSeqP.lookup_some_mem_k _ x _ (GZ_BMAP_LOOKUP _ _ x kx HL0 Lx)) as Hm.
                pose proof LT0 as LT0'. rewrite Forall_forall in LT0'. pose proof (LT0' _ Hm) as H. cbn in H. exact H. }
              assert (ZBI : Z.of_N bi = DState.d_alloc_n d0) by (rewrite Ebi; apply Z2N.id; lia).
              assert (ZBO : Z.of_N bo = DState.d_alloc_n d1) by (rewrite Ebo; apply Z2N.id; lia).
              assert (A01 : DState.d_alloc_n d0 <= DState.d_alloc_n d1) by lia.
              assert (A02 : DState.d_alloc_n d0 <= DState.d_alloc_n d2) by lia.
              assert (FRA : forall b, In b (gz_inf_blks s) ->
                              DState.d_alloc_n d0 <= Z.of_N b /\ ZHooksD.blk_lookup b (DState.d_blocks d2) = None).
              { intros b Ib. destruct (GGR b (@Permutation_in _ _ _ _ (@Permutation_sym _ _ _ PGI) Ib)) as (R & LU & _).
                split; [clear - R A02; lia | exact LU]. }
              assert (LBI2 : ZHooksD.blk_lookup bi (DState.d_blocks d2) <> None).
              { rewrite LU2bi, EB1. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate. }
              assert (LBO2 : ZHooksD.blk_lookup bo (DState.d_blocks d2) <> None).
              { rewrite EB2. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate. }
               
              assert (FRI : forall b k, In b (gz_inf_blks s) -> bmapS (DState.d_blocks d3) LBL3 b = Some k ->
                              In k LBL3 /\ forall kq, In kq (LB ++ LBL0) ->
                                blk_addr k + blk_size k <= blk_addr kq \/ blk_addr kq + blk_size kq <= blk_addr k).
              { intros b kb Ib Lk. destruct (GGR b (@Permutation_in _ _ _ _ (@Permutation_sym _ _ _ PGI) Ib)) as (Rb & LUb & k' & Lk' & Ik').
                rewrite Lk in Lk'. injection Lk' as <-. split; [exact Ik' |].
                intros kq Ikq.
                apply (GZ_RHEAP_DISJ st3 (LB ++ LBL3) m5 kb kq HR5); [apply in_or_app; right; exact Ik' | exact (INCL03 kq Ikq) |].
                intros Eid.
                assert (Ekq : kb = kq)
                  by exact (nodup_id_eq _ kb kq NDL3 (in_or_app _ _ _ (or_intror Ik')) (INCL03 kq Ikq) Eid).
                subst kq.
                apply in_app_or in Ikq. destruct Ikq as [IL | IL].
                - pose proof NDL3 as H. rewrite map_app in H.
                  exact (nodup_app_both _ _ (blk_id kb) H (@in_map _ _ blk_id _ _ IL) (@in_map _ _ blk_id _ _ Ik')).
                - destruct (GZ_LBL_NAMED0 (DState.d_blocks d0) LBL0 kb HL0 ND0 IL) as (x & Lx).
                  destruct (MKX x kb Lx) as (Lx3 & _ & _).
                  assert (Exb : x = b) by exact (GZ_BMAP_INJ (DState.d_blocks d3) LBL3 x b kb LR5 ND5 NDLBL3 Lx3 Lk).
                  subst x.
                  pose proof (GzKeepSeqP.lookup_some_mem_k _ b _ (GZ_BMAP_LOOKUP _ _ b kb HL0 Lx)) as Hm.
                  pose proof LT0 as LT0'. rewrite Forall_forall in LT0'. pose proof (LT0' _ Hm) as H. cbn in H.
                  clear - H Rb A02. lia. }
               
              assert (AP1 : gz_apart (bmapS (DState.d_blocks d3) LBL3) g1 p).
              { intros b kb Ib Lk.
                apply (la_g1_mem g0 bi fi bo fo (GzInf (ZIface.zr_strm zr) s) I00 O00 N00) in Ib.
                destruct Ib as [Ib | [<- | [<- | Ib]]].
                - assert (Ib0 : In b (gz_blks g0))
                    by (change (gz_blks g0) with (gz_self g0 :: gz_owned g0); right; exact Ib).
                  rewrite (proj1 (MK3 b Ib0)) in Lk. exact (HAP0 b kb Ib Lk).
                - rewrite (GBK bi k1 MB12) in Lk. injection Lk as <-.
                  destruct (head_apart st1 LB LBL0 m1 k1 ks HR1' IKS) as [H | H]; [right | left]; clear - H Aks Sks; lia.
                - rewrite (GBK bo k2 MB2) in Lk. injection Lk as <-.
                  destruct (head_apart st2 LB LBL1 m3 k2 ks HR3' (INCL1 ks IKS)) as [H | H]; [right | left];
                    clear - H Aks Sks; lia.
                - destruct (proj2 (FRI b kb Ib Lk) ks IKS) as [H | H]; [left | right]; clear - H Aks Sks; lia. }
              assert (IH1 : gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g1 (LB ++ LBL3)).
              { split; [| split].
                - apply (proj2 (NoDup_ListNoDup _)).
                  apply (@Permutation_NoDup _ _ _
                           (@Permutation_sym _ _ _ (la_g1_perm g0 bi fi bo fo (GzInf (ZIface.zr_strm zr) s) I00 O00 N00))).
                  apply nodup_app_mk; [exact NDown | |].
                  + constructor; [| constructor].
                    * intros [E | Ix]; [exact (NBIO (eq_sym E)) | exact (LBI2 (proj2 (FRA bi Ix)))].
                    * intros Ix. exact (LBO2 (proj2 (FRA bo Ix))).
                    * apply (@Permutation_NoDup _ _ _ PGI). exact (proj1 (NoDup_ListNoDup _) GND).
                  + intros x Ix [E | [E | Ix2]].
                    * subst x. pose proof (OLD0 bi Ix) as HX1. clear - HX1 ZBI. lia.
                    * subst x. pose proof (OLD0 bo Ix) as HX1. clear - HX1 ZBO A01. lia.
                    * pose proof (OLD0 x Ix) as HX1. pose proof (proj1 (FRA x Ix2)) as HX2. clear - HX1 HX2. lia.
                - intros b Ib. change (gz_blks g1) with (gz_self g0 :: gz_owned g1) in Ib.
                  assert (OLDC : In b (gz_blks g0) ->
                                 exists k, bmapS (DState.d_blocks d3) LBL3 b = Some k /\ In k (LB ++ LBL3)).
                  { intros Ib0. destruct (HINg b Ib0) as (kq & Lk & Ik). exists kq. rewrite (proj1 (MK3 b Ib0)).
                    exact (conj Lk (INCL03 kq Ik)). }
                  destruct Ib as [Eb | Ib]; [apply OLDC; rewrite <- Eb; exact (or_introl eq_refl) |].
                  apply (la_g1_mem g0 bi fi bo fo (GzInf (ZIface.zr_strm zr) s) I00 O00 N00) in Ib.
                  destruct Ib as [Ib | [<- | [<- | Ib]]].
                  + apply OLDC. change (gz_blks g0) with (gz_self g0 :: gz_owned g0). right. exact Ib.
                  + exists k1. split; [exact (GBK bi k1 MB12) | exact (INCL3 k1 (INCL2 k1 IK1))].
                  + exists k2. split; [exact (GBK bo k2 MB2) | exact (INCL3 k2 IK2)].
                  + destruct (GGR b (@Permutation_in _ _ _ _ (@Permutation_sym _ _ _ PGI) Ib)) as (_ & _ & kb & Lkb & Ikb).
                    exists kb. split; [exact Lkb | apply in_or_app; right; exact Ikb].
                - intros b1 b2 kx ky _ _ L1 L2 E.
                  assert (Exy : kx = ky) by exact (nodup_id_eq _ kx ky NDLBL3 (BMAP_IN _ _ _ _ L1) (BMAP_IN _ _ _ _ L2) E).
                  subst ky. exact (GZ_BMAP_INJ (DState.d_blocks d3) LBL3 b1 b2 kx LR5 ND5 NDLBL3 L1 L2). }
               
              assert (INB3 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL3) a).
              { intros a Ha. destruct (INB0 a Ha) as (kq & Ik & Rk). exists kq. exact (conj (INCL03 kq Ik) Rk). }
              assert (WR5 : wr_at psegsUS m5 (p + 148) 100).
              { split; [clear - HP0 HPB64; lia | split; [clear - HP0 HPB64; lia |]]. intros i Hi.
                apply (GZ_RHEAP_WR st3 (LB ++ LBL3) m5 (p + 148 + i) HR5). apply INB3. clear - Hi. lia. }
              destruct (wr_at_cellsUS m5 (p + 148) 100 WR5 ltac:(lia)) as (jw & CJW).
              assert (C136k : rw_cells psegsUS m5 (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 100 jw]).
              { assert (Q1' : rw_cells psegsUS m5 (p + 136) [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]).
                { exact (GzAvailPfU.rw_cells_join2 m5 (p + 136) [C8 (Z_to_bv 64 0)] [C4 (Z_to_bv 64 0)] C136m5
                           ltac:(replace (p + 136 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0)])) with (p + 144) by (cbn; lia);
                                 exact C144m5)). }
                refine (join_at _ _ (p + 148) _ _ Q1' ltac:(cbn; lia) _). exact CJW. }
              assert (C4856 : rw_cells psegsUS m5 (p + 48) [C8 (Z_to_bv 64 inb); C8 (Z_to_bv 64 outb)]).
              { apply (GzAvailPfU.rw_cells_join2 m5 (p + 48) [C8 (Z_to_bv 64 inb)] [C8 (Z_to_bv 64 outb)] C48m5).
                replace (p + 48 + Z.of_nat (cells_size [C8 (Z_to_bv 64 inb)])) with (p + 56) by (cbn; lia). exact C56m5. }
              pose proof (@ATOP_hi rc) as AH.
              assert (WRI : wr_at psegsUS m5 inb (gz_want g0)).
              { split; [clear - K1B Ak1; lia | split; [clear - K1B Ak1 Sk1 AH; lia |]]. intros i Hi.
                apply (GZ_RHEAP_WR st3 (LB ++ LBL3) m5 (inb + i) HR5). exists k1.
                split; [exact (INCL3 k1 (INCL2 k1 IK1)) | clear - Hi Ak1 Sk1; lia]. }
              destruct (wr_at_cellsUS m5 inb (gz_want g0) WRI ltac:(clear - WN0; lia)) as (ji & CJI).
              assert (WRO : wr_at psegsUS m5 outb (2 * gz_want g0)).
              { split; [clear - K2B Ak2; lia | split; [clear - K2B Ak2 Sk2 W2 AH; lia |]]. intros i Hi.
                apply (GZ_RHEAP_WR st3 (LB ++ LBL3) m5 (outb + i) HR5). exists k2.
                split; [exact (INCL3 k2 IK2) | clear - Hi Ak2 Sk2 W2; lia]. }
              destruct (wr_at_cellsUS m5 outb (2 * gz_want g0) WRO ltac:(clear - WN0; lia)) as (jo & CJO).
              assert (FIB : forall x, 0 <= fi x < 256)
                by exact (GzReadRunPf.malloc_bytes ZHooksD.G0 (gz_want g0) (ZHooksS.gs0 d0) (Some (bi, fi)) gh1
                            ltac:(intros x y; unfold ZHooksD.G0; lia) Erun1).
              assert (FOB : forall x, 0 <= fo x < 256)
                by exact (GzReadRunPf.malloc_bytes ZHooksD.G0 ((2 * gz_want g0) mod 4294967296) (ZHooksS.gs0 d1)
                            (Some (bo, fo)) gh2 ltac:(intros x y; unfold ZHooksD.G0; lia) Erun2).
              assert (HRG0 : gz_ranges g0).
              { pose proof Hrep as HrepX. unfold GzReadP.rep, gzrep in HrepX.
                destruct HrepX as (e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & e15 & e16 & e17
                                   & e18 & _ & _ & _ & _ & _ & _ & HRG & _).
                exact HRG. }
              assert (REP1 : GzReadP.rep psegsUS gz_defrep gz_infrep m5 (bmapS (DState.d_blocks d3) LBL3) p g1).
              { refine (gzrep_initok m0 m5 _ _ p g0 inb outb jw ji jo bi bo fi fo (GzInf (ZIface.zr_strm zr) s) Hrep
                          I00 O00 AIZ N00 MODE0 HHV0 ltac:(lia)
                          (ranges_la_g1 g0 bi fi bo fo _ HRG0 FIB FOB WN0) eq_refl IREP AP1
                          (fun b Ib => proj1 (MK3 b Ib)) MG5 C40m5 C4856 C136k _ CJI _ CJO).
                - exists k1. split; [exact (GBK bi k1 MB12) |]. split; [exact Ak1 | clear - Sk1; lia].
                - exists k2. split; [exact (GBK bo k2 MB2) |]. split; [exact Ak2 | clear - Sk2 W2; lia]. }
               
              apply (GzAvailPfU.avail_implMU _ _ (true, g1) d3 st3 Q1 _); [reflexivity |].
              rewrite ERC.
              eapply GzLookWalkU.gl_128ok.
              apply evt_done. unfold Q1. intros (kept & RLA) OKP TB. cbn [fst snd] in RLA, OKP, TB |- *.
              destruct RLA as ((_ & IL1 & _) & RH1 & (WB1 & WQ1 & UI1)).
              eapply (HK g1 d3 st3 m5 LBL3 F3 fc3).
              +  
                eapply (cpost_mono _ _ _ _ W5); [exact CP5 | intros a Ha; left; left; exact (W5IN a Ha)].
              +  
                intros x e kq _ _ Mk. apply GLL. rewrite EL2. right. rewrite EL1. right. exact (BMAP_IN _ _ _ _ Mk).
              + exact OKP.
              +  
                intros b Ib _. exact (proj1 (MK3 b Ib)).
              +  
                intros b Ib. change (gz_blks g1) with (gz_self g0 :: gz_owned g1) in Ib.
                destruct Ib as [Eb | Ib]; [left; rewrite <- Eb; exact (or_introl eq_refl) |].
                apply (la_g1_mem g0 bi fi bo fo (GzInf (ZIface.zr_strm zr) s) I00 O00 N00) in Ib.
                destruct Ib as [Ib | [<- | [<- | Ib]]].
                * left. change (gz_blks g0) with (gz_self g0 :: gz_owned g0). right. exact Ib.
                * right. clear - ZBI. lia.
                * right. clear - ZBO A01. lia.
                * right. exact (proj1 (FRA b Ib)).
              +  
                intros b Ib. change (gz_blks g0) with (gz_self g0 :: gz_owned g0) in Ib.
                change (gz_blks g1) with (gz_self g0 :: gz_owned g1).
                destruct Ib as [Eb | Ib]; [left; exact Eb | right].
                apply (la_g1_mem g0 bi fi bo fo (GzInf (ZIface.zr_strm zr) s) I00 O00 N00). left. exact Ib.
              +  
                intros b kb a Ib NIb Lk Ha (kq & Ikq & Hq).
                change (gz_blks g1) with (gz_self g0 :: gz_owned g1) in Ib.
                destruct Ib as [Eb | Ib]; [apply NIb; rewrite <- Eb; exact (or_introl eq_refl) |].
                apply (la_g1_mem g0 bi fi bo fo (GzInf (ZIface.zr_strm zr) s) I00 O00 N00) in Ib.
                destruct Ib as [Ib | [<- | [<- | Ib]]].
                * apply NIb. change (gz_blks g0) with (gz_self g0 :: gz_owned g0). right. exact Ib.
                * rewrite (GBK bi k1 MB12) in Lk. injection Lk as <-.
                  destruct (head_apart st1 LB LBL0 m1 k1 kq HR1' Ikq) as [H | H]; clear - Ha Hq H; lia.
                * rewrite (GBK bo k2 MB2) in Lk. injection Lk as <-.
                  destruct (head_apart st2 LB LBL1 m3 k2 kq HR3' (INCL1 kq Ikq)) as [H | H]; clear - Ha Hq H; lia.
                * destruct (proj2 (FRI b kb Ib Lk) kq Ikq) as [H | H]; clear - Ha Hq H; lia.
              + clear - AN3. lia.
              +  
                exact (CPNX (GZLOOK_DEPTH_SU - 32) 1 m5 st3 d3 LBL3 fc3 (Z_to_bv 64 GzLookWalkU.GL_44) CP5
                         ltac:(clear - HD_FREE; lia) (Z.le_refl _) ltac:(vm_compute; reflexivity) SCd3 CFd3 Z.le_0_1
                         ltac:(clear - AN3; lia) ltac:(clear - AN3; lia)).
              + exact REP1.
              + exact IH1.
              + exact RH1.
              + exact (proj1 IL1).
              + exact WQ1.
              + exact UI1.
              + exact WB1.
              + exact Hhow.
              + change (gz_size g1) with (gz_want g0). clear - WN0. lia.
              + exact HHV0.
              + reflexivity.
              + reflexivity.
              + split; [exact RF23 | split; [exact SW3 | exact ER3]].
              + exact FR5.
            -  
              cbn [GzMallocCalleeS.malloc_res] in Hres1, Hres2.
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
              assert (K1B : 0 < blk_addr k1 /\ blk_addr k1 + blk_size k1 <= ATOP).
              { pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k1 HR1 IK1) as (B1 & B2 & B3).
                pose proof (GZ_RHEAP_POS st1 (LB ++ LBL1) m1 k1 HR1 IK1). lia. }
              assert (FRESH1 : forall a, gz_blks_fp (bmapS (DState.d_blocks d2) LBL1) [bi] a ->
                                 blk_addr k1 <= a < blk_addr k1 + blk_size k1).
              { intros a (b & kq & [<- | []] & Lk & Ha). rewrite MB1 in Lk. injection Lk as <-. exact Ha. }
              assert (APART1 : forall a, GzCallP.gz_in_blks (LB ++ LBL0) a ->
                                 ~ (blk_addr k1 <= a < blk_addr k1 + blk_size k1)).
              { intros a (kq & Ik & Ha) Ha2.
                destruct (head_apart st1 LB LBL0 m1 k1 kq HR1' Ik) as [Hh | Hh]; clear - Ha Ha2 Hh; lia. }
              unfold la_cases. cbv beta iota zeta. rewrite (set_io_none g0 I00 O00).
               
              match goal with |- implM _ ?C _ ?Q _ => set (CO := C) end.
              apply (implM_evt psegsUS CO st2 Q1 (fun ms => implM psegsUS CO st2 Q1 ms)); [| intros ms Hm; exact Hm].
              eapply (GzLookWalkU.gl_e4o0 _ p inb (Z_to_bv 64 oa) m3 F2 fc2);
                [exact HP0 | exact HPB64 | lia | exact MI3 | exact C48c | exact C56d |].
              intros m4 MU4 WM4 MI4 C56e.
              eapply GzLookWalkU.gl_14c.
              eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rfree_null_spec; reflexivity |].
              intros ms' ->.
              rewrite (ret_pc_even GzLookWalkU.GL_150); [| unfold GzLookWalkU.GL_150; lia | reflexivity].
              assert (C48d : rw_cells psegsUS m4 (p + 48) [C8 (Z_to_bv 64 inb)])
                by exact (cells_munch_below m3 m4 (p + 48) _ (p + 56) (p + 64) C48c MU4 WM4 ltac:(cbn; lia)).
              eapply (GzLookWalkU.gl_150 _ p inb m4 F2 fc2); [exact HP0 | exact HPB64 | exact C48d |].
              apply evt_done. unfold CO.
               
              assert (MG4 : DrvAgree.magree psegsUS P m0 m4).
              { apply (DrvAgree.magree_trans psegsUS P m0 m3 m4 MG3).
                apply (mg_weak _ P m3 m4 (DrvAgree.magree_of_munch psegsUS _ m3 m4 MU4 WM4)).
                intros a (_ & Ha). cbn [Frame.outside]. split; [lia | exact I]. }
              assert (FR4 : rw_cells psegsUS m4 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
                by exact (cells_munch_above m3 m4 (SP + -32) _ (p + 56) (p + 64) FR3 MU4 WM4 ltac:(lia)).
              assert (C4856 : rw_cells psegsUS m4 (p + 48) [C8 (Z_to_bv 64 inb); C8 (Z_to_bv 64 0)]).
              { apply (GzAvailPfU.rw_cells_join2 m4 (p + 48) [C8 (Z_to_bv 64 inb)] [C8 (Z_to_bv 64 0)] C48d).
                replace (p + 48 + Z.of_nat (cells_size [C8 (Z_to_bv 64 inb)])) with (p + 56) by (cbn; lia). exact C56e. }
              assert (CP4 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                              (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => p + 48 <= a < p + 64) lo m0 st2 d2 m4 LBL1 fc2 B).
              { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                          rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                          GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                          _ _ m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 (SP + -32))
                          (Z_to_bv 64 (SP + -32)) tp fc0 fc2 lo B m0 m3 m4 _ _ st2 d2 LBL1 CPRE);
                  [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsUS m0) | exact CP3 | | exact WM4
                  | exact MI4 | | intros a Ha; left; cbv beta in Ha |- *; lia ].
                - intros x _ Hn. apply MU4. cbn [Frame.outside]. split; [| exact I]. intros Hxw. apply Hn.
                  split; [first [clear - Hxw; lia | lia] | apply INB2; first [clear - Hxw; lia | lia]].
                - rewrite USP. exact (stk_empty _ _ (proj1 SPB) (proj2 SPB)). }
              assert (CPREF : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                                FREE_STACK_S 0 m4 st2 d2 LB LBL1 (Z_to_bv 64 GzLookWalkU.GL_158) (Z_to_bv 64 (SP + -32))
                                tp fc2 lo B).
              { apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                         (GZLOOK_DEPTH_SU - 32) GzReadP.GZLOOK_TICKS_S FREE_STACK_S 0 m0 st0 d0 LB LBL0
                         (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 GzLookWalkU.GL_158) (Z_to_bv 64 (SP + -32)) tp fc0 lo B
                         (fun a => p + 48 <= a < p + 64) st2 d2 m4 LBL1 fc2 CPRE CP4).
                - intros a Ha. apply (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0). left. cbv beta in Ha. lia.
                - intros i Hi Hxi.
                  assert (IB : GzCallP.gz_in_blks (LB ++ LBL0) (bv_unsigned tp - 48 + i)).
                  { apply (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0). left. cbv beta in Hxi. lia. }
                  apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0 (bv_unsigned tp - 48 + i) HR IB). rewrite TP. lia.
                - clear - HD_FREE; lia.
                - vm_compute. reflexivity.
                - congruence.
                - congruence.
                - first [clear - AN0 AN1 AN2 BUD0 Ent1 Ent2; lia | lia].
                - first [clear - AN0 AN1 AN2 BUD0 Ent1 Ent2; lia | lia]. }
               
              apply (GzErrorNullU.zliftS_run_eq _
                       (fun hk => ZIface.sbind (ZHooksS.gh_free hk bi) (fun u =>
                          ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                            (fun g2 => ZIface.sret (false, g2))))); [reflexivity |].
              assert (RUNF : GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => ZHooksS.gh_free hk bi) [bi] (fun _ _ => True))
                by (apply GzRunFacts.gz_runL_free; [left; reflexivity | exact I]).
              eapply (callee_seq_keU psegsUS (fun hk => ZHooksS.gh_free hk bi)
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
              { first [clear - AN0 AN1 AN2 Ent1 Ent2 BUD0; lia | lia]. }
              { first [clear - AN0 AN1 AN2 Ent1 Ent2 BUD0; lia | lia]. }
              {  
                eapply HFREE; [| exact MB1 | rewrite Ak1; apply ulit; lia | exact CPREF].
                apply (ids_listed_one d2 LBL1 bi k1); [| exact MB1 | rewrite EL1; left; reflexivity].
                rewrite EB2, EB1. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate. }
               
              intros u es3 d3 st3 ms3 gh3 Erun3 Eerr3 Esys3 RW3 EVO3 Ent3 Ean3 Esc3 Ecf3 SW3 OK3 HQ3.
              unfold GzCloseCalleeS.callee_post in HQ3. cbv beta iota in HQ3.
              destruct HQ3 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & F3 & fc3 & m5
                               & LBL3 & Ems3 & Hcpf & Hfreed & _).
              subst ms3.
              rewrite (ret_pc_even GzLookWalkU.GL_158); [| unfold GzLookWalkU.GL_158; lia | reflexivity].
              pose proof Hcpf as ((MI5 & ST5 & _ & HR5 & LR5 & RPf & _) & _ & ND5 & ID5).
              rewrite USP, TP in RPf.
              destruct Hfreed as (ED3 & LK3 & KL3 & BM3).
              pose proof CPREF as ((HR4 & _) & _).
              assert (ES3 : DslZlibS.zt_sys (DState.d_t d3) = DslZlibS.zt_sys (DState.d_t d2)) by (rewrite ED3; reflexivity).
              assert (EE3 : DslZlibS.zt_errno (DState.d_t d3) = DslZlibS.zt_errno (DState.d_t d2))
                by (rewrite ED3; reflexivity).
              assert (EA3 : DState.d_alloc_n d3 = DState.d_alloc_n d2) by (rewrite ED3; reflexivity).
              assert (ESC3 : DState.d_sched32 d3 = DState.d_sched32 d2) by (rewrite ED3; reflexivity).
              assert (ECF3 : DState.d_cfg d3 = DState.d_cfg d2) by (rewrite ED3; reflexivity).
              assert (KEEP3' : forall k, In k LBL0 -> In k LBL3).
              { intros kq I. apply KL3; [rewrite EL1; right; exact I |].
                intros b [<- | []]. rewrite MB1. intros E. injection E as E.
                exact (head_not_in st1 LB LBL0 m1 k1 kq HR1' (in_or_app _ _ _ (or_intror I)) (eq_sym E)). }
              assert (KEEP3 : forall k, In k (LB ++ LBL0) -> In k (LB ++ LBL3)).
              { intros kq Ik. apply in_app_or in Ik. destruct Ik as [I | I]; apply in_or_app; [left; exact I | right].
                exact (KEEP3' kq I). }
              assert (MK3 : forall b, In b (gz_blks g0) ->
                              bmapS (DState.d_blocks d3) LBL3 b = bmapS (DState.d_blocks d0) LBL0 b).
              { intros b Ib. destruct (HINg b Ib) as (kq & Lk & _).
                assert (LU0 : ZHooksD.blk_lookup b (DState.d_blocks d0) = Some (blk_id kq, blk_size kq))
                  by exact (GZ_BMAP_LOOKUP _ _ b kq HL0 Lk).
                assert (NB : b <> bi).
                { intros ->. pose proof (GzKeepSeqP.lookup_some_mem_k _ bi _ LU0) as Hm.
                  rewrite Forall_forall in LT0. pose proof (LT0 _ Hm) as H. cbn in H.
                  rewrite Ebi in H. rewrite Z2N.id in H by (first [clear - AN0; lia | lia]). first [clear - H; lia | lia]. }
                assert (LU1 : ZHooksD.blk_lookup b (DState.d_blocks d1) = ZHooksD.blk_lookup b (DState.d_blocks d0)).
                { rewrite EB1. cbn [ZHooksD.blk_lookup].
                  destruct (N.eqb_spec bi b) as [E | _]; [exfalso; exact (NB (eq_sym E)) | reflexivity]. }
                pose proof (GZ_RHEAP_NODUP st1 _ m1 HR1) as NDb1. rewrite map_app in NDb1.
                assert (Lk1 : bmapS (DState.d_blocks d1) LBL1 b = Some kq).
                { apply (GZ_BMAP_KEEP _ _ _ _ b kq HL0 LR1 (NoDup_app_remove_l _ _ NDb1) Lk LU1).
                  rewrite EL1. right. exact (BMAP_IN _ _ _ _ Lk). }
                assert (Lk2 : bmapS (DState.d_blocks d2) LBL1 b = Some kq) by (rewrite EB2; exact Lk1).
                rewrite (BM3 b kq ltac:(intros [E | []]; exact (NB (eq_sym E))) Lk2). exact (eq_sym Lk). }
              assert (MG5 : DrvAgree.magree psegsUS P m0 m5).
              { apply (DrvAgree.magree_trans psegsUS P m0 m4 m5 MG4).
                apply (magree_call (LB ++ LBL1) (SP + -32) _ P m4 m5 st2 HR4 RPf).
                intros a Ha. split; [exact (INBL _ INCL1 a Ha) |].
                intros Hf. exact (APART1 a (PIN a Ha) (FRESH1 a Hf)). }
              assert (C4856' : rw_cells psegsUS m5 (p + 48) [C8 (Z_to_bv 64 inb); C8 (Z_to_bv 64 0)]).
              { apply (cells_kept_call (LB ++ LBL1) (SP + -32) _ m4 m5 st2 (p + 48) _ HR4 RPf); [| exact C4856].
                intros a Ha. cbn in Ha. split; [apply INB1; clear - Ha; lia |].
                intros Hf. exact (APART1 a (INB0 a ltac:(clear - Ha; lia)) (FRESH1 a Hf)). }
              assert (FR5 : rw_cells psegsUS m5 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
              { refine (frame_kept LB LBL1 SP _ m4 m5 [CB 8 j; C8 r9; C8 r8; C8 r1] st2 HR4 HSPA ltac:(lia) RPf _ eq_refl
                          FR4).
                intros a Ha [Hf | Hxs]; [| exact (HFX' a Ha Hxs)].
                pose proof (FRESH1 a Hf) as HF1. first [clear - Ha HF1 K1B HSPA; lia | lia]. }
              assert (CP5 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                              (Z_to_bv 64 (SP + -32)) tp LB LBL0
                              (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m5
                              LBL3 fc3 B).
              { eapply (cpost_mono _ _ _ _ (fun a => p + 48 <= a < p + 64)).
                - eapply (cpost_restrict _ _ _ _
                            (fun a => (p + 48 <= a < p + 64) \/ gz_blks_fp (bmapS (DState.d_blocks d2) LBL1) [bi] a));
                    [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 Hcpf) |].
                  intros a [Ha | Hf] HC; [exact Ha |]. exfalso.
                  apply (GZ_RCLIENT_FRESH st1 (LB ++ LBL0) (LB ++ LBL1) m1 (bv_unsigned (Z_to_bv 64 (SP + -32))) a HR1);
                    [| | | exact HC].
                  + destruct Hf as (b & kq & Ib & Lk & Ha). exists kq. split; [| exact Ha].
                    apply in_or_app. right. exact (BMAP_IN _ _ _ _ Lk).
                  + intros IB. exact (APART1 a IB (FRESH1 a Hf)).
                  + rewrite USP. pose proof (FRESH1 a Hf) as HF1. first [clear - HF1 K1B HSPA; lia | lia].
                - intros a Ha. left. left. cbv beta in Ha. first [clear - Ha; lia | lia]. }
               
              match goal with |- implM _ ?C _ ?Q _ => set (CR := C) end.
              apply (implM_evt psegsUS CR st3 Q1 (fun ms => implM psegsUS CR st3 Q1 ms)); [| intros ms Hm; exact Hm].
              eapply GzLookWalkU.gl_158. apply evt_done. unfold CR.
              assert (LKx : GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3)
                by (intros x e kq _ _ Mk; exact (KEEP3' kq (BMAP_IN _ _ _ _ Mk))).
              assert (ESCx : DState.d_sched32 d3 = DState.d_sched32 d0) by congruence.
              assert (ECFx : DState.d_cfg d3 = DState.d_cfg d0) by congruence.
              assert (ANx : DState.d_alloc_n d0 <= DState.d_alloc_n d3 <= DState.d_alloc_n d0 + 3) by lia.
              assert (ESYSx : DslZlibS.zt_sys (DState.d_t d3) = DslZlibS.zt_sys (DState.d_t d0))
                by (rewrite ES3; exact ES2).
              assert (RF2x : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d3))) by (unfold fb_ok; rewrite ESYSx; exact Hf2).
              assert (SWx : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3))) by (rewrite ESYSx; exact HSW).
              assert (EERRx : - 2^31 <= DslZlibS.zt_errno (DState.d_t d3) < 2^31)
                by (rewrite EE3, EE2; unfold DslZlibS.ENOMEM; lia).
              exact (look1_tail g0 m5 st3 d3 LBL3 F3 fc3 _ _ _ _ _ _ _ _ _ _ _ _ _ CP5 LKx ESCx ECFx ANx RF2x SWx EERRx
                       (gzrep_recell_io m0 m5 _ _ p g0 inb 0 Hrep I00 O00 NL0 AIZ N00 MK3 MG5 C4856')
                       (in_heap_keep _ _ g0 (LB ++ LBL0) (LB ++ LBL3) Hheap MK3 KEEP3) MK3 eq_refl eq_refl Hrh Hmok I00 N00
                       FR5). }
           
          cbn [GzMallocCalleeS.malloc_res] in Hres1. destruct Hres1 as (Einb & ELB1 & ED1). subst inb LBL1.
          assert (EB1 : DState.d_blocks d1 = DState.d_blocks d0) by (rewrite ED1; reflexivity).
          assert (ES1 : DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d0)) by (rewrite ED1; reflexivity).
          assert (EE1 : DslZlibS.zt_errno (DState.d_t d1) = DslZlibS.ENOMEM) by (rewrite ED1; reflexivity).
          unfold la_cases. cbv beta iota zeta. rewrite (set_io_none g0 I00 O00).
           
          assert (REST : forall (m5 : mem) (st3 : PState) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
                     (LBL3 : list block) (F3 : bvmap 5 word) (fc3 : bv 32)
                     (y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
            GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
              (Z_to_bv 64 (SP + -32)) tp LB LBL0
              (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m5 LBL3 fc3 B ->
            GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3 ->
            DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
            DState.d_alloc_n d0 <= DState.d_alloc_n d3 <= DState.d_alloc_n d0 + 2 ->
            DslZlibS.zt_sys (DState.d_t d3) = DslZlibS.zt_sys (DState.d_t d0) ->
            - 2^31 <= DslZlibS.zt_errno (DState.d_t d3) < 2^31 ->
            gzrep psegsUS gz_defrep gz_infrep m5 (bmapS (DState.d_blocks d3) LBL3) p g0 ->
            gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g0 (LB ++ LBL3) ->
            (forall b, In b (gz_blks g0) -> bmapS (DState.d_blocks d3) LBL3 b = bmapS (DState.d_blocks d0) LBL0 b) ->
            rw_cells psegsUS m5 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
            rw_cells psegsUS m5 (p + 48) [C8 (Z_to_bv 64 0)] ->
            implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                             (fun hk => ZIface.sbind (GzReadM.gz_free_opt hk None) (fun _ =>
                                ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                  (fun g2 => ZIface.sret (false, g2)))) d3) st3 Q1
              (MS (mkR (Z_to_bv 64 GzLookWalkU.GL_150) (Z_to_bv 64 (SP + -32)) gp tp y5 y6 y7 (Z_to_bv 64 p) y9 y10 y11
                       y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
                  F3 (Z_to_bv 64 GzLookWalkU.GL_150) fc3 None m5 (seg_rom psegsUS))).
          { intros m5 st3 d3 LBL3 F3 fc3 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
              CPx LKx ESCx ECFx ANx ESYSx EERRx REPx IHx MKx FRx C48x.
            apply (GzErrorNullU.zliftS_run_eq _
                     (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                                  (fun g2 => ZIface.sret (false, g2)))); [reflexivity |].
            match goal with |- implM _ ?C _ ?Q _ => set (CR := C) end.
            apply (implM_evt psegsUS CR st3 Q1 (fun ms => implM psegsUS CR st3 Q1 ms)); [| intros ms Hm; exact Hm].
            eapply (GzLookWalkU.gl_150 _ p 0 m5 F3 fc3); [exact HP0 | exact HPB64 | exact C48x |].
            eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rfree_null_spec; reflexivity |].
            intros ms' ->.
            rewrite (ret_pc_even GzLookWalkU.GL_158); [| unfold GzLookWalkU.GL_158; lia | reflexivity].
            eapply GzLookWalkU.gl_158. apply evt_done. unfold CR.
            assert (ANx' : DState.d_alloc_n d0 <= DState.d_alloc_n d3 <= DState.d_alloc_n d0 + 3) by lia.
            assert (RF2x : fb_ok (gz_fd g0) (DslZlibS.zt_sys (DState.d_t d3))) by (unfold fb_ok; rewrite ESYSx; exact Hf2).
            assert (SWx : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3))) by (rewrite ESYSx; exact HSW).
            exact (look1_tail g0 m5 st3 d3 LBL3 F3 fc3 y5 y6 y7 y9 y13 y14 y15 y16 y17 y28 y29 y30 y31 CPx LKx ESCx ECFx ANx'
                     RF2x SWx EERRx REPx IHx MKx eq_refl eq_refl Hrh Hmok I00 N00 FRx). }
           
          match goal with |- implM _ ?C _ ?Q _ => set (CA := C) end.
          apply (implM_evt psegsUS CA st2 Q1 (fun ms => implM psegsUS CA st2 Q1 ms)); [| intros ms Hm; exact Hm].
          eapply (GzLookWalkU.gl_e4i0 _ p outb (Z_to_bv 64 oa) m3 F2 fc2);
            [exact HP0 | exact HPB64 | exact ONR | exact MI3 | exact C48c | exact C56d |].
          intros m4 MU4 WM4 MI4 C56e.
          eapply GzLookWalkU.gl_14c.
           
          assert (MG4 : DrvAgree.magree psegsUS P m0 m4).
          { apply (DrvAgree.magree_trans psegsUS P m0 m3 m4 MG3).
            apply (mg_weak _ P m3 m4 (DrvAgree.magree_of_munch psegsUS _ m3 m4 MU4 WM4)).
            intros a (_ & Ha). cbn [Frame.outside]. split; [lia | exact I]. }
          assert (FR4 : rw_cells psegsUS m4 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1])
            by exact (cells_munch_above m3 m4 (SP + -32) _ (p + 56) (p + 64) FR3 MU4 WM4 ltac:(lia)).
          assert (C48d : rw_cells psegsUS m4 (p + 48) [C8 (Z_to_bv 64 0)])
            by exact (cells_munch_below m3 m4 (p + 48) _ (p + 56) (p + 64) C48c MU4 WM4 ltac:(cbn; lia)).
          assert (C4856 : rw_cells psegsUS m4 (p + 48) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 outb)]).
          { apply (GzAvailPfU.rw_cells_join2 m4 (p + 48) [C8 (Z_to_bv 64 0)] [C8 (Z_to_bv 64 outb)] C48d).
            replace (p + 48 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0)])) with (p + 56) by (cbn; lia). exact C56e. }
          assert (CP4 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                          (Z_to_bv 64 (SP + -32)) tp LB LBL0 (fun a => p + 48 <= a < p + 64) lo m0 st2 d2 m4 LBL2 fc2 B).
          { eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                      rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                      GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                      _ _ m0 st0 d0 LB LBL0 (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 (SP + -32))
                      (Z_to_bv 64 (SP + -32)) tp fc0 fc2 lo B m0 m3 m4 _ _ st2 d2 LBL2 CPRE);
              [ rewrite USP; lia | intros; reflexivity | exact (wmono_refl psegsUS m0) | exact CP3 | | exact WM4
              | exact MI4 | | intros a Ha; left; cbv beta in Ha |- *; lia ].
            - intros x _ Hn. apply MU4. cbn [Frame.outside]. split; [| exact I]. intros Hxw. apply Hn.
              split; [first [clear - Hxw; lia | lia] | apply INB2; first [clear - Hxw; lia | lia]].
            - rewrite USP. exact (stk_empty _ _ (proj1 SPB) (proj2 SPB)). }
          destruct ro as [[bo fo]|].
          2:{  
            cbn [GzMallocCalleeS.malloc_res] in Hres2. destruct Hres2 as (Eoutb & ELB2 & ED2). subst outb LBL2.
            assert (EB2 : DState.d_blocks d2 = DState.d_blocks d0)
              by (transitivity (DState.d_blocks d1); [rewrite ED2; reflexivity | exact EB1]).
            assert (ES2 : DslZlibS.zt_sys (DState.d_t d2) = DslZlibS.zt_sys (DState.d_t d0))
              by (transitivity (DslZlibS.zt_sys (DState.d_t d1)); [rewrite ED2; reflexivity | exact ES1]).
            assert (EE2 : DslZlibS.zt_errno (DState.d_t d2) = DslZlibS.ENOMEM) by (rewrite ED2; reflexivity).
            eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rfree_null_spec; reflexivity |].
            intros ms' ->.
            rewrite (ret_pc_even GzLookWalkU.GL_150); [| unfold GzLookWalkU.GL_150; lia | reflexivity].
            apply evt_done. unfold CA.
            apply (GzErrorNullU.zliftS_run_eq _
                     (fun hk => ZIface.sbind (GzReadM.gz_free_opt hk None) (fun _ =>
                        ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                          (fun g2 => ZIface.sret (false, g2))))); [reflexivity |].
            apply (REST m4 st2 d2 LBL0 F2 fc2).
            - eapply cpost_mono; [exact CP4 |]. intros a Ha. left. left. cbv beta in Ha. first [clear - Ha; lia | lia].
            - intros x e kq _ _ Mk. exact (BMAP_IN _ _ _ _ Mk).
            - congruence.
            - congruence.
            - lia.
            - exact ES2.
            - rewrite EE2. unfold DslZlibS.ENOMEM. lia.
            - rewrite EB2. exact (gzrep_recell_io m0 m4 _ _ p g0 0 0 Hrep I00 O00 NL0 AIZ N00 (fun b _ => eq_refl) MG4 C4856).
            - rewrite EB2. exact Hheap.
            - intros b _. rewrite EB2. reflexivity.
            - exact FR4.
            - exact C48d. }
          {  
          cbn [GzMallocCalleeS.malloc_res] in Hres2.
          destruct Hres2 as (Ebo & k2 & junk2 & EL2 & Ak2 & Sk2 & ED2 & CJ2).
          assert (EB2 : DState.d_blocks d2 = (bo, (blk_id k2, (2 * gz_want g0) mod 4294967296)) :: DState.d_blocks d1)
            by (rewrite ED2; reflexivity).
          assert (ES2 : DslZlibS.zt_sys (DState.d_t d2) = DslZlibS.zt_sys (DState.d_t d0))
            by (transitivity (DslZlibS.zt_sys (DState.d_t d1)); [rewrite ED2; reflexivity | exact ES1]).
          assert (EE2 : DslZlibS.zt_errno (DState.d_t d2) = DslZlibS.ENOMEM)
            by (transitivity (DslZlibS.zt_errno (DState.d_t d1)); [rewrite ED2; reflexivity | exact EE1]).
          assert (MB2 : bmapS (DState.d_blocks d2) LBL2 bo = Some k2) by (rewrite EB2, EL2; apply GZ_BMAP_HEAD0).
          assert (HR3' : RHEAP st2 (LB ++ k2 :: LBL0) m3) by (rewrite <- EL2; exact HR3).
          assert (K2B : 0 <= blk_addr k2 /\ blk_addr k2 + blk_size k2 <= ATOP).
          { assert (IK2 : In k2 (LB ++ LBL2)) by (rewrite EL2; apply in_or_app; right; left; reflexivity).
            pose proof (GZ_RHEAP_BELOW st2 (LB ++ LBL2) m3 k2 HR3 IK2) as (B1 & B2 & B3). lia. }
          assert (FRESH2 : forall a, gz_blks_fp (bmapS (DState.d_blocks d2) LBL2) [bo] a ->
                             blk_addr k2 <= a < blk_addr k2 + blk_size k2).
          { intros a (b & kq & [<- | []] & Lk & Ha). rewrite MB2 in Lk. injection Lk as <-. exact Ha. }
          assert (APART2 : forall a, GzCallP.gz_in_blks (LB ++ LBL0) a -> ~ (blk_addr k2 <= a < blk_addr k2 + blk_size k2)).
          { intros a (kq & Ik & Ha) Ha2.
            destruct (head_apart st2 LB LBL0 m3 k2 kq HR3' Ik) as [Hh | Hh]; clear - Ha Ha2 Hh; lia. }
          apply evt_done. unfold CA.
          assert (RUNF : GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => ZHooksS.gh_free hk bo) [bo] (fun _ _ => True))
            by (apply GzRunFacts.gz_runL_free; [left; reflexivity | exact I]).
          assert (CPREF : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                            FREE_STACK_S 0 m4 st2 d2 LB LBL2 (Z_to_bv 64 GzLookWalkU.GL_150) (Z_to_bv 64 (SP + -32)) tp
                            fc2 lo B).
          { apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                     RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                     (GZLOOK_DEPTH_SU - 32) GzReadP.GZLOOK_TICKS_S FREE_STACK_S 0 m0 st0 d0 LB LBL0
                     (Z_to_bv 64 GzLookWalkU.GL_d0) (Z_to_bv 64 GzLookWalkU.GL_150) (Z_to_bv 64 (SP + -32)) tp fc0 lo B
                     (fun a => p + 48 <= a < p + 64) st2 d2 m4 LBL2 fc2 CPRE CP4).
            - intros a Ha. apply (fp_in_blks _ p g0 (LB ++ LBL0) a Hheap SELF0). left. cbv beta in Ha. clear - Ha. lia.
            - intros i Hi Hxi.
              assert (IB : GzCallP.gz_in_blks (LB ++ LBL0) (bv_unsigned tp - 48 + i)).
              { apply (fp_in_blks _ p g0 (LB ++ LBL0) _ Hheap SELF0). left. cbv beta in Hxi. clear - Hxi. lia. }
              apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0 (bv_unsigned tp - 48 + i) HR IB). rewrite TP. first [clear - Hi; lia | lia].
            - clear - HD_FREE; lia.
            - vm_compute. reflexivity.
            - congruence.
            - congruence.
            - first [clear - AN0 AN1 AN2 BUD0 Ent1 Ent2; lia | lia].
            - first [clear - AN0 AN1 AN2 BUD0 Ent1 Ent2; lia | lia]. }
          apply (GzErrorNullU.zliftS_run_eq _
                   (fun hk => ZIface.sbind (ZHooksS.gh_free hk bo) (fun u =>
                      ZIface.sbind (GzReadM.gz_free_opt hk None) (fun _ =>
                        ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                          (fun g2 => ZIface.sret (false, g2)))))); [reflexivity |].
          eapply (callee_seq_keU psegsUS (fun hk => ZHooksS.gh_free hk bo)
                    (fun _ hk => ZIface.sbind (GzReadM.gz_free_opt hk None) (fun _ =>
                        ZIface.sbind (GzErrorS.gz_error_h hk g0 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                          (fun g2 => ZIface.sret (false, g2))))
                    (fun _ => 0) 0 0 [bo] (fun _ _ => True) d2 st2 _ Q1 _
                    (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RUNF) ltac:(intros a; lia)).
          + intros u. apply GzReadLfrS.lfr_of_lf.
            apply GzReadLfrS.lf_bind; [apply GzReadLfrS.free_opt_lf | intros u'].
            apply GzReadLfrS.lf_bind; [apply GzReadLfrS.error_h_lf | intros g2]. apply GzReadLfrS.lf_ret.
          + intros u kept gh _ SWg.
            destruct (tot_bind _ _ (tot_free_opt None)
                        (fun _ => tot_bind _ _ (tot_error_mem g0 (Some GzReadM.msg_oom) MO0) (fun g2 => tot_ret (false, g2)))
                        gh SWg) as (b & gh3 & E & S3 & C3 & _).
            exists b, gh3. exact (conj E (conj S3 C3)).
          + exact SW2.
          + constructor; [intros [] | constructor].
          + intros x [<- | []]. rewrite EB2. left. reflexivity.
          + exact ND3.
          + exact (proj1 ID3).
          + lia.
          + lia.
          +  
            eapply HFREE; [| exact MB2 | rewrite Ak2; apply ulit; lia | exact CPREF].
            apply (ids_listed_one d2 LBL2 bo k2); [| exact MB2 | rewrite EL2; left; reflexivity].
            rewrite EB2. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate.
          +  
            intros u es3 d3 st3 ms3 gh3 Erun3 Eerr3 Esys3 RW3 EVO3 Ent3 Ean3 Esc3 Ecf3 SW3 OK3 HQ3.
            unfold GzCloseCalleeS.callee_post in HQ3. cbv beta iota in HQ3.
            destruct HQ3 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & F3 & fc3 & m5
                             & LBL3 & Ems3 & Hcpf & Hfreed & _).
            subst ms3.
            rewrite (ret_pc_even GzLookWalkU.GL_150); [| unfold GzLookWalkU.GL_150; lia | reflexivity].
            pose proof Hcpf as ((MI5 & ST5 & _ & HR5 & LR5 & RPf & _) & _ & ND5 & ID5).
            rewrite USP, TP in RPf.
            destruct Hfreed as (ED3 & LK3 & KL3 & BM3).
            pose proof CPREF as ((HR4 & _) & _).
            assert (ES3 : DslZlibS.zt_sys (DState.d_t d3) = DslZlibS.zt_sys (DState.d_t d2)) by (rewrite ED3; reflexivity).
            assert (EE3 : DslZlibS.zt_errno (DState.d_t d3) = DslZlibS.zt_errno (DState.d_t d2))
              by (rewrite ED3; reflexivity).
            assert (EA3 : DState.d_alloc_n d3 = DState.d_alloc_n d2) by (rewrite ED3; reflexivity).
            assert (ESC3 : DState.d_sched32 d3 = DState.d_sched32 d2) by (rewrite ED3; reflexivity).
            assert (ECF3 : DState.d_cfg d3 = DState.d_cfg d2) by (rewrite ED3; reflexivity).
             
            assert (KEEP3' : forall k, In k LBL0 -> In k LBL3).
            { intros kq I. apply KL3; [rewrite EL2; right; exact I |].
              intros b [<- | []]. rewrite MB2. intros E. injection E as E.
              exact (head_not_in st2 LB LBL0 m3 k2 kq HR3' (in_or_app _ _ _ (or_intror I)) (eq_sym E)). }
            assert (KEEP3 : forall k, In k (LB ++ LBL0) -> In k (LB ++ LBL3)).
            { intros kq Ik. apply in_app_or in Ik. destruct Ik as [I | I]; apply in_or_app; [left; exact I | right].
              exact (KEEP3' kq I). }
            assert (MK3 : forall b, In b (gz_blks g0) ->
                            bmapS (DState.d_blocks d3) LBL3 b = bmapS (DState.d_blocks d0) LBL0 b).
            { intros b Ib. destruct (HINg b Ib) as (kq & Lk & _).
              assert (Lk1 : bmapS (DState.d_blocks d1) LBL0 b = Some kq) by (rewrite EB1; exact Lk).
              assert (LU1 : ZHooksD.blk_lookup b (DState.d_blocks d1) = Some (blk_id kq, blk_size kq))
                by exact (GZ_BMAP_LOOKUP _ _ b kq LR1 Lk1).
              assert (NB : b <> bo).
              { intros ->. pose proof (GzKeepSeqP.lookup_some_mem_k _ bo _ LU1) as Hm.
                pose proof (proj1 ID1) as LT1. rewrite Forall_forall in LT1. pose proof (LT1 _ Hm) as H. cbn in H.
                rewrite Ebo in H. rewrite Z2N.id in H by (first [clear - AN0 AN1; lia | lia]). first [clear - H; lia | lia]. }
              assert (LU2 : ZHooksD.blk_lookup b (DState.d_blocks d2) = ZHooksD.blk_lookup b (DState.d_blocks d1)).
              { rewrite EB2. cbn [ZHooksD.blk_lookup].
                destruct (N.eqb_spec bo b) as [E | _]; [exfalso; exact (NB (eq_sym E)) | reflexivity]. }
              pose proof (GZ_RHEAP_NODUP st2 _ m3 HR3) as NDb2. rewrite map_app in NDb2.
              assert (Lk2 : bmapS (DState.d_blocks d2) LBL2 b = Some kq).
              { apply (GZ_BMAP_KEEP _ _ _ _ b kq LR1 LR3 (NoDup_app_remove_l _ _ NDb2) Lk1 LU2).
                rewrite EL2. right. exact (BMAP_IN _ _ _ _ Lk1). }
              rewrite (BM3 b kq ltac:(intros [E | []]; exact (NB (eq_sym E))) Lk2). exact (eq_sym Lk). }
             
            assert (MG5 : DrvAgree.magree psegsUS P m0 m5).
            { apply (DrvAgree.magree_trans psegsUS P m0 m4 m5 MG4).
              apply (magree_call (LB ++ LBL2) (SP + -32) _ P m4 m5 st2 HR4 RPf).
              intros a Ha. split; [exact (INBL _ (fun k Ik => INCL2 k (INCL1 k Ik)) a Ha) |].
              intros Hf. exact (APART2 a (PIN a Ha) (FRESH2 a Hf)). }
            assert (C4856' : rw_cells psegsUS m5 (p + 48) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 outb)]).
            { apply (cells_kept_call (LB ++ LBL2) (SP + -32) _ m4 m5 st2 (p + 48) _ HR4 RPf); [| exact C4856].
              intros a Ha. cbn in Ha. split; [apply INB2; first [clear - Ha; lia | lia] |].
              intros Hf. exact (APART2 a (INB0 a ltac:(lia)) (FRESH2 a Hf)). }
            destruct (GzAvailPfU.rw_cells_split2 m5 (p + 48) [C8 (Z_to_bv 64 0)] [C8 (Z_to_bv 64 outb)] C4856')
              as [C48e _].
            assert (FR5 : rw_cells psegsUS m5 (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1]).
            { refine (frame_kept LB LBL2 SP _ m4 m5 [CB 8 j; C8 r9; C8 r8; C8 r1] st2 HR4 HSPA ltac:(lia) RPf _ eq_refl FR4).
              intros a Ha [Hf | Hxs]; [| exact (HFX' a Ha Hxs)].
              pose proof (FRESH2 a Hf) as HF2. first [clear - Ha HF2 K2B HSPA; lia | lia]. }
             
            assert (CP5 : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                            (Z_to_bv 64 (SP + -32)) tp LB LBL0
                            (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.no_buf a) lo m0 st3 d3 m5
                            LBL3 fc3 B).
            { eapply (cpost_mono _ _ _ _ (fun a => p + 48 <= a < p + 64)).
              - eapply (cpost_restrict _ _ _ _
                          (fun a => (p + 48 <= a < p + 64) \/ gz_blks_fp (bmapS (DState.d_blocks d2) LBL2) [bo] a));
                  [exact (cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 Hcpf) |].
                intros a [Ha | Hf] HC; [exact Ha |]. exfalso.
                apply (GZ_RCLIENT_FRESH st2 (LB ++ LBL0) (LB ++ LBL2) m3 (bv_unsigned (Z_to_bv 64 (SP + -32))) a HR3);
                  [| | | exact HC].
                + destruct Hf as (b & kq & Ib & Lk & Ha). exists kq. split; [| exact Ha].
                  apply in_or_app. right. exact (BMAP_IN _ _ _ _ Lk).
                + intros IB. exact (APART2 a IB (FRESH2 a Hf)).
                + rewrite USP. pose proof (FRESH2 a Hf) as HF2. first [clear - HF2 K2B HSPA; lia | lia].
              - intros a Ha. left. left. cbv beta in Ha. first [clear - Ha; lia | lia]. }
            apply (REST m5 st3 d3 LBL3 F3 fc3).
            * exact CP5.
            * intros x e kq _ _ Mk. exact (KEEP3' kq (BMAP_IN _ _ _ _ Mk)).
            * congruence.
            * congruence.
            * lia.
            * rewrite ES3. exact ES2.
            * rewrite EE3, EE2. unfold DslZlibS.ENOMEM. lia.
            * exact (gzrep_recell_io m0 m5 _ _ p g0 0 outb Hrep I00 O00 NL0 AIZ N00 MK3 MG5 C4856').
            * exact (in_heap_keep _ _ g0 (LB ++ LBL0) (LB ++ LBL3) Hheap MK3 KEEP3).
            * exact MK3.
            * exact FR5.
            * exact C48e. }
    Qed.
  End Look1.

  Lemma look1_allocU : look1_alloc_stmt.
  Proof.
    unfold look1_alloc_stmt.
    intros p SP lo B r1 r8 r9 gp tp j LB g0 m0 st0 d0 LBL0 F0 fc0
      v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 k QP
      HP0 HP8 HPB HSPA HSP64 CPRE Hrep Hheap Hrh Hmok Hwq Hui Hwb Hhow HSZ HHV0 Hd Hx HFX FR0 HKF HKL HKT HQ HK.
     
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
     
    eapply (callee_seq_keU psegsUS
              (fun hk => GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g0) k
              (fun _ => 3) 3 3 (gz_blks g0) (GzReadRunPf.rlaW g0) d0 st0
              (fun r st1 ms1 => (exists kept, GzReadRunPf.rlaW g0 (fst r) kept) ->
                 GzKeepSeqP.gz_oldkeep d0 (snd r) -> DState.d_alloc_n (snd r) <= DState.d_alloc_n d0 + 3 ->
                 implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (fst r)) (snd r)) st1 QP ms1)
              QP _
              (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _
                 (GzReadRunPf.gz_look_alloc_runW GzReadUiPf.gz_init2_ui ZHooksD.G0 g0
                    ltac:(intros x y; unfold ZHooksD.G0; lia) IL0 Hrh (conj Hwb (conj Hwq Hui))))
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
      exact (look1_inner p SP lo B r1 r8 r9 gp tp j LB g0 m0 st0 d0 LBL0 F0 fc0 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31 k QP HP0 HP8 HPB HSPA HSP64 CPRE Hrep Hheap Hrh Hmok Hwq Hui Hwb Hhow HSZ HHV0 Hd Hx HFX FR0 HKF HKL HKT HQ HK).
    -  
      intros a es d1 st1 ms1 gh1 _ _ _ RWa _ Ent Ean _ _ _ OKP HQ1.
      apply HQ1; [exists (GzRunS.gz_kept (gz_blks g0) es); exact RWa | exact OKP |].
      cbv beta in Ent.
      assert (AN1 : DState.d_alloc_n d1 = DState.d_alloc_n d0 + Z.of_nat (GzRunS.gz_ntick es))
        by (rewrite Ean; unfold GzRunFacts.gz_tick_end; apply ZLiftFacts.ticks_eq; lia).
      cbn [snd]. lia.
  Qed.
End GzLookAllocU.
