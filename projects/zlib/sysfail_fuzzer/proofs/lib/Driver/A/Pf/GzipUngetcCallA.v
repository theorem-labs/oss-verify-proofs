(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzRdOpsM GzErrorS StrError ZHooksS GzipBufferedUngetc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzCallInstSA GzFreeRouteKitA GzStateA GzRdOpsKSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrPfA GzUngetcFrameA GzUngetcWalkA GzUngetcWalkSeekA GzUngetcCutsA
  GzipUngetcInputsA GzipUngetcPushA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcBufferedMainA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation heap := (C.gzc_AHEAPA AI).
#[local] Abbreviation wz := (Z_to_bv 64).

Definition field := @GzipUngetcBufferedMainA.field.
Definition call_post := @GzipUngetcBufferedMainA.call_post.
Arguments call_post {rc}.

Section Call.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (depth : Z).
  #[local] Abbreviation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi heap
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l => AMalloc_iface.aresv_ok l resv) depth).
  #[local] Abbreviation post := (@GzCallA.gz_call_postA rc psegsAS heap (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).
  Theorem buffered L R m st d lb lib fk lo B g c p sf f low
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) :
    192 <= depth -> 0 < p -> 0 <= c < 2^31 ->
    pre GzRdOpsP.GZUNGETC_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
    let map := bmapA (DState.d_blocks d) lib in
    GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m map p g ->
    gz_in_heapA map g (lb ++ lib) -> GzRdOpsKSA.rdo_hpreKA g ->
    GzipBufferedUngetc.initialized g -> (0 < gz_have g -> 0 < gz_next g) ->
    rw_cells psegsAS m (bv_unsigned sp + -192)
      (GzUngetcWalkA.gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    rw_cells psegsAS m (bv_unsigned sp + -112) [C8 (wz (p+120))] ->
    ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
           (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f c g) d) st
      (fun r st' R' ms => let '(res,d') := r in
        exists v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 m',
          ms = MS (mkR ra sp gp tp v0 v1 v2 s0 s1 (wz (fst res)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 v3 v4 v5 v6) F (ret_pc ra) fc None m' (seg_rom psegsAS)
          /\ post sp tp L R lb lib fk (fun x => gzfpA map p g x \/ GzReadP.no_buf x) lo m st' d' m' lib fc B R'
          /\ GzCallA.gz_lkeepA d d' lib lib
          /\ GzRdOpsKSA.rdo_hpostWRKA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p res m map m' (bmapA (DState.d_blocks d') lib)
          /\ (gz_size (snd res) = 0 -> gz_how (snd res) = LOOK /\ gz_again (snd res) = 0))
      (MS (mkR xra (wz (bv_unsigned sp + -192)) gp tp t0 t1 t2 (wz c) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
            (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
          F (wz GzUngetcCutsA.GZUA_SEEKT) fc None m (seg_rom psegsAS)).
  Proof.
    intros fits nonnull character entry map represented owned hpre ready next saved spill.
    destruct (GzRdOpsNrPfA.nr_entryA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
      C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
      (fun l => AMalloc_iface.aresv_ok l resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA)
      ltac:(apply C.gzc_aheap_fp_lawA) ltac:(apply C.gzc_rt_shbase_lawA)
      depth GzRdOpsP.GZUNGETC_TICKS_W 192 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) entry represented owned)
      as (valid & stack & geometry & footprint & handle_stack & [null|(_ & handle_footprint)] &
          hp_range & floor & room & heap_bounds); [lia|].
    pose proof represented as (pa & ma & ia & oa & nx & stream & junk & how & eof & rs & fn & ni & no & ao &
      pad1 & pad2 & zr1 & zr2 & self & cells & pd1 & pd2 & z1 & z2 & ranges & rest & _ & _ & apart & block).
    assert (skip_cell : rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))])
      by (eapply (field m p _ 112%nat _ cells); reflexivity).
    pose proof ready as (_ & _ & zero_skip & _). rewrite zero_skip in skip_cell.
    apply GzFreeRouteKitA.implMDA_prefixA.
    eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=0); [exact nonnull|lia|exact valid|exact (proj1 footprint)|
      exact block|exact handle_footprint|exact skip_cell| |intros; contradiction].
    intros _. eapply GzUngetcWalkSeekA.gzua_noseek with (c:=c); [lia| |lia].
    intros _. apply ExecF.evtF_done. eapply GzipUngetcBufferedMainA.main; eassumption.
  Qed.
End Call.
