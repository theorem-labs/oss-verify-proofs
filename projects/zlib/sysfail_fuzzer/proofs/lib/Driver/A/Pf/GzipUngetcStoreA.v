(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcStoreModel.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzRdOpsM GzErrorS StrError ZHooksS GzipBufferedUngetc GzipUngetcTail GzipUngetcOperation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzCallInstSA GzFreeRouteKitA GzStateA GzRdOpsKSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrPfA GzUngetcFrameA GzUngetcWalkA GzUngetcWalkSeekA GzUngetcCutsA
  GzipUngetcInputsA GzipUngetcPushA GzipUngetcBufferedMainA GzipUngetcSlideCallA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation heap := (C.gzc_AHEAPA AI).
#[local] Abbreviation wz := (Z_to_bv 64).

Section Call.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (depth : Z).
  #[local] Abbreviation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi heap
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l => AMalloc_iface.aresv_ok l resv) depth).
  #[local] Abbreviation post := (@GzCallA.gz_call_postA rc psegsAS heap (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).
  Theorem push L R m st d lb lib fk lo B g c p low
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (xra t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 : word)
      (F : bvmap 5 word) (fc : bv 32) :
    192 <= depth -> 0 < p -> 0 <= c < 2^31 ->
    pre GzRdOpsP.GZUNGETC_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
    let map := bmapA (DState.d_blocks d) lib in
    GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m map p g ->
    gz_in_heapA map g (lb ++ lib) -> GzRdOpsKSA.rdo_hpreKA g ->
    GzipUngetcTail.space g ->
    rw_cells psegsAS m (bv_unsigned sp + -192)
      (GzUngetcWalkA.gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    rw_cells psegsAS m (bv_unsigned sp + -112) [C8 (wz (p+120))] ->
    evtF psegsAS R (fun ms => let res:=GzipBufferedUngetc.result c g in
        exists v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 m',
          ms = MS (mkR ra sp gp tp v0 v1 v2 s0 s1 (wz (fst res)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 v3 v4 v5 v6) F (ret_pc ra) fc None m' (seg_rom psegsAS)
          /\ post sp tp L R lb lib fk (fun x => gzfpA map p g x \/ GzReadP.no_buf x) lo m st d m' lib fc B R
          /\ GzCallA.gz_lkeepA d d lib lib
          /\ GzRdOpsKSA.rdo_hpostWRKA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p res m map m' (bmapA (DState.d_blocks d) lib)
          /\ (gz_size (snd res) = 0 -> gz_how (snd res) = LOOK /\ gz_again (snd res) = 0))
      (MS (mkR xra (wz (bv_unsigned sp + -192)) gp tp t0 t1 t2 u0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7
            (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
          F (wz GzUngetcCutsA.GZUA_MAIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros fits nonnull character entry map represented owned hpre space saved spill.
    destruct (GzipUngetcStoreModel.position g (proj1 hpre)) as [direct|[used zero]].
    - eapply GzipUngetcBufferedMainA.storage; eassumption.
    - eapply GzipUngetcSlideCallA.storage; eassumption.
  Qed.
End Call.
