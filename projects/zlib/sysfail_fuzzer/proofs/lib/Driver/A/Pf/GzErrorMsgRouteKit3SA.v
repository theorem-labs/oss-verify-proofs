(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowA LayoutA DASImg StackA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a Callee6a CalleeF6a CalleeI6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_strlenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrPathBr2A GzErrorMsgRouteKit2SA.
Import ListNotations.
Open Scope Z_scope.

Section GzErrorMsgRouteKit3SA.
  Context {rc : runConstT}.
  Variable AI : AMallocIface.
  Hypothesis HT8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMallocTail.ablock_tail8 AI.

  Lemma gemr_strlen_heap2A :
    forall L RNG st LB (m : word -> option byte) (pp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr)
           (a n' q : Z) (str : list byte),
      AHEAP AI L RNG st LB m ->
      In (HB pp a n') LB -> Z.of_nat (length str) + 1 <= n' ->
      bytes_at asegs m a (str ++ [Z_to_bv 8 0]) ->
      ~ In (Z_to_bv 8 0) str ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs m a
        (Z.of_nat (length str) + 1) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeI6a.rt_real_slots m ->
      mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK ->
      q <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m q
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK)
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK ->
      ATOP + 8 <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK ->
      rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_lo
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_lo) ->
      rng RNG (q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK)
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK ->
      0 <= a ->
      exists slack : list byte, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_strlenA.strlen_okA RNG m q a str slack.
  Proof.
    intros L RNG st LB m pp a n' q str HAH Hin Hn Hby NN Hshz RTC RRS MI HL S47 SZ0 MAP HLQ FIMG FSTK A0.
    destruct (GzErrPathBr2A.heap_str_slackA AI HT8 L RNG st LB m pp a n' str HAH Hin Hn)
      as (slack & BS & SL & RG & TOP & AW & WSR).
    exists slack.
    apply (GzErrorMsgRouteKit2SA.gemr_strlen_okA RNG m q a str slack Hby NN BS SL A0);
      [ pose proof (@ATOP_hi rc) as AH; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in HL; lia
      | exact Hshz | exact AW | exact RTC | exact RRS | exact MI | exact HL | exact S47 | exact SZ0 | exact MAP
      | left; lia | exact FIMG | exact FSTK | exact RG | exact WSR ].
  Qed.
End GzErrorMsgRouteKit3SA.
