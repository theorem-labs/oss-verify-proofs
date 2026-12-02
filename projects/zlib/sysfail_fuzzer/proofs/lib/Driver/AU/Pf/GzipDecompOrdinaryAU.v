(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipInputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipFreshStatement GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInflateLiftAU GzipInflateReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Import -(notations) ZIface InflateState GzHeader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
#[local] Abbreviation psa_so := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation to_ablockS := GzCallAU.to_ablockS.
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation inf_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.

Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipFreshStatement.
Module Lift := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipInflateLiftAU.
Module Returns := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipInflateReturnAU.
Import GzInflCallSAU.
Local Abbreviation AI := AInstanceFSAU.AI_SA.
Local Abbreviation gz_infrep := GzRepsCAU.gz_infrepCA.
Local Abbreviation sm_freeS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free.
Local Abbreviation ck_tabs_shz0S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDecompWalkPfAU GzRdOpsNrLeafPfAU.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzDecompWalkPfAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0 GzDcL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA.
Module Impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module N:=GzRdOpsNrLeafPfAU.
Module H:=GzHandleSAU.
Section Ordinary.
Context {rc:runConstT} (resv:list (Z*Z)) (R:footprint) (d:DSA) (s:PStateA).
Variables (s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)
  (fr:bvmap 5 word) (fc:bv 32) (m:mem) (p had SP:Z).
Local Notation atpc pc status value x y:=(Walk.gdc_at_msAU (AddrAUS.f_gz_decomp+pc) p had status value ra gp tp
    t0 t1 t2 x y a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Local Notation lift f := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 f d).
Variable Q:(Z*list Z*gzst)*DSA->PStateA->footprint->machine_state->Prop.

Theorem dispatch tgt f acc g answer :
  let rv:=GzDcL0.drc answer in let next:=GzDcL0.dacc acc answer in let h:=GzDcL0.dg2 acc g answer in
  let left:=had-Z.of_nat (length next) in
  -2^31<=rv<2^31 -> rv<>Z_STREAM_ERROR -> rv<>Z_NEED_DICT -> rv<>Z_MEM_ERROR -> rv<>Z_DATA_ERROR ->
  0<=left<2^31 -> H.gz_blkA m p -> N.nrl_fpA R 160 SP -> H.gz_fpA R p ->
  (left=0 \/ rv=Z_STREAM_END -> forall x y,Impl.implMDA R (lift (fun _=>GzDcL0.dtail tgt (rv,next,h))) s Q
     (atpc 668 (wz rv) (wz rv) x y)) ->
  (0<left -> rv<>Z_STREAM_END -> forall y,
    Impl.implMDA R (lift (GzDcL.dprog tgt f had rv next h)) s Q
       (atpc 192 (wz 1) (wz rv) (wz left) y)) ->
  Impl.implMDA R (lift (fun hk=>ZIface.sbind (GzDcL0.dafter hk f had acc g answer) (GzDcL0.dtail tgt))) s Q
     (atpc 292 s3 (wz rv) (wz left) a1).
Proof.
  intros rv next h left code stream dict memerr data room block sf hf finish again.
  pose proof (fun hk=>GzDcL0.dafter_other hk f had acc g answer stream dict memerr data) as equation.
  fold rv next h left in equation. change Z_STREAM_END with 1 in *.
  change Z_NEED_DICT with 2 in dict;change Z_STREAM_ERROR with (-2) in stream.
  change Z_MEM_ERROR with (-4) in memerr;change Z_DATA_ERROR with (-3) in data.
  assert (stop : left=0 \/ rv=1 ->
    forall hk, ZIface.sbind (GzDcL0.dafter hk f had acc g answer) (GzDcL0.dtail tgt) (ZHooksS.gs0 d) =
      GzDcL0.dtail tgt (rv,next,h) (ZHooksS.gs0 d)).
  { intros closed hk;rewrite equation.
    assert (test:((left=?0)||(rv=?1))%bool=true)
      by (apply Bool.orb_true_iff;destruct closed;[left|right];now apply Z.eqb_eq).
    rewrite test;reflexivity. }
  destruct (Z.eqb_spec left 0) as [full|room_left].
  - eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
        (fun _=>GzDcL0.dtail tgt (rv,next,h)));[symmetry;apply stop;now left|].
      rewrite full. unfold Impl.implMDA. eapply ITreeAU2.implF_evtF.
    + apply (Walk.gz_decomp_res_full_any_walkAU s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p had rv R SP);
        assumption.
    + intros ms (x & y & ->);apply finish;now left.
  - destruct (Z.eqb_spec rv 1) as [ended|more].
    + eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
        (fun _=>GzDcL0.dtail tgt (rv,next,h)));[symmetry;apply stop;now right|].
      rewrite ended. unfold Impl.implMDA. eapply ITreeAU2.implF_evtF.
      * apply (Walk.gz_decomp_res_end_walkAU s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p had left R SP);
          first [assumption|lia].
      * intros ms (x & y & ->);rewrite <-ended;apply finish;now right.
    + eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
          (GzDcL.dprog tgt f had rv next h));[unfold GzDcL.dprog;cbv beta;now rewrite equation|].
      unfold Impl.implMDA. eapply ITreeAU2.implF_evtF.
      * apply (Walk.gz_decomp_res_more_any_walkAU s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p had rv left R SP);
          first [assumption|lia].
      * intros ms (y & ->);apply again;[lia|exact more].
Qed.
End Ordinary.
