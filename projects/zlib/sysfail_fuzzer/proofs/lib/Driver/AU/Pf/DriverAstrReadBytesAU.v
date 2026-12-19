(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU A_nsiteS A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadQueriesAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A39_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverDispatchA DriverRuntimeKitA ArmFrameKitSA ArmLocalKitSA ShadowKitA ZLiftSplitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrGetsCallAU DriverAstrGetsDataAU
  DriverAstrFreadDataReportAU DriverAstrRetainedKeepAU DriverAstrReadOutputAU DriverAstrReadOperationAU DriverAstrReadCallAU
  GzipReadCallAU GzipQuerySlotFrameAU GzErrorCallAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A39_steps.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation io := AddrAUS.d_sc_io.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Local Notation site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA.
Local Notation fp_trans := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans.
Local Notation pres_trans := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans.
Local Notation prefix := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
Local Notation bind_call := BufferContractAU.implMDA_bindD37.
Local Ltac wordpc := apply bv_eq;vm_compute;reflexivity.

Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Lemma bytes_after_query F FB m mx bytes :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  zlength bytes<=32768 -> bytes_at image m io (to_bytes bytes) ->
  munch (GzipReadQueriesAU.changes F FB) m mx -> bytes_at image mx io (to_bytes bytes).
Proof.
  intros ok top block width data writes. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch;[exact data|exact writes|].
  intros i inside. unfold to_bytes in inside;rewrite length_map in inside.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_numA FB block) as (fb_low & fb_end & sh_low & sh_end).
  pose proof (@ATOP_lo rc). pose proof ok as (_ & low & depth & _).
  assert (image_end:io+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  unfold GzipReadQueriesAU.changes,ARM_STACK_A,SAU_DS_FRAME,zlength in *.
  cbn [outside fst snd];intuition lia.
Qed.

Local Lemma success_bit n : 0<n<=32768 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 n) 31)=0.
Proof.
  intros width. unfold bv_wrap,bv_modulus. change (2^Z.of_N 32) with (2^32).
  rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.div_small by lia. reflexivity.
Qed.

Local Lemma literal : DriverAstrGetsCallAU.format_ok 0x235c0 SU_A39_note.ZF_gz_read39.
Proof. vm_compute;reflexivity. Qed.

Theorem output (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv)
    request cases (width:0<=request<=32768) : DriverAstrReadOperationAU.positive_output resv request cases.
Proof.
  intros F FB R0 d0 m0 sv R d s m c idx e g p keep t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok sp block aligned len initial fp original_mem frame fake inv frm kept effect cursor room ticks reserved kit steps run program src guard
    result bytes g' dx sx Rx mx positive facts.
  pose proof (proj2 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) original_mem)) as original_buffer.
  pose proof src as (pos & slot & number & kind & payload & entry & pointer).
  set (filed:=ShadowGzipHandle.store idx (DslState.h_n e) g' dx).
  destruct facts as (k & cx & mm & fcx & frx & ra & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u0 & u1 & u2 & u3 & u4 & u5 & u6
    & -> & form & (range & count & size & octets & data) & fk & fpx & memx & real & fakex & saved & delta & budget & invariant & selected & ptr & retain).
  fold filed in memx,delta,invariant,selected.
  pose proof (retain original_buffer) as buffer. pose proof (count positive) as byte_count.
  assert (bs:zlength bytes=result) by (unfold zlength;lia).
  assert (bytes0:bytes_at image mm io (to_bytes bytes)).
  { pose proof (proj2 (proj1 data)) as raw. cbn [cells_bytes cbytes] in raw. now rewrite app_nil_r in raw. }
  pose proof (ArmKitPA.mf_transA 0 k d0 d filed effect delta ltac:(lia) ltac:(lia)) as combined.
  pose proof (pres_trans _ _ _ _ _ _ kept saved) as prefix0.
  pose proof (fp_trans _ _ _ _ initial fk) as range0.
  pose proof (ArmKitPA.mf_pcA _ _ _ delta) as pos_pc. pose proof (ArmKitPA.mf_feA _ _ _ delta) as fe.
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ combined) as output_space.
  destruct (GzErrorCallAU.handle_cells F FB Rx filed sx mm cx idx g' p block memx invariant ltac:(lia) slot selected ptr)
    as (_ & _ & _ & _ & _ & valid & _).
  eapply (BufferContractAU.implMDA_ext37 Rx _
    (bindD (znote psa_so set_so_psa (SU_A39_note.rd39_line request result (gz_err g') (GzqS.gzeof_m g')))
       (fun _=>bindD (bindD (SA_A39_steps.rd39_mRP bytes)
         (fun _=>if keep then SA_A39_steps.rd39_mKP resv bytes else retD tt))
         (fun _=>retD DslState.DSL_OK)) filed)).
  { intros st. unfold DriverAstrReadCallAU.after,SA_A39_steps.rd39_mNT,GzqS.gz_errnum.
    rewrite valid,(proj2 (Z.ltb_lt 0 result) positive),(proj2 (Z.ltb_ge result 0) ltac:(lia)). reflexivity. }
  apply prefix. eapply (GzipReadQueriesAU.queries F FB Rx filed sx cx sv p request result) with (g:=g')(idx:=idx);
    try solve [eassumption|lia|exact (conj fpx (conj memx (conj real fakex)))].
  intros mq y1 y2 y3 y4 y5 y6 (fpq & memq & frameq & fakeq) savedq writes err eof.
  pose proof (GzipQuerySlotFrameAU.after_query F FB 272 mm mq _ _ _ _ ok sp block ltac:(lia) writes buffer memq) as strongq.
  pose proof (bytes_after_query F FB mm mq bytes ok sp block ltac:(lia) bytes0 writes) as bytesq.
  unfold arm_regsSAU. do 8 zstep. apply ExecF.evtF_done. eapply bind_call.
  { eapply (DriverAstrGetsCallAU.note F FB Rx filed sx mq cx sv (AddrAUS.f_dsl_step+10032) 0x235c0
      SU_A39_note.ZF_gz_read39 (SU_A39_note.rd39_line request result (gz_err g') (GzqS.gzeof_m g'))
      (SU_A39_note.rd39_args request result (gz_err g') (GzqS.gzeof_m g')));
      try solve [eassumption|lia|wordpc|exact literal|apply SU_A39_note.rd39_renders;lia|apply SU_A39_note.rd39_line_bytes|
        apply SU_A39_note.rd39_line_len|apply SU_A39_note.rd39_fp_calls].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA SU_A39_note.rd39_args]. repeat apply conj;first [apply SU_A39_note.arg_u39|apply SU_A39_note.arg_i39|exact I];lia. }
  intros [] dn sn Rn msn (grow1 & rv & fn & mn & cn & rn & formn & fpn & memn & framen & faken & presn & stepn & invn & changes & mono).
  destruct rn as (ran & n0 & n1 & n2 & n11 & n12 & n13 & n14 & n15 & n16 & n17 & n3 & n4 & n5 & n6 & frn & ->).
  assert (bytesn:bytes_at image mn io (to_bytes bytes)).
  { eapply DriverAstrGetsDataAU.buffer_unchanged;[exact (proj1 (site F FB ok block))|change (0<=zlength bytes<=32768);lia|exact bytesq|exact changes]. }
  cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.implMDA_bindD_assoc_revA.
  eapply bind_call.
  { apply prefix. unfold arm_regsSAU. zstep. unfold bv_lts. rewrite !Shadow.signed_lit_small64 by lia.
    rewrite (proj2 (Z.ltb_lt _ _) positive). cbn [negb]. do 8 zstep. apply ExecF.evtF_done.
    rewrite <-bs. eapply DriverAstrFreadDataReportAU.data;try solve [eassumption|lia|wordpc].
    pose proof (ArmKitPA.mf_out_bytesA _ _ _ stepn) as next_space. cbn [fst snd] in next_space. lia. }
  intros [] dk sk Rk msk ((grow2 & vk & fck & mk & ck & rk & formk & fpk' & memk & (lo & mid & framek) & fakek & presk & stepk & invk) & bytesk).
  destruct rk as (rak & k0 & k1 & k2 & k11 & k12 & k13 & k14 & k15 & k16 & k17 & k3 & k4 & k5 & k6 & frk & ->).
  assert (effects:ArmKitPA.mfSA (k+2) d0 dk).
  { replace (k+2) with ((k+1)+1) by lia.
    exact (ArmKitPA.mf_transA (k+1) 1 d0 dn dk (ArmKitPA.mf_transA k 1 d0 filed dn combined stepn ltac:(lia) ltac:(lia)) stepk ltac:(lia) ltac:(lia)). }
  assert (preserved:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mk).
  { eapply pres_trans;[eapply pres_trans;[eapply pres_trans;[exact prefix0|exact savedq]|exact presn]|exact presk]. }
  assert (retained:fpk (ac_L F) R0 Rk) by (eapply fp_trans;[eapply fp_trans;[exact range0|exact grow1]|exact grow2]).
  destruct keep.
  - cbn [Z.b2z]. eapply bind_call.
    { apply prefix. unfold arm_regsSAU. zstep. try if_false. do 6 zstep. apply ExecF.evtF_done.
      assert (kitk:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mk).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit| |].
        - eapply pres_trans;[eapply pres_trans;[eapply pres_trans;[exact saved|exact savedq]|exact presn]|exact presk].
        - destruct memk as (la & lib & errno & opened). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto. }
      rewrite <-bs. eapply (DriverAstrRetainedKeepAU.run false resv F FB Rk sk dk mk ck 1 bytes lo mid sv) with (a3:=wz 0);
        first [eassumption|left;reflexivity|change (zlength bytes<=32769);lia|reflexivity|
          rewrite (ArmKitPA.mf_progA _ _ _ stepk),(ArmKitPA.mf_progA _ _ _ stepn),(ArmKitPA.mf_progA _ _ _ delta);exact program|
          pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);pose proof (ArmKitPA.mf_alloc_nA _ _ _ effects);
          unfold ARM_TICKS_MAX,GzCloseM.GZCLOSE_TICKS_S in *;lia]. }
    intros [] da sa Ra msa (grow3 & rra & v0 & v1 & v2 & val & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & fra & fca & ma & ca
      & -> & forma & mema & framea & fakea & presa & stepa & inva).
    match goal with |- context [ret_pc ?v]=>replace (ret_pc v) with v by wordpc end.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. unfold arm_regsSAU. do 2 zstep. apply ExecF.evtF_done.
    rewrite success_bit by lia.
    eapply (DriverAstrReadOutputAU.exit_at F FB R0 d0 m0 sv Ra da sa ma ca ((k+2)+15) DslState.DSL_OK);
      try solve [eassumption|now exists lo,mid|lia|unfold DslState.DSL_OK;lia].
    + exact (fp_trans _ _ _ _ retained grow3).
    + exact (pres_trans _ _ _ _ _ _ preserved presa).
    + exact (ArmKitPA.mf_transA (k+2) 15 d0 dk da effects stepa ltac:(lia) ltac:(lia)).
  - cbn [Z.b2z]. apply (BufferContractAU.implMDA_run37 Rk _ (fun x:DS=>(DslState.DSL_OK,x)));[intros;reflexivity|].
    unfold arm_regsSAU. zstep. try if_true. zstep. zstep. apply ExecF.evtF_done.
    rewrite success_bit by lia. eapply (DriverAstrReadOutputAU.exit_at F FB R0 d0 m0 sv Rk dk sk mk ck (k+2) DslState.DSL_OK);try solve [eassumption|now exists lo,mid|lia|unfold DslState.DSL_OK;lia].
Qed.
End Read.
