(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcOperation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsGen ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk DriverAstrHandleAU DriverAstrFinishAU DriverAstrUngetcOperandAU DriverAstrUngetcFinishAU.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation MD := (DslMonad.MD PStateA AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Module B := BufferContractAU.
Module W := SAU_A42_walk.
Module Site := DriverAstrUngetcSiteAU.
Module K := ArmKitM1SA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Section Operation.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition on_input (d:DS) : Prop.
Proof.
  let op:=eval hnf in (DriverAstrOperationsAU.operation resv 42%N) in
  lazymatch op with forall F FB R state, @?rest F FB R state => exact (forall F FB R, rest F FB R d) end.
Defined.
Definition accesses (d:DS) (cases:Z->gzst->Prop) :=
  let '(w,d1):=K.hgetDA K_GZ d in let '(code,d2):=K.boundedDA 257 d1 in
  match GzRdArmsS.gz_of w with Some (_,_,g)=>cases (Z.of_N code-1) g | None=>True end.
Definition body (w:option (N*DslState.handle zobj)) (code:N) : MD Z :=
  let ch:=Z.of_N code-1 in
  match GzRdArmsS.gz_of w with
  | None=>retD DslState.DSL_SKIP
  | Some (idx,n,g)=>bindD (Site.push resv ch g) (fun '(r,g')=>
      bindD (ZArmsGen.hstore idx K_GZ (ZO_gz g') n) (fun _=>
      bindD (znote psa_so set_so_psa (GzipUngetcOperation.line ch r g')) (fun _=>
        retD (if r <? 0 then DslState.DSL_LIBERR else DslState.DSL_OK))))
  end.



Theorem on_selected cases d
    (service : GzipUngetc.Spec.contract (GzipUngetc.Combined.selected resv cases d)) :
    accesses d cases -> on_input d.
Proof.
  pose proof (GzipUngetc.Combined.lower resv cases d service) as native.
  intros covered F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
    ok stack block fp (c & mem) len frame fake inv ((cursor & room & output) & prog) nbits reserved -> -> frm cap gzip kit.
  eapply (B.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 42%N d));
    [intros;apply GzipModel.capped_step;[lia|apply cap;lia]|].
  lazymatch goal with |- _ _ _ _ _ ?ms => change (impl R (bindD SA_A37_proof.mHG37 (fun w=>bindD (DslPrimD.dsl_bounded DslZlib.Lz 257) (body w)) d) s
      (DriverAstrUngetcFinishAU.post F FB R d m sv) ms) end.
  destruct (K.hgetDA K_GZ d) as [w d1] eqn:lookup. destruct (K.boundedDA 257 d1) as [code d2] eqn:operand.
  unfold accesses in covered;rewrite lookup,operand in covered.
  eapply (B.implMDA_run_bind37 R _ _ d (w,d1));[intro sx;unfold SA_A37_proof.mHG37;rewrite K.dsl_hget_runA,lookup;reflexivity|].
  cbn [fst snd]. eapply (B.implMDA_run_bind37 R _ _ d1 (code,d2));[intro sx;rewrite K.dsl_bounded_runA,operand;reflexivity|].
  cbn [fst snd]. apply B.implMDA_prefix37. rewrite <- W.sa42_entry_arm;unfold arm_regsSAU. apply W.sa42_s0.
  pose proof (DriverAstrHandleAU.get F FB R d s m c sv W.SA42_RET_HGET (wz 2) t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB)
    (wz (V_A F)) t3 t4 t5 t6 fr fc ltac:(apply bv_eq;vm_compute;reflexivity) ok stack block len fp mem
    (ex_intro _ lo (ex_intro _ mid frame)) fake inv cursor prog frm) as hget.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA,SA_A37_proof.mHG37 in hget. rewrite K.dsl_hget_runA,lookup in hget.
  eapply ExecF.evtF_cut;[exact hget|]. intros ms got. change (DriverAstrHandleAU.post F FB R d s m c sv W.SA42_RET_HGET (wz 2)
    s6 s7 s8 s9 (wz SHB) (wz (V_A F)) w d1 s R ms) in got.
  unfold DriverAstrHandleAU.post in got. cbv zeta in got.
  destruct got as (_ & _ & state1 & p & fc1 & m1 & ret & frm1 & fp1 & mem1 & frame1 & fake1 & kept1 & ticks1 & inv1 & prange & source).
  set (pc1:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d) in *. set (c1:=set_pc c pc1) in *.
  destruct ret as (ry & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fr1 & ->).
  eapply (DriverAstrUngetcOperandAU.read F FB R d1 s m1 c1 sv p);try solve [eassumption|rewrite state1;exact prog].
  - pose proof (ArmKitPA.mf_pcA _ _ _ ticks1);rewrite (ArmKitPA.mf_feA _ _ _ ticks1);lia.
  - intros u pc mm result width pc_range inv2 ticks2 mem2 frame2 fake2 kept2 link z1 z2 z3 z4 z5 z6 z7.
    rewrite operand in result. injection result as -> ->. cbn [fst snd].
    assert (range:0<=u mod 258<258) by (apply Z.mod_pos_bound;lia).
    set (ch:=u mod 258-1). assert (character:-1<=ch<=256) by (unfold ch;lia).
    assert (kept:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mm) by (eapply B.presFA_trans37;eassumption).
    pose proof (ArmKitPA.mf_transA 0 0 _ _ _ ticks1 ticks2 ltac:(lia) ltac:(lia)) as ticks.
    change (ArmKitPA.mfSA 0 d (sd_pc d1 pc)) in ticks.
    destruct w as [[idx e]|].
    + destruct source as (g & src). pose proof src as (pos & slot & hn & kind & payload & at_slot & ptr).
      unfold body,GzRdArmsS.gz_of. rewrite payload,Z2N.id by lia. fold ch.
      cbn [GzRdArmsS.gz_of] in covered. rewrite payload,Z2N.id in covered by lia. fold ch in covered.
      split;[intro;exfalso;lia|]. intros nonnull scratch. apply ExecF.evtF_done. eapply B.implMDA_bindD37.
      { eapply (native F FB R (sd_pc d1 pc) ltac:(rewrite state1;reflexivity) ltac:(rewrite state1;reflexivity) s mm (set_pc c1 pc) sv idx e g p ch);
          try solve [eassumption|exact src|change (pc<=d_fe d1);lia|rewrite state1;apply cap;lia].
        - pose proof (ArmKitPA.mf_alloc_nA _ _ _ ticks);lia.
        - rewrite (ArmKitPA.mf_stepsA _ _ _ ticks);exact (proj1 gzip).
        - rewrite (ArmKitPA.mf_stepsA _ _ _ ticks). eapply (proj2 gzip idx g slot).
          rewrite state1 in at_slot;rewrite at_slot;exact payload.
        - exists m;exact (conj kit kept). }
      intros [r g'] dx sx Rx msx returned.
      eapply (DriverAstrUngetcFinishAU.receipt F FB R d m sv R (sd_pc d1 pc) mm idx (DslState.h_n e) p ch s9 (wz SHB));
        try solve [eassumption|lia|apply FP.fpk_refl].
      eapply FrameAlignment.AU.arm_frame_aligned;exact mem.
    + subst p. split;[|congruence]. intro zero. apply ExecF.evtF_done. unfold body,GzRdArmsS.gz_of,retD.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,ExecF.evtF_done. unfold DriverAstrUngetcFinishAU.post.
      eapply (DriverAstrFinishAU.post 42%N F FB R R d (sd_pc d1 pc) s m mm sv 0 _ _ DslState.DSL_SKIP);
        try solve [eassumption|apply FP.fpk_refl|unfold DslState.DSL_SKIP;lia|exists (set_pc c1 pc);exact mem2].
Qed.

Theorem operation_on cases (native:Site.call resv cases) d : accesses d cases -> on_input d.
Proof.
  apply on_selected, GzipUngetc.Spec.strengthen, GzipUngetc.Combined.lift. exact native.
Qed.

Theorem missing d : GzRdArmsS.gz_of (fst (K.hgetDA K_GZ d))=None -> on_input d.
Proof.
  intro absent. eapply (operation_on (fun _ _=>False)).
  - unfold Site.call;intros;contradiction.
  - unfold accesses. destruct (K.hgetDA K_GZ d) as [w d1]. destruct (K.boundedDA 257 d1).
    cbn [fst] in absent. rewrite absent;exact I.
Qed.

Theorem public (native:Site.call resv (fun _ _=>True)) : DriverAstrOperationsAU.operation resv 42%N.
Proof.
  intros F FB R d. apply (operation_on _ native d).
  unfold accesses. destruct (K.hgetDA K_GZ d) as [w d1]. destruct (K.boundedDA 257 d1).
  destruct (GzRdArmsS.gz_of w) as [[[i number] g]|];exact I.
Qed.
End Operation.
