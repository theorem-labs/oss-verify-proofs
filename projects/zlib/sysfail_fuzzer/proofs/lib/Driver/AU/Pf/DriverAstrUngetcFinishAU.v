(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcOperation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A42_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk DriverAstrSlotAU GzipPrintfErrorCallAU DriverAstrNoteAU DriverAstrFinishAU.
Local Open Scope Z_scope.
Module B := BufferContractAU.
Module W := SAU_A42_walk.
Module U := SU_A42_note.
Module E := DriverAstrSlotAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation status r := (if r <? 0 then DslState.DSL_LIBERR else DslState.DSL_OK).
Local Lemma literal : DriverAstrNoteAU.format_ok W.SA42_NFMT U.ZF_gz_ungetc42.
Proof. vm_compute;reflexivity. Qed.

Section Caller.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R0:ExecF.footprint) (d0:DS) (m0:word->option byte) (sv:list word).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Definition post (x:Z*DS) (s:PStateA) (R:ExecF.footprint) (ms:machine_state) :=
  FP.fpk (ac_L F) R0 R /\ arm_postSAU lr hp AI F FB 42%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) x s R ms.

Theorem finish R (d:DS) s m c slot number g p k ch r
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  let filed := GzipUngetcOperation.filed d slot number g in
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 ->
  length sv=13%nat -> FP.fpk (ac_L F) R0 R -> fpA F R ->
  MemInvAc lr hp AI (arm_ctxA F FB) R filed s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv filed ->
  pres m0 m -> ArmKitPA.mfSA k d0 filed -> 0<=k<64 ->
  d_pc filed<=d_fe filed -> d_out_bytes filed+239<2^63 -> frm0 fc ->
  0<p -> (slot<16)%N ->
  DslBytes.nthN slot (pws c) 0=p -> -2^31<=ch<2^31 -> -2^31<=r<2^31 ->
  impl R (bindD (ZArmsGen.hstore slot K_GZ (ZO_gz g) number)
     (fun _=>bindD (znote psa_so set_so_psa (GzipUngetcOperation.line ch r g)) (fun _=>retD (status r))) d) s post
    (MS (arm_regsSAU F FB (wz (FB+224)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7
       (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz W.SA42_RET_UNG) fc None m (seg_rom psegsAUS)).
Proof.
  intros dx ok sp block aligned len extends fp mem frame fake inv kept ticks room cursor space frm pos valid ptr cw rw.
  assert (located:DslState.h_p (DslBytes.nthN slot (d_h dx) DslState.h_empty)=Some (ZO_gz g)).
  { pose proof (vw_h_len _ (di_wf _ inv)) as slots.
    unfold dx,GzipUngetcOperation.filed in slots |- *. cbn [sd_h d_h] in slots |- *.
    rewrite length_set_nthN in slots. rewrite nthN_nth,set_nthN_set_nth,nth_set_nth_same;[reflexivity|lia]. }
  eapply (B.implMDA_run_bind37 R _ _ d (tt,dx));[intros;reflexivity|]. cbn [fst snd].
  apply B.implMDA_prefix37. unfold arm_regsSAU.
  assert (slot_ok:LK.slot_okA 224 4 (224/8) 1) by (change (LK.slot_okA 224 4 28 1);unfold LK.slot_okA,SAU_DS_LOC,SAU_DS_FKN;lia).
  destruct (LK.arm_slot_numA FB block) as (fb0 & fb1 & sh0 & sh1).
  assert (img:0<=AddrAUS.img_hi) by (vm_compute;congruence).
  assert (align8:FB mod 8=0) by (clear - aligned;Z.div_mod_to_equations;lia).
  destruct (E.open_slot F FB R dx s c sv 224 slot_ok m fp mem frame fake) as (sb & old & opened).
  pose proof (E.cells F FB R dx s c sv 224 slot_ok _ _ _ opened) as (mi & cs & ce & rs & re).
  eapply (W.sa42_err1 _ R (shadow_of FB) sb);[lia|lia|exact mi|exact cs|exact rs|].
  intros m1 change1 writes1 mem1 cell1. replace (shadow_of FB+29) with (shadow_of FB+28+1) in change1 by lia.
  destruct (E.shadow F FB R dx s c sv 224 ok sp block aligned len slot_ok _ _ _ _ _ opened change1 writes1 mem1 cell1) as (live & first).
  pose proof (E.cells F FB R dx s c sv 224 slot_ok _ _ _ live) as (_ & _ & local & _).
  eapply (W.sa42_err2 _ R FB old);[lia|lia|exact align8|exact mem1|exact local|exact re|].
  intros m2 change2 writes2 mem2 cell2. replace (FB+228) with (FB+224+4) in change2 by lia.
  destruct (E.store_preserves_frame F FB R dx s c sv 224 ok sp block aligned len slot_ok _ _ _ _ _ live change2 writes2 mem2 cell2) as (zero & second).
  destruct (proj1 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) zero) as [ordinary retained].
  eapply (GzipPrintfErrorCallAU.gzerror_call F FB R dx s m2 c sv slot g p 224);try solve [eassumption|reflexivity].
  intros m3 v3 y1 y2 y3 y4 y5 y6 err updated third preserve.
  pose proof (proj2 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) (conj updated (preserve retained))) as result.
  replace (ret_pc (wz W.SA42_RET_GZERR)) with (wz W.SA42_RET_GZERR) by (apply bv_eq;vm_compute;reflexivity).
  pose proof (E.cells F FB R dx s c sv 224 slot_ok _ _ _ result) as (mi3 & cs3 & ce3 & _).
  eapply (W.sa42_note _ R (V_A F) FB (shadow_of FB) (gz_err g) (Z_to_bv 8 4));
    [exact err|lia|lia|exact align8|lia|lia|exact mi3|exact ce3|exact cs3|exact re|exact rs|].
  intros m4 change4 writes4 mem4 cell4. replace (shadow_of FB+29) with (shadow_of FB+28+1) in change4 by lia.
  destruct (E.shadow F FB R dx s c sv 224 ok sp block aligned len slot_ok _ _ _ _ _ result change4 writes4 mem4 cell4) as (closed & fourth).
  destruct (E.close_slot F FB R dx s c sv 224 slot_ok _ _ eq_refl closed) as (fp4 & mem4' & frame4 & fake4).
  apply ExecF.evtF_done. eapply B.implMDA_bindD37.
  { eapply (DriverAstrNoteAU.note F FB R dx s m4 c sv W.SA42_RET_NOTE W.SA42_NFMT U.ZF_gz_ungetc42
      (U.ug42_line ch r (gz_err g)) (U.ug42_args ch r (gz_err g)));
      try solve [eassumption|apply bv_eq;vm_compute;reflexivity|exact literal|apply U.ug42_args_static;assumption
        |apply U.ug42_renders_args;assumption|apply U.ug42_fp_calls_args|apply U.ug42_line_len|apply U.ug42_line_bytes]. }
  cbv beta. intros [] d5 s5 R5 ms5 note. cbn [fst snd] in note.
  destruct note as (extended & a & fc5 & m5 & c5 & ret & form & fp5 & mem5 & frame5 & fake5 & printed & step & inv5).
  destruct ret as (ra5 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr5 & ->).
  apply (B.implMDA_run37 R5 _ (fun z:DS=>(status r,z)));[intros;reflexivity|].
  unfold arm_regsSAU. eapply W.sa42_tail;[exact rw|]. apply ExecF.evtF_done.
  unfold post. eapply (DriverAstrFinishAU.post 42%N F FB R0 R5 d0 d5 s5 m0 m5 sv (k+1) _ _ (status r)).
  - eapply FP.fpk_trans;eassumption.
  - exact form.
  - unfold DslState.DSL_LIBERR,DslState.DSL_OK;destruct (r <? 0);lia.
  - exists c5;exact mem5.
  - exact frame5.
  - exact fake5.
  - eapply B.presFA_trans37;[exact kept|]. eapply B.presFA_trans37;[exact first|].
    eapply B.presFA_trans37;[exact second|]. eapply B.presFA_trans37;[exact third|].
    eapply B.presFA_trans37;eassumption.
  - eapply ArmKitPA.mf_transA;eassumption || lia.
  - lia.
Qed.
Theorem receipt R (d:DS) m slot number p ch s9 s10 r g dx sx Rx ms :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 -> length sv=13%nat ->
  FP.fpk (ac_L F) R0 R -> pres m0 m -> ArmKitPA.mfSA 0 d0 d -> d_out_bytes d0+ARM_OUT_MAX<2^63 ->
  0<p -> (slot<16)%N -> -2^31<=ch<2^31 ->
  DriverAstrUngetcSiteAU.after F FB R d m sv slot number p ch s9 s10 ((r,g),dx) sx Rx ms ->
  impl Rx (bindD (ZArmsGen.hstore slot K_GZ (ZO_gz g) number)
     (fun _=>bindD (znote psa_so set_so_psa (GzipUngetcOperation.line ch r g)) (fun _=>retD (status r))) dx) sx post ms.
Proof.
  intros ok stack block aligned len grows before ticks space pos slot_ok width
    (k & c & mm & fc & fr & ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s8 & t3 & t4 & t5 & t6 & ->
       & frm & result & ext & fp & memory & frame & fake & kept & model & room & inv & pointed).
  set (filed:=GzipUngetcOperation.filed dx slot number g) in *.
  pose proof (ArmKitPA.mf_transA 0 k _ _ _ ticks model ltac:(lia) ltac:(lia)) as total.
  replace (0+k) with k in total by lia.
  eapply (finish Rx dx sx mm c slot number g p k ch r);try solve [eassumption|eapply FP.fpk_trans;eassumption|eapply B.presFA_trans37;eassumption].
  - change (d_pc filed<=d_fe filed). rewrite (ArmKitPA.mf_feA _ _ _ total). exact (proj2 (ArmKitPA.mf_pcA _ _ _ total)).
  - change (d_out_bytes filed+239<2^63). pose proof (ArmKitPA.mf_out_bytesA _ _ _ total).
    unfold ARM_OUT_MAX,ARM_NOTES_MAX in space;lia.
Qed.
End Caller.
