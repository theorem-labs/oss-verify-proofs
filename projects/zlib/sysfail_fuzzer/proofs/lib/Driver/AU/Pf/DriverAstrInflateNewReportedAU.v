(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU DriverAstrInflateNewFileAU DriverAstrInflateNewMessageAU DriverAstrInflateNewPrintAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewPrintAU DriverAstrInflateNewExitAU InflateNewTailWalkA InflateNewLabelsA DriverAstrInflateNewFileAU DriverAstrInflateNewMessageAU StreamMessagePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfNoteA A_nsiteS PendingStreamA DriverRuntimeKitA DriverCloseSiteA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS InflateNewWords.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module E:=DriverAstrInflateNewExitAU. Module P:=DriverAstrInflateNewPrintAU. Module W:=InflateNewTailWalkA. Module L:=InflateNewLabelsA.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.
Module N:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Section Result.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0 R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(lo mid:list BvBase.byte)(sv:list word).
Variables (p:aptrA)(A:Z)(LA LBL:list(aptrA*Z*Z))(er:word)(HA:Z->option Z)(wb:Z)(pl:bool)(zr:ZRet).
Variables (t0 t1 t2 a5 a6 a7 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation q:=(A+16).
#[local] Abbreviation head:=((p,A,128)::LA).
#[local] Abbreviation mask:=(wz(V_A F)).
#[local] Abbreviation fixed:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA).
#[local] Abbreviation kill:=(@DslZlibDS.z_killS PStateA aptrA (ZArmsModelSA.ZKDA resv)(ZArmsModelSA.ZKIA resv)(ZArmsModelSA.ZKGA resv)).
Let v:=zr_rc zr.
Let z:=zr_strm zr.
Let line:=InflateNewWords.line wb (Z.b2z pl) v.
Let after:=N.vnote_dA true line d.
Let cell:=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line)).
Definition file_or_msg (os:option InflateState.inflate_state):MD PStateA aptrA zt zobj Z:=
 let err:=bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa z) (fun _=>retD 1) in
 match os with Some st=>if v=?Z_OK then bindD (dsl_hput DslZlib.Lz kill 4 (Some (ZO_inf z st)) (wb+64)) (fun _=>retD 0) else err | None=>err end.
Definition report os:=bindD (znote psa_so set_so_psa line) (fun _=>file_or_msg os).
Theorem reported k (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) os :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> arm_roomA d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 ->
 E.history F FB R0 d0 m0 k R d m -> 0<=k<=38 -> dinv d -> fpA F R -> dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc ->
 0<q<2^64 -> -15<=wb<=47 -> -2^31<=v<2^31 ->
 (match os with Some st=>v=Z_OK /\ exists nb nl,MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.pending (ZO_inf z st) q (wb+64) nb) HP AI G R d s m c head (nl++LBL) er
  | None=>v<>Z_OK /\ zs_msg z=MSG_NULL /\ rw_cells psegsAUS m q I.fresh_zstreamA /\ MemInvAo fixed HP AI G R d s m c head LBL er end) ->
 implMDA R (report os d) s (E.result F FB R0 d0 m0 sv)
 (P.entry F FB m wb q v pl t0 t1 t2 a5 a6 a7 s9 s10 t3 t4 t5 t6 fr fc).
Proof.
 intros ctx top fake len reserve room kit hist kr valid fp df fk f0 ptr wr vr info.
 destruct os as [st|].
 - destruct info as (ok & nb & nl & opened). unfold report. eapply (P.print (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.pending (ZO_inf z st) q (wb+64) nb) F FB R0 R d0 d s m0 m c lo mid sv);
     first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfNoteAU.note_pending|exact hist|assumption|solve [lia]|solve [apply MemInvAc_iff;now exists head,(nl++LBL),er]|idtac].
   intros sx Rx mx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 frx fcx h di fp' inv df' fk' f0' mu.
   unfold file_or_msg. rewrite (proj2 (Z.eqb_eq v Z_OK) ok). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU.
   eapply W.noted;[exact vr| |].
   + intros eq;apply ExecF.evtF_done. replace (wz v) with (wz 0) by now rewrite eq. eapply (DriverAstrInflateNewFileAU.file resv F FB R0 Rx d0 after sx m0 mx cell lo mid sv q wb pl z st nb u0 u1 u2 b4 b5 b6 b7 s9 s10 mask u3 u4 u5 u6 frx fcx (k+1) native);
       first [exact native|exact ctx|exact top|exact fake|exact len|exact reserve|exact room|exact kit|exact h|exact di|exact fp'|exact inv|exact df'|exact fk'|exact f0'|exact ptr|lia].
   + intros bad;exfalso;apply bad;exact ok.
 - destruct info as (bad & null & fresh & opened). unfold report. eapply (P.print fixed F FB R0 R d0 d s m0 m c lo mid sv);
     first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfNoteAU.note_fixed|exact hist|assumption|solve [lia]|solve [apply MemInvAc_iff;now exists head,LBL,er]|idtac].
   intros sx Rx mx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 frx fcx h di fp' inv df' fk' f0' mu.
   assert (ar:d_arena after=d_arena d) by (unfold after,N.vnote_dA;destruct (d_terse d),(262144<?d_out_written d+zlength line);reflexivity).
   assert (site:actx_siteA G) by (apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake))).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.StreamMessagePinA.after_note G (ac_s1 F) R Rx s sx m mx p A LA LBL 0 fixed fixed d after c cell er site
      ltac:(change (ac_s1 F<=ac_sp F);unfold SAU_DS_FRAME in top;lia) opened inv ar eq_refl (E.fresh_cell m q fresh) mu) as (wordAt & al & nz & below & ceiling & sh & data & shadows).
   apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU. eapply W.noted;[exact vr| |].
   + intros eq;contradiction.
   + intros neq;apply ExecF.evtF_done. eapply (DriverAstrInflateNewMessageAU.message F FB R0 Rx d0 after sx m0 mx cell lo mid sv q z);
     first [exact ctx|exact top|exact fake|exact len|exact room|exact h|exact di|exact fp'|apply (E.fixed_closed F FB HA);exact inv|exact df'|exact fk'|exact f0'|exact null|exact wordAt|exact al|exact nz|exact below|exact ceiling|exact sh|exact data|exact shadows|lia].
Qed.
End Result.
