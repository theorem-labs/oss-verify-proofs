(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFlagAU DriverAstrInflateNewAllocateAU DriverAstrInflateNewExitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU DriverAstrInflateNewAllocateAU InflateNewWidthA InflateNewLabelsA DriverAstrFlagAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseSiteA A_zallocA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ir2StmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflateNewWords.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module E:=DriverAstrInflateNewExitAU. Module A:=DriverAstrInflateNewAllocateAU. Module W:=InflateNewWidthA. Module L:=InflateNewLabelsA.
Section Bit.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(lo mid:list BvBase.byte)(sv:list word).
Variables (base mode:Z)(empty:bool)(t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation mask:=(wz(V_A F)).
Let ret:=L.FLAG.
Let wb:=SA_A15_lib.nwbSA base mode.
Definition model w:=bindD dsl_flag (fun bit=>A.allocate resv w bit).
Definition entry:=MS (arm_regsSAU F FB (wz 2) (wz ret) (wz(ac_gp F))(wz RATP_A) t0 t1 t2 (wz(V_A F)) a1 a2 a3 a4 a5 a6 a7
 (wz(mode mod 5)) (wz(base mod 8)) s8 s9 s10 mask t3 t4 t5 t6)
 fr (wz AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS).
Theorem run (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv):
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> arm_roomA d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 ->
 E.history F FB R d0 m0 0 R d m -> dinv d -> fpA F R -> MemInvAc LR HP AI G R d s m c ->
 dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc -> 0<=base<256 -> 0<=mode<256 -> (empty=true -> mode=0) ->
 implMDA R (model wb d) s (E.result F FB R d0 m0 sv) entry.
Proof.
 intros ctx top fake len reserve room kit hist di fp inv df fk f0 br mr empty_zero.
 pose proof (E.limits F FB R d0 m0 0 R d m room hist ltac:(lia)) as (_ & _ & prog).
 pose proof (vw_cur _ (di_wf _ di)) as cur.
 unfold model. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.implMDA_run_bind R _ FlagModel.flagD);[apply FlagModel.dsl_flag_run|].
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut.
 - unfold entry,arm_regsSAU. eapply (DriverAstrFlagAU.call F FB R d s m c sv lo mid fr fc);eassumption.
 - intros ms (y1 & y5 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & inv' & df' & fk' & kept & _).
   set (bit:=fst (FlagModel.flagD d)) in *. set (e:=snd (FlagModel.flagD d)) in *.
   pose proof (FlagModel.flagD_dinv d di) as valid;fold e in valid.
   assert (h:E.history F FB R d0 m0 0 R e mx).
   { apply (E.extend F FB R d0 m0 0 0 R R d e m mx);[exact hist|lia|lia|apply E.P.fpk_refl|exact kept|apply FlagModel.flagD_mf;lia]. }
   assert (wr:-15<=wb<=47) by (apply SA_A15_lib.nwbSA_range;lia).
   assert (legal:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok wb) by (apply InflateNewWords.window_bits;lia).
   assert (go:forall x y s8' :word, implMDA R (A.allocate resv wb bit e) s (E.result F FB R d0 m0 sv)
    (A.entry F FB mx wb bit y5 t1 t2 x y b3 b4 b5 b6 b7 s8' s9 s10 t3 t4 t5 t6 fr fc)).
   { intros. eapply (A.run resv F FB R R d0 e s m0 mx _ lo mid sv wb bit y5 t1 t2 x y b3 b4 b5 b6 b7 s8' s9 s10 t3 t4 t5 t6 fr fc 0 native);
      first [exact ctx|exact top|exact fake|exact len|exact reserve|exact room|exact kit|exact h|exact valid|exact fp|exact inv'|exact df'|exact fk'|exact f0|exact wr|exact legal|lia]. }
   unfold ret in *. replace (MState.ret_pc(wz L.FLAG)) with (wz L.FLAG) by (apply bv_eq;vm_compute;reflexivity).
   eapply W.window;[exact br|]. intros x y nw ->;apply ExecF.evtF_done;apply go.
Qed.
End Bit.
