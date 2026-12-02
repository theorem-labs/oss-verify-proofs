(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderBeginAU DriverAstrDefHeaderByteFieldsAU DriverAstrDefHeaderBytesAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderClockAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderScalarAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DefHeaderLayoutA DriverAstrDefHeaderBytesAU DriverAstrDefHeaderByteFieldsAU DriverAstrDefHeaderScalarAU
 DriverAstrDefHeaderClockAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderArmAU DriverAstrDefHeaderBeginAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverOperationsA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel DefHeaderFields HeaderChoice.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA. Module U:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.
Definition saved_mark (F:actxA)(r:M.ready)(m:mem):Prop:=rw_cells psegsAUS m (ac_s1 F+72) [C8(wz(DefHeaderModel.rewound r))].
Section Bytes.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Definition crc_path := forall F FB R0 d0 m0 sv r (before:DS) c key hb la lb er pv s R d m fr fc text time os xf
 (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 P.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c -> 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 ->
 rw_cells psegsAUS m hb (L.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0) ->
 DriverAstrDefHeaderScalarAU.saved F m -> saved_mark F r m ->
 implMDA R (DefHeaderFields.after_flags resv r text time os xf d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
   (DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) (wz(V_A F)) fr fc (M.rewound r)
     ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderByteFieldsAU.crc_call m).
Lemma choice R c (d:DS) s pay cfg k (Q:(Z*DS)->PStateA->footprint->machine_state->Prop) ms :
 vm_rel HP pay cfg d c -> vm_wf d ->
 implMDA R (k (Z.to_N(U.u8_val c (to_bytes(d_prog d)))) (sd_pc d (U.u8_pc c))) s Q ms ->
 implMDA R (DslMonad.bindD (DslPrimD.dsl_choice 256) k d) s Q ms.
Proof. intros rel wf native. unfold implMDA. rewrite (HeaderChoice.bind HP pay cfg d c s k rel wf);exact native. Qed.
Lemma flags (crc:crc_path) F FB R0 d0 m0 sv r (before:DS) c key hb la lb er pv s R d m fr fc text time os
 (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) :
 B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 P.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c -> 0<=time<2^32 -> 0<=Z.of_N os<256 ->
 rw_cells psegsAUS m hb (L.layout (Z.b2z text) time 0 (Z.of_N os) 0 0 0 0 0) -> DriverAstrDefHeaderScalarAU.saved F m ->
 implMDA R (DefHeaderFields.after_os resv r text time os d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
   (DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) (wz(V_A F)) fr fc (M.rewound r)
     ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderBytesAU.flags_entry m).
Proof.
 intros ctx kit f0 grow held timeR osR layout pin.
 pose proof ctx as (ok & top & fake & len & reserve). pose proof held as (opened & _). pose proof opened as (_ & rel & wf & _).
 unfold DefHeaderFields.after_os. eapply (choice R c d s (ac_pay F) (ac_cfg F));[exact rel|exact wf|].
 apply B.implMDA_prefix13. eapply ExecF.evtF_cut.
 - exact (DriverAstrDefHeaderBytesAU.flags F FB d0 m0 sv r pv key hb before [] la lb er R s d c m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ok top fake len held).
 - intros ms (rx & i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & mx & -> & range & held' & header & stack).
   set (value:=U.u8_val c (to_bytes(d_prog d))) in *. set (pc:=U.u8_pc c) in *. set (cx:=set_pc c pc) in *.
   assert (pin':DriverAstrDefHeaderScalarAU.saved F mx) by (apply (stack 88 _ ltac:(lia) pin)).
   eapply (DriverAstrDefHeaderByteFieldsAU.flags F FB d0 m0 sv r pv key hb before [] la lb er R s (sd_pc d pc) cx mx text time (Z.of_N os) rx i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 z3 z4 z5 z6 fr fc value);
    [exact ok|exact top|exact fake|exact held'|exact pin'|exact range|apply header;[change (80<=80);lia|exact layout]|].
   intros mz y11 y12 owned layout' mark pinned. apply ExecF.evtF_done.
   assert (as_number:Z.of_N(Z.to_N value)=value) by (apply Z2N.id;lia).
   eapply (crc F FB R0 d0 m0 sv r before cx key hb la lb er pv s R (sd_pc d pc) mz fr fc text time os (Z.to_N value)
    rx i0 i1 i2 (wz value) y11 y12 b3 b4 b5 b6 b7 z3 z4 z5 z6);
    [exact ctx|exact kit|exact f0|exact grow|exact owned|exact timeR|exact osR|rewrite as_number;exact range|now rewrite as_number|exact pinned|exact mark].
Qed.
Lemma bytes (crc:crc_path) : DriverAstrDefHeaderClockAU.pinned_os_path resv.
Proof.
 intros F FB R0 d0 m0 sv r before c key hb la lb er pv s R d m fr fc text time ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ctx kit f0 grow held timeR layout pin.
 pose proof ctx as (ok & top & fake & len & reserve). pose proof held as (opened & _). pose proof opened as (_ & rel & wf & _).
 unfold DefHeaderFields.after_time. eapply (choice R c d s (ac_pay F) (ac_cfg F));[exact rel|exact wf|].
 apply B.implMDA_prefix13. eapply ExecF.evtF_cut.
 - exact (DriverAstrDefHeaderBytesAU.os F FB d0 m0 sv r pv key hb before [] la lb er R s d c m ra t0 t1 t2 (wz time) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ok top fake len held).
 - intros ms (rx & i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & mx & -> & range & held' & header & stack).
   set (value:=U.u8_val c (to_bytes(d_prog d))) in *. set (pc:=U.u8_pc c) in *. set (cx:=set_pc c pc) in *.
   assert (pin':DriverAstrDefHeaderScalarAU.saved F mx) by (apply (stack 88 _ ltac:(lia) pin)).
   eapply (DriverAstrDefHeaderByteFieldsAU.os F FB d0 m0 sv r pv key hb before [] la lb er R s (sd_pc d pc) cx mx text time rx i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 z3 z4 z5 z6 fr fc value);
    [exact ok|exact top|exact fake|exact held'|exact pin'|exact range|apply header;[change (80<=80);lia|exact layout]|].
   intros mz y11 y12 owned layout' pinned. apply ExecF.evtF_done.
   assert (as_number:Z.of_N(Z.to_N value)=value) by (apply Z2N.id;lia).
   eapply (flags crc F FB R0 d0 m0 sv r before cx key hb la lb er pv s R (sd_pc d pc) mz fr fc text time (Z.to_N value)
    rx i0 i1 i2 (wz value) y11 y12 b3 b4 b5 b6 b7 z3 z4 z5 z6);
    [exact ctx|exact kit|exact f0|exact grow|exact owned|exact timeR|rewrite as_number;exact range|now rewrite as_number|exact pinned].
Qed.
Theorem from_crc (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (crc:crc_path) : DriverAstrOperationsAU.operation resv 8%N.
Proof. apply (DriverAstrDefHeaderArmAU.from_allocation resv close),DriverAstrDefHeaderBeginAU.allocate,DriverAstrDefHeaderScalarAU.enter,DriverAstrDefHeaderClockAU.enter_pinned,bytes;exact crc. Qed.
End Bytes.
