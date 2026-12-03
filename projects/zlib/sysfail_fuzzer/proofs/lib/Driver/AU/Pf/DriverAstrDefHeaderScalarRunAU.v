(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderByteFieldsAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderFlagAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderScalarAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DefHeaderLayoutA DriverAstrDefHeaderFlagAU DriverAstrDefHeaderByteFieldsAU DriverAstrDefHeaderByteDriverAU
 DriverAstrDefHeaderScalarAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverOperationsA DriverCloseSiteA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel DefHeaderFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Section Crc.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Definition extra_path := forall F FB R0 d0 m0 sv r (before:DS) c key hb la lb er pv s R d m fr fc text time os xf crc
 (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 P.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c -> 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 ->
 rw_cells psegsAUS m hb (L.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z crc)) ->
 DriverAstrDefHeaderScalarAU.saved F m -> DriverAstrDefHeaderByteDriverAU.saved_mark F r m ->
 rw_cells psegsAUS m (ac_s1 F+DriverAstrDefHeaderCrcAU.shadow_slot) [C8(wz(shadow_of(hb+68)))] ->
 implMDA R (DefHeaderFields.after_crc resv r text time os xf crc d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
   (DriverAstrDefHeaderCrcAU.point F FB r pv hb fr fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderCrcAU.extra m).
Lemma enter (extra:extra_path) : DriverAstrDefHeaderByteDriverAU.crc_path resv.
Proof.
 intros F FB R0 d0 m0 sv r before c key hb la lb er pv s R d m fr fc text time os xf ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ctx kit f0 grow held timeR osR flagsR layout pin mark.
 pose proof ctx as (ok & top & fake & len & reserve).
 unfold DefHeaderFields.after_flags. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.implMDA_run_bind R _ FlagModel.flagD);[apply FlagModel.dsl_flag_run|].
 cbv beta zeta. apply B.implMDA_prefix13. unfold DriverAstrDefHeaderClearAU.point,DriverAstrDefHeaderByteFieldsAU.crc_call. do 2 zstep.
 eapply (DriverAstrDefHeaderFlagAU.read F FB d0 m0 sv r pv key hb before [] la lb er R s d c m);
 [exact ok|exact top|exact fake|exact len|exact held|].
 intros rx tx b1 b2 b3 b4 b5 b6 b7 mx held' header stack.
 set (answer:=FlagModel.flagD d) in *. set (cx:=dsl_flag_spec_r2.flag_vmc c (to_bytes(d_prog d))) in *.
 assert (pin':DriverAstrDefHeaderScalarAU.saved F mx) by (apply (stack 88 _ ltac:(lia) pin)).
 assert (mark':DriverAstrDefHeaderByteDriverAU.saved_mark F r mx) by (apply (stack 72 _ ltac:(lia) mark)).
 replace (MState.ret_pc (wz (addr! (AddrAUS.f_dsl_step+0x21fc)))) with (wz DriverAstrDefHeaderCrcAU.returned) by (apply bv_eq;vm_compute;reflexivity).
 eapply (DriverAstrDefHeaderCrcAU.store F FB d0 m0 sv r pv key hb before [] la lb er R s (snd answer) cx mx text time os xf (fst answer)
   rx tx t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 fr fc);
  [exact ok|exact top|exact fake|exact held'|exact pin'|exact mark'|apply header;[change (80<=80);lia|exact layout]|].
 intros mz y11 kept pin'' mark'' shadow cells. apply ExecF.evtF_done.
 eapply (extra F FB R0 d0 m0 sv r before cx key hb la lb er pv s R (snd answer) mz fr fc text time os xf (fst answer)
 rx tx t1 t2 (wz(Z.b2z(fst answer))) y11 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6);
 [exact ctx|exact kit|exact f0|exact grow|exact kept|exact timeR|exact osR|exact flagsR|exact cells|exact pin''|exact mark''|exact shadow].
Qed.
Theorem from_extra (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (extra:extra_path) : DriverAstrOperationsAU.operation resv 8%N.
Proof. apply (DriverAstrDefHeaderByteDriverAU.from_crc resv close),enter;exact extra. Qed.
End Crc.
