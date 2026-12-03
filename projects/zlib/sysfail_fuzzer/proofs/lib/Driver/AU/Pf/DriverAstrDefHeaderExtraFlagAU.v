(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderFlagAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderScalarRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU
  DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderFlagAU DefHeaderLayoutA DriverAstrDefHeaderPayloadAU
  DriverAstrDefHeaderScalarAU DriverAstrDefHeaderScalarRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA DriverRuntimeKitA
  DriverOperationsA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderFields DefHeaderModel HeaderOptional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope. Local Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module M := DefHeaderModel.

Section Extra.
Context {rc : runConstT}.
Variable resv : list (Z*Z).
Definition selected := forall F FB R0 d0 m0 sv r (before : DS) c key hb la lb er pv
  s R d m fr fc text time os xf crc present
  (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  DriverAstrDefHeaderPayloadAU.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c ->
  0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 ->
  rw_cells psegsAUS m hb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os)
    0 0 0 0 (Z.b2z crc)) ->
  DriverAstrDefHeaderScalarAU.saved F m -> DriverAstrDefHeaderByteDriverAU.saved_mark F r m ->
  rw_cells psegsAUS m (ac_s1 F+DriverAstrDefHeaderCrcAU.shadow_slot) [C8(wz(shadow_of(hb+68)))] ->
  rw_cells psegsAUS m (ac_s1 F+80) [C8(wz(hb+32))] ->
  implMDA R (HeaderOptional.optional resv r text time os xf crc present d) s
    (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
    (DriverAstrDefHeaderCrcAU.point F FB r pv hb fr fc ra t0 t1 t2 (wz(Z.b2z present))
      (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (if present then DriverAstrDefHeaderExtraStartAU.take_entry else DriverAstrDefHeaderExtraStartAU.name_entry) m).

Lemma enter (continue : selected) : DriverAstrDefHeaderScalarRunAU.extra_path resv.
Proof.
  intros F FB R0 d0 m0 sv r before c key hb la lb er pv s R d m fr fc text time os xf crc
    ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ctx kit f0 grow held timeR osR xfR
    layout pin mark shadow.
  pose proof ctx as (ok & top & fake & len & reserve).
  rewrite HeaderOptional.fields.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.implMDA_run_bind R _ FlagModel.flagD).
  { apply FlagModel.dsl_flag_run. }
  cbv beta zeta. apply B.implMDA_prefix13.
  unfold DriverAstrDefHeaderCrcAU.point, DriverAstrDefHeaderCrcAU.extra. do 2 zstep.
  eapply (DriverAstrDefHeaderFlagAU.read F FB d0 m0 sv r pv key hb before [] la lb er R s d c m);
    [exact ok|exact top|exact fake|exact len|exact held|].
  intros rx tx b1 b2 b3 b4 b5 b6 b7 mx owned header stack.
  set (answer := FlagModel.flagD d) in *.
  set (cx := dsl_flag_spec_r2.flag_vmc c (to_bytes(d_prog d))) in *.
  replace (MState.ret_pc (wz (addr! (AddrAUS.f_dsl_step+0x2224)))) with
    (wz DriverAstrDefHeaderExtraStartAU.returned) by (apply bv_eq;vm_compute;reflexivity).
  eapply (DriverAstrDefHeaderExtraStartAU.select F FB d0 m0 sv r pv key hb before la lb er R s (snd answer) cx mx
    ok top fake owned).
  intros mz kept slot cap locals. apply ExecF.evtF_done.
  eapply (continue F FB R0 d0 m0 sv r before cx key hb la lb er pv s R (snd answer) mz fr fc
    text time os xf crc (fst answer) rx tx t1 t2 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6);
    [exact ctx|exact kit|exact f0|exact grow|exact kept|exact timeR|exact osR|exact xfR| | | | |exact slot].
  2: first [exact I|apply (locals 88 _ ltac:(lia) (stack 88 _ ltac:(lia) pin))].
  2: first [exact I|apply (locals 72 _ ltac:(lia) (stack 72 _ ltac:(lia) mark))].
  - apply cap;[change (80<=80);lia|apply header;[change (80<=80);lia|exact layout]].
  - apply locals;[cbv [DriverAstrDefHeaderCrcAU.shadow_slot];lia|apply stack;[cbv [DriverAstrDefHeaderCrcAU.shadow_slot];lia|exact shadow]].
Qed.
End Extra.
