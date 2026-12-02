(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderTimeRunA DefHeaderTimeA DefHeaderScalarA DefHeaderPayloadA DefHeaderLayoutA
 DefHeaderClearA DefHeaderArmA DefHeaderBeginA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseSiteA DriverOperationsA A_vop_libA A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel DefHeaderFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:=DefHeaderPayloadA. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Section Time.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Definition os_path := forall F FB R0 d0 m0 sv r (before:DS) c key hb la lb er pv s R d m fr fc text time
 (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 B.ctx13 resv F FB sv -> DriverRuntimeKitA.kit m0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 P.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c -> 0<=time<2^32 ->
 rw_cells psegsAUS m hb (L.layout (Z.b2z text) time 0 0 0 0 0 0 0) ->
 implMDA R (DefHeaderFields.after_time resv r text time d) s (DefHeaderArmA.returned F FB R0 d0 m0 sv)
   (DefHeaderClearA.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) (wz(V_A F)) fr fc (M.rewound r)
     ra t0 t1 t2 (wz time) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DefHeaderTimeA.next m).
Definition pinned_os_path := forall F FB R0 d0 m0 sv r (before:DS) c key hb la lb er pv s R d m fr fc text time
 (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 B.ctx13 resv F FB sv -> DriverRuntimeKitA.kit m0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 P.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c -> 0<=time<2^32 ->
 rw_cells psegsAUS m hb (L.layout (Z.b2z text) time 0 0 0 0 0 0 0) ->
 DefHeaderScalarA.saved F m -> implMDA R (DefHeaderFields.after_time resv r text time d) s (DefHeaderArmA.returned F FB R0 d0 m0 sv)
   (DefHeaderClearA.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) (wz(V_A F)) fr fc (M.rewound r)
     ra t0 t1 t2 (wz time) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DefHeaderTimeA.next m).
Lemma enter_pinned (os:pinned_os_path) : DefHeaderScalarA.word_path resv.
Proof.
 intros F FB R0 d0 m0 sv s9 r before c key hb la lb er pv s R d m fr fc text ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ctx kit f0 grow held layout pin.
 pose proof ctx as (ok & top & fake & len & reserve). unfold DefHeaderFields.after_text.
 apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind R _ A_vop_libA.u32DSA);[apply A_vop_libA.dsl_u32_evalSA|].
 cbv beta zeta. apply B.implMDA_prefix13. eapply ExecF.evtF_cut.
 - exact (DefHeaderTimeRunA.run F FB d0 m0 sv r pv key hb before [] la lb er R s d c m text s9 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ok top fake len held layout pin).
 - intros ms (rx & i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & mx & -> & range & held' & new & stack).
   apply ExecF.evtF_done. eapply (os F FB R0 d0 m0 sv r before _ key hb la lb er pv s R _ mx fr fc text _);
    [exact ctx|exact kit|exact f0|exact grow|exact held'|exact range|exact new|apply (stack 88 _ ltac:(lia) pin)].
Qed.
Lemma enter (os:os_path) : DefHeaderScalarA.word_path resv.
Proof. apply enter_pinned. unfold pinned_os_path;intros;eapply os;eassumption. Qed.
Theorem from_bytes (close:DriverCloseSiteA.close_spec resv) (os:os_path) : DriverOperationsA.operation resv 8%N.
Proof. apply (DefHeaderArmA.from_allocation resv close),DefHeaderBeginA.allocate,DefHeaderScalarA.enter,enter;exact os. Qed.
End Time.
