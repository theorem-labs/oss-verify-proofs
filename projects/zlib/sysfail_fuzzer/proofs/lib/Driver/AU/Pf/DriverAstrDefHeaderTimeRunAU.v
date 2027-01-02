(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderClearAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderTextAU DriverAstrDefHeaderTimeAU DriverAstrDefHeaderWordAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderClearAU DriverAstrDefHeaderWordAU DriverAstrDefHeaderTextAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderTimeAU DriverAstrDefHeaderPayloadAU DefHeaderLayoutA DefHeaderGrantedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Section Time.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem)(bit:bool).
Variables (s9 ra0 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let sp:=ac_s1 F. Let value:=fst(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.u32DSA d). Let dx:=snd(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.u32DSA d).
Let cx:=set_pc c (U_u32.u32_pc c (to_bytes(d_prog d))).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Definition point:=DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) s9 fr fc (M.rewound r).
Definition output:=DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) (wz(V_A F)) fr fc (M.rewound r).
Definition post (ms:machine_state) := exists ra t0' t1' t2' y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 mx,
 ms=output ra t0' t1' t2' (wz value) y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 DriverAstrDefHeaderTimeAU.next mx /\
 0<=value<2^32 /\ O R dx s mx cx /\ rw_cells psegsAUS mx hb (L.layout (Z.b2z bit) value 0 0 0 0 0 0 0) /\
 (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
Lemma run : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c -> rw_cells psegsAUS m hb (L.layout (Z.b2z bit) 0 0 0 0 0 0 0 0) -> DriverAstrDefHeaderScalarAU.saved F m ->
 evtFA psegsAUS R post (point ra0 t0 t1 t2 (wz(Z.b2z bit)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderTextAU.next m).
Proof.
 intros ctx top fake len held old pin. unfold point,DriverAstrDefHeaderClearAU.point,DriverAstrDefHeaderTextAU.next.

 pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & fp & _).
 pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
 pose proof fp as (stack & _). pose proof ctx as (_ & floor & depth & ceiling & bound & _ & _ & reach & _).
 assert (rng88:rng R (ac_s1 F+88) 8) by (eapply ExecF.rng_sub;[exact stack| |];unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
 unfold DriverAstrDefHeaderScalarAU.saved in pin.
do 3 zstep.
 eapply (DriverAstrDefHeaderWordAU.read F FB d0 m0 sv r pv key hb before pre la lb er R s d c m);
 [exact ctx|exact top|exact fake|exact len|exact held|].
 intros rx b1 b2 b3 b4 b5 b6 b7 mx range held' header kept.
 replace (MState.ret_pc (wz (addr! (AddrAUS.f_dsl_step+0x218c)))) with (wz DriverAstrDefHeaderTimeAU.returned) by (apply bv_eq;vm_compute;reflexivity).
 eapply (DriverAstrDefHeaderTimeAU.store F FB d0 m0 sv r pv key hb before pre la lb er R s dx cx mx bit value rx t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 fr fc);
 [exact ctx|exact top|exact fake|exact held'|exact range|apply header;[change (80<=80);lia|exact old]|].
 intros mz y11 y12 new layout kept'. apply ExecF.evtF_done. unfold post,output,DriverAstrDefHeaderClearAU.point.
 do 16 eexists;split;[reflexivity|]. split;[exact range|]. split;[exact new|]. split;[exact layout|].
 intros off w limits cell;apply kept';[exact limits|now apply kept].
Qed.
End Time.
