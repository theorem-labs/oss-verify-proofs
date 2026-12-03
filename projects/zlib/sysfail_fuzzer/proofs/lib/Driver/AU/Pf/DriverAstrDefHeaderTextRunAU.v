(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderClearAU DriverAstrDefHeaderFlagAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderTextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderClearAU DriverAstrDefHeaderFlagAU DriverAstrDefHeaderTextAU DriverAstrDefHeaderPayloadAU DefHeaderLayoutA DefHeaderGrantedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Section Text.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Variables (s9 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let sp:=ac_s1 F. Let bit:=fst(FlagModel.flagD d). Let dx:=snd(FlagModel.flagD d).
Let cx:=dsl_flag_spec_r2.flag_vmc c (to_bytes(d_prog d)).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Definition point:=DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) s9 fr fc (M.rewound r).
Definition post (ms:machine_state) := exists ra t0' t1' t2' y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 mx,
 ms=point ra t0' t1' t2' (wz(Z.b2z bit)) y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 DriverAstrDefHeaderTextAU.next mx /\
 O R dx s mx cx /\ rw_cells psegsAUS mx hb (L.layout (Z.b2z bit) 0 0 0 0 0 0 0 0) /\
 (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
Lemma run : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c -> rw_cells psegsAUS m hb (L.layout 0 0 0 0 0 0 0 0 0) ->
 evtFA psegsAUS R post (point (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderGrantedA.flag_return) t0 t1 t2 (wz(V_A F)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 AddrAUS.f_dsl_flag m).
Proof.
 intros ctx top fake len held zero. unfold point,DriverAstrDefHeaderClearAU.point.
 eapply (DriverAstrDefHeaderFlagAU.read F FB d0 m0 sv r pv key hb before pre la lb er R s d c m);
 [exact ctx|exact top|exact fake|exact len|exact held|].
 intros rx t0' b1 b2 b3 b4 b5 b6 b7 mx held' header stack.
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 eapply (DriverAstrDefHeaderTextAU.store F FB d0 m0 sv r pv key hb before pre la lb er R s dx cx mx bit s9 rx t0' t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 fr fc);
 [exact ctx|exact top|exact fake|exact held'|apply header;[change (80<=80);lia|exact zero]|].
 intros mz y11 y12 new layout stack'. apply ExecF.evtF_done. unfold post,point,DriverAstrDefHeaderClearAU.point.
 do 16 eexists;split;[reflexivity|]. split;[exact new|]. split;[exact layout|].
 intros off w bound cell;apply stack';[exact bound|now apply stack].
Qed.
End Text.
