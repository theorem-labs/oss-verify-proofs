(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderCrcAU DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderFlagAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderFlagAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU.
Definition returned : Z:=addr! (AddrAUS.f_dsl_step+0x2330).
Section Flags.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let sp:=ac_s1 F.
Let name:=FlagModel.flagD d. Let comment:=FlagModel.flagD (snd name).
Let nc:=dsl_flag_spec_r2.flag_vmc c (to_bytes(d_prog d)).
Let cc:=dsl_flag_spec_r2.flag_vmc nc (to_bytes(d_prog (snd name))).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Definition public tx b2 b3 b4 b5 b6 b7 mx :=
 MS (mkR (wz returned) (wz sp) (wz(ac_gp F)) (wz RATP_A) tx t1 t2 (wz(ac_sp F)) (wz sp) (wz pv) (wz hb) b2 b3 b4 b5 b6 b7
  (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(hb+40)) (wz pv) (wz hb) (wz(V_A F)) (wz SHB) (wz(hb+56))
  t3 t4 t5 t6) fr (wz AddrAUS.f_deflateSetHeader) fc None mx (seg_rom psegsAUS).
Lemma flags (Q:machine_state->Prop) :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c -> fst name=false -> fst comment=false ->
 (forall tx b2 b3 b4 b5 b6 b7 mx,O R (snd comment) s mx cc ->
  (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) ->
  (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]) ->
  evtFA psegsAUS R Q (public tx b2 b3 b4 b5 b6 b7 mx)) ->
 evtFA psegsAUS R Q (DriverAstrDefHeaderCrcAU.point F FB r pv hb fr fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderExtraStartAU.name_entry m).
Proof.
 intros ctx top fake len held no_name no_comment resume.
 unfold DriverAstrDefHeaderCrcAU.point,DriverAstrDefHeaderExtraStartAU.name_entry. do 2 zstep.
 eapply (DriverAstrDefHeaderFlagAU.read F FB d0 m0 sv r pv key hb before pre la lb er R s d c m);
  [exact ctx|exact top|exact fake|exact len|exact held|].
 intros rn tn n1 n2 n3 n4 n5 n6 n7 mn hn header1 stack1. change (O R (snd name) s mn nc) in hn. fold name. rewrite no_name.
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 zstep. zstep. try brF_t0 taken. do 2 zstep.
 eapply (DriverAstrDefHeaderFlagAU.read F FB d0 m0 sv r pv key hb before pre la lb er R s (snd name) nc mn);
  [exact ctx|exact top|exact fake|exact len|exact hn|].
 intros rc' tc c1 c2 c3 c4 c5 c6 c7 mc hc header2 stack2. change (O R (snd comment) s mc cc) in hc. fold comment. rewrite no_comment.
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 zstep. zstep. try brF_t0 taken. do 3 zstep.
 apply resume;[exact hc|intros;apply header2;auto|intros;apply stack2;auto].
Qed.
End Flags.
