(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderInputAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WordOperandA SAU_A00_u32 SAU_A00_mf CoreCallsAU DriverAstrDefHeaderInputAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel.
Section Reader.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let all:=pre++(key,hb-16,96)::la.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Let answer:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.u32DSA d. Let cx:=set_pc c (U_u32.u32_pc c (to_bytes(d_prog d))).
Variables (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)
 (fr:bvmap 5 word)(fc:bv 32)(Q:machine_state->Prop).
Lemma read : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c ->
 (forall y1 y11 y12 y13 y14 y15 y16 y17 mx,
     0<=fst answer<2^32 -> O R (snd answer) s mx cx ->
     (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) ->
     (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]) ->
     evtFA psegsAUS R Q (MS (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz(fst answer)) y11 y12 y13 y14 y15 y16 y17
       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (MState.ret_pc ra) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz(V_A F)) x11 x12 x13 x14 x15 x16 x17
       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_u32) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake len held next. pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & fp & ((lo & mid & df) & hn) & fk & _ & room & _ & mf & di).
 pose proof opened as (_ & rel & wf & _). pose proof rel as (_ & _ & ipc & _ & ife & _).
 pose proof (vw_cur _ wf) as cur. set (bs:=to_bytes(d_prog d)).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A00_u32.u32_simA HP (ac_pay F) (ac_cfg F) d c rel wf) as (value & _ & wf4 & stay).
 pose proof stay as (_ & _ & _ & handles & table & arena & blocks & _).
 assert (prog:0<zlength(d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact (proj2 room)).
 assert (model:snd answer=sd_pc d (snd(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.u32_funSA (d_fe d) bs (d_pc d)))).
 { unfold answer;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.u32DSA_fun by (first [apply (vw_prog _ wf)|lia]);reflexivity. }
 assert (di':dinv(snd answer)) by (rewrite model;fold answer in wf4;rewrite model in wf4;destruct di;constructor;first [exact wf4|assumption]).
 pose proof (U_u32.u32_bounds (mv_frame_end c) bs (mv_pc c) ltac:(lia)) as (range & _).
 change (0<=U_u32.u32_val c bs<2^32) in range. fold bs in value.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.WordOperandA.open_call LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
  ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
  ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell]) Q F FB R d s m c all lb er lo mid sv fr fc);
  [exact ctx|exact top|exact fake|exact fp|exact opened|exact prog|exact len|exact df|exact fk|].
 intros mx y1 y11 y12 y13 y14 y15 y16 y17 opened' df' fk' pr mu mono eqv.
 assert (writes:munch (DriverAstrDefHeaderInputAU.edits F) m mx).
 { eapply munch_weaken;[|exact mu];intros t outside0;cbn [DriverAstrDefHeaderInputAU.edits outside] in *;intuition lia. }
 destruct (DriverAstrDefHeaderInputAU.read F FB d0 m0 sv r pv key hb before pre la lb er R s d (snd answer) c cx m mx ctx top fake held opened'
      handles table blocks arena eq_refl (ex_intro _ lo (ex_intro _ mid df')) fk' pr
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A00_mf.u32DSA_mfA0 d ltac:(lia)) di' writes mono) as (updated & header & stack).
 rewrite <-eqv. apply next;[unfold answer;rewrite value;exact range|exact updated|exact header|exact stack].
Qed.
End Reader.
