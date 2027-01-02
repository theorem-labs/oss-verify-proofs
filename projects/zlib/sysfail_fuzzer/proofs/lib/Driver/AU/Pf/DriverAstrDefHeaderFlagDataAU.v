(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderInputAU DriverAstrDefHeaderPayloadAU DriverAstrInflateHeaderLocalKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFlagAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFlagAU DriverAstrDefHeaderInputAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderFileDataAU DefHeaderStringBuffersA DriverAstrInflateHeaderLocalKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel.
Section Reader.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let all:=pre++(key,hb-16,96)::la.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Let answer:=FlagModel.flagD d. Let cx:=dsl_flag_spec_r2.flag_vmc c (to_bytes(d_prog d)).
Variables (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)
 (fr:bvmap 5 word)(fc:bv 32)(Q:machine_state->Prop).
Variables (text:bool)(time:Z)(os xf:N)(crc:bool)(ex nm cm:option(list Z))(ep np cp:Z).
Let ready:=DriverAstrDefHeaderFileDataAU.ready F r key hb text time os xf crc pre.
Lemma read : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c -> ready m ex nm cm ep np cp ->
 (forall y1 y5 y11 y12 y13 y14 y15 y16 y17 mx,
     O R (snd answer) s mx cx ->
     ready mx ex nm cm ep np cp ->
     evtFA psegsAUS R Q (MS (mkR y1 (wz sp) x3 x4 y5 x6 x7 x8 x9 (wz(Z.b2z(fst answer))) y11 y12 y13 y14 y15 y16 y17
       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (MState.ret_pc ra) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz(V_A F)) x11 x12 x13 x14 x15 x16 x17
       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake len held data next. pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & fp & ((lo & mid & df) & hn) & fk & _ & room & _ & mf & di).
 pose proof opened as (_ & rel & wf & _). pose proof (FlagModel.flag_sim HP _ _ d c rel wf) as (_ & _ & _ & stay).
 pose proof stay as (_ & _ & _ & handles & table & arena & blocks & _).
 assert (prog:0<zlength(d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact (proj2 room)).
 eapply ExecF.evtF_cut.
 - eapply (DriverAstrFlagAU.open_call all lb er F FB R d s m c sv lo mid);first [exact ctx|exact top|exact fake|exact fp|exact len|exact opened|exact df|exact fk|exact prog].
 - intros ms (y1 & y5 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & mx & -> & opened' & df' & fk' & pr & mu & mono).
   assert (writes:munch (DriverAstrDefHeaderInputAU.edits F) m mx).
   { eapply munch_weaken;[|exact mu];intros t outside0;cbn [DriverAstrDefHeaderInputAU.edits DriverAstrFlagAU.changes outside] in *;intuition lia. }
   destruct (DriverAstrDefHeaderInputAU.read F FB d0 m0 sv r pv key hb before pre la lb er R s d (snd answer) c cx m mx ctx top fake held opened'
      handles table blocks arena eq_refl (ex_intro _ lo (ex_intro _ mid df')) fk' pr
      (FlagModel.flagD_mf d (proj1 (proj2(vw_cur _ (di_wf _ di))))) (FlagModel.flagD_dinv d di) writes mono) as (updated & header & stack).
   apply next;[exact updated|].
   eapply DriverAstrDefHeaderFileDataAU.transport;[exact data|exact stack|].
   assert (wide:munch (DriverAstrInflateHeaderLocalKeepAU.area F 64) m mx).
   { eapply munch_weaken;[|exact writes];intros x outside0;cbn [DriverAstrInflateHeaderLocalKeepAU.area DriverAstrDefHeaderInputAU.edits outside] in *;unfold SAU_V_SIZE in *;intuition lia. }
   pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
   pose proof opened as (_ & _ & _ & _ & _ & heap & _).
   intros b a cs member low high cell. eapply rw_cells_transport;[exact cell|exact wide|exact mono|].
   eapply (DriverAstrInflateHeaderLocalKeepAU.apart_at 64 ltac:(lia) F FB R s all lb m ctx top site heap b);[|exact low|exact high].
   apply in_or_app;right;apply in_or_app;left. apply in_app_or in member as [p|[<-|bad]];unfold all;apply in_or_app;
     [now left|right;now left|contradiction].
Qed.
End Reader.
