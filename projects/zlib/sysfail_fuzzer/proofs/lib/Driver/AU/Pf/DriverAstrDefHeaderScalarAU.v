(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAccessAU DriverAstrDefHeaderArmAU DriverAstrDefHeaderBeginAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderTextAU DriverAstrDefHeaderTextRunAU DriverAstrInflateHeaderFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderBeginAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderFirstAU DefHeaderGrantedA DriverAstrDefHeaderPayloadAU
 DriverAstrDefHeaderTextAU DriverAstrDefHeaderTextRunAU DefHeaderLayoutA DriverAstrDefHeaderAccessAU DriverAstrInflateHeaderFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel DefHeaderFields FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Definition saved (F:actxA)(m:mem):Prop:=rw_cells psegsAUS m (ac_s1 F+88) [C8(wz(V_A F))].
Section Fields.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Definition word_path := forall F FB R0 d0 m0 sv s9 r (before:DS) c key hb la lb er pv s R d m fr fc text
 (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 P.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c ->
 rw_cells psegsAUS m hb (L.layout (Z.b2z text) 0 0 0 0 0 0 0 0) -> saved F m ->
 implMDA R (DefHeaderFields.after_text resv r text d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
   (DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) s9 fr fc (M.rewound r)
     ra t0 t1 t2 (wz(Z.b2z text)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderTextAU.next m).
Lemma enter (word:word_path) : DriverAstrDefHeaderBeginAU.fields_path resv.
Proof.
 intros F FB R0 d0 m0 sv s8 s9 r d c key a la lb er pv s R m fr fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
 cbv zeta. intros ctx kit room grow hist f0 state src opened original mapped zeros.
 pose proof state as (fp & closed & frame & fk). pose proof ctx as (ok & top & fake & len & reserve).
 set (hb:=a+16). set (dx:=FilingModel.grant d key 96). set (cx:=set_arena c a (mv_live c+96)).
 assert (row:hb-16=a) by (unfold hb;lia).
 assert (held:P.owned F FB d0 m0 sv r pv key hb d [] la lb er R dx s m cx).
 { unfold P.owned;cbn [app];rewrite row. split;[exact opened|]. split;[exact original|]. split;[exact mapped|].
   split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. exact (conj src (conj fp (conj frame (conj fk (conj hist room))))). }
 assert (layout:rw_cells psegsAUS m hb (L.layout 0 0 0 0 0 0 0 0 0)) by (apply L.initial;exact zeros).
 pose proof held as (owned & _).
 pose proof (DriverAstrDefHeaderAccessAU.field F FB R dx s m cx key hb [] la lb er ok top owned 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (pos & below & _ & high & salign & _ & _ & _ & _ & _ & mi).
 rewrite DefHeaderFields.fields. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.implMDA_run_bind R _ FlagModel.flagD);[apply FlagModel.dsl_flag_run|].
 cbv beta zeta. apply B.implMDA_prefix13.
 assert (go:forall mx,P.owned F FB d0 m0 sv r pv key hb d [] la lb er R dx s mx cx ->
   rw_cells psegsAUS mx hb (L.layout 0 0 0 0 0 0 0 0 0) -> saved F mx ->
   evtFA psegsAUS R (implMDA R (DefHeaderFields.after_text resv r (fst(FlagModel.flagD dx)) (snd(FlagModel.flagD dx))) s
     (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv))
     (DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) s9 fr fc (M.rewound r)
      (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderGrantedA.flag_return) t0 t1 t2 (wz(V_A F)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 AddrAUS.f_dsl_flag mx)).
 { intros mx held' header pin. eapply ExecF.evtF_cut.
   - exact (DriverAstrDefHeaderTextRunAU.run F FB d0 m0 sv r pv key hb d [] la lb er R s dx cx mx s9 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ok top fake len held' header).
   - intros ms (ra & i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & mz & -> & held'' & layout' & stack).
     apply ExecF.evtF_done. eapply (word F FB R0 d0 m0 sv s9 r d _ key hb la lb er pv s R _ mz fr fc _);
        first [exact ctx|exact kit|exact f0|exact grow|exact held''|exact layout'|apply (stack 88 _ ltac:(lia) pin)]. }
 unfold DriverAstrDefHeaderClearAU.point. fold hb. 
 destruct (DriverAstrInflateHeaderFrameAU.word_slot F FB R (FilingModel.grant d key 96) s m (set_arena c a (mv_live c+96)) 88 ok top closed ltac:(lia)) as (old & cell).
 pose proof ok as (_ & floor & depth & ceiling & bound & _ & _ & reach & _). pose proof fp as (stack & _).
 assert (rng88:rng R (ac_s1 F+88) 8).
 { eapply ExecF.rng_sub;[exact stack| |];unfold ARM_STACK_A,SAU_DS_FRAME in *;lia. }
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderGrantedA.select R _ (ac_s1 F) hb m fr fc) with (old:=old);
  [lia|unfold SAU_DS_FRAME,ARM_STACK_A in *;lia|lia|exact salign|exact mi|exact cell|exact rng88|intros;lia|].
 intros nonzero mx mu mono valid pinned.
 assert (wide:munch [(hb,hb+80);(ac_s1 F+64,ac_s1 F+96)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia. }
 pose proof (P.stored F FB d0 m0 sv r pv key hb d [] la lb er R (FilingModel.grant d key 96) s m mx (set_arena c a (mv_live c+96)) ok top fake held wide mono valid) as held'.
 apply (go mx);[exact held'| |exact pinned]. eapply rw_cells_transport;[exact layout|exact mu|exact mono|].
 change (disjoint_from [(ac_s1 F+88,ac_s1 F+96)] hb 80). cbn [disjoint_from];split;[left;lia|exact I].
Qed.
End Fields.
