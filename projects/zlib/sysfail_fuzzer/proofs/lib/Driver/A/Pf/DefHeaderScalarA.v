(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderArmA DefHeaderBeginA DefHeaderClearA DefHeaderFirstA DefHeaderGrantedA DefHeaderPayloadA
 DefHeaderTextA DefHeaderTextRunA DefHeaderLayoutA DefHeaderAccessA HeaderFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel DefHeaderFields FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module P:=DefHeaderPayloadA. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Definition saved (F:actxA)(m:mem):Prop:=True.
Section Fields.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Definition word_path := forall F FB R0 d0 m0 sv s7 s10 r (before:DS) c key hb la lb er pv s R d m fr fc text
 (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 B.ctx13 resv F FB sv -> DriverRuntimeKitA.kit m0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 P.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c ->
 rw_cells psegsAS m hb (L.layout (Z.b2z text) 0 0 0 0 0 0 0 0) -> saved F m ->
 implMDA R (DefHeaderFields.after_text resv r text d) s (DefHeaderArmA.returned F FB R0 d0 m0 sv)
   (DefHeaderClearA.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) s7 (wz hb) s10 fr fc (M.rewound r)
     ra t0 t1 t2 (wz(Z.b2z text)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DefHeaderTextA.next m).
Lemma enter (word:word_path) : DefHeaderBeginA.fields_path resv.
Proof.
 intros F FB R0 d0 m0 sv s7 s8 s10 r d c key a la lb er pv s R m fr fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
 cbv zeta. intros ctx kit room grow hist f0 state src opened original mapped zeros.
 pose proof state as (fp & closed & frame & fk). pose proof ctx as (ok & top & fake & len & reserve).
 set (hb:=a+16). set (dx:=FilingModel.grant d key 96). set (cx:=set_arena c a (mv_live c+96)).
 assert (row:hb-16=a) by (unfold hb;lia).
 assert (held:P.owned F FB d0 m0 sv r pv key hb d [] la lb er R dx s m cx).
 { unfold P.owned;cbn [app];rewrite row. split;[exact opened|]. split;[exact original|]. split;[exact mapped|].
   split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. exact (conj src (conj fp (conj frame (conj fk (conj hist room))))). }
 assert (layout:rw_cells psegsAS m hb (L.layout 0 0 0 0 0 0 0 0 0)) by (apply L.initial;exact zeros).
 pose proof held as (owned & _).
 pose proof (DefHeaderAccessA.field F FB R dx s m cx key hb [] la lb er ok top owned 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (pos & below & _ & high & salign & _ & _ & _ & _ & _ & mi).
 rewrite DefHeaderFields.fields. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.implMDA_run_bind R _ FlagModel.flagD);[apply FlagModel.dsl_flag_run|].
 cbv beta zeta. apply B.implMDA_prefix13.
 assert (go:forall mx,P.owned F FB d0 m0 sv r pv key hb d [] la lb er R dx s mx cx ->
   rw_cells psegsAS mx hb (L.layout 0 0 0 0 0 0 0 0 0) -> saved F mx ->
   evtFA psegsAS R (implMDA R (DefHeaderFields.after_text resv r (fst(FlagModel.flagD dx)) (snd(FlagModel.flagD dx))) s
     (DefHeaderArmA.returned F FB R0 d0 m0 sv))
     (DefHeaderClearA.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) s7 (wz hb) s10 fr fc (M.rewound r)
      (wz DefHeaderGrantedA.flag_return) t0 t1 t2 (wz(V_A F)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 AddrAS.f_dsl_flag mx)).
 { intros mx held' header pin. eapply ExecF.evtF_cut.
   - exact (DefHeaderTextRunA.run F FB d0 m0 sv r pv key hb d [] la lb er R s dx cx mx s7 s10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ok top fake len held' header).
   - intros ms (ra & i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & mz & -> & held'' & layout' & stack).
     apply ExecF.evtF_done. eapply (word F FB R0 d0 m0 sv s7 s10 r d _ key hb la lb er pv s R _ mz fr fc _);
        first [exact ctx|exact kit|exact f0|exact grow|exact held''|exact layout'|exact I]. }
 unfold DefHeaderClearA.point. fold hb. 
 eapply (DefHeaderGrantedA.select R _ (ac_s1 F) hb m fr fc);[lia|intros;lia|].
 intro nonzero. apply (go m);[exact held|exact layout|exact I].
Qed.
End Fields.
