(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A23_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=InflateCopyBodyA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateCopyStateA InflateCopyNoteA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS InfNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Section Log.
Context {rc:runConstT}.
Variable rep:mem->DS->list Z->list(aptrA*Z*Z)->list(aptrA*Z*Z)->Prop.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R:footprint)(d0 d:DS)(s:PStateA)(m:mem)(c:vmc)(lo mid:list BvBase.byte)(sv:list word)(hw:word)
 (rv q pv:Z)(t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Definition logged (r:unit*DS) sx Rx ms:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R Rx /\ exists b0 fc' mx cx,
 C.ret23 F FB (wz rv) SA23_RET_NOTE b0 (wz q) (wz pv) s8 s9 s10 s11 fc' mx ms /\ frm0 fc' /\
 fpA F Rx /\ MemInvAc rep HP AI (arm_ctxA F FB) Rx (snd r) sx mx cx /\ dframeA F FB lo mid sv mx /\ dfkA FB mx /\
 rw_cells psegsAS mx (ac_s1 F+112) [C8 hw] /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx /\ C.room23 d0 24 (snd r).
Lemma write: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.note_siteA_stmt rep HP AI -> C.ctx23 resv F FB sv -> C.room23 d0 23 d -> fpA F R ->
 MemInvAc rep HP AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> rw_cells psegsAS m (ac_s1 F+112) [C8 hw] ->
 -2^31<=rv<2^31 -> frm0 fc ->
 implMDA R (C.mNT23 rv d) s logged
 (MS (arm_regsSA F FB (wz rv) (wz SA23_RET_NOTE) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(V_A F)) (wz SA23_FMT)
 (wz rv) a3 a4 a5 a6 a7 (wz q) (wz pv) s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).
Proof.
 intros note (ctx & top & fake & len & reserved) (room & gz & budget & di) fp inv df fk out rr f0.
 pose proof room as ((_ & _ & bounds) & _);pose proof (mf_out_bytesA _ _ _ budget);unfold ARM_OUT_MAX,ARM_NOTES_MAX in bounds.
 unfold arm_regsSA,C.mNT23. eapply K.implMDA_mono.
 - eapply (InflateCopyNoteA.call rep F FB R d s m c sv lo mid rv hw);
   first [exact note|exact ctx|exact top|exact fake|exact len|exact fp|exact inv|exact di|exact df|exact fk|exact out|exact rr|exact f0|lia].
 - intros [u e] sx Rx ms (grow & next & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & -> & good & fpx & invx & dfx & fkx & pres & valid & mf & hx).
   cbn [snd] in next. subst e. rewrite (MState.ret_pc_even SA23_RET_NOTE) by (vm_compute;intuition congruence).
   split;[exact grow|]. exists b0,fc',mx. eexists. split;[do 16 eexists;reflexivity|].
   split;[exact good|]. split;[exact fpx|]. split;[exact invx|]. split;[exact dfx|]. split;[exact fkx|]. split;[exact hx|]. split;[exact pres|].
   exact (conj room (conj gz (conj (mf_transA 23 1 _ _ _ budget mf ltac:(lia) ltac:(lia)) valid))).
Qed.
End Log.
Theorem plain {rc:runConstT} resv : C.NOTE23_stmt resv LR HP AI.
Proof.
 intros F FB R d0 d s m sv hw rv q pv t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ctx
   (c & fp & inv & ((lo & mid & df) & out) & fk) room rr f0.
 eapply K.implMDA_mono.
 - eapply (write LR resv F FB R d0 d s m c lo mid sv hw);first [exact CoreCallsA.note_call|assumption].
 - intros r sx Rx ms (grow & b & fx & mx & cx & ret & good & fpx & invx & df' & fkx & hx & pr & valid).
   split;[exact grow|]. exists b,fx,mx,hw. split;[exact ret|]. split;[exact good|].
   split;[exists cx;exact (conj fpx (conj invx (conj (conj (ex_intro _ lo (ex_intro _ mid df')) hx) fkx)))|exact (conj pr valid)].
Qed.
Theorem pending {rc:runConstT} resv : C.NOTEP23_stmt resv AI InflateCopyStateA.pending.
Proof.
 intros F FB R d0 d s m sv hn z st rv q pv t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ctx
   (c & nb & lo & mid & inv & fp & df & fk & hx & ptr & range) room rr f0.
 eapply K.implMDA_mono.
 - eapply (write (PendingStreamA.librepPendA (ZO_inf z st) q hn nb) resv F FB R d0 d s m c lo mid sv (wz hn));first [apply InfNoteA.note_pending|assumption].
 - intros r sx Rx ms (grow & b & fx & mx & cx & ret & good & fpx & invx & df' & fkx & hnew & pr & valid).
   split;[exact grow|]. exists b,fx,mx. split;[exact ret|]. split;[exact good|]. split.
   + exists cx,nb,lo,mid. exact (conj invx (conj fpx (conj df' (conj fkx (conj hnew (conj ptr range)))))).
   + split;[exact fpx|]. split;[eapply C.minvc_meminv23;exact invx|]. split;[eapply C.minvc_glob23;exact invx|].
     exact (conj hnew (conj pr valid)).
Qed.
