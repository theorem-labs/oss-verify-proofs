(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushClearA InflatePushKeepFrameA InflatePushKeepProgressA InflatePushReportOutputA InflateCopyBodyA SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA AFpZoneSAU DriverRuntimeKitA DriverDispatchA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Frame:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepFrameA. Module Clear:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushClearA.
Module C:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA. Module Out:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportOutputA.
Module Note:=Out.Note. Module Zone:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Definition vm_after c line:=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line)).
Section Carry.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R0:footprint) (d0:DS) (m0:mem)
 (slot:N) (pv outp:Z) (ds:deflate_state) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let W:=Note.noteWA G sp. Let bytes:=zr_output zr.
Definition state k R d s m c:=
 fpA G R /\ MemInvAc LR HP AI G R d s m c /\ h_p (nthN slot (d_h d) h_empty)=Some (ZO_def (zr_strm zr) ds) /\ nthN slot (pws c) 0=pv /\
 mfSA k d0 d /\ dinv d /\ Zone.fpk (ac_L F) R0 R /\ presFA AI G (winArmSAU F FB) m0 m /\
 Frame.saved F FB sv m /\ Clear.spills F pv m /\ dfkA FB m /\ DriverRuntimeKitA.kit m /\ Out.payload W m outp bytes.
Lemma budget k R d s m c : arm_roomA d0 -> 0<=k<=49 -> state k R d s m c ->
 d_out_bytes d+239<2^63 /\ d_alloc_n d+15<2^31 /\ 0<zlength (d_prog d).
Proof.
 intros ((pc & room & out) & prog) bound (_ & _ & _ & _ & progress & _).
 pose proof (mf_out_bytesA _ _ _ progress);pose proof (mf_alloc_nA _ _ _ progress).
 unfold ARM_OUT_MAX,ARM_NOTES_MAX in out;unfold ARM_TICKS_MAX in room.
 split;[lia|]. split;[lia|now rewrite (mf_progA _ _ _ progress)].
Qed.
Lemma frame_above m mx : ac_sp F=sp+SAU_DS_FRAME -> length sv=13%nat -> Frame.above F m mx ->
 Frame.saved F FB sv m -> Clear.spills F pv m -> Frame.saved F FB sv mx /\ Clear.spills F pv mx.
Proof.
 intros top len keep [mid link] (s0 & s8 & s24 & s32 & p8 & p24 & p32). split.
 - exists mid;apply keep;[lia| |exact link].
   rewrite Frame.links_size by exact len. unfold sp,SAU_DS_FRAME in top;lia.
 - unfold Clear.spills;cbn zeta. repeat lazymatch goal with |- _ /\ _=>split end;first [eapply keep;[unfold sp in *;lia|unfold sp,SAU_DS_FRAME in *;cbn [cells_size csize];lia|eassumption]|eassumption].
Qed.
Lemma keep_frame R Rn d s m c dn sn mn cn :
 B.ctx13 resv F FB sv -> MemInvAc LR HP AI G R d s m c -> MemInvAc LR HP AI G Rn dn sn mn cn ->
 presFA AI G (winVA G) m mn -> dfkA FB m -> DriverRuntimeKitA.kit m -> dfkA FB mn /\ DriverRuntimeKitA.kit mn.
Proof.
 intros (ctx & top & fake & _) closed (la & lbl & err & opened) pres fake_in kit.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _). split.
 - eapply (SAU_A16_sites.dfk_pres16 AI F FB);eassumption.
 - eapply DriverDispatchA.exit_kit_keep;[exact kit|exact pres|eapply (C.minvc_glob23 LR HP AI G Rn dn sn mn cn);now exists la,lbl,err].
Qed.
Lemma step k R d s m c line dn sn Rn mn :
 B.ctx13 resv F FB sv -> arm_roomA d0 -> 0<=k<49 -> zlength line<=239 -> state k R d s m c ->
 dn=Note.vnote_dA true line d -> Zone.fpk (ac_L G) R Rn -> MemInvAc LR HP AI G Rn dn sn mn (vm_after c line) ->
 presFA AI G (winVA G) m mn -> munch W m mn -> wmono psegsAUS m mn ->
 state (k+1) Rn dn sn mn (vm_after c line).
Proof.
 intros ctx room bound size (fp & closed & selected & address & history & valid & growth & prior & links & spills & fake & kit & payload) update grown current preserve moved mono.
 pose proof ctx as (ok & top & block & len & _). pose proof (actx_site_pushA F FB ok block) as site. fold G in site.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP G R Rn Rn dn sn mn (vm_after c line) site current grown fp) as fpn.
 pose proof (InflatePushKeepProgressA.fold_notes [line] d0 d k room history valid ltac:(lia) ltac:(change (k+1<=64);lia) ltac:(constructor;[exact size|constructor])) as progress.
 change (mfSA (k+1) d0 (Note.vnote_dA true line d) /\ dinv (Note.vnote_dA true line d)) in progress;rewrite <-update in progress.
 assert (same:d_h dn=d_h d) by (rewrite update;unfold Note.vnote_dA;cbv zeta;repeat match goal with |- context [if ?b then _ else _]=>destruct b end;reflexivity).
 destruct (frame_above m mn top len (Frame.keep_above resv F FB sv m mn ctx moved mono) links spills) as (links' & spills').
 destruct (keep_frame R Rn d s m c dn sn mn (vm_after c line) ctx closed current preserve fake kit) as (fake' & kit').
 unfold state. split;[exact fpn|]. split;[exact current|]. split;[now rewrite same|]. split;[exact address|].
 split;[exact (proj1 progress)|]. split;[exact (proj2 progress)|]. split;[eapply Zone.fpk_trans;eassumption|].
 split;[|exact (conj links' (conj spills' (conj fake' (conj kit' (Out.payload_keep W m mn outp bytes payload moved mono)))))]. eapply C.presFA_trans23;[exact prior|].
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact preserve]. intros a hit;now right.
Qed.
Lemma carry_local_frame k R d s m c mx :
 B.ctx13 resv F FB sv -> state k R d s m c -> munch [(sp-16,sp)] m mx -> wmono psegsAUS m mx -> presFA AI G (winVA G) m mx ->
 MemInvAc LR HP AI G R d s mx c -> state k R d s mx c.
Proof.
 intros ctx (fp & closed & selected & address & history & valid & growth & prior & links & spills & fake & kit & payload) changed mono preserve current.
 pose proof ctx as (ok & top & block & len & _). pose proof ok as (_ & floor & depth & _).
 assert (moved:munch W m mx).
 { eapply munch_weaken;[|exact changed]. intros a outside_note. pose proof (proj1 outside_note) as skip. change (~(ac_lo F<=a<sp)) in skip.
   split;[|exact I]. intros inside;apply skip;unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia. }
 destruct (frame_above m mx top len (Frame.keep_above resv F FB sv m mx ctx moved mono) links spills) as (links' & spills').
 destruct (keep_frame R R d s m c d s mx c ctx closed current preserve fake kit) as (fake' & kit').
 unfold state. split;[exact fp|]. split;[exact current|]. split;[exact selected|]. split;[exact address|]. split;[exact history|]. split;[exact valid|]. split;[exact growth|].
 split;[|exact (conj links' (conj spills' (conj fake' (conj kit' (Out.payload_keep W m mx outp bytes payload moved mono)))))]. eapply C.presFA_trans23;[exact prior|].
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact preserve]. intros a hit;now right.
Qed.
End Carry.
