(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDictionaryState17AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrDictionaryState17AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryRegionA BufferSourceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS AFpZoneSAU ArmNoteRetSA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU DictionaryWalk17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryBody17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module Q := DictionaryBody17A.
Section Bind.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation G F FB := (arm_ctxA F FB).
Lemma stack F : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A<=ac_s1 F /\ ac_s1 F<=ac_sp F-32 /\
  ac_s1 F mod 16=0 /\ 0<=ac_s1 F<=2^64.
Proof.
  intros (a32 & lo & floor & band & ceil & _) top. pose proof (@ATOP_lo rc).
  unfold SAU_DS_FRAME,ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A in *. Z.div_mod_to_equations;lia.
Qed.
Lemma room k d0 d : 0<=k<=23 -> Q.room7 d0 k d -> d_pc d<=d_fe d /\ d_out_bytes d+239<2^63.
Proof.
 intros range (((pc & ticks & out) & prog) & gz & before & di).
 pose proof (mf_pcA _ _ _ before). pose proof (mf_feA _ _ _ before). pose proof (mf_out_bytesA _ _ _ before).
 unfold ARM_OUT_MAX,ARM_NOTES_MAX in out;lia.
Qed.
Definition post F FB R d0 m sv p bs k rcw ret s8 s9 s10 s11 (r:unit*DS) s' R' ms' :=
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ exists a0 (fc':bv 32) m',
 Q.ret7 F FB rcw ret a0 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 fc' m' ms' /\
 frm0 fc' /\ Q.st7I LR HP AI F FB R' (snd r) s' m' sv (zlength bs) p /\ data F FB R' (snd r) s' m' p bs /\
 presFA AI (G F FB) (winArmSAU F FB) m m' /\ Q.room7 d0 (k+1) (snd r).
Lemma after F FB R d0 d s m c sv (p:Z) bs k rcw ret s8 s9 s10 s11 line r sx Rx ms :
 Q.ctx7 resv F FB sv -> Q.st7Ic LR HP AI F FB R d s m c sv (zlength bs) p -> data F FB R d s m p bs ->
 Q.room7 d0 k d -> 0<=k<=23 -> 0<=zlength line<=239 -> zlength bs<=32768 -> ret_pc (wz ret)=wz ret ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_postA LR HP AI (G F FB) d c line m (ac_s1 F) (wz ret) (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz FB) rcw (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 r sx Rx ms ->
 post F FB R d0 m sv p bs k rcw ret s8 s9 s10 s11 r sx Rx ms.
Proof.
 intros ctx (old & pv & pointer) (payload & bytes) oldroom range linebound bound even grow
    (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & frx & fx & mx &
     -> & f0x & eq & invx & prx & writes & wm & above).
 pose proof ctx as (ok & top & fake & aligned & len & reserve).
 pose proof old as (fp & inv & (lo & mid & df) & _). pose proof oldroom as (budget & gz & mf & di).
 pose proof (actx_site_pushA F FB ok fake) as site. destruct (room k d0 d range oldroom) as (pc & space).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DictionaryRegionA.preserve (G F FB) (ac_s1 F) site ltac:(change (ac_s1 F<=ac_sp F);unfold SAU_DS_FRAME in top;lia)
     R d s m c p bs mx (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv)) (conj pv pointer) payload bound writes) as (loc' & payload').
 assert (df':dframeA F FB lo mid sv mx).
 { unfold dframeA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact df|]. pose proof (rw_cells_bound _ _ _ _ df);intros a bounds;apply above;lia. }
 split;[exact grow|]. exists y10,fx,mx. split.
 { unfold Q.ret7. rewrite even. do 16 eexists;reflexivity. }
 split;[exact f0x|]. split.
 - eexists. split;[|exact loc']. eapply DriverAstrDictionaryState17AU.vm_after;[exact ctx|exact old| |exact invx|exact df'|exact prx].
   eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP (G F FB) R Rx R d s m c);[exact site|exact inv|exact grow|exact fp].
 - split;[exact (conj payload' bytes)|]. split.
   + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact prx]. intros a hit;now right.
   + split;[exact budget|]. split;[exact gz|]. rewrite eq. split.
     * eapply (mf_transA k 1 d0 d);[exact mf|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.mf_vnoteA;lia|lia|lia].
     * exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.dinv_vnoteA line d linebound space di).
Qed.
End Bind.
