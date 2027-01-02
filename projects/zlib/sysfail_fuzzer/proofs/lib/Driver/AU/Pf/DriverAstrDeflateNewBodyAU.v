(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFailureAU DriverAstrDeflateNewInitAU DriverAstrDeflateNewNoteAU DriverAstrDeflateNewStateAU DriverAstrDeflateNewSuccessAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateNewWalkA DriverAstrDeflateNewStateAU DriverAstrDeflateNewFileAU DriverAstrDeflateNewMessageAU DriverAstrDeflateNewNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ArmFrameKitSA SpillFrameAU A_hsiteS RuntimeInsertionProofA A_zallocA PendingStreamA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval ZBridge.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewInitAU DriverAstrDeflateNewSuccessAU DriverAstrDeflateNewFailureAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateNewLogA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewLine.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamNoteA A_nsiteS.
Module H := DriverAstrDeflateNewStateAU.
Section Branch.
Context {rc:runConstT}.
Variables (resv:list(Z*Z)) (F:actxA) (FB:Z) (R0 R:footprint) (d0 d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).
Variables (lv wb ml st:Z) (pl:bool) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation hist := (H.history F FB R0 d0 m0).
#[local] Abbreviation post := (H.post F FB R0 d0 m0 sv).
#[local] Abbreviation sp := (ac_s1 F).
Variables (p:aptrA) (A:Z) (LA LBL:list(aptrA*Z*Z)) (er:word) (HA:Z->option Z).
Variables (os:option DeflateState.deflate_state) (zr:ZIface.ZRet).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation flag := (Z.b2z pl).
#[local] Abbreviation ret := (zr_rc zr).
#[local] Abbreviation line := (DeflateNewModel.line lv wb ml st flag ret).
#[local] Abbreviation saved := (wz (addr! (AddrAUS.f_dsl_step+0x32b4))).
Definition entry :=
 MS (arm_regsSAU F FB (wz lv) saved (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0x22720)
     (wz lv) (wz wb) (wz ml) (wz st) (wz flag) (wz ret) (wz wb) (wz q) (wz (V_A F)) (wz ml) (wz st) (wz ret) t3 t4 t5 t6)
   fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS).
Definition printed rep := DriverAstrDeflateNewNoteAU.post rep F FB R d m c line saved (wz (ac_sp F)) (wz sp)
 (wz FB) (wz (shadow_of FB)) (wz FB) (wz lv) (wz wb) (wz q) (wz (V_A F)) (wz ml) (wz st) (wz ret) lo mid sv.
Local Lemma print rep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_siteA_stmt rep HP AI -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
 MemInvAc rep HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
 d_out_bytes d+239<2^63 -> -2^31<=lv<2^31 -> -2^31<=wb<2^31 -> -2^31<=ml<2^31 -> -2^31<=st<2^31 -> -2^31<=ret<2^31 -> frm0 fc ->
 implMDA R (DslZlibDS.znote psa_so set_so_psa line d) s (printed rep) entry.
Proof.
 intros write ctx top fake len fp inv df fk di kit out lvr wbr mlr str rcr f0.
 unfold entry,arm_regsSAU,printed. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewLogA.call rep F FB R d s m c lv wb ml st flag ret);
       first [exact write|exact ctx|exact top|exact fake|exact fp|exact inv|exact f0|exact out|exact lvr|exact wbr|exact mlr|exact str|exact rcr|destruct pl;cbn;lia].
 - intros r s' R' ms' logged. eapply (DriverAstrDeflateNewNoteAU.collect rep F FB R d s m c line);
       first [exact ctx|exact top|exact fake|exact len|exact fp|exact inv|exact di|exact df|exact fk|exact kit|exact logged|exact out|exact (proj2 (DeflateNewLine.length_bound _ _ _ _ _ _))].
Qed.
Theorem run (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> hist 5 R d m -> arm_roomA d0 -> 0<q<2^64 -> 0<=wb+64<2^64 ->
 DriverAstrDeflateNewInitAU.branch F FB c p A LA LBL er HA wb os zr d s R m ->
 dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
 -2^31<=lv<2^31 -> -2^31<=wb<2^31 -> -2^31<=ml<2^31 -> -2^31<=st<2^31 -> -2^31<=ret<2^31 -> frm0 fc ->
 implMDA R (DeflateNewModel.after_init resv lv ml st wb pl (os,zr) d) s post entry.
Proof.
 intros ctx top fake len fp h room ptr scalar branch df fk di kit reserved lvr wbr mlr str rcr f0.
 destruct (H.room F FB R0 d0 m0 5 R d m h room ltac:(lia)) as (prog & ticks & bytes).
 change (implMDA R (DslMonad.bindD (DslZlibDS.znote psa_so set_so_psa line) (fun _=>DeflateNewModel.after_note resv wb os zr) d) s post entry).
 unfold DslMonad.bindD. destruct os as [ds|].
 - destruct branch as (ok & nb & nl & opened).
   set (rep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.pending (ZO_def (zr_strm zr) ds) q (wb+64) nb) in *.
   assert (closed:MemInvAc rep HP AI G R d s m c) by (apply MemInvAc_iff;now exists ((p,A,128)::LA),(nl++LBL),er).
   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
   + eapply (print rep);first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamNoteAU.note_pending|assumption|lia].
   + intros [[] e] s' R' ms (u5 & u6 & u7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & fr' & fc' & mx &
       -> & f0' & grown & fp' & inv' & df' & fk' & kept & di' & budget & kit' & mu & above & da).
     cbn [fst snd]. unfold DeflateNewModel.after_note. rewrite ok,Z.eqb_refl.
     rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
     pose proof (H.grow F FB R0 d0 m0 5 1 R d m R' e mx h grown kept budget ltac:(lia) ltac:(lia)) as hist'.
     eapply DriverAstrDeflateNewSuccessAU.run;first [exact close|exact ctx|exact top|exact fake|exact len|exact fp'|exact hist'|exact room|exact ptr|exact scalar|exact inv'|exact df'|exact fk'|exact di'|exact kit'|exact reserved|exact f0'].
 - destruct branch as (bad & opened & ma & msg & ch).
   set (rep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) in *.
   assert (closed:MemInvAc rep HP AI G R d s m c) by (apply MemInvAc_iff;now exists ((p,A,128)::LA),LBL,er).
   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
   + eapply (print rep);first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamNoteAU.note_fixed|assumption|lia].
   + intros [[] e] s' R' ms (u5 & u6 & u7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & fr' & fc' & mx &
       -> & f0' & grown & fp' & inv' & df' & fk' & kept & di' & budget & kit' & mu & above & da).
     cbn [fst snd DeflateNewModel.after_note]. rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
     pose proof (H.grow F FB R0 d0 m0 5 1 R d m R' e mx h grown kept budget ltac:(lia) ltac:(lia)) as hist'.
     eapply DriverAstrDeflateNewFailureAU.run with (p:=p) (ma:=ma);first [exact ctx|exact top|exact fake|exact len|exact fp'|exact hist'|exact room|exact opened|exact inv'|exact da|reflexivity|exact mu|exact ch|exact msg|exact df'|exact fk'|exact di'|exact kit'|exact rcr|exact bad|exact f0'].
Qed.
End Branch.
