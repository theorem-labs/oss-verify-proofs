(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFrameAU DriverAstrDeflateNewSpillAU DriverAstrDeflateNewStartAU DriverAstrDeflateNewStateAU DriverAstrNewStreamEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateNewWalkA DriverAstrDeflateNewStateAU DriverAstrDeflateNewStartAU DriverAstrDeflateNewFrameAU DriverAstrDeflateNewSpillAU DeflateNewSpillWalkAU DeflateNewParametersAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA NewStreamEntryA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval ZBridge.
Import ListNotations. Local Open Scope Z_scope.
Module H := DriverAstrDeflateNewStateAU.
Section Start.
Context {rc:runConstT}.
Variables (resv:list(Z*Z)) (F:actxA) (FB:Z) (R0 R:footprint) (d0 d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).

Variables (level_byte ml_byte st_byte wb:Z) (pl:bool) (ra t0 t1 t2 s9 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation hist := (H.history F FB R0 d0 m0).
#[local] Abbreviation post := (H.post F FB R0 d0 m0 sv).
#[local] Abbreviation lv := (level_byte mod 12-2).
#[local] Abbreviation ml := (ml_byte mod 11).
#[local] Abbreviation st := (st_byte mod 6).
Theorem run (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> hist 0 R d m -> arm_roomA d0 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
 MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
 rw_cells psegsAUS m (sp+72) [C8 (wz level_byte)] -> rw_cells psegsAUS m (sp+88) [C8 (wz (V_A F))] ->
 rw_cells psegsAUS m (sp+80) [C8 (wz (Z.b2z pl))] -> 0<=level_byte<256 -> 0<=ml_byte<256 -> 0<=st_byte<256 -> -15<=wb<=31 -> frm0 fc ->
 implMDA R (DeflateNewModel.allocate resv lv ml st wb pl d) s post
 (MS (arm_regsSAU F FB (wz 2) (wz (addr! (AddrAUS.f_dsl_step+0x2fe0))) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
       (wz wb) (wz (V_A F)) (wz (V_A F)) (wz ml_byte) (wz 171) (wz st_byte) t3 t4 t5 t6)
     fr (wz AddrAUS.f_new_stream) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake len fp h room reserved inv df fk di kit cell72 cell88 cell80 bl bm bs wbr f0.
 pose proof (Z.mod_pos_bound level_byte 12 ltac:(lia)) as lvr.
 pose proof (Z.mod_pos_bound ml_byte 11 ltac:(lia)) as mlr.
 pose proof (Z.mod_pos_bound st_byte 6 ltac:(lia)) as str.
 unfold DeflateNewModel.allocate,DslMonad.bindD,arm_regsSAU.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
 - eapply (DriverAstrNewStreamEntryAU.call resv F FB R d s m c);first [assumption|vm_compute;reflexivity].
 - intros [ok e] s' R' ms' (y5 & y6 & y7 & ret & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & mx &
        -> & grown & fp' & di' & mf & above & pres & branch).
   rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
   destruct (DriverAstrDeflateNewFrameAU.keep F FB R d s m mx c LR lo mid sv ctx top fake len inv df fk ltac:(intros ? ? low high cells;exact (above _ _ cells low high)) pres)
      as (df' & fk' & keep).
   pose proof (H.grow F FB R0 d0 m0 0 0 R d m R' e mx h grown keep mf ltac:(lia) ltac:(lia)) as h'.
   destruct ok;cbn [fst snd negb].
   + destruct branch as (p & A & la & lbl & er & ha & -> & -> & range & fresh & origin & opened).
     assert (ptr:0<A+16<2^64).
     { destruct range as (bounds & _). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ bounds) as (_ & low & _ & high).
       pose proof (@ATOP_hi rc). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in bounds. lia. }
     assert (kit':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx) by (eapply (H.keep_kit _ G R' _ s' m mx _ _);[exact kit|exact keep|apply MemInvAc_iff;exists ((p,A,128)::la),lbl,er;exact opened]).
     apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
     destruct (DriverAstrDeflateNewSpillAU.bounds F R' 72 ctx top fp' ltac:(lia)) as (splow & align & rg72 & hi72).
     destruct (DriverAstrDeflateNewSpillAU.bounds F R' 80 ctx top fp' ltac:(lia)) as (_ & _ & rg80 & hi80).
     destruct (DriverAstrDeflateNewSpillAU.bounds F R' 88 ctx top fp' ltac:(lia)) as (_ & _ & _ & hi88).
     pose proof (above _ _ cell72 ltac:(lia) hi72) as lv'.
     pose proof (above _ _ cell80 ltac:(lia) hi80) as flag'.
     pose proof (above _ _ cell88 ltac:(lia) hi88) as vm'.
     pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.allocation_granted;[exact ptr|].
     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewParametersAU.prepare;[exact bm|].
     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewSpillWalkAU.read_level;[exact splow|exact align|exact mi|exact lv'|exact rg72|].
     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewParametersAU.parameters;[exact bl|exact bm|exact bs|]. intros u10 u11 u12 u13 u14.
     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewSpillWalkAU.read_flag;[exact splow|exact align|exact mi|exact flag'|exact rg80|].
     apply ExecF.evtF_done.
     eapply DriverAstrDeflateNewStartAU.run with (before:=d) (c:=_) (p:=p) (LA:=la) (LBL:=lbl) (er:=er) (HA:=ha);
       first [exact close|exact ctx|exact top|exact fake|exact len|exact fp'|exact h'|exact room|exact ptr|exact reserved|exact opened|exact origin|exact fresh|exact df'|exact fk'|exact di'|exact kit'|exact vm'|exact flag'|exact wbr|exact f0|reflexivity|lia].
   + destruct branch as (-> & -> & reopened). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.allocation_refused. apply ExecF.evtF_done.
     eapply (H.finish F FB R0 d0 m0 0 R' d mx s' c sv lo mid 2);first [exact h'|exact reopened|exact df'|exact fk'|exact f0|lia].
Qed.
End Start.
