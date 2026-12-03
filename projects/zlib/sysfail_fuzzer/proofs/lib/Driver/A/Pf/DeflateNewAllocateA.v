(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewWalkA DeflateNewStateA DeflateNewStartA DeflateNewFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA NewStreamEntryA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval ZBridge.
Import ListNotations. Local Open Scope Z_scope.
Module H := DeflateNewStateA.
Section Start.
Context {rc:runConstT}.
Variables (resv:list(Z*Z)) (F:actxA) (FB:Z) (R0 R:footprint) (d0 d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).

Variables (lv wb ml st:Z) (pl:bool) (ra t0 t1 t2 s9 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation hist := (H.history F FB R0 d0 m0).
#[local] Abbreviation post := (H.post F FB R0 d0 m0 sv).
Theorem run (close:DriverCloseSiteA.close_spec resv) :
 actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> hist 0 R d m -> arm_roomA d0 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
 MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> DriverRuntimeKitA.kit m ->
 -2<=lv<=9 -> -15<=wb<=31 -> 0<=ml<=10 -> 0<=st<=5 -> frm0 fc ->
 implMDA R (DeflateNewModel.allocate resv lv ml st wb pl d) s post
 (MS (arm_regsSA F FB (wz 2) (wz (addr! (AddrAS.f_dsl_step+0x3824))) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
       (wz lv) (wz ml) (wz st) s9 (wz wb) (wz (Z.b2z pl)) t3 t4 t5 t6)
     fr (wz AddrAS.f_new_stream) fc None m (seg_rom psegsAS)).
Proof.
 intros ctx top fake len fp h room reserved inv df fk di kit lvr wbr mlr str f0.
 unfold DeflateNewModel.allocate,DslMonad.bindD,arm_regsSA.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind.
 - eapply (NewStreamEntryA.call resv F FB R d s m c);first [assumption|vm_compute;reflexivity].
 - intros [ok e] s' R' ms' (y5 & y6 & y7 & ret & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & mx &
        -> & grown & fp' & di' & mf & above & pres & branch).
   rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
   destruct (DeflateNewFrameA.keep F FB R d s m mx c LR lo mid sv ctx top fake len inv df fk ltac:(intros ? ? low high cells;exact (above _ _ cells low high)) pres)
      as (df' & fk' & keep).
   pose proof (H.grow F FB R0 d0 m0 0 0 R d m R' e mx h grown keep mf ltac:(lia) ltac:(lia)) as h'.
   destruct ok;cbn [fst snd negb].
   + destruct branch as (p & A & la & lbl & er & ha & -> & -> & range & fresh & origin & opened).
     assert (ptr:0<A+16<2^64).
     { destruct range as (bounds & _). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ bounds) as (_ & low & _ & high).
       pose proof (@ATOP_hi rc). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in bounds. lia. }
     assert (kit':DriverRuntimeKitA.kit mx) by (eapply (H.keep_kit _ G R' _ s' m mx _ _);[exact kit|exact keep|apply MemInvAc_iff;exists ((p,A,128)::la),lbl,er;exact opened]).
     apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
     eapply DeflateNewWalkA.allocation_granted;[exact ptr|]. apply ExecF.evtF_done.
     eapply DeflateNewStartA.run with (before:=d) (c:=_) (p:=p) (LA:=la) (LBL:=lbl) (er:=er) (HA:=ha);
       first [exact close|exact ctx|exact top|exact fake|exact len|exact fp'|exact h'|exact room|exact ptr|exact reserved|exact opened|exact origin|exact fresh|exact df'|exact fk'|exact di'|exact kit'|exact lvr|exact wbr|exact mlr|exact str|exact f0|reflexivity].
   + destruct branch as (-> & -> & reopened). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret.
     eapply DeflateNewWalkA.allocation_refused. apply ExecF.evtF_done.
     eapply (H.finish F FB R0 d0 m0 0 R' d mx s' c sv lo mid 2);first [exact h'|exact reopened|exact df'|exact fk'|exact f0|lia].
Qed.
End Start.
