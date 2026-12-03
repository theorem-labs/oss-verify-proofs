(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewWalkA DeflateNewStateA DeflateNewBodyA DeflateNewInitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA DriverRuntimeKitA DriverCloseSiteA.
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
Variables (resv:list(Z*Z)) (F:actxA) (FB:Z) (R0 R:footprint) (d0 before d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).
Variables (p:aptrA) (A:Z) (LA LBL:list(aptrA*Z*Z)) (er:word) (HA:Z->option Z).
Variables (lv wb ml st:Z) (pl:bool) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation hist := (H.history F FB R0 d0 m0).
#[local] Abbreviation post := (H.post F FB R0 d0 m0 sv).
#[local] Abbreviation fixed := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullAH HA).
#[local] Abbreviation head := ((p,A,128)::LA).
Local Lemma init_kit wb' os zr R' d' s' m' :
  DriverRuntimeKitA.kit m -> presFA AI G (winArmSA F FB) m m' ->
  DeflateNewInitA.branch F FB c p A LA LBL er HA wb' os zr d' s' R' m' ->
  DriverRuntimeKitA.kit m'.
Proof.
  intros kit pres. destruct os as [ds|].
  - intros (_ & nb & nl & opened). eapply (H.keep_kit _ G R' d' s' m m' c _);[exact kit|exact pres|apply MemInvAc_iff;exists head,(nl++LBL),er;exact opened].
  - intros (_ & opened & _). eapply (H.keep_kit fixed G R' d' s' m m' c _);[exact kit|exact pres|apply MemInvAc_iff;exists head,LBL,er;exact opened].
Qed.
Theorem run (close:DriverCloseSiteA.close_spec resv) :
 actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> hist 0 R d m -> arm_roomA d0 -> 0<q<2^64 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
 MemInvAo fixed HP AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
 d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
 rw_cells psegsAS m q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_i2wStmt.fresh_zstreamA ->
 dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> DriverRuntimeKitA.kit m ->
 -2<=lv<=9 -> -15<=wb<=31 -> 0<=ml<=10 -> 0<=st<=5 -> frm0 fc ->
 implMDA R (DeflateNewModel.initialize resv lv ml st wb pl d) s post
 (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
       (wz lv) (wz ml) (wz st) (wz q) (wz wb) (wz (Z.b2z pl)) t3 t4 t5 t6)
     fr (wz (addr! (AddrAS.f_dsl_step+0x3830))) fc None m (seg_rom psegsAS)).
Proof.
 intros ctx top fake len fp h room ptr reserved inv orig arena handles table blocks fresh df fk di kit lvr wbr mlr str f0.
 destruct (H.room F FB R0 d0 m0 0 R d m h room ltac:(lia)) as (prog & ticks & bytes).
 unfold arm_regsSA,DeflateNewModel.initialize,DslMonad.bindD. destruct pl;cbn [Z.b2z].
 all: apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
 all: first [eapply DeflateNewWalkA.simple_init;eapply DeflateNewWalkA.default_init|eapply DeflateNewWalkA.custom_init];apply ExecF.evtF_done.
 all: eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind;
   [eapply (DeflateNewInitA.call resv F FB R before d s m c p A LA LBL er HA lo mid sv);
     first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserved|exact inv|exact orig|exact arena|exact handles|exact table|exact blocks|exact df|exact fk|exact di|exact f0|exact fresh|lia|vm_compute;reflexivity]|].
 all: intros [[os zr] e] s' R' ms' (u5 & u6 & u7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & fr' & fc' & mx &
         -> & f0' & grown & fp' & di' & mf & above & df' & fk' & pres & rcr & branch).
 all: pose proof (H.grow F FB R0 d0 m0 0 5 R d m R' e mx h grown pres mf ltac:(lia) ltac:(lia)) as h'.
 all: pose proof (init_kit _ _ _ _ _ _ _ kit pres branch) as kit'.
 all: rewrite MState.ret_pc_even by (vm_compute;intuition congruence);
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
 all: first [eapply DeflateNewWalkA.simple_initialized|eapply DeflateNewWalkA.custom_initialized];
      eapply DeflateNewWalkA.describe;apply ExecF.evtF_done.
 all: eapply DeflateNewBodyA.run with (c:=c) (p:=p) (LA:=LA) (LBL:=LBL) (er:=er) (HA:=HA);
     first [exact close|exact ctx|exact top|exact fake|exact len|exact fp'|exact h'|exact room|exact ptr|exact branch|exact df'|exact fk'|exact di'|exact kit'|exact reserved|exact rcr|exact f0'|lia].
Qed.
End Start.
