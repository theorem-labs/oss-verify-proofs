(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewBodyAU DriverAstrDeflateNewInitAU DriverAstrDeflateNewSpillAU DriverAstrDeflateNewStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateNewWalkA DriverAstrDeflateNewStateAU DriverAstrDeflateNewBodyAU DriverAstrDeflateNewInitAU DriverAstrDeflateNewSpillAU DeflateNewSpillWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA DriverRuntimeKitA DriverCloseSiteA.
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
Variables (resv:list(Z*Z)) (F:actxA) (FB:Z) (R0 R:footprint) (d0 before d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).
Variables (p:aptrA) (A:Z) (LA LBL:list(aptrA*Z*Z)) (er:word) (HA:Z->option Z).
Variables (lv wb ml st:Z) (pl:bool) (ra t0 t1 t2 raw a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation hist := (H.history F FB R0 d0 m0).
#[local] Abbreviation post := (H.post F FB R0 d0 m0 sv).
#[local] Abbreviation fixed := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA).
#[local] Abbreviation head := ((p,A,128)::LA).
Local Lemma init_kit wb' os zr R' d' s' m' :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> presFA AI G (winArmSAU F FB) m m' ->
  DriverAstrDeflateNewInitAU.branch F FB c p A LA LBL er HA wb' os zr d' s' R' m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m'.
Proof.
  intros kit pres. destruct os as [ds|].
  - intros (_ & nb & nl & opened). eapply (H.keep_kit _ G R' d' s' m m' c _);[exact kit|exact pres|apply MemInvAc_iff;exists head,(nl++LBL),er;exact opened].
  - intros (_ & opened & _). eapply (H.keep_kit fixed G R' d' s' m m' c _);[exact kit|exact pres|apply MemInvAc_iff;exists head,LBL,er;exact opened].
Qed.
Local Lemma init_mem wb' os zr R' d' s' m' :
  DriverAstrDeflateNewInitAU.branch F FB c p A LA LBL er HA wb' os zr d' s' R' m' -> mem_inv psegsAUS m'.
Proof.
 destruct os as [ds|];[intros (_ & nb & nl & opened)|intros (_ & opened & _)];
 destruct opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _);
 exact mi.
Qed.
Theorem run (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> hist 0 R d m -> arm_roomA d0 -> 0<q<2^64 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
 MemInvAo fixed HP AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
 d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
 rw_cells psegsAUS m q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.fresh_zstreamA ->
 dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
 rw_cells psegsAUS m (sp+88) [C8 (wz (V_A F))] -> rw_cells psegsAUS m (sp+80) [C8 (wz (Z.b2z pl))] ->
 -2<=lv<=9 -> -15<=wb<=31 -> 0<=ml<=10 -> 0<=st<=5 -> frm0 fc ->
 implMDA R (DeflateNewModel.initialize resv lv ml st wb pl d) s post
 (MS (arm_regsSAU F FB (wz lv) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (Z.b2z pl)) a1 a2 a3 a4 a5 a6 a7
       (wz wb) (wz q) (wz (V_A F)) (wz ml) (wz st) raw t3 t4 t5 t6)
     fr (wz (addr! (AddrAUS.f_dsl_step+0x306c))) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake len fp h room ptr reserved inv orig arena handles table blocks fresh df fk di kit vmcell flagcell lvr wbr mlr str f0.
 destruct (H.room F FB R0 d0 m0 0 R d m h room ltac:(lia)) as (prog & ticks & bytes).
 destruct (DriverAstrDeflateNewSpillAU.bounds F R 88 ctx top fp ltac:(lia)) as (splow & align & _ & hi88).
 destruct (DriverAstrDeflateNewSpillAU.bounds F R 80 ctx top fp ltac:(lia)) as (_ & _ & _ & hi80).
 unfold arm_regsSAU,DeflateNewModel.initialize,DslMonad.bindD. destruct pl;cbn [Z.b2z].
 all: apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 all: first [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.simple_init;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.default_init|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.custom_init];apply ExecF.evtF_done.
 all: eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind;
   [eapply (DriverAstrDeflateNewInitAU.call resv F FB R before d s m c p A LA LBL er HA lo mid sv);
     first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserved|exact inv|exact orig|exact arena|exact handles|exact table|exact blocks|exact df|exact fk|exact di|exact f0|exact fresh|lia|vm_compute;reflexivity]|].
 all: intros [[os zr] e] s' R' ms' (u5 & u6 & u7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & fr' & fc' & mx &
         -> & f0' & grown & fp' & di' & mf & above & df' & fk' & pres & rcr & branch).
 all: pose proof (H.grow F FB R0 d0 m0 0 5 R d m R' e mx h grown pres mf ltac:(lia) ltac:(lia)) as h'.
 all: pose proof (init_kit _ _ _ _ _ _ _ kit pres branch) as kit'.
 all: pose proof (init_mem _ _ _ _ _ _ _ branch) as mix.
 all: pose proof (above (sp+88) [C8 (wz (V_A F))] ltac:(lia) hi88 vmcell) as vm'.
 all: match type of flagcell with rw_cells _ _ _ ?cs => pose proof (above (sp+80) cs ltac:(lia) hi80 flagcell) as flag' end.
 all: pose proof (DriverAstrDeflateNewSpillAU.bounds F R' 88 ctx top fp' ltac:(lia)) as (_ & _ & rg88 & _).
 all: pose proof (DriverAstrDeflateNewSpillAU.bounds F R' 80 ctx top fp' ltac:(lia)) as (_ & _ & rg80 & _).
 all: rewrite MState.ret_pc_even by (vm_compute;intuition congruence);
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 all: first [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.simple_initialized|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.custom_initialized];
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.describe_format;
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewSpillWalkAU.restore_vm;[exact splow|exact align|exact mix|exact vm'|exact rg88|];
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.describe_arguments;
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewSpillWalkAU.restore_flag;[exact splow|exact align|exact mix|exact flag'|exact rg80|];
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.describe;apply ExecF.evtF_done.
 all: eapply DriverAstrDeflateNewBodyAU.run with (c:=c) (p:=p) (LA:=LA) (LBL:=LBL) (er:=er) (HA:=HA);
     first [exact close|exact ctx|exact top|exact fake|exact len|exact fp'|exact h'|exact room|exact ptr|exact branch|exact df'|exact fk'|exact di'|exact kit'|exact reserved|exact rcr|exact f0'|lia].
Qed.
End Start.
