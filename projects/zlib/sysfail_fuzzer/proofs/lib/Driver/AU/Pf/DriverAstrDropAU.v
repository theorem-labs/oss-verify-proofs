(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrDropClearAU DriverAstrDropKillAU DriverAstrDropStartAU DriverAstrRepAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA SAUSpFrame StackA StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import OpenFrameAU ShzArithA ArmReadLemA A_minvA ASpKitSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_sitesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ArmStmtSAUx kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA A_hinsPfA ASpKitTDSAU DropClearRelA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverDispatchA SpillFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DropStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DropClearStateA DropAfterA DriverKillA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU RTlsA.
#[local] Abbreviation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DropClearNativeA DropKillA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeInsertionProofA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DropClearRunA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DropScanAU DropStartAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DropSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_hinsPfA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Drop.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
 (sv:list word) (lo mid:list BvBase.byte) (resv:list (Z*Z)) (kind:Z).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
#[local] Abbreviation kill := (DslZlibDS.z_killS (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation b := (DropSemantics.byte c d).
#[local] Abbreviation d1 := (DropSemantics.head d c).
#[local] Abbreviation c1 := (set_pc c (U_u8.u8_pc c)).
Definition returned found FR fc mem t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
 MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz (Z.b2z found)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
 FR (ret_pc ra) fc None mem (seg_rom psegsAUS).
Definition result (r:bool*DS) s' R' ms := exists FR' fc' m' c' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
 ms=returned (fst r) FR' fc' m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ frm0 fc' /\
 MemInvAc LR HP AI G R' (snd r) s' m' c' /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\
 presFA AI G (winArmSAU F FB) m m' /\ dinv (snd r) /\ mfSA 0 d (snd r).
Lemma run FR fc t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
 MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
 frm0 fc -> dinv d -> d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> 0<zlength (d_prog d) -> (kind=3 \/ kind=4) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (DslPrimD.dsl_hdrop DslZlib.Lz kill kind d) s result
 (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz (V_A F)) (wz kind) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
 FR (wz AddrAUS.f_dsl_hdrop) fc None m (seg_rom psegsAUS)).
Proof.
 intros ok top fake len fp closed df fk kit fr di ticks prog kind_range.
 pose proof closed as (la & lb & e & vat & rel & wf & _).
 pose proof (DropSemantics.progress HP _ _ d c rel wf di) as (di1 & mf1).
 pose proof (DropSemantics.scan HP _ _ d c kind rel wf) as matching.
 unfold DslPrimD.dsl_hdrop. change (DslState.DSL_HANDLES DslZlib.Lz) with 16%N.
 apply (RuntimeInsertionProofA.implMDA_run_bind R _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.choiceDA 16));[intros;apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.dsl_choice_runA|].
 rewrite (DropSemantics.choice HP _ _ d c rel wf). cbn [fst snd].
 apply (RuntimeInsertionProofA.implMDA_run_bind R _ (fun v:DS=>(v,v)));[intros;reflexivity|]. cbn [fst snd].
 match goal with |- _ _ _ _ _ ?ms => change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R ((match DropSemantics.pick d c kind with
   | None=>DslPrimD.ret false | Some slot=>bindD (DslPrimD.dsl_hclear kill slot) (fun _=>DslPrimD.ret true) end) d1) s result ms) end.
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 eapply (DriverAstrDropStartAU.start _ F FB R d s m c sv lo mid kind FR fc);try assumption.
 intros m1 y1 y12 mc df1 fk1 keep1 saved.
 destruct (ProgramInputA.available LR HP AI F FB R d1 s m1 c1 ok top fake fp mc prog)
     as (v1 & pay & mi1 & pre & stk & room & high & apart & pend & plen & base & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel1 & wf1).
 pose proof pre as (wfc & al & _). pose proof ok as (_ & lower & big & highsp & cap & _). unfold ARM_STACK_A in big.
 pose proof top as t; unfold SAU_DS_FRAME in t. pose proof (@ATOP_lo rc) as al0.
 pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as br. change (0<=b<256) in br.
 eapply (DropScanAU.scan 16 _ R b kind (V_A F) c1);first [exact v1|exact wfc|exact vr|exact vf|exact al|exact shv|exact vs|solve [cbn [Z.of_nat];lia]|idtac].
 - intros miss q10 q11 q12 q15 q16. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hdrop_scanA (mv_h c) b 16 kind=None) in miss.
   destruct (DropSemantics.pick d c kind) as [slot|] eqn:pick;[destruct matching as (some & _);congruence|].
   apply ExecF.evtF_done. apply RuntimeInsertionProofA.implMDA_retD'.
   eapply (DropStackAU.finish false _ R sp (ac_lo F));[exact saved|exact sr|lia|lia|lia|].
   apply ExecF.evtF_done. unfold result. do 18 eexists. split;[reflexivity|].
   split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
   exact (conj fp (conj fr (conj mc (conj df1 (conj fk1 (conj keep1 (conj di1 mf1))))))).
 - intros slot q10 q12 q15 q16 hit. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hdrop_scanA (mv_h c) b 16 kind=Some slot) in hit.
   destruct (DropSemantics.pick d c kind) as [i|] eqn:pick;[|congruence]. destruct matching as (some & small & which).
   assert (selected:slot=Z.of_N i) by congruence. subst slot.
   eapply DropStackAU.clear. apply ExecF.evtF_done. apply RuntimeInsertionProofA.implMDA_bindD_cps.
   pose proof mc as mc0. apply MemInvAc_iff in mc0 as (LA & LBL & er & opened).
   assert (kit1:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m1).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit|exact keep1|]. clear - opened.
     destruct opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & glob & _);exact glob. }
   eapply (DriverAstrDropClearAU.run F FB i R d1 s m1 c1 LA LBL er sv lo mid ra s0 s1 s2 resv);
     first [exact ok|exact top|exact fake|exact len|exact fp|exact opened|exact df1|exact fk1|exact saved|exact kit1|exact fr|exact di1|exact ticks|exact small|exact prog|solve [change (h_kind (nthN i (d_h d) h_empty)=3 \/ h_kind (nthN i (d_h d) h_empty)=4);rewrite which;exact kind_range]|idtac].
   intros dk s' R' FR' fc' m' v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 grown fp' fr' closed' df' fk' saved' keep2 di' frame.
   cbn [fst snd]. unfold DriverAstrDropKillAU.returned. apply RuntimeInsertionProofA.implMDA_retD'.
   assert (rng':ExecF.rng R' (ac_lo F) (sp-ac_lo F)).
   { pose proof fp' as (rs & _). pose proof ok as (_ & _ & _ & _ & _ & _ & _ & upto & _).
     eapply ExecF.rng_sub';[exact rs|lia]. }
   eapply (DropStackAU.finish true _ R' sp (ac_lo F));[exact saved'|exact rng'|lia|lia|lia|].
   apply ExecF.evtF_done. unfold result. do 18 eexists. split;[reflexivity|].
   split;[exact grown|]. split;[exact fp'|]. split;[exact fr'|]. split;[exact closed'|]. split;[exact df'|]. split;[exact fk'|].
   split;[eapply ASpPresSAU.presFA_trans;[exact keep1|exact keep2]|]. split;[exact di'|].
   eapply (mf_transA 0 0);[exact mf1|apply (DropSemantics.cleared i);[exact frame|pose proof (vw_cur _ (di_wf _ di1));lia]|lia|lia].
Qed.
End Drop.
