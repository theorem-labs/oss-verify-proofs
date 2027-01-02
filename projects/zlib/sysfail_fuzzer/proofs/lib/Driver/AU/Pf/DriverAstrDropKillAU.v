(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrDropAfterAU DriverAstrDropClearStateAU DriverAstrRepAU.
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
Definition depth := 32.
Definition back := addr! (AddrAUS.f_dsl_hdrop+0x9c).
Section Kill.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (i:N) (R:ExecF.footprint) (d:DS) (s:PStateA) (m m1:mem) (c:vmc)
  (LA LBL:list ablk3) (er:word) (sv:list word) (lo mid:list BvBase.byte).
Variables (ra s0 s1 s2:word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F-depth).
#[local] Abbreviation slot := (Z.of_N i).
#[local] Abbreviation save m := (DropStackAU.saved (ac_s1 F) ra s0 s1 s2 m).
Variables pv kd n entry:Z.
Variable act : DS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA (unit*DS).
Variables t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ss0 ss1 ss2 ss3 ss4 ss5 ss6 ss7 ss8 ss9 ss10 ss11 : word.
Definition returned FR fc m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
 MS (mkR (wz back) (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 ss0 ss1 a0 a1 a2 a3 a4 a5 a6 a7 ss2 ss3 ss4 ss5 ss6 ss7 ss8 ss9 ss10 ss11 t3 t4 t5 t6)
 FR (wz back) fc None m' (seg_rom psegsAUS).
Lemma run (Q:unit*DS->PStateA->ExecF.footprint->machine_state->Prop) FR fc :
 kill_stmtSAU.kill_stmtPSAU LR HP AI entry kill_stmtSAU.KILL_STACK_SAU kill_frame act pv G i d ->
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
 MemInvAo LR HP AI G R d s m c LA LBL er -> dframeA F FB lo mid sv m -> dfkA FB m -> save m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
 frm0 fc -> dinv d -> d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> (i<16)%N ->
 nth_error (mv_h c) (Z.to_nat slot)=Some (kd,pv,n) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclr_mem (V_A F) slot sp (ac_lo F) c m m1 ->
 (forall dk s' R' FR' fc' m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' -> fpA F R' -> frm0 fc' -> MemInvAc LR HP AI G R' dk s' m' (DriverAstrDropClearStateAU.cell c slot) ->
   dframeA F FB lo mid sv m' -> dfkA FB m' -> save m' -> presFA AI G (winArmSAU F FB) m m' ->
   dinv dk -> kill_frame (hclr i d) dk ->
   Q (tt,dk) s' R' (returned FR' fc' m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (act (hclr i d)) s Q
 (MS (mkR (wz back) (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 ss0 ss1 (wz pv) a1 a2 a3 a4 a5 a6 a7 ss2 ss3 ss4 ss5 ss6 ss7 ss8 ss9 ss10 ss11 t3 t4 t5 t6) FR (wz entry) fc None m1 (seg_rom psegsAUS)).
Proof.
 intros native ok top fake len fp inv df fk saved kit fr di ticks small row cleared next.
 pose proof ok as (align & low & band & high & h47 & _ & _ & atop & _). unfold ARM_STACK_A in band.
 pose proof top as t. unfold SAU_DS_FRAME in t. pose proof (@ATOP_lo rc) as al.
 assert (alsp:sp mod 16=0) by (unfold depth;Z.div_mod_to_equations;lia).
 assert (u:bv_unsigned (wz sp)=sp) by (apply Mem.wa_unsigned;unfold depth;lia).
 assert (site:actx_siteA G) by exact (proj1 (arm_site_ofSA F FB ok fake)).
 destruct (DriverAstrDropClearStateAU.restore F FB R d s m m1 c sv lo mid LA LBL er slot kd pv n sp ok top fake len inv df fk
     ltac:(unfold depth;lia) alsp ltac:(lia) row cleared) as (mk & df1 & fk1 & keep1 & above).
 rewrite N2Z.id in mk. destruct cleared as (vat & mu & wm & _).
 assert (save1:save m1).
 { unfold DropStackAU.saved in *.
   eapply rw_cells_transport;[exact saved|exact mu|exact wm|]. apply above;cbn [cells_size csize Nat.add];unfold depth;lia. }
 assert (loc:kill_stmtSAU.LOCALE_OK_SAU m1) by (eapply DriverAstrDropAfterAU.locale;[exact kit|exact keep1|exact mk]).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply native;[exact site|exact fp|exact mk|exact di| | | |reflexivity|reflexivity| |reflexivity|exact fr|exact loc|exact ticks].
   + rewrite u. change (ac_sp F-131072+40960<=sp<=ac_sp F). unfold depth;lia.
   + rewrite u. change (sp<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)). unfold depth;lia.
   + now rewrite u.
   + vm_compute;reflexivity.
 - intros [[] dk] s' R' ms (grown & v5 & v6 & v7 & v10 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & fr' & f' & m' &
     -> & fr0 & closed & pres & ar & same & di' & frame & write).
   rewrite u in same. destruct (DriverAstrDropAfterAU.keep F FB R d s m m1 m' c LA LBL er sv lo mid sp ra s0 s1 s2 ok top fake len inv df1 fk1 save1 pres ltac:(unfold depth;lia) same)
     as (df2 & fk2 & save2 & keep2).
   assert (orig:MemInvAc LR HP AI G R d s m c) by (apply MemInvAc_iff;now exists LA,LBL,er).
   assert (fp':fpA G R') by (eapply AFpZoneSAU.fpA_fpk_minvc;[exact site|exact orig|exact grown|exact fp]).
   replace (ret_pc (wz back)) with (wz back) by (apply bv_eq;vm_compute;reflexivity).
   eapply next;[exact grown|exact fp'|exact fr0|exact closed|exact df2|exact fk2|exact save2| |exact di'|exact frame].
   eapply ASpPresSAU.presFA_trans;[exact keep1|exact keep2].
Qed.
End Kill.
