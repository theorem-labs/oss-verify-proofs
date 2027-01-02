(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStoreAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Arr RunConst Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ASpKitSAU ASpCloseSAU DsFrameSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RealStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Step Cells InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation wz := (Z_to_bv 64).
Definition ctx {rc:runConstT} F FB (sv:list word) := actx_okA F /\ ac_sp F=ac_s1 F+SAU_DS_FRAME /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) /\ length sv=13%nat.
Definition state {rc:runConstT} F FB R (d:DS) s m c sv :=
 fpA F R /\ MemInvAc librep hp AI (arm_ctxA F FB) R d s m c /\ (exists lo mid,dframeA F FB lo mid sv m) /\ dfkA FB m.
Section Slots.
  Context {rc:runConstT}.
  Lemma bounds F R off : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> fpA F R -> 0<=off<=88 ->
    0<=ac_s1 F<2^47 /\ ac_s1 F mod 8=0 /\ ExecF.rng R (ac_s1 F+off) 8 /\ ac_s1 F+off+8<=2^47.
  Proof.
    intros (align & low & depth & hi & ceil & _ & _ & bound & _) top (fp & _) ofs.
    pose proof (@ATOP_lo rc). unfold SAU_DS_FRAME,ARM_STACK_A,ATOP_MIN in *. split;[lia|].
    split;[Z.div_mod_to_equations;lia|]. split;[eapply ExecF.rng_sub';[exact fp|lia]|lia].
  Qed.
  Lemma cell F FB RNG (d:DS) s m c sv off :
    ctx F FB sv -> state F FB RNG d s m c sv -> 0<=off<=88 ->
    0<=ac_s1 F<2^47 /\ ac_s1 F mod 8=0 /\ mem_inv psegsAUS m /\
    wr_at psegsAUS m (ac_s1 F+off) 8 /\ ExecF.rng RNG (ac_s1 F+off) 8 /\
    exists old, rw_cells psegsAUS m (ac_s1 F+off) [C8 old].
  Proof.
    intros (OK & SP & BK & LEN) ((FS & _) & MC & DF & DK) O.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & er & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & ST & _).
    change (stk psegsAUS m (ac_lo F) (ac_sp F)) in ST.
    pose proof OK as (A32 & LO & ROOM & AB & HI & _ & _ & ATOPF & _). pose proof (@ATOP_lo rc) as AL.
    unfold SAU_DS_FRAME,ARM_STACK_A,ATOP_MIN in *. destruct (FreeFrameBand.stack_bytes psegsAUS m _ _ (ac_s1 F+off) 8 ST ltac:(lia) ltac:(lia)) as (bs & C).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.c8_of_CB _ _ _ C) as (old & CW & _).
    split;[lia|]. split;[Z.div_mod_to_equations;lia|]. split;[exact MI|]. split;[exact (proj2 CW)|].
    split;[eapply ExecF.rng_sub';[exact FS|lia]|exists old;exact CW].
  Qed.
  Lemma store F FB RNG (d:DS) s m c sv off v :
    ctx F FB sv -> state F FB RNG d s m c sv -> 0<=off<=88 ->
    let a:=ac_s1 F+off in let mx:=write_to_mem m (wa a) (le8 v) in
    state F FB RNG d s mx c sv /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    rw_cells psegsAUS mx a [C8 v] /\ munch [(a,a+8)] m mx /\ wmono psegsAUS m mx.
  Proof.
    intros CTX ST OFS. cbv zeta. set (a:=ac_s1 F+off). set (mx:=write_to_mem m (wa a) (le8 v)).
    destruct (cell F FB RNG d s m c sv off CTX ST OFS) as (R & AL8 & MI & WR & RG & old & OC).
    destruct CTX as (OK & ESP & BK & LEN). destruct ST as (FP & MC & (lo & mid & DF) & DK).
    fold a in OC,WR,RG. pose proof WR as (L & H & _).
    assert (MU:munch [(a,a+8)] m mx).
    { apply munch_write;[apply munch_refl|lia|rewrite length_le8;lia|rewrite length_le8;left;split;lia]. }
    assert (WM:wmono psegsAUS m mx) by (apply wmono_write,wmono_refl).
    pose proof (rw_cells_write psegsAUS m a [C8 old] 0 (C8 old) (C8 v) OC eq_refl eq_refl I) as C.
    rewrite Z.add_0_r in C. change (rw_cells psegsAUS mx a [C8 v]) in C.
    assert (MI':mem_inv psegsAUS mx).
    { apply (mem_inv_store_cbytes psegsAUS m (wa a) (C8 v));[exact MI|exact I|].
      pose proof (wr_at_store_ok psegsAUS m a 8 0 8 WR ltac:(lia) ltac:(lia)) as W. rewrite Z.add_0_r in W. exact W. }
    assert (MB:munch [(ac_s1 F,ac_s1 F+120)] m mx).
    { refine (munch_weaken _ _ _ _ _ MU). unfold a;intros x;cbn [outside];intuition lia. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStoreAU.frame_store_low F FB RNG d s m mx c OK ESP BK FP MC DK MB WM MI') as (MC' & DK' & PR).
    destruct (proj1 (MemInvAc_iff librep hp AI _ _ _ _ _ _) MC') as (LA & LBL & er & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST' & _).
    change (stk psegsAUS mx (ac_lo F) (ac_sp F)) in ST'.
    pose proof OK as (_ & _ & ROOM & _). unfold ARM_STACK_A,SAU_DS_FRAME in *.
    destruct (FreeFrameBand.stack_bytes psegsAUS mx (ac_lo F) (ac_sp F) (ac_s1 F) 96 ST' ltac:(lia) ltac:(lia)) as (lo' & low).
    assert (DF':dframeA F FB lo' mid sv mx).
    { change (rw_cells psegsAUS m (ac_s1 F) ([CB 96 lo]++(C8 (wz FB)::CB 16 mid::map C8 sv))) in DF.
      change (rw_cells psegsAUS mx (ac_s1 F) ([CB 96 lo']++(C8 (wz FB)::CB 16 mid::map C8 sv))).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app in DF as (_ & tail). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app. split;[exact low|].
      eapply rw_cells_transport;[exact tail|exact MU|exact WM|]. unfold a;cbn [disjoint_from cells_size csize]. split;[right;lia|exact I]. }
    split;[exact (conj FP (conj MC' (conj (ex_intro _ lo' (ex_intro _ mid DF')) DK')))|]. exact (conj PR (conj C (conj MU WM))).
  Qed.
End Slots.
