(*                      (                      ;    ): the r2 text D17b/DUA/Tr2/Sp/A_ipushHA.v =        
   D17b/DUA/Sp/A_ipushHA.v (replay-free) through           's recipe (relabel_a1: nothing to map; repath_a1: 18 From lines,
   5 qualified names to the D17b/DUA/Tr2 paths); no statement or proof line changed. Built over       plus     copies of the
   published, not yet placed                     (        ) and                        (        ):      PROVISIONAL. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): zi_hook_pre_ofA's premise is `sp <= ac_sp F - 32` (it was `sp <= ac_sp F`). A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                             (set A). *)
(*         (ASan arm 20 [inf_push], r0           ): the shared precondition of the inflate-family whole calls
   (       's A_irwStmt.zi_hook_preA: the heap, the D-state, the machine, the stack and the image in the footprint) at
   an arm: [zi_hook_pre_ofA] gives it from the opened invariant (MemInvAo at the concrete library, LIBX at the slot's
   header map), dinv, the reservation and the tick counter's room, for a call made from sp with STK bytes of stack
   below it inside the arm's zero-shadow window. Any arm that calls inflate, inflateSetDictionary or inflateReset2 on
   ASan can use it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section P20H.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  (** the zalloc hook's cells are client image data (A_hookStmt) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.

  Lemma zi_hook_pre_ofA : forall F RNG (d : DS) s m c LA LBL errv HA (sp : Z) (ra tp : word) (fc : bv 32) (STK : Z),
    actx_siteA F -> fpA F RNG -> MemInvAo LIB hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    LIBX m d (pws c) LA LBL HA -> dinv d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> d_alloc_n d + 1 < 2^31 ->
    0 < STK -> ac_sp F - ARM_STACK_A + STK <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
    tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    A_irwStmt.zi_hook_preA AI RESV (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m ra (wz sp) tp fc (ac_lo F) STK.
  Proof.
    intros F RNG d s m c LA LBL errv HA sp ra tp fc STK AOK FP MO LX DI RSV ROOM STK0 SPW SPS SP16 TP RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK1
                      & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof LX as (_ & _ & LRL & _).
    unfold ARM_STACK_A in *.
    assert (USP : bv_unsigned (wz sp) = sp) by (rewrite unsigned_lit by lia; reflexivity).
    unfold A_irwStmt.zi_hook_preA. rewrite USP.
    split; [unfold LBa in HP; rewrite <- app_assoc; exact HP|].
    split; [exact RSV|]. split; [exact HCI|]. split; [exact LRL|]. split; [exact AEF|].
    split; [exact (vw_sched32 _ WF)|]. split; [exact (proj1 (vw_alloc_n _ WF))|]. split; [exact ROOM|].
    split; [exact (vw_cfg _ WF)|]. split; [exact (di_ids _ DI)|].
    split; [exact MI|]. split; [exact RTC|].
    split; [destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK1 ltac:(lia)) as [S1 _]; exact S1|].
    split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [lia|]. split; [exact SP16|].
    split.
    { unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [| | | | | exact SZ0]; clear - ALO ALS AL AH AB47 AAB SPW SPS STK0; lia. }
    split; [exact TP|]. split; [exact RA|]. split; [exact FC|].
    split; [exact FSTK|]. split; [exact FSTKS|]. split; [exact FIMG| exact FIMGS].
  Qed.
End P20H.
