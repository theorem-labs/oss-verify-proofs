(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_V.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_nsiteS A_vsiteA A_runsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Section VnoteMidSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
   
  Hypothesis VSITE : vnote_siteA_stmt librep hp AI.

  Lemma implMDA_bindDnSA : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply ImplAKit.implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_retDnSA : forall {A} RNG (a : A) (d : DS) s Q ms,
    ExecF.evtF psegsAS RNG (Q (a, d) s RNG) ms -> implMDA RNG (DslPrimD.ret a d) s Q ms.
  Proof. intros A RNG a d s Q ms H. unfold DslPrimD.ret, retD. apply ImplAKit.implMDA_ret. exact H. Qed.

  

  Lemma vnote_midSA : forall (F : actxA) (K : spconstSA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m m0 : mem)
      (k : saconst) (s : pslotsSA) (sv : svregsSA) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A ra : Z) (ok : bool)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSA F K SPE -> fpA F RNG -> sprivSA F SPE k s sv m -> dconstSA K d -> MemInvAc librep hp AI F RNG d st m c ->
    presFA AI F (winFSA F SPE) m0 m -> frm0 fc ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 2 < 2^63 ->
    fmt_staticA A fmt = true -> args_staticA [x12; x13; x14; x15; x16; x17] args ->
    Printf_lines.renders fmt args line -> PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    0 <= ra < 2^64 -> ra mod 2 = 0 ->
    (forall (RNG' : footprint) (Q : machine_state -> Prop) (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32)
            (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       ExecF.evtF psegsAS RNG' Q (MS (lregsSA F SPE (wz ra) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 (wz 1) t3 t4 t5 t6)
                                    FR' (wz (if ok then SA_JOIN else SA_FAIL_TAIL)) fc' None m' (seg_rom psegsAS)) ->
       ExecF.evtF psegsAS RNG' Q (MS (lregsSA F SPE (wz ra) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 (wz 1) t3 t4 t5 t6)
                                    FR' (wz ra) fc' None m' (seg_rom psegsAS))) ->
    implMDA RNG ((DslPrimD.dsl_vnote psa_so set_so_psa Lz line ;;; DslPrimD.ret ok) d) st
      (fun r st' RNG' ms' => chk_midSA librep hp AI F SPE RNG k s sv m0 r st' RNG' ms' /\ dconstSA K (snd r))
      (MS (lregsSA F SPE (wz ra) x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 x19 x20 (wz 1) x28 x29 x30 x31)
          FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros F K SPE RNG d st m m0 k s sv c fmt line args A ra ok x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 FR fc
      SP FPA SPR DC MC PR0 FRM OB NF FMT ARGS REN FPC LEN BYT RA RA2 TAIL.
    close_ctxSA F K SPE SP.
    pose proof MC as MC0. apply MemInvAc_iff in MC0. destruct MC0 as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK & _ & _ & SZST & SWST & _).
    eapply implMDA_bindDnSA.
    { unfold lregsSA, SA_DSL_VNOTE.
      change (V_A F) with (V_A (run_ctxSA F)). change (ac_gp F) with (ac_gp (run_ctxSA F)).
      eapply (VSITE (run_ctxSA F) RNG d st m c fmt line args A (ac_sp F) []).
      all: lazymatch goal with
        | |- actx_siteA (run_ctxSA _) => eapply run_ctx_siteSA; exact SP
        | |- fpA (run_ctxSA _) _ => eapply fpA_runSA; [exact SP| exact FPA]
        | |- MemInvAc _ _ _ (run_ctxSA _) _ _ _ _ _ => eapply minvc_to_runSA; [exact SP| exact SPR| exact MC]
        | |- FrameOccA.sm_free _ _ 0 => exact SMF0
        | |- FrameOccA.sm_free _ _ 3 => destruct SMF3 as (p1 & p2 & R1 & R2 & NE & N1 & _); exists p1; split; [exact R1| exact N1]
        | |- _ mod 16 = 0 => pose proof SP as (_ & _ & _ & SS1 & _); rewrite SS1; unfold sa_tr_s1; change 16 with (2^4);
            rewrite <- Z.land_ones by lia; rewrite <- Z.land_assoc; change (Z.land (-32) (Z.ones 4)) with 0; apply Z.land_0_r
        | |- _ - ARM_STACK_A + NOTE_STACK_A <= _ => cbn [run_ctxSA ac_sp]; unfold ARM_STACK_A, NOTE_STACK_A; lia
        | |- _ + 8 * zlength _ <= _ => cbn [run_ctxSA ac_sp]; unfold zlength; cbn [length Z.of_nat]; lia
        | |- bytes_at _ _ _ (u64s []) => cbn; split; [unfold ARM_STACK_A in *; lia| split; [cbn [length Z.of_nat]; unfold ARM_STACK_A in *; lia| intros i Hi; exfalso; cbn in Hi; exact (Nat.nlt_0_r i Hi)]]
        | |- fmt_staticA _ _ = true => exact FMT
        | |- PL.fp_calls _ _ _ = [] => exact FPC
        | |- args_staticA _ _ => cbn [app]; exact ARGS
        | |- Printf_lines.renders _ _ _ => exact REN
        | |- 1 <= zlength _ <= 239 => exact LEN
        | |- Forall _ _ => exact BYT
        | |- d_out_bytes _ + 239 < 2^63 => exact OB
        | |- frm0 _ => exact FRM
        end. }
    intros [] d4 st4 RNG4 ms4 (FK4 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR4 & fc4 & m4
                               & -> & FRM4 & ED4 & MC4 & PR4 & MU4 & WM4 & UP4).
    apply implMDA_retDnSA.
    rewrite (ret_pc_even ra RA RA2).
    eapply TAIL. apply ExecF.evtF_done.
    assert (MC5 : exists c5, MemInvAc librep hp AI F RNG4 d4 st4 m4 c5).
    { eexists. eapply minvc_from_runSA; [exact SP| | exact STK| exact SZST| exact SWST| exact MU4| exact WM4| exact MC4]. lia. }
    assert (PR5 : presFA AI F (winVA F) m m4).
    { eapply presFA_from_runSA; [exact SP| | exact PR4| exact MU4| exact WM4| exact UP4]. lia. }
    cbn [snd fst] in ED4 |- *.
    split.
    - split; [exact FK4|].
      exists (wz ra), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x19, x20, (wz 1), t3, t4, t5, t6, FR4, fc4, m4.
      split; [reflexivity|]. split; [exact FRM4|]. split; [exact MC5|].
      split; [exact (sprivSA_presFA AI F K SPE (winVA F) k s sv m m4 SP SPR PR5 (win_privSA_winVA F K SPE SP))|].
      split; [eapply presFA_trans; [exact PR0| eapply presFA_weaken; [exact PR5| intros a Ha; apply winVA_winFSA; exact Ha]]|].
      rewrite ED4. unfold vnote_dA. destruct (d_terse d); [| destruct (262144 <? _)]; cbn; lia.
    - rewrite ED4. unfold vnote_dA. destruct (d_terse d); [| destruct (262144 <? _)]; exact DC.
  Qed.
End VnoteMidSA.
