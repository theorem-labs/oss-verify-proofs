(*                        (              ,           ): proof of the ASan target_run segment A_S05_J = frag_J_stmtA
   (                 , tree path D17b/DUA/Tr2/Seg/A_S05_J.v), api r2         , ASan pin         , lps          
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_S05_J_proof. Port of the 11-15 D17b/DUA/Sp/A_fr_loop
   .frag_J_proofA (          's            base, replay-free) over the placed r2 kits (A_minvA, ASpPres, ASpKit, ASpKitS,
   ASpKitF, ASpClose:             's frag_closeA / afrag_openA) and the walk              's D17b/DUA/Tr2/Sp/A_tr_J (     );
   the form of            's A_S03_L_proof (the same 11-15 A_fr_loop).
   r2 changes, forced: r2's A_tr_J no longer takes the frame word at S1+520 (the r2 join sets s5 := 1 by li), the frame
   footprint or the placement premises, so the 11-15 steps that cut W520 out of the frame cells and the frame-range fact
   RS1 are dropped; A_tr_J's FB argument is ac_fr F (its register files take shadow_of FB themselves); the r2 frame top is
   ac_sp F = ac_s1 F + A_TRF_SIZE (ESP), so two stack-bound side goals unfold A_TRF_SIZE.
   Section hypotheses: the 11-15 A_fr_loop ones, same names and text: LR_FRAME, LR_VM, GS_FRAME, ACI_FILE, ACI_BUF.
   The 11-15 image-bound imports of A_fr_loop (D17b/DU/Sp/U_fetch, U_frame_hdr; A_tr_T0, A_tr_L0) are not used by frag_J and
   are not imported (       rule 4). Symbol + offset only. *)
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
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitS ASpKitF ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_S05_J.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

Section FrJA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the 11-15 A_fr_loop Section hypotheses, text unchanged (relabel/e5 l.49-65) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  #[local] Ltac afrag_open F SPE SP FP MI := afrag_openA librep hp AI glob_shzA F SPE SP FP MI.

  (** ** frag_J (11-15 A_fr_loop.frag_J_proofA) *)
  Lemma frag_J_proofA : frag_J_stmtA librep hp AI glob_shzA.
  Proof.
    unfold frag_J_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 FR fc SP FP MI
      SPR DC.
    afrag_open F SPE SP FP MI.
    assert (WVS : win_vs1 F (ac_lo F + 4096) [(V_A F + 16, V_A F + 24)]).
    { constructor; [left; cbn; unfold A_V_SIZE; lia| constructor]. }
    (* both exits close the same way *)
    assert (POST : forall m', VAT psegs m' (V_A F) (set_pc c (mv_frame_end c)) -> munch [(V_A F + 16, V_A F + 24)] m m' ->
                     wmono psegs m m' -> mem_inv psegs m' ->
                     MemInvA librep hp AI glob_shzA F RNG (sd_pc d (d_fe d)) st m' /\ sprivXA F SPE T sv m'
                     /\ presFA AI F (winFA F SPE) m m').
    { intros m' V' MU WM MI'.
      eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d (sd_pc d (d_fe d)) st m m'
                T sv c (set_pc c (mv_frame_end c)) LA LBL errv _ (ac_lo F + 4096) SP MO SPR MU WM MI');
        [eapply stk_munchA; [| exact MU| exact WM| cbn; split; [lia| exact I]];
           destruct STK as (S0 & S1 & S2); split; [exact S0|]; split; [lia|]; intros a Ha; apply S2;
           (* r2: the stack top is ac_sp F = ac_s1 F + A_TRF_SIZE (ESP) *)
           rewrite ESP; unfold A_TRF_SIZE; lia
        | exact WVS| lia| unfold ARM_STACK_A in ALS; unfold A_TRF_SIZE in ESP; lia| exact V'| vm_rel_fromA REL
        | destruct WF; constructor; dvcbnA; try assumption; lia| reflexivity..]. }
    (* the walk:              's r2 A_tr_J (no frame word, no frame range: r2 premises are only dropped) *)
    change (jregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31)
      with (lregs0j (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_JOIN) with (Z_to_bv 64 A_TR_JOIN0).
    apply (A_tr_J RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31).
    - exact VIM.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A in *. lia.
    - exact V.
    - exact WFC.
    - exact MEMI.
    - exact FP6.
    - intros m' LT V' MU WM MI'. apply ExecF.evtF_done. exists m'.
      destruct (POST m' V' MU WM MI') as (P1 & P2 & P3). split; [| exact (conj P1 (conj P2 P3))].
      rewrite E2, E5 in LT |- *. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity.
    - intros m' GE V' MU WM MI'. apply ExecF.evtF_done. exists m'.
      destruct (POST m' V' MU WM MI') as (P1 & P2 & P3). split; [| exact (conj P1 (conj P2 P3))].
      rewrite E2, E5 in GE |- *. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity.
  Qed.
End FrJA.
