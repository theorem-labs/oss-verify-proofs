(*                       (api r2         , ASan pin          =                            , lps         ): target_run segment A_S11_X, FIXED STATEMENT.
   Fragments: frag_X_stmtA (the 11-15 D17b/DUA/Sp/ASpFrags.v statements over the r2 ASan vocabulary).
   Entry target_run+0x6310; exits RET (          has the full row: instructions, callees, report sites).
   11-15 route (        D17b/DUA/Sp, replay-free): A_tr_X, A_fr_X. Section Variables: rc, RESV, zstepD, zkill_def, zkill_inf,
   zser_def, zser_inf, librep, hp, AI, glob_shzA, exit_kitA (keep them free). r2 changes in this text: the cut points,
   the r2 register files (ASpInv.lregsA / hregsA, A_SegBase.jregsA) and frame (ArmStmtA.aflo_cells); one flag word
   (flags_slotsA without status); see            Prove it in a SEPARATE file A_S11_X_proof.v; never edit this one. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require BudDef.   (* C: the arm budget (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.

Section Frags.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the exit path's cells (ArmStmtA's Section Variable; at the top DUA/Sp/ExitA.exit_kitA) *)
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation KILL := (z_killD zkill_def zkill_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).

  (** X (target_run+0x6310): "return any_failed ? 3 : 0" (r2: no status word): V's shadow poisoned (f8), the frame's retired magic, __asan_stack_free_5 (or the fake frame's shadow cleared when it lives on the stack),
      the saves restored, ret *)
  Definition frag_X_stmtA : Prop :=
    forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (T : atrsA) (sv : svregs)
           (rep : Z) (any_failed : bool) (LF : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okA F K SPE -> fpA F RNG -> RepHeadA AI glob_shzA F RNG d st m -> sprivXA F SPE T sv m ->
      (* the frame words X reads (V's shadow, the fake frame twice) and the saves' footprint up to SPE, which can lie
         above al_top (dtarget_run_stmtA's rng over [lo, sp)) *)
      slots_invA F K T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_lo F) (SPE - ac_lo F) ->
      flags_slotsA T any_failed ->
      ac_fk F = LF ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC) (ac_fr F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)] ->
      frm0 fc ->
      ExecF.evtF psegs RNG
        (fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                           (errv bits : word),
             ms' = MS (mkR (sv1 sv) (wz SPE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (sv8 sv) (sv9 sv)
                           (wz (if any_failed then 3 else 0)) a1 a2 a3 a4 a5 a6 a7
                           (sv18 sv) (sv19 sv) (sv20 sv) (sv21 sv) (sv22 sv) (sv23 sv) (sv24 sv) (sv25 sv) (sv26 sv) (sv27 sv)
                           t3 t4 t5 t6)
                      FR' (ret_pc (sv1 sv)) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ mem_inv psegs m' /\ stk psegs m' (ac_lo F) SPE /\ rw_cells psegs m' RERRNO_A [C4 errv]
             /\ rauxv_okA m' (ac_ab F)
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st)
                  (map to_ablock (ac_lb F) ++ LF) m'
             /\ stdout_file m' (psa_so st)
             /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (wz (d_alloc_n d))]
             /\ stk_shz0 psegs m' SPE A_TR_KEEP /\ stk_shw psegs m' SPE A_TR_KEEP   (* as SSTA r4's post *)
             /\ PRES F SPE m m' /\ glob_shzA m')   (* glob_shzA: the exit kit after target_run (SpineStmtA r10) *)
        (MS (hregsA F SPE (rep + 1) x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
            FR (wz A_TR_X) fc None m (seg_rom psegs)).

End Frags.
