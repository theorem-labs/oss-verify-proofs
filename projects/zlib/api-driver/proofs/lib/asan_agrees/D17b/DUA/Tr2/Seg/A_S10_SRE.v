(*                       (api r2         , ASan pin          =                            , lps         ): target_run segment A_S10_SRE, FIXED STATEMENT.
   Fragments: frag_S0_stmtA, frag_RE_stmtA (the 11-15 D17b/DUA/Sp/ASpFrags.v statements over the r2 ASan vocabulary).
   Entry target_run+0x6150; exits target_run+0x62ec (          has the full row: instructions, callees, report sites).
   11-15 route (        D17b/DUA/Sp, replay-free): A_tr_S0, A_tr_RE, A_fr_S0, A_fr_RE. Section Variables: rc, RESV, zstepD, zkill_def, zkill_inf,
   zser_def, zser_inf, librep, hp, AI, glob_shzA, exit_kitA (keep them free). r2 changes in this text: the cut points,
   the r2 register files (ASpInv.lregsA / hregsA, A_SegBase.jregsA) and frame (ArmStmtA.aflo_cells); one flag word
   (flags_slotsA without status); see            Prove it in a SEPARATE file A_S10_SRE_proof.v; never edit this one. *)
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

  (** S0: summaryD: arena = live = 0 (__asan_memset of V.arena / V.live), the line buffer unpoisoned, snprintf of the
      summary line, fwrite(line, 1, min(r, 239), stdout) (r2: the ASan snprintf / fwrite interceptors), the line buffer poisoned back. s2, s3, s4 kept *)
  Definition frag_S0_stmtA : Prop :=
    forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (T : atrsA) (sv : svregs) (rep : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okA F K SPE -> fpA F RNG -> FreedA hp AI glob_shzA F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T ->
      dconstA K d -> dinv d -> 0 <= rep < k_repeats K -> at_rep T = rep -> frm0 fc ->
      ImplA.implMDA RNG (summaryD psa_so set_so_psa TGT rep d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
                     (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (T' : atrsA),
             ms' = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 y28 y29 y30 y31)
                      FR' (wz A_TR_RE) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ SummedA hp AI glob_shzA F RNG' (snd r) st' m' /\ sprivXA F SPE T' sv m' /\ slots_invA F K T'
             /\ at_rep T' = rep /\ PRES F SPE m m'
             /\ (forall af, flags_slotsA T af -> flags_slotsA T' af))
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_SUM) fc None m (seg_rom psegs)).

  (** RE (target_run+0x62ec): end of a repeat: "if (V.failed) any_failed = 1; rep == rep_last ? X : repeat head with
      rep + 1" (r2: no status word). s3 = 8208 and s4 = config_len in and out *)
  Definition frag_RE_stmtA : Prop :=
    forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (T : atrsA) (sv : svregs) (rep : Z)
           (any_failed : bool)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okA F K SPE -> fpA F RNG -> SummedA hp AI glob_shzA F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T ->
      flags_slotsA T any_failed -> at_rep T = rep -> dconstA K d -> 0 <= rep < k_repeats K ->
      ExecF.evtF psegs RNG
        (fun ms' => exists (y11 y12 : word) (m' : mem) (T' : atrsA),
             ms' = MS (hregsA F SPE (rep + 1) x1 x5 x6 x7 y11 y12 x13 x14 x15 x16 x17 x18 (wz 8208) (wz (zlength (k_cfg K))) x28 x29 x30 x31)
                      FR (wz (if rep + 1 =? k_repeats K then A_TR_X else A_TR_REP)) fc None m' (seg_rom psegs)
             /\ RepHeadA AI glob_shzA F RNG d st m' /\ sprivXA F SPE T' sv m' /\ slots_invA F K T'
             /\ flags_slotsA T' (any_failed || d_failed d)
             /\ at_rep T' = rep /\ PRES F SPE m m')
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 8208) (wz (zlength (k_cfg K))) x28 x29 x30 x31) FR (wz A_TR_RE)
            fc None m (seg_rom psegs)).

End Frags.
