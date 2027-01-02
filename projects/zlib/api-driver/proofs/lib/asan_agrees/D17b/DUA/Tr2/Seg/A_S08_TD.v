(*                       (api r2         , ASan pin          =                            , lps         ): target_run segment A_S08_TD, FIXED STATEMENT.
   Fragments: frag_TD_head_stmtA, frag_TD_ohead_stmtA, frag_TD1_body_stmtA, frag_TD_itail_stmtA, frag_TD_otail_stmtA, frag_TD2_head_stmtA, frag_TD2_body_stmtA, frag_TD2_tail_stmtA (the 11-15 D17b/DUA/Sp/ASpFrags.v statements over the r2 ASan vocabulary).
   Entry target_run+0x6094; exits target_run+0x6098 (          has the full row: instructions, callees, report sites).
   11-15 route (        D17b/DUA/Sp, replay-free): A_tr_TD, A_tr_TDB, A_fr_TD. Section Variables: rc, RESV, zstepD, zkill_def, zkill_inf,
   zser_def, zser_inf, librep, hp, AI, glob_shzA, exit_kitA (keep them free). r2 changes in this text: the cut points,
   the r2 register files (ASpInv.lregsA / hregsA, A_SegBase.jregsA) and frame (ArmStmtA.aflo_cells); one flag word
   (flags_slotsA without status); see            Prove it in a SEPARATE file A_S08_TD_proof.v; never edit this one. *)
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

  (** TD, the teardown's loop control: i in s2, k in s3, the handle pointer in s4 (r2 as 11-15). Head target_run+0x6094: a0 := 64 *)
  Definition frag_TD_head_stmtA : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (m : mem)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      ExecF.evtF psegs RNG
        (fun ms' => ms' = MS (lregsA F SPE x1 x5 x6 x7 (wz 64) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                             FR (wz A_TR_TDO) fc None m (seg_rom psegs))
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_TD) fc None m (seg_rom psegs)).

  (** outer head target_run+0x6098 (k in a0): i := 0 (s2), s3 := k, s4 := &V.h[0] (r2: `mv s4,s11` at +0x60a0, a register copy; the 11-15 code loaded it from a frame word, so this
      fragment reads memory and takes the frame premises; the memory is untouched) *)
  Definition frag_TD_ohead_stmtA : Prop :=
    forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (k : Z) (m : mem) (T : atrsA) (sv : svregs)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okA F K SPE -> fpA F RNG -> sprivXA F SPE T sv m ->
      ExecF.evtF psegs RNG
        (fun ms' => ms' = MS (lregsA F SPE x1 x5 x6 x7 (wz k) x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz k) (wz (V_A F + 192))
                                      x28 x29 x30 x31) FR (wz A_TR_TD1) fc None m (seg_rom psegs))
        (MS (lregsA F SPE x1 x5 x6 x7 (wz k) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_TDO) fc None m (seg_rom psegs)).

  (** inner body target_run+0x60a4 for (k, i): "if (V.h[i].kind == k) dsl_hclear(&V, i)" -> inner tail target_run+0x60b8 *)
  Definition frag_TD1_body_stmtA : Prop :=
    forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (T : atrsA) (sv : svregs) (k i : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> dconstA K d -> dinv d -> 1 <= k <= 64 ->
      0 <= i < 16 -> frm0 fc ->
      ImplA.implMDA RNG (bindD (handle_at (Z.to_N i)) (fun e => if h_kind e =? k then dsl_hclear KILL (Z.to_N i) else ret tt) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) (wz k) (wz (V_A F + 192 + 24 * i))
                                y28 y29 y30 y31)
                      FR' (wz A_TR_TDI) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m'
             /\ dinv (snd r) /\ td1_relA k (Z.to_N i) d (snd r))
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz k) (wz (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
            FR (wz A_TR_TD1) fc None m (seg_rom psegs)).

  (** inner tail target_run+0x60b8: s4 += 24, i++; s4 <> &V.h[16] (= s9 on r2) -> body, else outer tail *)
  Definition frag_TD_itail_stmtA : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (k i : Z) (m : mem)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      0 <= V_A F -> V_A F + 576 <= 2^64 -> 0 <= i < 16 ->
      ExecF.evtF psegs RNG
        (fun ms' => ms' = MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz (i + 1)) (wz k) (wz (V_A F + 192 + 24 * (i + 1)))
                                      x28 x29 x30 x31)
                             FR (wz (if i + 1 <? 16 then A_TR_TD1 else A_TR_TDT)) fc None m (seg_rom psegs))
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz k) (wz (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
            FR (wz A_TR_TDI) fc None m (seg_rom psegs)).

  (** outer tail target_run+0x60c4: a0 := k - 1; 1 < k (`bltu s5,s3`, s5 = 1) -> outer head, else the second loop's head *)
  Definition frag_TD_otail_stmtA : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (k : Z) (m : mem)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      1 <= k <= 64 ->
      ExecF.evtF psegs RNG
        (fun ms' => ms' = MS (lregsA F SPE x1 x5 x6 x7 (wz (k - 1)) x11 x12 x13 x14 x15 x16 x17 x18 (wz k) x20 x28 x29 x30 x31)
                             FR (wz (if 1 <? k then A_TR_TDO else A_TR_TD2I)) fc None m (seg_rom psegs))
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz k) x20 x28 x29 x30 x31) FR (wz A_TR_TDT) fc None m (seg_rom psegs)).

  (** the second loop's head target_run+0x60cc: i := 0 (s2), s3 := 16 *)
  Definition frag_TD2_head_stmtA : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (m : mem)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      ExecF.evtF psegs RNG
        (fun ms' => ms' = MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz 16) x20 x28 x29 x30 x31)
                             FR (wz A_TR_TD2) fc None m (seg_rom psegs))
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_TD2I) fc None m (seg_rom psegs)).

  (** the second loop's body target_run+0x60d4 for i: "dsl_hclear(&V, i)" (s2 = i, s3 = 16) -> its tail target_run+0x60e0 *)
  Definition frag_TD2_body_stmtA : Prop :=
    forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (T : atrsA) (sv : svregs) (i : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> dconstA K d -> dinv d -> 0 <= i < 16 -> frm0 fc ->
      ImplA.implMDA RNG (dsl_hclear KILL (Z.to_N i) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) (wz 16) x20 y28 y29 y30 y31)
                      FR' (wz A_TR_TD2T) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m'
             /\ dinv (snd r) /\ hclear_relA (Z.to_N i) d (snd r))
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz 16) x20 x28 x29 x30 x31) FR (wz A_TR_TD2) fc None m (seg_rom psegs)).

  (** the second loop's tail target_run+0x60e0: i++; i + 1 <> 16 -> body, else dsl_end *)
  Definition frag_TD2_tail_stmtA : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (i : Z) (m : mem)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      0 <= i < 16 ->
      ExecF.evtF psegs RNG
        (fun ms' => ms' = MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz (i + 1)) (wz 16) x20 x28 x29 x30 x31)
                             FR (wz (if i + 1 <? 16 then A_TR_TD2 else A_TR_END)) fc None m (seg_rom psegs))
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz 16) x20 x28 x29 x30 x31) FR (wz A_TR_TD2T) fc None m (seg_rom psegs)).

End Frags.
