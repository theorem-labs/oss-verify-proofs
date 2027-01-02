(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2cB_loop.v, SHA-256
   30b02b92ab56f8c3ebfde30ea3a11cba11397a55c917a4b0edd9aeb901715d46; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2cB_loop.v, SHA-256
   a1c827a00a02c16c10f2f06f9782857b9b58a10dfc82f5f3cdf330e653eec6b9 and
   projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U3B/U2cB_loop.v, SHA-256
   7dd0d25d122f3a50d491402d9e1d04d63cefb8a3a25cc82c13a73a8b0391b954; with the module paths and addresses of this target;
   the room for the output is a variable of 0 to 262,144 bytes and the compressed data may begin behind the start of its
   block, since this harness reads the length from its first bytes; as in the second file. *)
(* the 1.4 uncompress chain on the combined image, as U2A/U2cA_loopAndInfA_leave_adl.v (module U2cA_loop) on the ASan
   image, with the combined image's registers: s3 = destLen, s5 = left, the return code in s6, and frame slot 16 =
   shadow(sourceLen). The comment below names the registers of the ASan image. *)
(* The 1.4 uncompress2_z loop: after inflateInit returns the code stores dest (from the frame cell SPA + 24) to
   next_out, then sets avail_out and avail_in from left (s3) and len (s11) against max (s6 = 0xffffffff), and calls
   inflate from two sites (one after the avail_in refill). Both sites merge on a zero return and leave the loop on a
   nonzero one. The exit path stores *sourceLen -= len + avail_in and *destLen -= left + avail_out (through the frame
   cells SPA + 8 and SPA + 16, with their shadow checks) and calls inflateEnd. Register file in the loop: s2 = Fu, s3 =
   left, s4 = SL, s5 = shadow SL, s6 = max, s7 = Zs, s8 = shadow Fu, s9 = Fu, s10 = the shadow offset, s11 = len. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac InitMem
  SysStepAndMonadX.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells.
Import BImg Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
Import C8_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABase.

Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2ABlobAndU2AStore U2AArrAnd3More.
Import U2AShadow U2AKit U2ABlobAndU2AStore.U2ABlob U2AArrAnd3More.UwAKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2BCall U2IfaceAnd2More U2cB_pre U2BKit_p04.
Import U2BObj U2GlueAndU2Client.U2BClient U2BCall U2GlueAndU2Client.U2BGlue U2IfaceAnd2More.U2BIface
  U2IfaceAnd2More.U2BIfaceS U2cB_pre U2BKit_p04.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw StrFun.
Import STRW_memsetAndRunDraw.RunDraw StrFun.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variables (gp tp sp : word) (FR : bvmap 5 word) (fc : bv 32).
  Variables (D F1 Fu S lo SPA : Z) (RNG : footprint).
  Notation SP := (bv_unsigned sp).
  Variable SL : Z.
  Hypothesis ESL : SL = SP + 8.
  Notation DL := (SP + 16).
  Notation Zs := (Fu + 32).
  Hypothesis FU256 : Fu mod 256 = 0.
  Hypothesis FUB : ablk Fu (Fu + 256).
  Hypothesis RFU : rng RNG Fu 256.
  Hypothesis RSFU : rng RNG (Z.shiftr Fu 3 + 2147450880) 32.

  (* the 1.4 loop register file; v10 rides in s6 (D before the loop, max in it) *)
  Notation LOOP pc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 len v10 left x28 x29 x30 x31 mm :=
    (MS (mkR x1 (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) x10 x11 x12 x13 x14 x15 x16 x17
             (* the COMBINED 1.4 image: s3 = destLen, s5 = left (mv a0,s5; sub s5,s5,a0); the ASan 1.4 image has left in
                s3 and shadow(sourceLen) in s5 *)
             (Z_to_bv 64 Fu) (Z_to_bv 64 DL) (Z_to_bv 64 SL) (Z_to_bv 64 left) v10 (Z_to_bv 64 Zs)
             (Z_to_bv 64 (Z.shiftr Fu 3 + 2147450880)) (Z_to_bv 64 Fu) (Z_to_bv 64 2147450880) (Z_to_bv 64 len) x28 x29 x30 x31)
        FR (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).

  Lemma uc_first : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m (n0 dl : Z) (j8 j16 : list
    byte)
      (ti no ao to msg state za zf opq dt adler reserved p1 p2 p3 : word),
    mem_inv bsegs m ->
    rw_cells bsegs m SPA (UFRA sp SL Fu j8 j16) ->
    rw_cells bsegs m Zs (strm_cells (Z_to_bv 64 D) (Z_to_bv 64 0) ti no ao to msg state za zf opq dt adler reserved p1 p2 p3) ->
    shadow_bytes m (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14) (fun _ => 0) ->
    0 <= n0 < 67108864 -> 0 <= dl <= 262144 ->
    rng RNG SPA 56 -> ATOP + 4096 <= SPA -> SPA + 56 <= SP ->
    evtF bsegs RNG (fun ms' => exists m',
        ms' = LOOP A_INFLATE (Z_to_bv 64 0x8d284) x5 x6 x7 (Z_to_bv 64 Zs) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17 0
          (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m'
        /\ munch [(Fu + 32, Fu + 144)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
        /\ rw_cells bsegs m' Zs (strm_cells (Z_to_bv 64 D) (Z_to_bv 64 n0) ti (Z_to_bv 64 6341952) (Z_to_bv 64 dl) to
          msg state za zf opq dt adler reserved p1 p2 p3))
      (LOOP 0x8d06c (Z_to_bv 64 0x8d06c) x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 n0 (Z_to_bv 64 D) dl x28
        x29 x30 x31 m).
  Proof using All.
    intros until p3. intros MI FRA STRM SHZ N0 DLR RFRM SPA1 SPA2. unfold UFRA, strm_cells, A_INFLATE in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    atop_facts. pose proof (ablk_lin _ _ FUB) as (FB1 & FB2 & FB3 & FB4). unfold AIMG_HI in FB1.
    assert (Z8 : Zs mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (F8 : Fu mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (DJZ : disjoint_from [(Fu + 32, Fu + 144)] (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14 - (Z.shiftr Zs 3 + 2147450880))).
    { cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ablk, AIMG_HI, KLS in FUB. Z.div_mod_to_equations. lia. }
    band_ind FUB bU.
    pose proof (munch_refl [(Fu + 32, Fu + 144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    zrung [0x8d280].
    (* dest is not 0, so dest | left is not 0 either *)
    assert (LOR : negb (bv_eqb (Z_to_bv 64 (Z.lor 6341952 dl)) (Z_to_bv 64 0)) = true).
    { pose proof (lor_lt_pow2 6341952 dl 64 ltac:(lia) ltac:(lia)) as LRB.
      apply negb_true_iff. change ((bv_unsigned (Z_to_bv 64 (Z.lor 6341952 dl)) =? bv_unsigned (Z_to_bv 64 0)) = false).
      rewrite !unsigned_lit by lia. apply Z.eqb_neq.
      intros E. apply zb_lor_eq0 in E. lia. }
    if_cases K; [| congruence].
    zrung [0x8d280].
    zs.
    try replace (n0 - n0) with 0 by lia. try replace (dl - dl) with 0 by lia.
    apply evtF_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STRM].
  Qed.

  Lemma uc_ret0 : forall (rapc : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m,
    rapc = 0x8d240 \/ rapc = 0x8d284 ->
    evtF bsegs RNG (fun ms' => ms' = LOOP 0x8d288 (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
      0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m)
      (LOOP rapc (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m).
  Proof using All.
    intros until m. intros [->| ->].
    - zs. apply evtF_done. reflexivity.
    - zs. apply evtF_done. reflexivity.
  Qed.

  Lemma uc_retN : forall (rapc rcode : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m,
    rapc = 0x8d240 \/ rapc = 0x8d284 -> rcode <> 0 -> 0 <= rcode < 2^64 ->
    evtF bsegs RNG (fun ms' => ms' = LOOP 0x8d294 (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 rcode) x11 x12 x13 x14 x15 x16
      x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m)
      (LOOP rapc (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 rcode) x11 x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m).
  Proof using All.
    intros until m. intros [->| ->] NZ RR.
    - zs. zbr K. zs. apply evtF_done. reflexivity.
    - zs. zbr K. apply evtF_done. reflexivity.
  Qed.

  Lemma uc_next : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m (avin avout : Z)
      (ni ti no to msg state za zf opq dt adler reserved p1 p2 p3 : word),
    mem_inv bsegs m ->
    rw_cells bsegs m Zs (strm_cells ni (Z_to_bv 64 avin) ti no (Z_to_bv 64 avout) to msg state za zf opq dt adler reserved p1 p2 p3) ->
    0 <= avin <= 67108864 -> 0 <= avout <= 262144 ->
    evtF bsegs RNG (fun ms' => exists m' (rapc : Z) (y10' : word),
        (rapc = 0x8d240 \/ rapc = 0x8d284)
        /\ ms' = LOOP A_INFLATE (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 Zs) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m'
        /\ munch [(Fu + 32, Fu + 144)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
        /\ rw_cells bsegs m' Zs (strm_cells ni (Z_to_bv 64 avin) ti no (Z_to_bv 64 avout) to msg state za zf opq dt adler reserved p1 p2 p3))
      (LOOP 0x8d288 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m).
  Proof using All.
    intros until p3. intros MI STRM AVI AVO. unfold strm_cells, A_INFLATE in *.
    atop_facts. pose proof (ablk_lin _ _ FUB) as (FB1 & FB2 & FB3 & FB4). unfold AIMG_HI in FB1.
    band_ind FUB bU.
    pose proof (munch_refl [(Fu + 32, Fu + 144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    zrung [0x8d23c; 0x8d280].
    zbr KO.
    all: zrung [0x8d23c; 0x8d280].
    all: try zbr KI.
    all: zrung [0x8d23c; 0x8d280].
    all: zs.
    all: try replace (0 - 0) with 0 by lia.
    all: apply evtF_done;
         first [ (eexists _, 0x8d240, (Z_to_bv 64 0); split; [left; reflexivity|]; split; [reflexivity|])
               | (eexists _, 0x8d284, (Z_to_bv 64 0); split; [right; reflexivity|]; split; [reflexivity|]) ];
         split; [exact MU|]; split; [exact WM|]; split; [eassumption|].
    all: first [ exact STRM
               | (assert (avin = 0) by lia; subst avin; exact STRM)
               | (assert (avout = 0) by lia; subst avout; exact STRM)
               | (assert (avout = 0) by lia; assert (avin = 0) by lia; subst avout avin; exact STRM) ].
  Qed.

  Hypothesis RSDL : rng RNG (Z.shiftr DL 3 + 2147450880) 1.
  Hypothesis RSSL : rng RNG (Z.shiftr SL 3 + 2147450880) 1.
  Hypothesis RFRM : rng RNG SPA 56.
  Hypothesis SPAR : ATOP + 4096 <= SPA /\ SPA + 56 <= SP.
  Hypothesis SPT : SP + 48 <= 2^47.
  Hypothesis SP16 : SP mod 16 = 0.
  Hypothesis RSLC : rng RNG SL 8.
  Hypothesis RDLC : rng RNG DL 8.

  (* 1.4 exit: from the loop exit (a0 = the nonzero inflate return) to the inflateEnd call. *)
  Lemma uc_exit : forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m (rcode : Z) (j8 j16 : list byte)
      (ni ai ti no ao to msg state za zf opq dt adler reserved p1 p2 p3 dlv slv : word),
    mem_inv bsegs m ->
    rw_cells bsegs m SPA (UFRA sp SL Fu j8 j16) ->
    rw_cells bsegs m Zs (strm_cells ni ai ti no ao to msg state za zf opq dt adler reserved p1 p2 p3) ->
    rw_cells bsegs m DL [C8 dlv] -> rw_cells bsegs m SL [C8 slv] ->
    shadow_bytes m (Z.shiftr DL 3 + 2147450880) (Z.shiftr DL 3 + 2147450880 + 1) (fun _ => 0) ->
    shadow_bytes m (Z.shiftr SL 3 + 2147450880) (Z.shiftr SL 3 + 2147450880 + 1) (fun _ => 0) ->
    0 <= rcode < 2^64 ->
    evtF bsegs RNG (fun ms' => exists m' (slv' dlv' y11 y12 q27 : word),
        ms' = MS (mkR (Z_to_bv 64 0x8d2e0) (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) (Z_to_bv 64 Zs) y11 y12
          x13 x14 x15 x16 x17
                     (* the COMBINED 1.4 image at the inflateEnd call: s3 = destLen, s5 = left = 0, and the inflate
                        return code in s6 (mv s6,a0, over max); ASan: left in s3, the code in s5, max in s6 *)
                     (Z_to_bv 64 Fu) (Z_to_bv 64 DL) (Z_to_bv 64 SL) (Z_to_bv 64 0) (Z_to_bv 64 rcode) (Z_to_bv 64 Zs)
                     (Z_to_bv 64 (Z.shiftr Fu 3 + 2147450880)) (Z_to_bv 64 Fu) (Z_to_bv 64 2147450880) q27 x28 x29 x30 x31)
                 FR (Z_to_bv 64 A_INFLATEEND) fc None m' (seg_rom bsegs)
        /\ munch [(DL, DL + 8); (SL, SL + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
        /\ rw_cells bsegs m' DL [C8 dlv'] /\ rw_cells bsegs m' SL [C8 slv'])
      (LOOP 0x8d294 x1 x5 x6 x7 (Z_to_bv 64 rcode) x11 x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30
        x31 m).
  Proof using All.
    intros until slv. intros MI FRA STRM DLC SLC SHD SHSL RC. unfold strm_cells, UFRA, A_INFLATEEND in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    atop_facts. pose proof (ablk_lin _ _ FUB) as (FB1 & FB2 & FB3 & FB4). unfold AIMG_HI in FB1.
    pose proof SPAR as (SPA1 & SPA2).
    assert (SP8 : SP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    pose (W := [(DL, DL + 8); (SL, SL + 8)]).
    assert (DJD : disjoint_from W (Z.shiftr DL 3 + 2147450880) (Z.shiftr DL 3 + 2147450880 + 1 - (Z.shiftr DL 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite ESL. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold KLS. Z.div_mod_to_equations. lia. }
    assert (DJL : disjoint_from W (Z.shiftr SL 3 + 2147450880) (Z.shiftr SL 3 + 2147450880 + 1 - (Z.shiftr SL 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite ESL. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold KLS. Z.div_mod_to_equations. lia. }
    band_ind FUB bU.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl bsegs m) as WM. subst W.
    zrung [0x8d2dc].
    zs.
    apply evtF_done. do 6 eexists. split; [reflexivity|]. split; [try replace (SP + 24) with (DL + 8) by lia; exact MU|].
    split; [exact WM|]. split; [eassumption|].
    split; eassumption.
  Qed.
End S.
End CANSEC1.
