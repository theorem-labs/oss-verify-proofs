(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2cA_loop.v, SHA-256
   a15f8db3426096b43b2b6d92f1784418eb7185fafa25732ddf77b13dfbffe2e8 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_epi.v, SHA-256
   5bd48e87390f29cbf95620cfbfc76d2f89d246faadcbe8f2070d3bc293f490e7 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_fin.v, SHA-256
   3dc408fa7ddfee618b9675ce58a56c8fa50df3f8e15f35829192aed748813672; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_finAnd2More.v, SHA-256
   852e8c84ebbe4c9f6c67c30de899dacfb5f7525b7529114a308a93fd28c49677 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_leave_adl.v, SHA-256
   fb50e261817d0aab6ffdce4a4a54bd954634369106b2aa2e1f587d6dd6149de3; 2 modules of those files joined in this one; one
   lemma that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2cA_loopAndInfA_leave_adl.v,
   SHA-256 38a3bcf68d1d6daccfcc27dfd4df918e73885fa7ad68bbc49b1877395e5a2c20 and
   projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U3A/U2cA_loop.v, SHA-256
   81237fc3caf30a507dbfbe0212df4d3db4fb99c79e6e684a5934e29820af4e8b; with the module paths and addresses of this target;
   the room for the output is a variable of 0 to 262,144 bytes and the compressed data may begin behind the start of its
   block, since this harness reads the length from its first bytes; as in the second file. *)
(* 2 modules, each named after the file that it was; other files name them U2cA_loopAndInfA_leave_adl.<module>:
   U2cA_loop, InfA_leave_adl. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals Tac InitMem SysStepAndMonadX LiaTuning ZifyLit MachineSteps_FastStepsAndStepDiet
  StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells ABase ABytes AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2ABlobAndU2AStore U2AArrAnd3More U2AObj U2GlueAndU2Client U2ACall U2IfaceAnd2More U2cA_pre InfABase InfAKit
  InfAGlue InfPure_entryAnd3More InfA_leave_dt.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.

Module U2cA_loop.
(* The 1.4 uncompress2_z loop: after inflateInit returns the code stores dest (from the frame cell SPA + 24) to
   next_out, then sets avail_out and avail_in from left (s3) and len (s11) against max (s6 = 0xffffffff), and calls
   inflate from two sites (one after the avail_in refill). Both sites merge on a zero return and leave the loop on a
   nonzero one. The exit path stores *sourceLen -= len + avail_in and *destLen -= left + avail_out (through the frame
   cells SPA + 8 and SPA + 16, with their shadow checks) and calls inflateEnd. Register file in the loop: s2 = Fu, s3 =
   left, s4 = SL, s5 = shadow SL, s6 = max, s7 = Zs, s8 = shadow Fu, s9 = Fu, s10 = the shadow offset, s11 = len. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  SysStepAndMonadX.SysStep.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes.
Import KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
Import U2AShadow U2AKit U2ABlobAndU2AStore.U2ABlob U2AArrAnd3More.UwAKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2ACall U2GlueAndU2Client.U2AGlue U2IfaceAnd2More.U2AIface U2IfaceAnd2More.U2AIfaceS
  U2cA_pre.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw StrFun.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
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
             (Z_to_bv 64 Fu) (Z_to_bv 64 left) (Z_to_bv 64 SL) (Z_to_bv 64 (Z.shiftr SL 3 + 2147450880)) v10 (Z_to_bv 64 Zs)
             (Z_to_bv 64 (Z.shiftr Fu 3 + 2147450880)) (Z_to_bv 64 Fu) (Z_to_bv 64 2147450880) (Z_to_bv 64 len) x28 x29 x30 x31)
        FR (Z_to_bv 64 pc) fc None mm (seg_rom asegs)).

  Lemma uc_first : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m (n0 dl : Z) (j8 j16 : list
    byte)
      (ti no ao to msg state za zf opq dt adler reserved p1 p2 p3 : word),
    mem_inv asegs m ->
    rw_cells asegs m SPA (UFRA sp Fu j8 j16) ->
    rw_cells asegs m Zs (strm_cells (Z_to_bv 64 D) (Z_to_bv 64 0) ti no ao to msg state za zf opq dt adler reserved p1 p2 p3) ->
    shadow_bytes m (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14) (fun _ => 0) ->
    0 <= n0 < 67108864 -> 0 <= dl <= 262144 ->
    rng RNG SPA 56 -> ATOP + 4096 <= SPA -> SPA + 56 <= SP ->
    evtF asegs RNG (fun ms' => exists m',
        ms' = LOOP A_INFLATE (Z_to_bv 64 0x8d22c) x5 x6 x7 (Z_to_bv 64 Zs) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17 0
          (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m'
        /\ munch [(Fu + 32, Fu + 144)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
        /\ rw_cells asegs m' Zs (strm_cells (Z_to_bv 64 D) (Z_to_bv 64 n0) ti (Z_to_bv 64 6336512) (Z_to_bv 64 dl) to
          msg state za zf opq dt adler reserved p1 p2 p3))
      (LOOP 0x8d014 (Z_to_bv 64 0x8d014) x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 n0 (Z_to_bv 64 D) dl x28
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
    pose proof (munch_refl [(Fu + 32, Fu + 144)] m) as MU. pose proof (wmono_refl asegs m) as WM.
    zrunb [0x8d228].
    (* dest is not 0, so dest | left is not 0 either *)
    assert (LOR : negb (bv_eqb (Z_to_bv 64 (Z.lor 6336512 dl)) (Z_to_bv 64 0)) = true).
    { pose proof (lor_lt_pow2 6336512 dl 64 ltac:(lia) ltac:(lia)) as LRB.
      apply negb_true_iff. change ((bv_unsigned (Z_to_bv 64 (Z.lor 6336512 dl)) =? bv_unsigned (Z_to_bv 64 0)) = false).
      rewrite !unsigned_lit by lia. apply Z.eqb_neq.
      intros E. apply zb_lor_eq0 in E. lia. }
    if_cases K; [| congruence].
    zrunb [0x8d228].
    zs.
    try replace (n0 - n0) with 0 by lia. try replace (dl - dl) with 0 by lia.
    apply evtF_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STRM].
  Qed.

  Lemma uc_ret0 : forall (rapc : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m,
    rapc = 0x8d1e8 \/ rapc = 0x8d22c ->
    evtF asegs RNG (fun ms' => ms' = LOOP 0x8d230 (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
      0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m)
      (LOOP rapc (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m).
  Proof using All.
    intros until m. intros [->| ->].
    - zs. apply evtF_done. reflexivity.
    - zs. apply evtF_done. reflexivity.
  Qed.

  Lemma uc_retN : forall (rapc rcode : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m,
    rapc = 0x8d1e8 \/ rapc = 0x8d22c -> rcode <> 0 -> 0 <= rcode < 2^64 ->
    evtF asegs RNG (fun ms' => ms' = LOOP 0x8d23c (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 rcode) x11 x12 x13 x14 x15 x16
      x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m)
      (LOOP rapc (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 rcode) x11 x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m).
  Proof using All.
    intros until m. intros [->| ->] NZ RR.
    - zs. zbr K. zs. apply evtF_done. reflexivity.
    - zs. zbr K. apply evtF_done. reflexivity.
  Qed.

  Lemma uc_next : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m (avin avout : Z)
      (ni ti no to msg state za zf opq dt adler reserved p1 p2 p3 : word),
    mem_inv asegs m ->
    rw_cells asegs m Zs (strm_cells ni (Z_to_bv 64 avin) ti no (Z_to_bv 64 avout) to msg state za zf opq dt adler reserved p1 p2 p3) ->
    0 <= avin <= 67108864 -> 0 <= avout <= 262144 ->
    evtF asegs RNG (fun ms' => exists m' (rapc : Z) (y10' : word),
        (rapc = 0x8d1e8 \/ rapc = 0x8d22c)
        /\ ms' = LOOP A_INFLATE (Z_to_bv 64 rapc) x5 x6 x7 (Z_to_bv 64 Zs) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m'
        /\ munch [(Fu + 32, Fu + 144)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
        /\ rw_cells asegs m' Zs (strm_cells ni (Z_to_bv 64 avin) ti no (Z_to_bv 64 avout) to msg state za zf opq dt adler reserved p1 p2 p3))
      (LOOP 0x8d230 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m).
  Proof using All.
    intros until p3. intros MI STRM AVI AVO. unfold strm_cells, A_INFLATE in *.
    atop_facts. pose proof (ablk_lin _ _ FUB) as (FB1 & FB2 & FB3 & FB4). unfold AIMG_HI in FB1.
    band_ind FUB bU.
    pose proof (munch_refl [(Fu + 32, Fu + 144)] m) as MU. pose proof (wmono_refl asegs m) as WM.
    zrunb [0x8d1e4; 0x8d228].
    zbr KO.
    all: zrunb [0x8d1e4; 0x8d228].
    all: try zbr KI.
    all: zrunb [0x8d1e4; 0x8d228].
    all: zs.
    all: try replace (0 - 0) with 0 by lia.
    all: apply evtF_done;
         first [ (eexists _, 0x8d1e8, (Z_to_bv 64 0); split; [left; reflexivity|]; split; [reflexivity|])
               | (eexists _, 0x8d22c, (Z_to_bv 64 0); split; [right; reflexivity|]; split; [reflexivity|]) ];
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
    mem_inv asegs m ->
    rw_cells asegs m SPA (UFRA sp Fu j8 j16) ->
    rw_cells asegs m Zs (strm_cells ni ai ti no ao to msg state za zf opq dt adler reserved p1 p2 p3) ->
    rw_cells asegs m DL [C8 dlv] -> rw_cells asegs m SL [C8 slv] ->
    shadow_bytes m (Z.shiftr DL 3 + 2147450880) (Z.shiftr DL 3 + 2147450880 + 1) (fun _ => 0) ->
    shadow_bytes m (Z.shiftr SL 3 + 2147450880) (Z.shiftr SL 3 + 2147450880 + 1) (fun _ => 0) ->
    0 <= rcode < 2^64 ->
    evtF asegs RNG (fun ms' => exists m' (slv' dlv' y11 y12 q27 : word),
        ms' = MS (mkR (Z_to_bv 64 0x8d288) (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) (Z_to_bv 64 Zs) y11 y12
          x13 x14 x15 x16 x17
                     (Z_to_bv 64 Fu) (Z_to_bv 64 0) (Z_to_bv 64 SL) (Z_to_bv 64 rcode) (Z_to_bv 64 4294967295) (Z_to_bv 64 Zs)
                     (Z_to_bv 64 (Z.shiftr Fu 3 + 2147450880)) (Z_to_bv 64 Fu) (Z_to_bv 64 2147450880) q27 x28 x29 x30 x31)
                 FR (Z_to_bv 64 A_INFLATEEND) fc None m' (seg_rom asegs)
        /\ munch [(DL, DL + 8); (SL, SL + 8)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
        /\ rw_cells asegs m' DL [C8 dlv'] /\ rw_cells asegs m' SL [C8 slv'])
      (LOOP 0x8d23c x1 x5 x6 x7 (Z_to_bv 64 rcode) x11 x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30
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
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM. subst W.
    zrunb [0x8d284].
    zs.
    apply evtF_done. do 6 eexists. split; [reflexivity|]. split; [try replace (SP + 24) with (DL + 8) by lia; exact MU|].
    split; [exact WM|]. split; [eassumption|].
    split; eassumption.
  Qed.
End S.
End CANSEC1.
End U2cA_loop.

Module InfA_leave_adl.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes.
Import KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2ABlobAndU2AStore.U2AStore U2IfaceAnd2More.U2AIface U2ACall InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure U2IfaceAnd2More.AdlUIface InfA_leave_dt.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.

Section CANSEC1. Context {rc : runConstT}.

Lemma f8arr_sub_bytes : forall m A n f (a k : nat), f8arr asegs m A n f -> (a + k <= n)%nat ->
  bytes_at asegs m (A + Z.of_nat a) (map (Z_to_bv 8) (map (fun i => f (Z.of_nat i)) (seq a k))).
Proof.
  intros m A n f a k [(H0 & H1 & HB) _] Hk. rewrite length_map, length_seq in H1.
  split; [lia|]. split; [rewrite !length_map, length_seq; lia|].
  intros i Hi. rewrite !length_map, length_seq in Hi.
  replace (A + Z.of_nat a + Z.of_nat i) with (A + Z.of_nat (a + i)) by lia.
  rewrite (HB (a + i)%nat) by (rewrite length_map, length_seq; lia).
  rewrite !nth_error_map. rewrite !nth_error_seq.
  destruct (Nat.ltb_spec (a + i) n) as [X|X]; [| lia]. destruct (Nat.ltb_spec i k) as [Y|Y]; [| lia]. cbn. reflexivity.
Qed.

Definition adl_postz (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (SPV lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (res : Z) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 SPV) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(SPV - 160, SPV)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo SPV.

Lemma adler32_callz : adler32_stmtU ->
  forall (lo : Z) (bs : list Z) (RNG : footprint) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (SPV adler A v : Z),
  0 <= SPV < 2^64 ->
  mem_inv asegs m ->
  stk asegs m lo SPV -> lo <= SPV - 160 -> KHIGH <= lo ->
  rt_got m -> rt_shbase m ->
  0 <= adler < 2^64 -> 1 <= A -> A + Z.of_nat (length bs) <= lo ->
  0 <= v < 2^64 -> v mod 2^32 = Z.of_nat (length bs) ->
  bytes_at asegs m A (map (Z_to_bv 8) bs) -> Forall (fun b => 0 <= b < 256) bs ->
  unpoisoned m A (A + Z.of_nat (length bs)) ->
  rng RNG A (Z.of_nat (length bs)) ->
  (A < A + Z.of_nat (length bs) -> rng RNG (shad A) (shad (A + Z.of_nat (length bs) - 1) + 1 - shad A)) ->
  rng_aimg RNG -> rng RNG lo (SPV - lo) ->
  evtF asegs RNG (adl_postz ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc SPV lo m)
       (MS (mkR ra (Z_to_bv 64 SPV) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 adler) (Z_to_bv 64 A) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 A_ADLER32) fc None m (seg_rom asegs)).
Proof.
  intros ADL. intros until v. intros RS. intros.
  eapply evtF_mono; [eapply (ADL RNG _ (Z_to_bv 64 SPV) _ _ _ _ _ _ _ (Z_to_bv 64 adler) (Z_to_bv 64 A) (Z_to_bv 64 v) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m lo adler A v bs);
                     rewrite ?unsigned_lit by lia; try eassumption; reflexivity|].
  cbv beta. unfold adl_postU, adl_postz, ADL_STACK. rewrite !unsigned_lit by lia. intros ms' PO. exact PO.
Qed.

Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).
  Hypothesis ADL : adler32_stmtU.

  Lemma inf_leave_adl : forall (cx : ictx) (ly : ilay) (st : ist) (rv : Z) (lf cf wf fo : Z -> Z)
      (v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x22 x26 x31 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx ->
    sinv cx st lf cf -> inf_arr_ok cx wf fo -> 0 <= rv < 18446744073709551616 ->
    t_out st <> c_osz cx - t_cout st ->
    inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v240 v504 vnext j512 j520
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) zti (Z_to_bv 64 (c_ob cx + t_cout st)) (Z_to_bv 64 (c_osz cx - t_cout st))
            zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (t_bits st)) back was pad m ->
    inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m ->
    (forall zadl' check' : word,
       LV_K1 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly st rv lf cf wf fo
             v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zadl' zres zp1 zp2 zp3 havedict dmax check' total back was pad) ->
    (forall zadl' check' : word,
       LV_K2 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly st rv lf cf wf fo
             v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zadl' zres zp1 zp2 zp3 havedict dmax check' total back was pad) ->
    evtF asegs RNG POST
      (* the 1.4 state (branch out <> left): flags pointer t3 = S+28, s4 = out - left, s5 = SHB, s7 = rv, s8 / s9 = the
         fake frame, s11 = have, t4 = left *)
      (MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 x7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) (Z_to_bv 64 (l_F0 ly))
               (Z_to_bv 64 ((t_out st - (c_osz cx - t_cout st)) mod 4294967296)) x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (l_Zs ly)) x19 (Z_to_bv 64 (t_out st - (c_osz cx - t_cout st))) (Z_to_bv 64 2147450880) x22 (Z_to_bv 64 rv)
               (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly)) x26 (Z_to_bv 64 (c_n cx - t_cin st))
               (Z_to_bv 64 (c_p cx + 28)) (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880)) x31)
          FR (Z_to_bv 64 0x92af0) fc None m (seg_rom asegs)).
  Proof.
    intros until m. intros CTX PLEN SI ARR RRV KOUT VIS HID K1 K2.
    pose proof HID as (AH0 & _). pose proof (AI_rtcells AI _ _ _ _ _ AH0) as ART. unfold artcells in ART.
    destruct ART as (_ & RTG & _ & _ & RTS & _).
    inf_arm_open.
    assert (FL0 : flags = 0).
    { pose proof SI as (_ & _ & PR & MO). destruct MO as (_ & MFL & _). destruct PR as (_ & _ & P3).
      cbn [c_osz c_cout0 t_mode t_flags t_cout t_out] in MFL, P3.
      destruct (Z.eq_dec flags (-1)) as [E|E]; [exfalso; destruct (MFL E) as (_ & C0); lia| unfold hid in *; lia]. }
    pose proof (proj2 ARR) as ARO. cbn [c_osz] in ARO.
    zrunb [0x92b40].
    pose proof (bv_unsigned_in_range 64 check) as RCHK. unfold bv_modulus in RCHK.
    lazymatch goal with H : f8arr asegs ?mx 6336512 _ fo |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      pose proof (f8arr_sub_bytes mx 6336512 (Z.to_nat osz) fo (Z.to_nat (cout - (out - (osz - cout)))) (Z.to_nat (out -
        (osz - cout))) H ltac:(lia)) as BUF end.
    replace (6336512 + Z.of_nat (Z.to_nat (cout - (out - (osz - cout))))) with (6336512 + (cout - (out - (osz - cout))))
      in BUF by lia.
    set (bs := map (fun i => fo (Z.of_nat i)) (seq (Z.to_nat (cout - (out - (osz - cout)))) (Z.to_nat (out - (osz - cout))))) in *.
    assert (BL : Z.of_nat (length bs) = out - (osz - cout)) by (subst bs; rewrite length_map, length_seq; lia).
    assert (BR : Forall (fun b => 0 <= b < 256) bs).
    { subst bs. apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (i & <- & Hi). apply in_seq in Hi. apply ARO. lia. }
    clearbody bs.
    assert (ODR : 0 < out - (osz - cout) <= cout /\ cout <= osz /\ osz <= 262144) by lia.
    zs.
    setreg 11 (Z_to_bv 64 (6336512 + (cout - (out - (osz - cout))))) ltac:(rewrite Z.mod_small by lia; f_equal; lia).
    setreg 10 (Z_to_bv 64 (bv_unsigned check)) ltac:(apply Z_to_bv_bv_unsigned).
    callq (adler32_callz ADL lo bs RNG).
    all: lazymatch goal with
         | |- evtF _ _ _ _ => idtac
         | |- bytes_at _ _ _ _ => exact BUF
         | |- Forall _ _ => exact BR
         | |- stk _ _ _ _ => eassumption
         | |- mem_inv _ _ => eassumption
         | |- rw_cells _ _ _ _ => eassumption
         | |- rng_aimg _ => exact RI
         | |- unpoisoned _ _ _ => rewrite BL; eapply (unp_of_sh0 _ 6336512 32768); [exact (sh0_mu _ _ _ _ _ SHO MU DJO)|
           reflexivity| lia| lia| lia| lia| lia]
         | |- rng _ ?l _ => first [ constr_eq l lo; eapply rng_sub'; [exact RSTK| lia] | rewrite BL; eapply rng_sub'; [exact ROB| lia] ]
         | |- _ -> rng _ _ _ => intros _; rewrite BL; eapply rng_sub'; [exact ROBS|]; rewrite !shad_div; unfold ASHOFF;
                                rewrite ?Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - ODR; Z.div_mod_to_equations; lia
         | |- _ => first [ rewrite BL; unfold KHIGH; lia | unfold KHIGH; lia | rewrite BL; apply Z.mod_small; lia ]
         end.
    zrunb [0x92b8c].
    eapply (inf_leave_dt AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh
              (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
              (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) rv lf cf wf fo);
      [exact CTX0| exact PLEN| exact SI| exact ARR| exact RRV| inf_vis_close| inf_hid_close| eapply K1| eapply K2].
    (* v240 is a vestige binder at 1.4 *)
    Unshelve. all: try exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfA_leave_adl.
