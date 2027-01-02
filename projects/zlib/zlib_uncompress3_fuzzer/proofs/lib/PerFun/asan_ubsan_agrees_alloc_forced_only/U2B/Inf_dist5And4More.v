(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_dist4.v, SHA-256
   231493369f9da422e490032569a876a6490e0aa0af6409768488fa7fe1bb836d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_dist5.v, SHA-256
   eaaaea0731b620a6cfa6a4cb5f8fac1cb1902905994ce7e36f100539874d4050 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_dist3.v, SHA-256
   e67282ba6a3a56a2305dcb41b3defd1f93348d2f7a8dab4644a378f0e19f9ec5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_dist1.v, SHA-256
   9bdb1a53c9f0ed394f0a1919d0a5550d5217f4fdc87bec019bfbe3f66b826403 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_dist6.v, SHA-256
   1f6b1ecd483a0f9573bb4db76ef4ecb70bb9bc9efd2cedbf766f99e05f6dd4ea and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_len1.v, SHA-256
   f19d21d192aececa70af370d22d647b4b8129dac94220b79694d3e37639d9cc5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_len6.v, SHA-256
   84f4c970d92d14ae9720c81e53977ef77a02053cb9c535632c781931d60827a6; 7 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_dist5And6More.v,
   SHA-256 e2b16e3b76f4a8515ada8632cc9af82012e720eb7e99632a26f79aba895f6662; 5 modules of that file joined in this one;
   repeated notations left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/Inf_dist5And4More.v, SHA-256
   60a7fbb15497dbbb9a8229329e6ce9b4688bc654b2246524b92f2ce33f806f14; with the module paths and addresses of this target.
   *)
(* 5 modules, each named after the file that it was; other files name them Inf_dist5And4More.<module>: InfB_dist4,
   InfB_dist5, InfB_dist3, InfB_len1, InfB_len6. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals Tac InitMem StoreFast LiaTuning ZifyLit MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells ABase ABytes BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2ABlobAndU2AStore InfAGlue InfPure_entryAnd3More InfPure_w7 InfPure_w7e InfPure_w7f InfAGlue_w7b.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj
  InfPure_w7hAndUbFit2_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2IfaceAnd2More InfBBase InfBKit InfBTables Inf_uwAnd6More InfB_w7tabAnd3More InfB_w7pull
  InfB_w7distrAndInfB_match1 Inf_w7lenrAnd2More U2BKit U2BKit_p04 InfBTraps InfB_len13S InfB_len2 Inf_len5AndInf_len4
  InfB_len5b InfB_len3 InfB_lenx InfB_lenFS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module InfB_dist4.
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
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f.
Import InfPure_w7hAndUbFit2_data.InfPure_w7h.
Import U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7tabAnd3More.InfB_w7tab16 InfB_w7pull
  InfB_w7distrAndInfB_match1.InfB_w7distr Inf_w7lenrAnd2More.InfB_dist2.
Import StepFAndExecF.StepF.
Import U2BKit U2BKit_p04 InfBTraps.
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
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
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
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.


Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).

  Notation DXS cx ly := (DX_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  Lemma d_fin2 : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits was pad : word)
      (x5 x6 x7 x10 x11 x13 x15 x16 x17 x21 x22 x30 : word) (m : amem) (c1 c2 A4 T6 bk : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits (Z_to_bv 64 bk) was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    0 <= c1 < 4294967296 -> 0 <= c2 < 4294967296 -> 1 <= code_bits c1 <= 15 -> 0 <= code_bits c2 <= 15 -> code_bits c1 + code_bits c2 <= t_bits st ->
    A4 - T6 = t_bits st - code_bits c1 -> 0 <= bk <= 45 ->
    ((16 <= code_op c2 <= 29 /\ 1 <= code_val c2 /\ code_val c2 + 2 ^ (code_op c2 - 16) - 1 <= 32768) \/ Z.land (code_op c2) 64 <> 0) ->
    evtF bsegs RNG POST
      (MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 x7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) x10 x11
               (Z_to_bv 64 c2) x13 (Z_to_bv 64 A4) x15 x16 x17
               (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (c_n cx - t_cin st)) x21 (Z_to_bv 64 2147450880) x22 (Z_to_bv 64 (t_hold st))
               (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (code_bits c2)) (Z_to_bv 64 (Z.shiftr c2 8)) (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (Z.shiftr c1 8)) (Z_to_bv 64 (code_bits c1)) x30 (Z_to_bv 64 T6))
          FR (Z_to_bv 64 0x920cc) fc None m (seg_rom bsegs)).
  Proof.
    intros until bk. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA HC1 HCR HB1 HB2 HBB HAS HBK HTERM.
    pose proof KA as (KD & KB & KL & KLV).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    pose proof (code_op_range c2) as OPR. pose proof (code_val_range c2) as VALR.
    pose proof (cw_land192 c2 ltac:(lia)) as L192. pose proof (cw_mod64 c2 ltac:(lia)) as M64.
    pose proof (cw_land31 c1 ltac:(lia)) as L31. pose proof (cw_shr8_range c1 HC1) as S8R.
    remember (code_bits c1) as rb eqn:ERB.
    set (hb := code_bits c2) in *.
    inf_arm_open.
    pose proof (pow2_le_40 bits ltac:(lia)) as P40.
    pose proof (drop_bound hold bits rb ltac:(lia) ltac:(lia)) as DB1.
    zrung [0x92104].
    eapply (dist_drop2 RNG POST) with (c1 := c1) (c2 := c2) (A4 := A4) (T6 := T6) (H := hold); [clear - HOLD0 P40; lia| exact HC1| exact HCR| rewrite <- ERB; clear - HB1; lia| clear - HAS HBB HB2 HB1 BITS0; lia|].
    rewrite <- ERB.
    replace (A4 - T6) with (bits - rb) by (clear - HAS; lia).
    zrung [0x9211c].
    pose proof (drop_bound (hold / 2 ^ rb) (bits - rb) hb ltac:(lia) ltac:(lia)) as DB.
    pose proof (pow2_le_40 (bits - rb) ltac:(lia)) as P40b.
    pose proof (pow2_le_40 (bits - rb - hb) ltac:(lia)) as P40c.
    destruct (sinv_pull _ _ lf cf cin (hold / 2 ^ rb / 2 ^ hb) (bits - rb - hb) SI ltac:(icx_cbn; lia) ltac:(icx_cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(icx_cbn; lia) ltac:(icx_cbn; lia)) as (SI1 & ME1).
    zs. rewrite L192.
    zrung [0x92150].
    zrung [0x9215c].
    zs. rewrite M64. rewrite (Z.shiftr_div_pow2 (hold / 2 ^ rb) hb) by lia.
    zs.
    zrung [0x92170].
    zs. zbr0 KI.
    -
      zrung [0x8e5ec].
      pose proof (sinv_bad_ofP _ _ lf cf SI1) as SIB.
      pose proof (meas_bad_ofP (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (st_pull (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cin (hold / 2 ^ rb / 2 ^ hb) (bits - rb - hb))) as MEB.
      st_norm SI1. st_norm ME1. unfold bad_ofP in SIB, MEB. st_norm SIB. st_norm MEB. subst mode. change (rank DIST) with 16 in *.
      eapply (KD (IST BAD last flags cin cout (hold / 2 ^ rb / 2 ^ hb) (bits - rb - hb) out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact SIB| clear - ME1 MEB HBB HB1 HB2; unfold meas, Wm in *; icx_cbn; lia| exact ARR| change BAD with 16209; inf_vis_close| inf_hid_close].
    -
      destruct HTERM as [(OP1 & VAL1 & VAL2)|BADOP]; [| exfalso; lia].
      pose proof (op_land15 (code_op c2) OP1) as L15.
      zrung [0x921d4].
      rewrite L15 in *. rewrite (code_word_val c2 HCR) in *.
      set (val := code_val c2) in *. set (op := code_op c2) in *.
      destruct (sinv_to_distext _ _ lf cf val (op - 16) SI1 MODE ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (SI2 & ME2).
      st_norm SI1. st_norm ME1. st_norm SI2. st_norm ME2.
      eapply (HDX (IST DISTEXT last flags cin cout (hold / 2 ^ rb / 2 ^ hb) (bits - rb - hb) out ret len val (op - 16) lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact CTX0| exact PAYR| exact PLEN| reflexivity| exact SI2| exact ARR| change DISTEXT with 16203; inf_vis_close| inf_hid_close| eapply KALL_mono; [| exact KA]; lia].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_dist4.

Module InfB_dist5.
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
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f.
Import InfPure_w7hAndUbFit2_data.InfPure_w7h.
Import U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7tabAnd3More.InfB_w7tab16 InfB_w7pull
  InfB_w7tabAnd3More.InfB_w7dsrc InfB_w7distrAndInfB_match1.InfB_w7distr Inf_w7lenrAnd2More.InfB_dist2 InfB_dist4.
Import StepFAndExecF.StepF.
Import U2BKit U2BKit_p04 InfBTraps.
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
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load_hyp :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] => match goal with HR : ov_read_bytes segs m a n = Some _ |- _ => rewrite HR end
  end; load_post.
Local Ltac solve_load ::= first [ solve_load_hyp | solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint_hyp := lazymatch goal with |- acc_in ?R ?x => match goal with HA : acc_in R x |- _ => exact HA end end.
Local Ltac acc_hint ::= first [ acc_hint_hyp | acc_hint_sh ].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).
  Notation DXS cx ly := (DX_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  Notation SIX val rb op H := (H mod 2 ^ (rb + op) / 2 ^ rb + val).

  Definition D_L2 (cx : ictx) (ly : ilay) (st : ist) (TA c1 A4 T6 T0 T1 T2 T7 : Z) (x10 x12 x23 x26 x30 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 T0) (Z_to_bv 64 T1) (Z_to_bv 64 T2) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            x10 (Z_to_bv 64 (c_q cx + t_cin st)) x12 (Z_to_bv 64 (SIX (code_val c1) (code_bits c1) (code_op c1) (t_hold st))) (Z_to_bv 64 A4) (Z_to_bv 64 TA) (Z_to_bv 64 1) (Z_to_bv 64 T7)
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (c_n cx - t_cin st)) (Z_to_bv 64 (2 ^ (code_bits c1 + code_op c1) - 1)) (Z_to_bv 64 2147450880) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 (t_hold st))
            (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) x23 x26 (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (Z.shiftr c1 8)) (Z_to_bv 64 (code_bits c1)) x30 (Z_to_bv 64 T6))
       FR (Z_to_bv 64 0x91fb0) fc None m (seg_rom bsegs).

  Lemma d_loop2 : forall (N : nat) (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits was pad : word)
      (x10 x12 x23 x26 x30 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (c1 A4 T6 T0 T1 T2 T7 bk : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 (Z_to_bv 64 (code_val c1)) (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits (Z_to_bv 64 bk) was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dist_src (c_p cx) cf TA nd XT NS rd -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    0 <= c1 < 4294967296 -> 1 <= code_bits c1 <= 15 -> 1 <= code_op c1 -> code_op c1 <= 15 - code_bits c1 -> code_val c1 + 2 ^ code_op c1 <= nd -> nd <= 65536 ->
    (forall j, 0 <= j < 2 ^ code_op c1 -> term_ok DISTS (15 - code_bits c1) (rd (code_val c1 + j)) = true) ->
    c_n cx - t_cin st < Z.of_nat N ->
    A4 - T6 = t_bits st - code_bits c1 -> 0 <= A4 <= 40 -> code_bits c1 <= t_bits st -> 0 <= bk <= 45 ->
    T2 + T0 = c_q cx + c_n cx -> T1 + T7 = t_bits st + 8 * (c_n cx - t_cin st) -> 0 <= T0 < 67108864 -> 0 <= T1 < 536870912 -> 0 < T2 < 140737488355328 -> 0 <= T7 <= 64 ->
    evtF bsegs RNG POST (D_L2 cx ly st TA c1 A4 T6 T0 T1 T2 T7 x10 x12 x23 x26 x30 m).
  Proof.
    induction N as [|N IH]; intros until bk; intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA TS XT8 XT0 XTL XTH RXT RTA TAP TAH HC1 RB15 OP1 OP15 VND ND16 SUB HN HAS HA4 HRB HBK HT20 HT17 HT0 HT1 HT2 HT7.
    { exfalso. pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & _). clear - HN CINN. lia. }
    pose proof KA as (KD & KB & KL & KLV).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    pose proof (code_val_range c1) as VALR.
    unfold D_L2.
    remember (code_bits c1) as rb eqn:ERB. remember (code_op c1) as op eqn:EOP. remember (code_val c1) as val eqn:EVAL.
    revert IH. inf_arm_open. intros IH.
    destruct (TS m CODES MI SHS SHDF) as (DT & DT16 & SBT).
    pose proof (pow2_le_40 bits ltac:(lia)) as P40. pose proof (pow2_le_15 (rb + op) ltac:(lia)) as P15. pose proof (pow2_le_15 rb ltac:(lia)) as PRB. pose proof (pow2_le_15 op ltac:(lia)) as POP.
    pose proof (sidx_range rb op hold ltac:(lia) ltac:(lia)) as JR.
    assert (JND : 0 <= SIX val rb op hold < nd) by (clear - JR VND VALR; lia).
    assert (TOK : term_ok InflateState.DISTS (15 - rb) (rd (SIX val rb op hold)) = true) by (replace (SIX val rb op hold) with (val + hold mod 2 ^ (rb + op) / 2 ^ rb) by (clear; lia); apply SUB; exact JR).
    destruct (term_dists _ _ TOK) as (TB & TCASE).
    remember (SIX val rb op hold) as I0 eqn:EI0. apply w7hide_in in EI0.
    destruct (DT I0 JND) as (RDR & RD0 & RD1 & RD2). pose proof (DT16 I0 JND) as RD16.
    set (c2 := rd I0) in *.
    pose proof (tab_sh0 m XT NS (TA + 4 * I0) SBT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as RDS0.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * I0) RXT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as ACS0.
    pose proof (tab_sh0 m XT NS (TA + 4 * I0 + 3) SBT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as RDS3.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * I0 + 3) RXT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as ACS3.
    zs. rewrite shl2. zs.
    zrung [0x91fdc].
    pose proof (code_val_range c2) as VALR2.
    assert (LO2 : 0 <= Z.land c2 65535 < 65536) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by (clear; lia); apply Z.mod_pos_bound; clear; lia).
    zs. cbv beta. rewrite (zx16_small (code_val c2)) by (clear - VALR2; lia).
    zs. cbv beta. rewrite (zx16_small (Z.land c2 65535)) by (clear - LO2; lia).
    eapply (dist_join2 RNG POST) with (c := c2) (rb := rb); [exact RDR| exact RB15|].
    zs. zbr0 KE.
    -
      apply w7hide_out in EI0. subst rb op val.
      eapply (d_fin2 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh
                (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
        with (c1 := c1) (c2 := c2) (A4 := A4) (T6 := T6) (bk := bk);
        [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact HC1| exact RDR
        | exact RB15| clear - TB RB15; lia| clear - KE; gcbn; lia| exact HAS| exact HBK| exact TCASE].
    -
      zs. zbr0 KH.
      +
        assert (CIR : 0 <= cin < n) by (clear - CIN0 CINN KH; lia).
        destruct (pull_facts RNG _ m m D n payload cin UNP MU DJP RD RSD PAYB PAYR PLEN D16 D1 CIR) as (b & RDB & CK & ACP & RDP & ACB & BZR).
        zrung [0x92020].
        zs. zs. zs. rewrite sxb_sval.
        eapply (dist_ck2 RNG POST) with (A := D + cin) (sb := sval b); [clear - D1 CIR DL2; lia| exact CK| intros y].
        zs. zs. cbv beta. rewrite (bz_val payload cin PAYR).
        eapply (dist_six_b1 RNG POST) with (H := hold) (B := bits) (bz := bz payload cin) (rb := rb) (op := op);
          [clear - BITS0; lia| exact HOLD0| exact BZR| exact RB15| exact OP1| clear - OP15; lia|].
        pose proof (pull_bound hold bits (bz payload cin) ltac:(clear - BITS0; lia) HOLD0 BZR) as PB.
        remember (hold + bz payload cin * 2 ^ bits) as H1 eqn:EH1.
        pose proof (sidx_range rb op H1 ltac:(clear - RB15; lia) ltac:(clear - OP1; lia)) as JR1.
        zs.
        eapply (dist_six_b2 RNG POST) with (TA := TA) (J := H1 mod 2 ^ (rb + op) / 2 ^ rb) (val := val);
          [clear - JR1 VALR POP; lia| exact VALR| clear - TAP TAH VND VALR POP; lia|].
        assert (I1R : 0 <= SIX val rb op H1 < 4294967296) by (clear - JR1 VALR POP; lia).
        remember (SIX val rb op H1) as I1 eqn:EI1. apply w7hide_in in EI1.
        zs. zs. zs.
        eapply (dist_six_c RNG POST) with (TA := TA) (idx := I1) (B := bits) (T6 := T6) (HV := n - cin) (NX1 := D + cin + 1);
          [clear - BITS0; lia| exact I1R| clear - TAP TAH VND VALR POP; lia| clear - CIR NR; lia| clear - D1 CIR DL2; lia| clear - HAS HA4 RB15 BITS0; lia|].
        replace (D + cin + 1) with (D + (cin + 1)) in * by (clear; lia). replace (n - cin + -1) with (n - (cin + 1)) by (clear; lia).
        destruct (sinv_pull _ _ lf cf (cin + 1) H1 (bits + 8) SI ltac:(gcbn; clear; lia) ltac:(gcbn; clear - CIR; lia) ltac:(clear - BITS0; lia) ltac:(clear - KE TB RB15; lia)
                    ltac:(clear - PB; lia) ltac:(clear - PB; lia) ltac:(clear - BLE; lia) ltac:(gcbn; clear; lia)) as (SI1 & ME1).
        st_norm SI1. st_norm ME1.
        apply w7hide_out in EI1. subst I1 H1 rb op val.
        eapply (IH (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags (cin + 1) cout (hold + bz payload cin * 2 ^ bits) (bits + 8) out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
          with (TA := TA) (nd := nd) (XT := XT) (NS := NS) (rd := rd) (c1 := c1) (A4 := A4) (T6 := T6 + -8) (T0 := T0) (T1 := T1) (T2 := T2) (T7 := T7) (bk := bk);
          [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI1| exact ARR| inf_vis_close| inf_hid_close| eapply KALL_mono; [| exact KA]; exact ME1
          | exact TS| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
          | exact HC1| exact RB15| exact OP1| exact OP15| exact VND| exact ND16
          | exact SUB
          | gcbn; clear - HN CIR; lia| gcbn; clear - HAS; lia| exact HA4| gcbn; clear - HRB; lia| exact HBK
          | gcbn; exact HT20| gcbn; clear - HT17; lia| exact HT0| exact HT1| exact HT2| exact HT7].
      +
        zrung [0x93758].
        assert (ECI : cin = n) by (clear - KH CINN; lia).
        replace (T1 + T7) with bits by (clear - HT17 ECI; icx_cbn; lia).
        replace (T2 + T0) with (D + cin) in * by (clear - HT20 ECI; icx_cbn; lia).
        replace (Z_to_bv 64 0) with (Z_to_bv 64 (n - cin)) by (f_equal; clear - ECI; lia).
        eapply (KLV (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) ret lf cf wf fo);
          [exact SI| exact ARR| inf_vis_close| inf_hid_close].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_dist5.

Module InfB_dist3.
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
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f.
Import InfPure_w7hAndUbFit2_data.InfPure_w7h.
Import U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7tabAnd3More.InfB_w7tab16 InfB_w7pull
  InfB_w7tabAnd3More.InfB_w7dsrc InfB_w7distrAndInfB_match1.InfB_w7distr Inf_w7lenrAnd2More.InfB_dist2 InfB_dist4
  InfB_dist5.
Import StepFAndExecF.StepF.
Import U2BKit U2BKit_p04 InfBTraps.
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
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load_hyp :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] => match goal with HR : ov_read_bytes segs m a n = Some _ |- _ => rewrite HR end
  end; load_post.
Local Ltac solve_load ::= first [ solve_load_hyp | solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint_hyp := lazymatch goal with |- acc_in ?R ?x => match goal with HA : acc_in R x |- _ => exact HA end end.
Local Ltac acc_hint ::= first [ acc_hint_hyp | acc_hint_sh ].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).
  Notation DXS cx ly := (DX_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  Definition D_E2 (cx : ictx) (ly : ilay) (st : ist) (TA c1 ci H B : Z) (x10 x13 x19 x21 x22 x23 x26 x31 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 (8 * (c_n cx - ci))) (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            x10 (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 c1) x13 (Z_to_bv 64 B) (Z_to_bv 64 TA) (Z_to_bv 64 1) (Z_to_bv 64 B)
            (Z_to_bv 64 (l_Zs ly)) x19 x21 (Z_to_bv 64 2147450880) x22 (Z_to_bv 64 H)
            (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) x23 x26 (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (Z.shiftr c1 8)) (Z_to_bv 64 (code_bits c1)) (Z_to_bv 64 (c_n cx - ci)) x31)
       FR (Z_to_bv 64 0x91f34) fc None m (seg_rom bsegs).

  Lemma d_sub : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits was pad : word)
      (x10 x13 x19 x21 x22 x23 x26 x31 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (c1 ci H B bk : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits (Z_to_bv 64 bk) was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dist_src (c_p cx) cf TA nd XT NS rd -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> code_bits c1 <= B -> B <= 40 -> 0 <= bk <= 45 ->
    0 <= c1 < 4294967296 -> 1 <= code_bits c1 <= 15 -> 1 <= code_op c1 -> code_op c1 <= 15 - code_bits c1 -> code_val c1 + 2 ^ code_op c1 <= nd -> nd <= 65536 ->
    (forall j, 0 <= j < 2 ^ code_op c1 -> term_ok DISTS (15 - code_bits c1) (rd (code_val c1 + j)) = true) ->
    evtF bsegs RNG POST (D_E2 cx ly st TA c1 ci H B x10 x13 x19 x21 x22 x23 x26 x31 m).
  Proof.
    intros until bk. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA TS XT8 XT0 XTL XTH RXT RTA TAP TAH HC HBE HH HRB HB40 HBK HC1 RB15 OP1 OP15 VND ND16 SUB.
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    pose proof (code_val_range c1) as VALR.
    unfold D_E2.
    inf_arm_open.
    pose proof (pow2_le_40 B ltac:(lia)) as P40. pose proof (pow2_le_15 (code_bits c1 + code_op c1) ltac:(lia)) as P15. pose proof (pow2_le_15 (code_bits c1) ltac:(lia)) as PRB. pose proof (pow2_le_15 (code_op c1) ltac:(lia)) as POP.
    pose proof (sidx_range (code_bits c1) (code_op c1) H ltac:(lia) ltac:(lia)) as JR.
    eapply (dist_six_a1 RNG POST) with (c1 := c1) (H := H); [clear - HH P40; lia| exact HC1| exact RB15| exact OP1| clear - OP15; lia|].
    zs.
    eapply (dist_six_a2 RNG POST) with (TA := TA) (J := H mod 2 ^ (code_bits c1 + code_op c1) / 2 ^ code_bits c1) (val := code_val c1) (rb := code_bits c1) (B := B);
      [clear - JR POP; lia| exact VALR| clear - TAP TAH VND VALR POP; lia|].
    zs. zs.
    destruct (sinv_pull _ _ lf cf ci H B SI ltac:(gcbn; clear - HC; lia) ltac:(gcbn; clear - HC; lia) ltac:(clear - HBE BITS0 HC; lia) ltac:(exact HB40) ltac:(clear - HH; lia) ltac:(clear - HH; lia)
                ltac:(clear - HBE BLE HC; lia) ltac:(gcbn; clear - HBE; lia)) as (SI1 & ME1).
    st_norm SI1. st_norm ME1.
    eapply (d_loop2 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (Datatypes.S (Z.to_nat (n - ci)))
              (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags ci cout H B out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
      with (TA := TA) (nd := nd) (XT := XT) (NS := NS) (rd := rd) (c1 := c1) (A4 := B) (T6 := code_bits c1) (T0 := n - ci) (T1 := 8 * (n - ci)) (T2 := D + ci) (T7 := B) (bk := bk);
      [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI1| exact ARR| inf_vis_close| inf_hid_close| eapply KALL_mono; [| exact KA]; exact ME1
      | exact TS| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
      | exact HC1| exact RB15| exact OP1| exact OP15| exact VND| exact ND16| exact SUB
      | gcbn; clear - HC; lia| gcbn; clear; lia| clear - HB40 HBE BITS0 HC; lia| gcbn; exact HRB| exact HBK
      | gcbn; clear; lia| gcbn; clear; lia| clear - HC NR CIN0; lia| clear - HC NR CIN0; lia| clear - D1 HC DL2 CIN0; lia| clear - HB40 HBE BITS0 HC; lia].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Definition D_E1 (cx : ictx) (ly : ilay) (st : ist) (TA c1 ci H B : Z) (x10 x13 x19 x21 x22 x23 x26 x31 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 (8 * (c_n cx - ci))) (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            x10 (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 c1) x13 (Z_to_bv 64 B) (Z_to_bv 64 TA) (Z_to_bv 64 1) (Z_to_bv 64 B)
            (Z_to_bv 64 (l_Zs ly)) x19 x21 (Z_to_bv 64 2147450880) x22 (Z_to_bv 64 H)
            (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) x23 x26 (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (Z.shiftr c1 8)) (Z_to_bv 64 (code_bits c1)) (Z_to_bv 64 (c_n cx - ci)) x31)
       FR (Z_to_bv 64 0x91f28) fc None m (seg_rom bsegs).

  Lemma d_root : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits was pad : word)
      (x10 x13 x19 x21 x22 x23 x26 x31 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (c1 ci H B bk : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits (Z_to_bv 64 bk) was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dist_src (c_p cx) cf TA nd XT NS rd -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> code_bits c1 <= B -> B <= 40 -> 0 <= bk <= 45 ->
    0 <= c1 < 4294967296 -> 1 <= t_db st <= 15 -> root_ok DISTS rd (t_db st) nd c1 = true -> nd <= 65536 ->
    evtF bsegs RNG POST (D_E1 cx ly st TA c1 ci H B x10 x13 x19 x21 x22 x23 x26 x31 m).
  Proof.
    intros until bk. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA TS XT8 XT0 XTL XTH RXT RTA TAP TAH HC HBE HH HRB HB40 HBK HC1 DB15 ROK ND16.
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    pose proof (code_op_range c1) as OPR.
    unfold D_E1.
    inf_arm_open.
    zs. rewrite ?(Z.mod_small c1 18446744073709551616) by (clear - HC1; lia). change (Z.land c1 255) with (code_op c1).
    zs. zs. zbr0 KOP.
    -
      destruct (root_term_or_link DISTS rd db nd c1 ltac:(clear - DB15; lia) ROK) as [(TERM & _)|(LINK & _)]; [| exfalso; clear - LINK KOP; lia].
      destruct (term_dists _ _ TERM) as (TB & TCASE).
      zrung [0x9211c].
      destruct (sinv_pull _ _ lf cf ci H B SI ltac:(gcbn; clear - HC; lia) ltac:(gcbn; clear - HC; lia) ltac:(clear - HBE BITS0 HC; lia) ltac:(exact HB40) ltac:(clear - HH; lia) ltac:(clear - HH; lia)
                  ltac:(clear - HBE BLE HC; lia) ltac:(gcbn; clear - HBE; lia)) as (SI1 & ME1).
      st_norm SI1. st_norm ME1.
      eapply (d_term AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh
                (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags ci cout H B out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
        with (c := c1) (bk := bk);
        [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI1| exact ARR| inf_vis_close| inf_hid_close| eapply KALL_mono; [| exact KA]; exact ME1
        | exact HC1| gcbn; clear - TB HRB; lia| clear - TB DB15; lia| clear - HBK; lia| exact TCASE].
    -
      destruct (root_term_or_link DISTS rd db nd c1 ltac:(clear - DB15; lia) ROK) as [(TERM & _)|(LINK & EB & OPL & VLO & VHI & SUBJ)].
      + exfalso. destruct (term_dists _ _ TERM) as (_ & [(O1 & _)|O64]); [clear - O1 KOP; lia|].
        apply O64. clear - KOP OPR. assert (C : 0 <= code_op c1 <= 15) by lia. revert C. generalize (code_op c1). intros op C. zcases op 0 15; reflexivity.
      + eapply (d_sub (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
          with (TA := TA) (nd := nd) (XT := XT) (NS := NS) (rd := rd) (c1 := c1) (ci := ci) (H := H) (B := B) (bk := bk);
          [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
          | exact TS| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
          | gcbn; exact HC| gcbn; exact HBE| exact HH| exact HRB| exact HB40| exact HBK
          | exact HC1| clear - EB DB15; lia| clear - LINK; lia| clear - OPL EB; lia| exact VHI| exact ND16
          | intros j Hj; rewrite EB; exact (proj1 (SUBJ j Hj))].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_dist3.

Module InfB_len1.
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
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f.
Import InfPure_w7hAndUbFit2_data.InfPure_w7h.
Import U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7tabAnd3More.InfB_w7tab16 InfB_w7pull
  InfB_w7tabAnd3More.InfB_w7ltab Inf_w7lenrAnd2More.InfB_w7lenr InfB_len13S.
Import StepFAndExecF.StepF.
Import U2BKit U2BKit_p04 InfBTraps.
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
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load_hyp :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] => match goal with HR : ov_read_bytes segs m a n = Some _ |- _ => rewrite HR end
  end; load_post.
Local Ltac solve_load ::= first [ solve_load_hyp | solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint_hyp := lazymatch goal with |- acc_in ?R ?x => match goal with HA : acc_in R x |- _ => exact HA end end.
Local Ltac acc_hint ::= first [ acc_hint_hyp | acc_hint_sh ].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.

Section CANSEC1. Context {rc : runConstT}.
Section R.
  Variables (RNG : footprint) (POST : machine_state -> Prop).
  Lemma len_pull1 : forall (x1 x2 x3 x4 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (H B bz : Z),
    0 <= B <= 40 -> 0 <= H < 2 ^ B -> 0 <= bz < 256 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 B) x6 x7 x8 x9 (Z_to_bv 64 (Z.shiftl bz (B mod 64))) x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 (Z_to_bv 64 (H + bz * 2 ^ B)) x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91a34) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 B) x6 x7 x8 x9 (Z_to_bv 64 bz) x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91a2c) fc None m (seg_rom bsegs)).
  Proof.
    intros until bz. intros BR HH BZ K.
    pose proof (pow2_le_40 B ltac:(lia)) as P40.
    pose proof (pull_bound H B bz ltac:(lia) ltac:(lia) BZ) as PB.
    pose proof (Z.pow_le_mono_r 2 (B + 8) 48 ltac:(lia) ltac:(lia)) as P48. change (2 ^ 48) with 281474976710656 in P48.
    zs. zs.
    rewrite (pull_hold H bz B) by lia.
    exact K.
  Qed.
End R.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).

  Lemma l_loop1 : forall (N : nat) (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x10 x13 x23 x26 x29 x30 : word) (m : amem) (k : ltk) (nd : Z) (ci H B : Z),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = LEN -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    lt_ok k nd -> tab_ok LENS (lt_rd cf k) (t_lb st) nd = true -> nd <= 65536 ->
    (forall ci' H' B' x10' x13' x23' x26', t_cin st <= ci' <= c_n cx -> B' = t_bits st + 8 * (ci' - t_cin st) -> 0 <= H' < 2 ^ B' ->
       code_bits (lt_rd cf k (H' mod 2 ^ t_lb st)) <= B' -> B' <= 40 ->
       evtF bsegs RNG POST (L_E1 gp tp FR fc cx ly st k (lt_rd cf k (H' mod 2 ^ t_lb st)) ci' H' B' x10' x13' x23' x26' m)) ->
    c_n cx - ci < Z.of_nat N ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> B <= 40 ->
    evtF bsegs RNG POST (L_L1 gp tp FR fc cx ly st k ci H B x10 x13 x23 x26 x29 x30 m).
  Proof.
    induction N as [|N IH]; intros until B; intros CTX PAYR PLEN MODE SI ARR VIS HID KA LOK TOK ND16 KE1 HN HC HBE HH HB40; [exfalso; clear - HN HC; lia|].
    pose proof KA as (KD & KB & KL & KLV).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    destruct (tab_ok_root _ _ _ _ TOK) as (LB15 & NDR & ROOT).
    unfold L_L1. unfold L_E1 in KE1.
    revert IH KE1. inf_arm_open. intros IH KE1.
    destruct (lt_facts RNG m S cf k nd LOK CODES RN MI SHS SHLF S8 RS RSS RI RISH SB) as (DT & DT16 & SBT & XT8 & XT0 & XTL & XTH & RXT & RTA & TAP & TAH).
    set (TA := lt_TA S k) in *. set (rd := lt_rd cf k) in *. set (XT := lt_XT S k) in *. set (NS := lt_NS k) in *.
    pose proof (pow2_le_15 lb ltac:(clear - LB15; lia)) as P15. pose proof (pow2_le_40 B ltac:(clear - HB40 HBE BITS0 HC; lia)) as P40.
    assert (IDX : 0 <= H mod 2 ^ lb < 2 ^ lb) by (apply mod_pow2_bound; clear - LB15; lia).
    pose proof (ROOT _ IDX) as ROK.
    assert (CBE : 1 <= code_bits (rd (H mod 2 ^ lb)) <= 15).
    { destruct (root_term_or_link InflateState.LENS rd lb nd _ ltac:(clear - LB15; lia) ROK) as [(TERM & _)|(_ & EB & _)].
      - pose proof (term_ok_bits _ _ _ TERM) as TBB. clear - TBB LB15. lia.
      - clear - EB LB15. lia. }
    assert (JND : 0 <= H mod 2 ^ lb < nd) by (clear - IDX NDR; lia).
    remember (H mod 2 ^ lb) as I0 eqn:EI0. apply w7hide_in in EI0.
    destruct (DT I0 JND) as (RDR & RD0 & RD1 & RD2). pose proof (DT16 I0 JND) as RD16.
    set (c1 := rd I0) in *.
    pose proof (tab_sh0 m XT NS (TA + 4 * I0) SBT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as RDS0.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * I0) RXT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as ACS0.
    pose proof (tab_sh0 m XT NS (TA + 4 * I0 + 3) SBT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as RDS3.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * I0 + 3) RXT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as ACS3.
    zs. rewrite shl2. zs.
    zrung [0x919d8].
    pose proof (code_val_range c1) as VALR1.
    assert (LO1 : 0 <= Z.land c1 65535 < 65536) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by (clear; lia); apply Z.mod_pos_bound; clear; lia).
    zs. cbv beta. rewrite (zx16_small (code_val c1)) by (clear - VALR1; lia).
    zs. cbv beta. rewrite (zx16_small (Z.land c1 65535)) by (clear - LO1; lia).
    eapply (len_join1 RNG POST) with (c := c1); [exact RDR|].
    zs. zbr0 KE.
    -
      apply w7hide_out in EI0. subst c1. subst I0.
      eapply (KE1 ci H B); [gcbn; exact HC| gcbn; exact HBE| exact HH| gcbn; clear - KE; lia| exact HB40].
    -
      zs. zbr0 KH.
      +
        assert (CIR : 0 <= ci < n) by (clear - CIN0 HC KH; lia).
        destruct (pull_facts RNG _ m m D n payload ci UNP MU DJP RD RSD PAYB PAYR PLEN D16 D1 CIR) as (b & RDB & CK & ACP & RDP & ACB & BZR).
        zrung [0x91a18].
        zs. zs. zs. rewrite sxb_sval.
        eapply (len_ck1 RNG POST) with (A := D + ci) (sb := sval b); [clear - D1 CIR DL2; lia| exact CK| intros y].
        zs. cbv beta. rewrite (bz_val payload ci PAYR).
        eapply (len_pull1 RNG POST) with (H := H) (B := B) (bz := bz payload ci); [clear - HB40 HBE BITS0 HC; lia| exact HH| exact BZR|].
        pose proof (pull_bound H B (bz payload ci) ltac:(clear - HB40 HBE BITS0 HC; lia) HH BZR) as PB.
        remember (H + bz payload ci * 2 ^ B) as H1 eqn:EH1.
        pose proof (Z.pow_le_mono_r 2 (B + 8) 48 ltac:(clear; lia) ltac:(clear - HB40; lia)) as P48. change (2 ^ 48) with 281474976710656 in P48.
        eapply (len_root_b RNG POST) with (TA := TA) (lb := lb) (H := H1) (NX := D + ci) (B := B) (T1 := n - ci) (T2 := 8 * (n - ci)) (HV := n - ci);
          [clear - PB P48; lia| exact LB15| clear - TAP TAH NDR P15; lia| clear - D1 CIR DL2; lia| clear - HB40 HBE BITS0 HC; lia
          | clear - CIR NR; lia| clear - CIR NR; lia| clear - CIR NR; lia|].
        replace (D + ci + 1) with (D + (ci + 1)) by (clear; lia). replace (n - ci + -1) with (n - (ci + 1)) by (clear; lia).
        replace (8 * (n - ci) + -8) with (8 * (n - (ci + 1))) by (clear; lia).
        apply w7hide_out in EI0. subst H1.
        eapply (IH (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
          with (k := k) (nd := nd) (ci := ci + 1) (H := H + bz payload ci * 2 ^ B) (B := B + 8);
          [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
          | exact LOK| exact TOK| exact ND16| exact KE1
          | gcbn; clear - HN CIR; lia| gcbn; clear - HC CIR; lia| gcbn; clear - HBE; lia| exact PB| clear - KE CBE EI0; subst c1 I0; lia].
      +
        zrung [0x93750].
        assert (ECI : ci = n) by (clear - KH HC; lia).
        replace ((n - cin) ≪ 3 + bits) with B by (rewrite Z.shiftl_mul_pow2 by (clear; lia); clear - HBE ECI; lia).
        replace (D + cin + (n - cin) mod 4294967296) with (D + n) in * by (rewrite Z.mod_small by (clear - CIN0 CINN NR; lia); clear; lia).
        destruct (sinv_pull _ _ lf cf n H B SI ltac:(gcbn; clear - CINN; lia) ltac:(gcbn; clear; lia) ltac:(clear - HBE BITS0 HC; lia) ltac:(exact HB40) ltac:(clear - HH; lia) ltac:(clear - HH; lia)
                    ltac:(clear - HBE BLE HC ECI; lia) ltac:(gcbn; clear - HBE ECI; lia)) as (SI1 & _).
        st_norm SI1.
        eapply (KL (IST mode last flags n cout H B out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
          [exact SI1| exact ARR| reflexivity| inf_vis_close| inf_hid_close].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_len1.

Module InfB_len6.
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
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f.
Import InfPure_w7hAndUbFit2_data.InfPure_w7h.
Import U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7tabAnd3More.InfB_w7tab16 InfB_w7pull
  InfB_w7tabAnd3More.InfB_w7ltab Inf_w7lenrAnd2More.InfB_w7lenr InfB_len13S InfB_len2 Inf_len5AndInf_len4.InfB_len4
  Inf_len5AndInf_len4.InfB_len5 InfB_len5b InfB_len3 InfB_len1 InfB_lenx InfB_lenFS.
Import StepFAndExecF.StepF.
Import U2BKit U2BKit_p04 InfBTraps.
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
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load_hyp :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] => match goal with HR : ov_read_bytes segs m a n = Some _ |- _ => rewrite HR end
  end; load_post.
Local Ltac solve_load ::= first [ solve_load_hyp | solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint_hyp := lazymatch goal with |- acc_in ?R ?x => match goal with HA : acc_in R x |- _ => exact HA end end.
Local Ltac acc_hint ::= first [ acc_hint_hyp | acc_hint_sh ].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).
  Notation LXB cx ly := (LXB_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).
  Notation LXZ cx ly := (LXZ_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  Notation GARM cx ly Lb X := (garm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).
  Notation LFAST cx ly := (LFAST_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  Lemma len_slow_k : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x6 x7 x10 x11 x12 x13 x14 x16 x19 x21 x22 x23 x26 x28 x29 x30 x31 : word) (m : amem) (k : ltk) (nd : Z),
    LXB cx ly -> LXZ cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = LEN -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    lt_ok k nd -> cp_addrA (c_p cx) (t_lc st) = lt_TA (c_p cx) k -> tab_ok LENS (lt_rd cf k) (t_lb st) nd = true -> nd <= 65536 ->
    evtF bsegs RNG POST (GARM_MS cx ly gp tp FR fc 0x918e8 st x6 x7 x10 x11 x12 x13 x14 x16 x19 x21 x22 x23 x26 x28 x29 x30 x31 m).
  Proof.
    intros until nd. intros HLXB HLXZ CTX PAYR PLEN MODE SI ARR VIS HID KA LOK ETA TOK ND16.
    destruct (tab_ok_root _ _ _ _ TOK) as (LB15 & NDR & ROOT).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    pose proof (proj1 SI) as RN1. unfold IDefs.RNG in RN1.
    assert (CFR : forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) by (repeat (destruct RN1 as [_ RN1]); exact RN1). clear RN1.
    unfold GARM_MS.
    inf_arm_open.
    destruct (lt_facts RNG m S cf k nd LOK CODES CFR MI SHS SHLF S8 RS RSS RI RISH SB) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & TAP & TAH).
    rewrite ETA in SSC.
    remember (lt_TA S k) as TA eqn:ETA'.
    zrung [0x91944].
    zs. rewrite (zx32_small lb) by (clear - LB15; lia).
    zrung [0x91954].
    pose proof (pow2_le_40 bits ltac:(clear - BITS0; lia)) as P40. pose proof (pow2_le_15 lb ltac:(clear - LB15; lia)) as P15.
    eapply (len_root_a RNG POST) with (H := hold) (lb := lb) (TA := TA); [clear - HOLD0 P40; lia| exact LB15| clear - TAP TAH NDR P15; lia|].
    eapply (len_prep RNG POST) with (B := bits) (HV := n - cin); [clear - BITS0; lia| clear - CIN0 CINN NR; lia|].
    zrung [0x919ac].
    subst TA.
    repeat match goal with HS : rw_cells _ _ _ _ |- _ => rewrite <- ETA in HS end.
    eapply (l_loop1 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (Datatypes.S (Z.to_nat (n - cin)))
              (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
      with (k := k) (nd := nd) (ci := cin) (H := hold) (B := bits);
      [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close| inf_hid_close| exact KA| exact LOK| exact TOK| exact ND16
      | | gcbn; clear - CIN0 CINN; lia| gcbn; clear - CIN0 CINN; lia| gcbn; clear; lia| exact HOLD0| clear - BITS0; lia].
    intros ci' H' B' x10' x13' x23' x26' HC' HBE' HH' HEB' HB40'.
    eapply (l_root AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh
              (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
      with (k := k) (nd := nd) (ci := ci') (H := H') (B := B');
      [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close| inf_hid_close| exact KA| exact LOK| exact TOK| exact ND16
      | exact HC'| exact HBE'| exact HH'| exact HEB'| exact HB40'].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Lemma len_slow : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x6 x7 x10 x11 x12 x13 x14 x16 x19 x21 x22 x23 x26 x28 x29 x30 x31 : word) (m : amem),
    LXB cx ly -> LXZ cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = LEN -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    evtF bsegs RNG POST (GARM_MS cx ly gp tp FR fc 0x918e8 st x6 x7 x10 x11 x12 x13 x14 x16 x19 x21 x22 x23 x26 x28 x29 x30 x31 m).
  Proof.
    intros until m. intros HLXB HLXZ CTX PAYR PLEN MODE SI ARR VIS HID KA.
    assert (LIVE : codes_liveP (t_mode st)) by (rewrite MODE; exact codes_live_LEN).
    destruct (sinv_tabs_cases _ _ _ _ SI LIVE) as [(o & ELC & EDC & LB15 & DB15 & O0 & ONX & NX & TL & TD)|(ELC & EDC & ELB & EDB & TL & TD)].
    -
      eapply (len_slow_k cx ly st lf cf wf fo) with (k := LTDyn 0) (nd := o);
        [exact HLXB| exact HLXZ| exact CTX| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VIS| exact HID| exact KA
        | cbn [lt_ok]; clear - O0 ONX NX; lia| rewrite ELC; reflexivity| exact TL| clear - ONX NX; lia].
    -
      eapply (len_slow_k cx ly st lf cf wf fo) with (k := LTFix) (nd := 512);
        [exact HLXB| exact HLXZ| exact CTX| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VIS| exact HID| exact KA
        | reflexivity| rewrite ELC; reflexivity| rewrite ELB; exact TL| clear; lia].
  Qed.

  Theorem len_garm : forall cx ly, GARM cx ly 0x91d9c DIST -> LFAST cx ly -> GARM cx ly 0x9174c LEN.
  Proof.
    intros cx ly HDIST HFAST.
    assert (HLXB : LXB cx ly) by (unfold LXB_STMT; intros; eapply (lenx_body AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly); eassumption).
    assert (HLXZ : LXZ cx ly) by (unfold LXZ_STMT; intros; eapply (lenx_zero AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly); eassumption).
    unfold garm_stmtA. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    unfold GARM_MS.
    inf_arm_open.
    zs. zs. zbr0 K6.
    - eapply (len_slow (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA].
    - zs. zs. zs. zbr0 K258.
      + eapply (len_slow (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
          [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA].
      + (* 1.4's third test, bits > 7 -> the slow path. LFAST_STMT keeps its statement (no bits premise is needed by InfB_lenF). *)
        zs. zs. zbr0 K7.
        * eapply (len_slow (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
            [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA].
        * eapply (HFAST (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
            [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| clear - K6; gcbn; lia| clear - K258; gcbn; lia].
  Qed.
End S.
End CANSEC1.
End InfB_len6.
