(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_dist2.v, SHA-256
   e37a4d07ea97684f965b31f8a643f3e9a25bbed897c26bdfdebe5538ef9c0052 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7distr.v, SHA-256
   752bfe1c27e7a57bbb3b5b7b5ea4f95fa1268edfb35046c4486ec6a10445ea33 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7lenr.v, SHA-256
   fb66df9cb1811e61c6b4115af107efd856f1da040ce8fe153e2c47190af01072 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_len_.v, SHA-256
   359166de2b240d3fdff1c1d9e8ba835570f4041c9edf14acd68ef1d9cab0dd93 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_match1.v, SHA-256
   2ca30592ec8789c746ef07116ee2342b332e8e260acc740310290f292abb4e0a; 5 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7distrAnd4More.v,
   SHA-256 d694987c95cd3cba8815effcf4c66a854c35c4fc3ca30cfd728800fffc102df5; 3 modules of that file joined in this one;
   repeated notations left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/Inf_w7lenrAnd2More.v,
   SHA-256 79b6acf7e7d55002f9ba225980e4946bf5875677269400d11ba32929db4d6615; with the module paths and addresses of this
   target. *)
(* 3 modules, each named after the file that it was; other files name them Inf_w7lenrAnd2More.<module>: InfB_dist2,
   InfB_w7lenr, InfB_len_. *)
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
  U2GlueAndU2Client U2IfaceAnd2More InfBBase InfBKit InfBTables Inf_uwAnd6More InfB_w7tabAnd3More InfB_w7pull U2BKit
  U2BKit_p04 InfBTraps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module InfB_dist2.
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
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7tabAnd3More.InfB_w7tab16 InfB_w7pull.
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

  Definition DX_STMT (cx : ictx) (ly : ilay) : Prop :=
    forall (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x6 x7 x10 x11 x13 x14 x15 x16 x19 x21 x22 x23 x26 x28 x29 x30 x31 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DISTEXT -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    evtF bsegs RNG POST
      (MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (t_bits st)) x6 x7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) x10 x11
               (Z_to_bv 64 (t_extra st)) x13 x14 x15 x16 (Z_to_bv 64 (c_n cx - t_cin st))
               (Z_to_bv 64 (l_Zs ly)) x19 x21 (Z_to_bv 64 2147450880) x22 (Z_to_bv 64 (t_hold st))
               (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) x23 x26 (Z_to_bv 64 (l_F0 ly)) x28 x29 x30 x31)
          FR (Z_to_bv 64 0x921d4) fc None m (seg_rom bsegs)).

  Lemma d_term : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits was pad : word)
      (x5 x6 x7 x10 x11 x15 x16 x17 x21 x22 x28 x29 x30 x31 : word) (m : amem) (c bk : Z),
    DX_STMT cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits (Z_to_bv 64 bk) was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    0 <= c < 4294967296 -> 0 <= code_bits c <= t_bits st -> code_bits c <= 15 -> 0 <= bk <= 64 ->
    ((16 <= code_op c <= 29 /\ 1 <= code_val c /\ code_val c + 2 ^ (code_op c - 16) - 1 <= 32768) \/ Z.land (code_op c) 64 <> 0) ->
    evtF bsegs RNG POST
      (MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 x7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) x10 x11
               (Z_to_bv 64 c) (Z_to_bv 64 (code_op c)) (Z_to_bv 64 (t_bits st)) x15 x16 x17
               (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (c_n cx - t_cin st)) x21 (Z_to_bv 64 2147450880) x22 (Z_to_bv 64 (t_hold st))
               (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (code_bits c)) (Z_to_bv 64 (Z.shiftr c 8)) (Z_to_bv 64 (l_F0 ly)) x28 x29 x30 x31)
          FR (Z_to_bv 64 0x9211c) fc None m (seg_rom bsegs)).
  Proof.
    intros until bk. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA HCR HHB HB15 HBK HTERM.
    pose proof KA as (KD & KB & KL & KLV).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    pose proof (code_op_range c) as OPR. pose proof (code_val_range c) as VALR.
    pose proof (cw_land192 c ltac:(lia)) as L192. pose proof (cw_mod64 c ltac:(lia)) as M64.
    set (hb := code_bits c) in *.
    inf_arm_open.
    pose proof (pow2_le_40 bits ltac:(lia)) as P40.
    pose proof (drop_bound hold bits hb ltac:(lia) ltac:(lia)) as DB.
    destruct (sinv_pull _ _ lf cf cin (hold / 2 ^ hb) (bits - hb) SI ltac:(icx_cbn; lia) ltac:(icx_cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(icx_cbn; lia) ltac:(icx_cbn; lia)) as (SI1 & ME1).
    zs. rewrite L192.
    zrung [0x92150].
    zrung [0x9215c].
    zs. rewrite M64. rewrite (Z.shiftr_div_pow2 hold hb) by lia.
    zs.
    zrung [0x92170].
    zs. zbr0 KI.
    -
      zrung [0x8e5ec].
      pose proof (sinv_bad_ofP _ _ lf cf SI1) as SIB.
      pose proof (meas_bad_ofP (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (st_pull (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cin (hold / 2 ^ hb) (bits - hb))) as MEB.
      st_norm SI1. st_norm ME1. unfold bad_ofP in SIB, MEB. st_norm SIB. st_norm MEB. subst mode. change (rank DIST) with 16 in *.
      eapply (KD (IST BAD last flags cin cout (hold / 2 ^ hb) (bits - hb) out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact SIB| clear - ME1 MEB HHB; unfold meas, Wm in *; icx_cbn; lia| exact ARR| change BAD with 16209; inf_vis_close| inf_hid_close].
    -
      destruct HTERM as [(OP1 & VAL1 & VAL2)|BADOP]; [| exfalso; lia].
      pose proof (op_land15 (code_op c) OP1) as L15.
      zrung [0x921d4].
      rewrite L15 in *. rewrite (code_word_val c HCR) in *.
      set (val := code_val c) in *. set (op := code_op c) in *.
      destruct (sinv_to_distext _ _ lf cf val (op - 16) SI1 MODE ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (SI2 & ME2).
      st_norm SI1. st_norm ME1. st_norm SI2. st_norm ME2.
      eapply (HDX (IST DISTEXT last flags cin cout (hold / 2 ^ hb) (bits - hb) out ret len val (op - 16) lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact CTX0| exact PAYR| exact PLEN| reflexivity| exact SI2| exact ARR| change DISTEXT with 16203; inf_vis_close| inf_hid_close| eapply KALL_mono; [| exact KA]; lia].
    (* v24 is a vestige binder of KDISP / DX_STMT at 1.4 (InfBBase's inf_locals no longer holds it) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_dist2.

Module InfB_w7lenr.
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
  InfPure_entryAnd3More.InfPure InfPure_w7 U2AArrAnd3More.InfAGlue_w7.
Import InfPure_entryAnd3More.InfPure_w7d.
Import InfPure_w7hAndUbFit2_data.InfPure_w7h.
Import InfAGlue_w7b.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7tabAnd3More.InfB_w7tab16.
Import StepFAndExecF.StepF.
Import U2BKit U2BKit_p04 InfBTraps.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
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

Lemma swrap32_submod : forall a b, -2147483648 <= a - b < 2147483648 ->
  bv_swrap 32 (a mod 18446744073709551616 - b mod 18446744073709551616) = a - b.
Proof.
  intros a b Hab. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variables (RNG : footprint) (POST : machine_state -> Prop).

  Lemma len_root_a : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA lb H : Z),
    0 <= H < 18446744073709551616 -> 1 <= lb <= 15 -> 0 < TA < 140737488355328 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (4 * (H mod 2 ^ lb) + TA)) (Z_to_bv 64 (H mod 2 ^ lb)) x13 x14 x15 (Z_to_bv 64 TA) (Z_to_bv 64 1) x18 (Z_to_bv 64 (2 ^ lb - 1)) x21 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91988) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 lb) x12 x13 x14 x15 (Z_to_bv 64 TA) x17 x18 x19 x21 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91954) fc None m (seg_rom bsegs)).
  Proof.
    intros until H. intros HH LB TAR K.
    pose proof (pow2_le_15 lb ltac:(lia)) as P15. pose proof (mod_pow2_bound H lb ltac:(lia)) as MR.
    zs. zs. zs.
    rewrite (mask_sllw lb) by lia.
    zs. rewrite (root_idx H lb) by lia.
    zs. rewrite shl2.
    zs.
    zrung [0x91988].
    exact K.
  Qed.

  Lemma len_root_b : forall (x1 x2 x3 x4 x8 x9 x10 x11 x12 x14 x18 x20 x21 x22 x23 x25 x26 x27 x29 x30 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA lb H NX B T1 T2 HV : Z),
    0 <= H < 18446744073709551616 -> 1 <= lb <= 15 -> 0 < TA < 140737488355328 ->
    0 < NX < 140737488355328 -> 0 <= B <= 40 -> 1 <= HV < 67108864 -> 1 <= T1 < 67108864 -> 8 <= T2 < 536870912 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (B + 8)) (Z_to_bv 64 (T1 + -1)) (Z_to_bv 64 (T2 + -8)) x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (NX + 1)) (Z_to_bv 64 (H mod 2 ^ lb)) (Z_to_bv 64 (NX + 1)) x14 (Z_to_bv 64 (B + 8)) (Z_to_bv 64 TA) (Z_to_bv 64 1) x18 (Z_to_bv 64 (2 ^ lb - 1)) x21 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 (Z_to_bv 64 (NX + 1)) x29 x30 (Z_to_bv 64 (HV + -1))) FR (Z_to_bv 64 0x919ac) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 B) (Z_to_bv 64 T1) (Z_to_bv 64 T2) x8 x9 x10 x11 x12 (Z_to_bv 64 (NX + 1)) x14 (Z_to_bv 64 B) (Z_to_bv 64 TA) (Z_to_bv 64 1) x18 (Z_to_bv 64 (2 ^ lb - 1)) x21 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 (Z_to_bv 64 NX) x29 x30 (Z_to_bv 64 HV)) FR (Z_to_bv 64 0x91a34) fc None m (seg_rom bsegs)).
  Proof.
    intros until HV. intros HH LB TAR NXR BR HVR T1R T2R K.
    pose proof (pow2_le_15 lb ltac:(lia)) as P15. pose proof (mod_pow2_bound H lb ltac:(lia)) as MR.
    zs. rewrite (root_idx H lb) by lia.
    zs. rewrite shl2.
    zs.
    zrung [0x919ac].
    exact K.
  Qed.

  Lemma len_drop2 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (c1 A5 S6 H : Z),
    0 <= H < 18446744073709551616 -> 0 <= c1 < 4294967296 -> 0 <= code_bits c1 <= 15 -> 0 <= A5 - S6 <= 64 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (code_bits c1)) x11 x12 x13 x14 (Z_to_bv 64 (A5 - S6)) x16 x17 x18 x19 x21 x25 (Z_to_bv 64 S6) (Z_to_bv 64 (H / 2 ^ code_bits c1)) x20 x23 x26 x27 x28 (Z_to_bv 64 (Z.shiftr c1 8)) x30 x31) FR (Z_to_bv 64 0x91c54) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 A5) x16 x17 x18 x19 x21 x25 (Z_to_bv 64 S6) (Z_to_bv 64 H) x20 x23 x26 x27 x28 (Z_to_bv 64 (Z.shiftr c1 8)) x30 x31) FR (Z_to_bv 64 0x91c48) fc None m (seg_rom bsegs)).
  Proof.
    intros until H. intros HH C1R RB AS K.
    pose proof (cw_land31 c1 RB) as L31. pose proof (cw_shr8_range c1 C1R) as S8R.
    zs. rewrite (swrap32_submod A5 S6) by lia.
    zs. rewrite ?(Z.mod_small (Z.shiftr c1 8)) by lia. rewrite L31.
    zs. rewrite (srl_div H (code_bits c1)) by lia.
    exact K.
  Qed.

  Lemma len_six_a : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA c1 H : Z),
    0 <= H < 18446744073709551616 -> 0 <= c1 < 4294967296 -> 1 <= code_bits c1 <= 15 -> 1 <= code_op c1 -> code_bits c1 + code_op c1 <= 15 -> 0 < TA < 140737488355328 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 (Z_to_bv 64 (4 * (H mod 2 ^ (code_bits c1 + code_op c1) / 2 ^ code_bits c1 + code_val c1) + TA))
                                 (Z_to_bv 64 (H mod 2 ^ (code_bits c1 + code_op c1) / 2 ^ code_bits c1 + code_val c1)) x14 x15 (Z_to_bv 64 TA) (Z_to_bv 64 1) x18 (Z_to_bv 64 (code_val c1)) (Z_to_bv 64 (2 ^ (code_bits c1 + code_op c1) - 1))
                                 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 x28 x29 (Z_to_bv 64 (code_bits c1)) x31) FR (Z_to_bv 64 0x91b10) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 c1) x13 x14 x15 (Z_to_bv 64 TA) (Z_to_bv 64 1) x18 x19 x21 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 x28 x29 (Z_to_bv 64 (code_bits c1)) x31) FR (Z_to_bv 64 0x91aa8) fc None m (seg_rom bsegs)).
  Proof.
    intros until H. intros HH C1R RB OP1 OP15 TAR K.
    pose proof (cw_landE000 c1 ltac:(lia)) as LE0. pose proof (code_val_range c1) as VALR.
    set (rb := code_bits c1) in *. set (op := code_op c1) in *.
    pose proof (pow2_le_15 (rb + op) ltac:(lia)) as P15. pose proof (pow2_le_15 rb ltac:(lia)) as PRB. pose proof (pow2_le_15 op ltac:(lia)) as POP.
    pose proof (mod_pow2_bound H (rb + op) ltac:(lia)) as MR. pose proof (sidx_range rb op H ltac:(lia) ltac:(lia)) as JR.
    zs. zs. rewrite LE0.
    zrung [0x91abc]. change (Z.land c1 255) with op.
    zrung [0x91acc].
    zs. rewrite (code_word_val c1 C1R). set (val := code_val c1) in *.
    zs. zs. zs.
    rewrite (mask_sllw (rb + op)) by lia.
    zs. rewrite (U2AArrAnd3More.InfAGlue_w7.land_mask_mod H (rb + op)) by lia.
    zs. rewrite (srlw_wrap_small (H mod 2 ^ (rb + op)) rb) by lia.
    zs. zs. zs. rewrite (zext32_shift30 (H mod 2 ^ (rb + op) / 2 ^ rb + val)) by lia.
    zrung [0x91b10].
    rewrite (Z.mod_small (H mod 2 ^ (rb + op) / 2 ^ rb + val)) by lia.
    exact K.
  Qed.

  Lemma len_six_b : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x18 x20 x22 x25 x26 x27 x28 x29 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA rb op val H B bz : Z),
    0 <= B <= 40 -> 0 <= H < 2 ^ B -> 0 <= bz < 256 -> 1 <= rb <= 15 -> 1 <= op -> rb + op <= 15 -> 0 <= val < 65536 -> 0 < TA < 140737488355328 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ((H + bz * 2 ^ B) mod 2 ^ (rb + op) / 2 ^ rb + val)) (Z_to_bv 64 (4 * ((H + bz * 2 ^ B) mod 2 ^ (rb + op) / 2 ^ rb + val) + TA)) x12
                                 (Z_to_bv 64 (Z.shiftl ((H + bz * 2 ^ B) mod 2 ^ (rb + op) / 2 ^ rb + val) 32)) x14 x15 (Z_to_bv 64 TA) (Z_to_bv 64 1) x18 (Z_to_bv 64 val) (Z_to_bv 64 (2 ^ (rb + op) - 1)) x25 x22
                                 (Z_to_bv 64 (H + bz * 2 ^ B)) x20 (Z_to_bv 64 B) x26 x27 x28 x29 (Z_to_bv 64 rb) x31) FR (Z_to_bv 64 0x91bd0) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 bz) x11 x12 x13 x14 x15 (Z_to_bv 64 TA) (Z_to_bv 64 1) x18 (Z_to_bv 64 val) (Z_to_bv 64 (2 ^ (rb + op) - 1)) x25 x22 (Z_to_bv 64 H) x20 (Z_to_bv 64 B) x26 x27 x28 x29 (Z_to_bv 64 rb) x31) FR (Z_to_bv 64 0x91ba8) fc None m (seg_rom bsegs)).
  Proof.
    intros until bz. intros BR HH BZ RB OP1 OP15 VAL TAR K.
    pose proof (pow2_le_40 B ltac:(lia)) as P40.
    pose proof (pull_bound H B bz ltac:(lia) ltac:(lia) BZ) as PB.
    pose proof (Z.pow_le_mono_r 2 (B + 8) 48 ltac:(lia) ltac:(lia)) as P48. change (2 ^ 48) with 281474976710656 in P48.
    zs. zs.
    rewrite (pull_hold H bz B) by lia.
    remember (H + bz * 2 ^ B) as H1 eqn:EH1.
    pose proof (pow2_le_15 (rb + op) ltac:(lia)) as P15. pose proof (pow2_le_15 rb ltac:(lia)) as PRB. pose proof (pow2_le_15 op ltac:(lia)) as POP.
    pose proof (mod_pow2_bound H1 (rb + op) ltac:(lia)) as MR. pose proof (sidx_range rb op H1 ltac:(lia) ltac:(lia)) as JR.
    zs. rewrite (U2AArrAnd3More.InfAGlue_w7.land_mask_mod H1 (rb + op)) by lia.
    zs. rewrite (srlw_wrap_small (H1 mod 2 ^ (rb + op)) rb) by lia.
    zs. zs. zs. rewrite (zext32_shift30 (H1 mod 2 ^ (rb + op) / 2 ^ rb + val)) by lia.
    zrung [0x91bd0].
    exact K.
  Qed.

  Lemma len_six_c : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x15 x16 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA idx B S6 HV NX1 : Z),
    0 <= B <= 64 -> 0 <= idx < 4294967296 -> 0 < TA < 140737488355328 -> 1 <= HV < 67108864 -> 0 < NX1 < 140737488355328 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 NX1) (Z_to_bv 64 NX1) (Z_to_bv 64 idx) (Z_to_bv 64 (HV + -1)) x15 x16 (Z_to_bv 64 1) x18 x19 x21 x25 (Z_to_bv 64 (S6 + -8)) x24 x20 (Z_to_bv 64 (B + 8)) x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91b20) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (4 * idx + TA)) (Z_to_bv 64 NX1) (Z_to_bv 64 (Z.shiftl idx 32)) (Z_to_bv 64 HV) x15 x16 (Z_to_bv 64 1) x18 x19 x21 x25 (Z_to_bv 64 S6) x24 x20 (Z_to_bv 64 B) x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91bdc) fc None m (seg_rom bsegs)).
  Proof.
    intros until NX1. intros BR IR TAR HVR NXR K.
    zrung [0x91b20].
    rewrite (Z.mod_small idx) by lia.
    exact K.
  Qed.

  Lemma len_join1 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (c : Z),
    0 <= c < 4294967296 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.shiftl (code_val c) 16)) x11 (Z_to_bv 64 c) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 (Z_to_bv 64 (Z.shiftr c 8)) (Z_to_bv 64 (code_bits c)) x31) FR (Z_to_bv 64 0x919f0) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (code_val c)) x11 (Z_to_bv 64 (Z.land c 65535)) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x919e0) fc None m (seg_rom bsegs)).
  Proof.
    intros until c. intros CR K.
    pose proof (code_val_range c) as VALR. pose proof (cw_shr8_range c CR) as S8R.
    assert (LO : 0 <= Z.land c 65535 < 65536) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    assert (SH : 0 <= Z.shiftl (code_val c) 16 < 4294967296) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 16) with 65536; lia).
    zs. zs. rewrite ?(Z.mod_small (Z.shiftl (code_val c) 16)) by lia.
    rewrite (code_word_join c CR).
    zs. zs. change (Z.land (Z.shiftr c 8) 255) with (code_bits c).
    exact K.
  Qed.
  Lemma len_join2 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (c rb : Z),
    0 <= c < 4294967296 -> 1 <= rb <= 15 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (code_bits c + rb)) x11 (Z_to_bv 64 c) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 (Z_to_bv 64 (Z.shiftr c 8)) x27 x28 x29 (Z_to_bv 64 rb) x31) FR (Z_to_bv 64 0x91b68) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (code_val c)) x11 (Z_to_bv 64 (Z.land c 65535)) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 (Z_to_bv 64 rb) x31) FR (Z_to_bv 64 0x91b54) fc None m (seg_rom bsegs)).
  Proof.
    intros until rb. intros CR RB K.
    pose proof (code_val_range c) as VALR. pose proof (cw_shr8_range c CR) as S8R.
    assert (LO : 0 <= Z.land c 65535 < 65536) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    assert (SH : 0 <= Z.shiftl (code_val c) 16 < 4294967296) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 16) with 65536; lia).
    zs. zs. rewrite ?(Z.mod_small (Z.shiftl (code_val c) 16)) by lia.
    rewrite (code_word_join c CR).
    zs. zs. zs. change (Z.land (Z.shiftr c 8) 255) with (code_bits c).
    exact K.
  Qed.

  Lemma len_ck1 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (A sb : Z),
    0 <= A < 140737488355328 -> (sb = 0 \/ (0 < sb <= 7 /\ A mod 8 + 1 - 1 < sb)) ->
    (forall y : word, evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y (Z_to_bv 64 A) (Z_to_bv 64 sb) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91a28) fc None m (seg_rom bsegs))) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 A) (Z_to_bv 64 sb) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91a24) fc None m (seg_rom bsegs)).
  Proof.
    intros until sb. intros AR CK K.
    ck_branchJ 10 0x91a28 CK.
    apply K.
  Qed.
  Lemma len_ck2 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (A sb : Z),
    0 <= A < 140737488355328 -> (sb = 0 \/ (0 < sb <= 7 /\ A mod 8 + 1 - 1 < sb)) ->
    (forall y : word, evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y (Z_to_bv 64 A) x12 (Z_to_bv 64 sb) x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91ba0) fc None m (seg_rom bsegs))) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 A) x12 (Z_to_bv 64 sb) x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91b9c) fc None m (seg_rom bsegs)).
  Proof.
    intros until sb. intros AR CK K.
    ck_branchJ 10 0x91ba0 CK.
    apply K.
  Qed.

  Lemma len_prep : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (B HV : Z),
    0 <= B <= 40 -> 0 <= HV < 67108864 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 B) (Z_to_bv 64 HV) (Z_to_bv 64 (8 * HV)) x8 x9 (Z_to_bv 64 (Z.shiftl B 32)) x11 x12 x13 (Z_to_bv 64 HV) (Z_to_bv 64 B) x16 x17 x18 x19 (Z_to_bv 64 (Z.shiftl HV 32)) x25 (Z_to_bv 64 B) x24 x20 x23 x26 x27 x28 x29 x30 (Z_to_bv 64 HV)) FR (Z_to_bv 64 0x919a4) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 (Z_to_bv 64 HV) x15 x16 x17 x18 x19 x21 x25 (Z_to_bv 64 B) x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91988) fc None m (seg_rom bsegs)).
  Proof.
    intros until HV. intros BR HVR K.
    assert (SH : 0 <= Z.shiftl HV 32 < 18446744073709551616) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 32) with 4294967296; lia).
    assert (SB : 0 <= Z.shiftl B 32 < 18446744073709551616) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 32) with 4294967296; lia).
    zrung [0x919a4].
    rewrite (shl32_shr32 B), (shl32_shr32 HV), (shl32_shr29 HV).
    exact K.
  Qed.

  Lemma lenx_ck : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (A sb : Z),
    0 <= A < 140737488355328 -> (sb = 0 \/ (0 < sb <= 7 /\ A mod 8 + 1 - 1 < sb)) ->
    (forall y : word, evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y (Z_to_bv 64 A) x12 x13 (Z_to_bv 64 sb) x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8e7d8) fc None m (seg_rom bsegs))) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 A) x12 x13 (Z_to_bv 64 sb) x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8e7d4) fc None m (seg_rom bsegs)).
  Proof.
    intros until sb. intros AR CK K.
    ck_branchJ 10 0x8e7d8 CK.
    apply K.
  Qed.
End S.
End CANSEC1.
End InfB_w7lenr.

Module InfB_len_.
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
  InfPure_entryAnd3More.InfPure InfPure_w7 U2AArrAnd3More.InfAGlue_w7.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base.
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

  Notation GARM cx ly Lb X := (garm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).

  Theorem len__garm : forall cx ly, GARM cx ly 0x9174c LEN -> GARM cx ly 0x91730 LEN_.
  Proof.
    intros cx ly HLEN. unfold garm_stmtA, GARM_MS. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    destruct (sinv_len_ cx st lf cf SI MODE) as (SI' & ME').
    inf_arm_open.
    st_norm SI'. st_norm ME'.
    zrung [0x9174c].
    eapply (HLEN (IST LEN last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
      [exact CTX0| exact PAYR| exact PLEN| reflexivity| exact SI'| exact ARR| change LEN with 16200; inf_vis_close| inf_hid_close| eapply KALL_mono; [| exact KA]; lia].
    (* v24 is a vestige binder of the arm statement at 1.4 (InfBBase's inf_locals no longer holds it) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_len_.
