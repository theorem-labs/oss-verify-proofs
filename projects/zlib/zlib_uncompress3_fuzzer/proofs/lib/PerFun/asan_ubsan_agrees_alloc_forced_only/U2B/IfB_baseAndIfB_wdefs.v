(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_base.v, SHA-256
   51048047f9713316cafcf739189c48e9c3117218edc84d779b6333c0d114afb7 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBTables.v, SHA-256
   ba2018f1809c28f3c1fae8d483599a5e5a9e56578b1f1495a3a13803ec2f00ac and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_wdefs.v, SHA-256
   45b9441f217f4e68aaf3e749ebf478327a0465caf1c3b5ccdbd58aac4b1542c4; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBTablesAnd2More.v,
   SHA-256 94d19d13fd7868d585af97d8cf0a7526e06853e00f4f57b8085327256a3f1c0b; 2 modules of that file joined in this one;
   loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_baseAndIfB_wdefs.v,
   SHA-256 c4143f5d8e57e92ea7c466035d816bd8eb2eb440a4450ebb5d623b3899db739e; with the module paths and addresses of this
   target. *)
(* 2 modules, each named after the file that it was; other files name them IfB_baseAndIfB_wdefs.<module>: IfB_base,
   IfB_wdefs. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr ZifyLit Tac
  MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj.

Module IfB_base.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes RegsEquivAnd2More.Image.
Import StepFAndExecF.ExecF Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2BObj.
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

Notation amem := (word -> option byte).
Section CANSEC1. Context {rc : runConstT}.

Definition if_locals (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 v152 v160 : word) : list cell :=
  [C8 v0; C8 v8; C8 v16; C8 v24; C8 v32; C8 v40; C8 v48; C8 v56; C8 v64; C8 v72; C8 v80; C8 v88; C8 v96; C8 v104; C8 v112; C8 v120; C8 v128;
   C8 v136; C8 v144; C8 v152; C8 v160].

Definition if_frm (Zs S OB bo wsz whave wnext Wd lb db : Z) : list cell :=
  if_locals (Z_to_bv 64 (wnext + wsz)) (Z_to_bv 64 (S + 7160)) (Z_to_bv 64 whave) (Z_to_bv 64 (OB + bo)) (Z_to_bv 64 Wd) (Z_to_bv 64 (2 ^ db - 1))
            (Z_to_bv 64 (Z.shiftr (S + 104) 3 + 2147450880)) (Z_to_bv 64 (Z.shiftr (S + 96) 3 + 2147450880)) (Z_to_bv 64 (S + 104)) (Z_to_bv 64 (S + 96))
            (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 32)) (Z_to_bv 64 (Z.shiftr (Zs + 24) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24))
            (Z_to_bv 64 (Z.shiftr (Zs + 8) 3 + 2147450880)) (Z_to_bv 64 (Zs + 8)) (Z_to_bv 64 (Z.shiftr Zs 3 + 2147450880))
            (Z_to_bv 64 wsz) (Z_to_bv 64 wnext) (Z_to_bv 64 1) (Z_to_bv 64 (2 ^ lb - 1)).

Definition ifW (SP Zs S OB osz : Z) : list (Z * Z) :=
  [(SP - 272, SP - 104); (Zs, Zs + 56); (S + 8, S + 12); (S + 96, S + 108); (OB, OB + osz)].

Definition xms (SP Zs S D n OB osz la da : Z) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32)
    (x5 x6 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 : word) (ci hold bits : Z) (pc : Z) (m : amem) : machine_state :=
  MS (mkR (Z_to_bv 64 31) (Z_to_bv 64 (SP + -272)) gp tp x5 x6 x7
          (Z_to_bv 64 (Z.lxor la 18446744073709551615)) (Z_to_bv 64 (Z.lxor da 18446744073709551615)) x10 x11 (Z_to_bv 64 Zs)
          (Z_to_bv 64 (D + ci)) x14 x15 (Z_to_bv 64 (OB + osz - 257)) (Z_to_bv 64 la) (Z_to_bv 64 (D + n - 5)) x19
          (Z_to_bv 64 2147450880) (Z_to_bv 64 2) (Z_to_bv 64 S) (Z_to_bv 64 63) x24 (Z_to_bv 64 hold) (Z_to_bv 64 bits) (Z_to_bv 64 da)
          x28 x29 x30 (Z_to_bv 64 (-1)))
     FR (Z_to_bv 64 pc) fc None m (seg_rom bsegs).
Definition gms (SP Zs S D n OB osz la da : Z) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32)
    (x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits : Z) (pc : Z) (m : amem) : machine_state :=
  xms SP Zs S D n OB osz la da gp tp FR fc x5 x6 x7 x10 x11 x14 x15 (Z_to_bv 64 (OB + co)) x24 x28 x29 x30 ci hold bits pc m.
Definition oms (SP Zs S D n OB osz la da : Z) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32)
    (x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 : word) (ci co hold bits : Z) (pc : Z) (m : amem) : machine_state :=
  xms SP Zs S D n OB osz la da gp tp FR fc x5 (Z_to_bv 64 (OB + co)) x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 ci hold bits pc m.
Definition fms (SP Zs S D n OB osz la da : Z) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32)
    (x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits : Z) (pc : Z) (m : amem) : machine_state :=
  gms SP Zs S D n OB osz la da gp tp FR fc (Z_to_bv 64 14) x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits pc m.

Definition fW (n osz ci bits co : Z) : Z := 8 * (n - ci) + bits + (osz - co).

Definition if_tab (RNG : footprint) (W : list (Z * Z)) (m1 : amem) (A na : Z) (rd : Z -> Z) : Prop :=
  bytes_at bsegs m1 A (u32s (fws rd (Z.to_nat na))) /\ A mod 4 = 0 /\ 0 < A /\ 0 <= na /\ A + 4 * na <= 2 ^ 47 /\ rng RNG A (4 * na)
  /\ (forall i, 0 <= i < na -> 0 <= rd i < 4294967296)
  /\ disjoint_from W A (4 * na)
  /\ exists s1 s2, shadow_bytes m1 s1 s2 (fun _ => 0) /\ rng RNG s1 (s2 - s1) /\ disjoint_from W s1 (s2 - s1)
                   /\ s1 <= Z.shiftr A 3 + 2147450880 /\ Z.shiftr (A + 4 * na - 1) 3 + 2147450880 < s2.

Definition if_ctx (RNG : footprint) (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z)
    (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem) : Prop :=
  let W := ifW SP Zs S OB osz in
  (Zs mod 8 = 0 /\ S mod 16 = 0 /\ OB mod 8 = 0 /\ D mod 8 = 0 /\ 0 < Zs /\ Zs + 112 <= lo /\ 0 < S /\ S + 7176 <= lo /\ 1 <= D /\ D + n <= lo /\
   0 < OB /\ OB + osz <= lo /\ 17594333495296 <= lo /\ lo <= SP - 272 /\ SP + 16 < 140737488355328 /\
   (Zs + 112 <= S \/ S + 7176 <= Zs) /\ (Zs + 112 <= OB \/ OB + osz <= Zs) /\ (S + 7176 <= OB \/ OB + osz <= S)) /\
  (6 <= n < 67108864 /\ 258 <= osz <= 262144 /\ 1 <= lb <= 15 /\ 1 <= db <= 15 /\ 0 <= bo /\
   0 <= whave <= wsz /\ 0 <= wnext <= wsz /\ (wsz = 0 \/ wsz = 32768) /\ (wnext = 0 \/ whave = wsz \/ wnext = whave)) /\
  (rng RNG (SP - 272) 272 /\ rng RNG Zs 112 /\ rng RNG (Z.shiftr Zs 3 + 2147450880) 14 /\ rng RNG S 7176 /\
   rng RNG (Z.shiftr S 3 + 2147450880) 897 /\ rng RNG D n /\ rng RNG (Z.shiftr D 3 + 2147450880) (n / 8 + 1) /\
   rng RNG OB osz /\ rng RNG (Z.shiftr OB 3 + 2147450880) ((osz + 7) / 8) /\ rng_aimg RNG) /\
  (shadow_bytes m1 (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14) (fun _ => 0) /\
   shadow_bytes m1 (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897) (fun _ => 0) /\
   shadow_bytes m1 (Z.shiftr OB 3 + 2147450880) (Z.shiftr OB 3 + 2147450880 + (osz + 7) / 8) (fun _ => 0) /\
   disjoint_from W (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14 - (Z.shiftr Zs 3 + 2147450880)) /\
   disjoint_from W (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897 - (Z.shiftr S 3 + 2147450880)) /\
   disjoint_from W (Z.shiftr OB 3 + 2147450880) (Z.shiftr OB 3 + 2147450880 + (osz + 7) / 8 - (Z.shiftr OB 3 + 2147450880))) /\
  (if_tab RNG W m1 la na rdL /\ if_tab RNG W m1 da nd rdD /\ tab_ok LENS rdL lb na = true /\ tab_ok DISTS rdD db nd = true /\
   bytes_at bsegs m1 D (map (Z_to_bv 8) payload) /\ Forall (fun c => 0 <= c < 256) payload /\ Z.of_nat (length payload) = n /\
   unpoisoned m1 D (D + n) /\ disjoint_from W D n /\
   disjoint_from W (shad D) (shad (D + n - 1) + 1 - shad D) /\
   rw_cells bsegs m1 (S + 7160) [C4 (Z_to_bv 64 1)] /\
   (forall i, 0 <= i < 32768 -> 0 <= fw i < 256) /\
   (wsz <> 0 -> f8arr bsegs m1 Wd 32768 fw /\ Wd mod 8 = 0 /\ 0 < Wd /\ Wd + 32768 <= lo /\ rng RNG Wd 32768 /\
                rng RNG (Z.shiftr Wd 3 + 2147450880) 4096 /\ disjoint_from W Wd 32768 /\
                shadow_bytes m1 (Z.shiftr Wd 3 + 2147450880) (Z.shiftr Wd 3 + 2147450880 + 4096) (fun _ => 0) /\
                disjoint_from W (Z.shiftr Wd 3 + 2147450880) (Z.shiftr Wd 3 + 2147450880 + 4096 - (Z.shiftr Wd 3 + 2147450880)))).

Record sdc := SDC { d_ti : word; d_to : word; d_alloc : word; d_free : word; d_opq : word; d_dt : word; d_adl : word; d_res : word;
                    d_p1 : word; d_p2 : word; d_p3 : word }.
Record idc := IDC { i_strm : word; i_last : word; i_wrap : word; i_havedict : word; i_flags : word; i_dmax : word; i_check : word;
                    i_total : word; i_head : word; i_wbits : word; i_length : word; i_offset : word; i_extra : word;
                    i_ncode : word; i_nlen : word; i_ndist : word; i_have : word; i_next : word }.
Definition if_sc (S : Z) (sd : sdc) (ni ai no ao msg : word) : list cell :=
  strm_cells ni ai (d_ti sd) no ao (d_to sd) msg (Z_to_bv 64 S) (d_alloc sd) (d_free sd) (d_opq sd) (d_dt sd) (d_adl sd) (d_res sd)
             (d_p1 sd) (d_p2 sd) (d_p3 sd).
Definition if_ic (wsz whave wnext Wd la da lb db : Z) (id : idc) (mode hw bw : word) : list cell :=
  istate_cells (i_strm id) mode (i_last id) (i_wrap id) (i_havedict id) (i_flags id) (i_dmax id) (i_check id) (i_total id) (i_head id)
               (i_wbits id) (Z_to_bv 64 wsz) (Z_to_bv 64 whave) (Z_to_bv 64 wnext) (Z_to_bv 64 Wd) hw bw
               (i_length id) (i_offset id) (i_extra id) (Z_to_bv 64 la) (Z_to_bv 64 da) (Z_to_bv 64 lb) (Z_to_bv 64 db)
               (i_ncode id) (i_nlen id) (i_ndist id) (i_have id) (i_next id).

Definition if_inv (SP Zs S OB osz bo wsz whave wnext Wd la da lb db : Z) (m1 m : amem)
    (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word) (fo : Z -> Z) : Prop :=
  mem_inv bsegs m /\ munch (ifW SP Zs S OB osz) m1 m /\ wmono bsegs m1 m /\
  rw_cells bsegs m (SP + -272) (if_frm Zs S OB bo wsz whave wnext Wd lb db) /\
  rw_cells bsegs m Zs (if_sc S sd ni ai no ao msg) /\ rw_cells bsegs m S (if_ic wsz whave wnext Wd la da lb db id mode hw bw) /\
  f8arr bsegs m OB (Z.to_nat osz) fo /\ (forall i, 0 <= i < osz -> 0 <= fo i < 256).

End CANSEC1.
End IfB_base.

Module IfB_wdefs.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes RegsEquivAnd2More.Image.
Import StepFAndExecF.ExecF Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2BObj IfB_base.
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

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Notation INV m fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo).

  Definition at_latch (ci' co' hold' bits' : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 : word) (fo' : Z -> Z),
      ms' = oms SP Zs S D n OB osz la da gp tp FR fc x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 ci' co' hold' bits' 0x98324 m' /\ INV m' fo'.

  Definition wst (x5 x6 x7 x10 x11 x24 x29 : word) (len dist op ci co hold bits pc : Z) (m : amem) : machine_state :=
    gms SP Zs S D n OB osz la da gp tp FR fc x5 x6 x7 x10 x11 (Z_to_bv 64 wnext) (Z_to_bv 64 len) x24 (Z_to_bv 64 op) x29 (Z_to_bv 64 dist)
        ci co hold bits pc m.

  Definition if_window_stmt : Prop :=
    if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 ->
    forall (m : amem) (fo : Z -> Z) (x5 x6 x7 x10 x11 x24 x29 : word) (len dist op ci co hold bits : Z),
    INV m fo -> wsz <> 0 -> 3 <= len <= 258 -> 1 <= dist <= 32768 -> op = dist - (co - bo) -> 1 <= op <= whave -> bo <= co -> co + 258 <= osz ->
    evtF bsegs RNG (at_latch ci (co + len) hold bits) (wst x5 x6 x7 x10 x11 x24 x29 len dist op ci co hold bits 0x985c8 m).
End P.
End CANSEC1.
End IfB_wdefs.
