(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_win.v, SHA-256
   f8042b7e2290c3d375be0569080539ed88e503ba1889c2f381ee157cbd92b8d7 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_err.v, SHA-256
   f96025432809b56d676c49583f50355882e04b796ef4d01081699d2b554229c8 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_decdist.v, SHA-256
   207376038645f918321a7a7e247eaac7efbfe4f4adf0654ca135ac1ccb0a8d00 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_wcopy2.v, SHA-256
   1580e697ff6d59eae6835b9941becc6dcd4486e481f877e409791e746b4030dd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_wloop.v, SHA-256
   177d44e3e726ad38b82837c606a5c963e7e38dc3f4a0f28fd60e4a98cc477e86 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_wcase.v, SHA-256
   6b8701ef75eb49cb5cd9d5e3b0592cfef5dc918d01cfbf86caed6ffd9cdcca56 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_wwrap.v, SHA-256
   6fa6f7a09b27fdb160c063fb1e99abd32a7f68e29776d6768a26f18f870412f9; 7 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_wwrapAnd6More.v, SHA-256
   4e405d9534ce91ccf1326779b9d92fb0473d4693cb0a580151c1201b5d2108d4; with the module paths and addresses of this target.
   *)
(* 7 modules, each named after the file that it was; other files name them IfA_wwrapAnd6More.<module>: IfA_win,
   IfA_err, IfA_decdist, IfA_wcopy2, IfA_wloop, IfA_wcase, IfA_wwrap. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals LiaTuning ZifyLit Tac MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit U2AObj ItAKit IfA_base IfAKit IfAStore If_lenbAnd2More InfATables IfA_direct IfA_wcopy.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module IfA_win.
(* inflate_state arrays at their 1.4 offsets (lens 168, work 808, codes 1384, sane 7160; 1.3.1: 152, 792, 1368, 7144) *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore If_lenbAnd2More.IfA_lit If_lenbAnd2More.IfA_lenb
  If_lenbAnd2More.IfA_distb.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_f8 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Notation GST := (gms SP Zs S D n OB osz lb la da gp tp FR fc).
  Notation DST := (dst FR fc gp tp SP Zs S D n OB osz lb la da bo).
  Notation DINV m v0 fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 (Z_to_bv 64 (Z.shiftr Zs 3 + 2147450880))
                              (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) sd id ni ai no ao msg mode hw bw fo).

  Definition wst (x1 x6 x10 x11 x15 x16 x21 : word) (len dist op ci co hold bits pc : Z) (m : amem) : machine_state :=
    GST x1 x6 (Z_to_bv 64 (Zs + 8)) (Z_to_bv 64 len) x10 x11 (Z_to_bv 64 op) x15 x16 (Z_to_bv 64 dist) x21
        (Z_to_bv 64 (Zs + 32)) (Z_to_bv 64 (Zs + 24)) (Z_to_bv 64 (Z.shiftr (Zs + 8) 3 + 2147450880)) ci co hold bits pc m.

  Definition wentry_post (m : amem) (len dist ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (x1 x6 x10 x11 x15 x16 x21 : word) (op : Z),
      op = dist - (co - bo) /\
      ((ms' = wst x1 x6 x10 x11 x15 x16 x21 len dist op ci co hold bits 0x97980 m /\ whave < op)
       \/ (ms' = wst x1 x6 x10 (Z_to_bv 64 wnext) x15 x16 x21 len dist op ci co hold bits 0x97380 m /\ op <= whave /\ wnext = 0)
       \/ (ms' = wst (Z_to_bv 64 (Zs + 8)) x6 x10 (Z_to_bv 64 wnext) x15 x16 x21 len dist op ci co hold bits 0x97420 m /\ op <= whave /\ op <= wnext)
       \/ (ms' = wst (Z_to_bv 64 (Zs + 8)) x6 x10 (Z_to_bv 64 wnext) x15 x16 x21 len dist op ci co hold bits 0x97130 m /\ op <= whave /\ 0 < wnext < op)).

  Lemma if_wentry : forall (m : amem) (v0 : word) (fo : Z -> Z) (x1 x6 x10 x13 x16 x21 : word) (len dist ci co hold bits : Z),
    DINV m v0 fo ->
    3 <= len <= 258 -> 1 <= dist <= 32768 -> co - bo < dist -> bo <= co -> co + 258 <= osz ->
    evtF asegs RNG (wentry_post m len dist ci co hold bits) (DST x1 x6 (Z_to_bv 64 (co - bo)) x13 x16 x21 len dist ci co hold bits 0x970f4 m).
  Proof using All.
    intros until bits. intros INV0 LEN DIST DCO BCO CO258.
    pose proof CX as CX0. open_fctx CX. open_finv INV0. unfold dst, gms, wentry_post.
    clear ZOD TOKL TOKD FWR DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD WIN
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ RZ RSZ SHO DJO ROB RSOB.
    assert (SANEC : rw_cells asegs m (S + 7160) [C4 (Z_to_bv 64 1)]).
    { eapply rw_cells_transport; [exact SANE| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. repeat split; try exact I; lia. }
    assert (WB : whave <= 32768 /\ wnext <= 32768) by lia.
    clear ZSD SOD WSZ WNX.
    zs. zs.
    setreg 13 (Z_to_bv 64 (dist - (co - bo))) ltac:(replace (dist - (OB + co - (OB + bo))) with (dist - (co - bo)) by lia; rewrite swrap32_small by lia; reflexivity).
    remember (dist - (co - bo)) as op eqn:EOP.
    zs. zs. zbr0 K.
    -
      zs. zs. zbr0 K1.
      +
        apply evtF_done. do 3 eexists. exists (Z_to_bv 64 0). do 3 eexists. exists op. split; [reflexivity|]. right. left.
        split; [unfold wst, gms; reflexivity| lia].
      + zs. zs. zbr0 K2.
        *
          apply evtF_done. exists (Z_to_bv 64 0). do 2 eexists. exists (Z_to_bv 64 0). do 3 eexists. exists op. split; [reflexivity|]. right. right. left.
          split; [unfold wst, gms; reflexivity| lia].
        *
          apply evtF_done. exists (Z_to_bv 64 0). do 2 eexists. exists (Z_to_bv 64 0). do 3 eexists. exists op. split; [reflexivity|]. right. right. right.
          split; [unfold wst, gms; reflexivity| lia].
    -
      zrunb [0x97980].
      apply evtF_done. do 7 eexists. exists op. split; [reflexivity|]. left.
      split; [unfold wst, gms; reflexivity| lia].
  Qed.
End P.
End CANSEC1.
End IfA_win.

Module IfA_err.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore If_lenbAnd2More.IfA_lenb IfA_win.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Notation ST := (fms SP Zs S D n OB osz lb la da gp tp FR fc).
  Notation INVM m v0 v24 v48 v56 msg mode fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 v24 v48 v56 sd id ni ai no ao msg mode hw bw fo).

  Definition at_exit (mode' : word) (ci' co' hold' bits' : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x1 x6 x10 x11 x13 x15 x16 x21 v0 v24 v48 v56 msg' : word) (fo' : Z -> Z),
      ms' = ST x1 x6 x10 x11 x13 x15 x16 x21 ci' co' hold' bits' 0x97890 m' /\ INVM m' v0 v24 v48 v56 msg' mode' fo'.

  Lemma if_ea8 : forall (m : amem) (v0 v24 v48 v56 msg mode : word) (fo : Z -> Z) (x1 x6 x10 x13 x15 x16 x21 : word) (ci co hold bits : Z),
    INVM m v0 v24 v48 v56 msg mode fo ->
    evtF asegs RNG (at_exit (Z_to_bv 64 16209) ci co hold bits)
      (ST x1 x6 x10 (Z_to_bv 64 (Zs + 48)) x13 x15 x16 x21 ci co hold bits 0x9784c m).
  Proof using All.
    intros until bits. intros INV0.
    open_fctx CX. open_finv INV0. unfold fms, at_exit.
    clear WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB.
    zrunb [0x97890].
    apply evtF_done. eexists. do 13 eexists. exists fo. split; [unfold fms; reflexivity|]. close_finv.
  Qed.

  Definition err_post (ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists mode' : word, (mode' = Z_to_bv 64 16191 \/ mode' = Z_to_bv 64 16209) /\ at_exit mode' ci co hold bits ms'.

  Lemma if_eob : forall (m : amem) (v0 v24 v48 v56 msg mode : word) (fo : Z -> Z) (x1 x6 x10 x11 x15 x16 x21 : word) (op ci co hold bits : Z),
    INVM m v0 v24 v48 v56 msg mode fo -> 0 <= op < 256 ->
    evtF asegs RNG (err_post ci co hold bits) (ST x1 x6 x10 x11 (Z_to_bv 64 op) x15 x16 x21 ci co hold bits 0x97828 m).
  Proof using All.
    intros until bits. intros INV0 OP. pose proof INV0 as INV1.
    open_fctx CX. open_finv INV0. unfold fms, err_post.
    clear WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB.
    zs. zs. zbr0 K.
    -
      zrunb [0x97890].
      apply evtF_done. exists (Z_to_bv 64 16191). split; [left; reflexivity|].
      unfold at_exit. eexists. do 13 eexists. exists fo. split; [unfold fms; reflexivity|]. close_finv.
    - zrunb [0x9784c].
      eapply evtF_mono; [eapply (if_ea8 m v0 v24 v48 v56 msg mode fo _ _ _ _ _ _ _ ci co hold bits INV1)|].
      cbv beta. intros ms' HP. exists (Z_to_bv 64 16209). split; [right; reflexivity| exact HP].
  Qed.

  Notation LST := (lst FR fc gp tp SP Zs S D n OB osz lb la da).
  Notation WST := (wst FR fc gp tp SP Zs S D n OB osz lb la da).

  Lemma if_baddist : forall (m : amem) (v0 v24 msg mode : word) (fo : Z -> Z) (x1 x6 x10 x11 x13 x15 x16 x21 : word) (len ci co hold bits : Z),
    INVM m v0 v24 (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) msg mode fo ->
    evtF asegs RNG (err_post ci co hold bits) (LST x1 x6 x10 x11 x13 x15 x16 x21 len ci co hold bits 0x97954 m).
  Proof using All.
    intros until bits. intros INV0. pose proof INV0 as INV1.
    open_fctx CX. open_finv INV0. unfold lst, gms, err_post.
    clear WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB.
    zrunb [0x9784c].
    eapply evtF_mono; [eapply (if_ea8 m _ _ _ _ msg mode fo _ _ _ _ _ _ _ ci co hold bits INV1)|].
    cbv beta. intros ms' HP. exists (Z_to_bv 64 16209). split; [right; reflexivity| exact HP].
  Qed.

  Lemma if_toofar : forall (m : amem) (v0 msg mode : word) (fo : Z -> Z) (x1 x6 x10 x11 x15 x16 x21 : word) (len dist op ci co hold bits : Z),
    INVM m v0 (Z_to_bv 64 (Z.shiftr Zs 3 + 2147450880)) (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) msg mode fo ->
    evtF asegs RNG (err_post ci co hold bits) (WST x1 x6 x10 x11 x15 x16 x21 len dist op ci co hold bits 0x97980 m).
  Proof using All.
    intros until bits. intros INV0. pose proof INV0 as INV1.
    open_fctx CX. open_finv INV0. unfold wst, gms, err_post.
    clear WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB.
    zrunb [0x9784c].
    eapply evtF_mono; [eapply (if_ea8 m _ _ _ _ msg mode fo _ _ _ _ _ _ _ ci co hold bits INV1)|].
    cbv beta. intros ms' HP. exists (Z_to_bv 64 16209). split; [right; reflexivity| exact HP].
  Qed.
End P.
End CANSEC1.
End IfA_err.

Module IfA_decdist.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv InflateInvTabAndInflateInv.InflateInvTab.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore If_lenbAnd2More.IfA_lenb.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Notation LST := (lst FR fc gp tp SP Zs S D n OB osz lb la da).
  Notation LINV m v0 v24 fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 v24
                                  (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) sd id ni ai no ao msg mode hw bw fo).

  Definition decdist_post (m : amem) (len ci co B : Z) : machine_state -> Prop :=
    fun ms' => exists (x1 x6 x10 x11 x13 x15 x16 x21 : word) (hold' bits' : Z),
      0 <= bits' /\ 1 <= B - bits' <= 15 /\ 0 <= hold' < 2 ^ bits' /\
      ((exists k, ms' = LST x1 x6 x10 (Z_to_bv 64 (da + 4 * k)) (Z_to_bv 64 (code_op (rdD k))) x15 x16 x21 len ci co hold' bits' 0x97048 m
                  /\ x11 = Z_to_bv 64 (da + 4 * k) /\ x13 = Z_to_bv 64 (code_op (rdD k)) /\ 0 <= k < nd
                  /\ 16 <= code_op (rdD k) <= 29 /\ 1 <= code_val (rdD k) /\ code_val (rdD k) + 2 ^ (code_op (rdD k) - 16) - 1 <= 32768)
       \/ ms' = LST x1 x6 x10 x11 x13 x15 x16 x21 len ci co hold' bits' 0x97954 m).

  Lemma if_dodist : forall (m : amem) (v0 v24 : word) (fo : Z -> Z) (x1 x6 x13 x15 x16 x21 : word) (len ci co hold bits B k maxb : Z),
    LINV m v0 v24 fo ->
    0 <= k < nd -> term_ok DISTS maxb (rdD k) = true ->
    code_bits (rdD k) <= bits -> bits <= B -> B - bits + maxb <= 15 -> bits <= 40 -> 0 <= hold < 2 ^ bits ->
    evtF asegs RNG (decdist_post m len ci co B)
      (LST x1 x6 (Z_to_bv 64 (code_bits (rdD k))) (Z_to_bv 64 (da + 4 * k)) x13 x15 x16 x21 len ci co hold bits 0x96fa8 m).
  Proof using All.
    intros until maxb. intros INV HK TM CB BB BM B40 HOLD.
    open_fctx CX. open_finv INV. unfold lst, gms, decdist_post.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL TOKD SANE FWR WH WN BO0 LB OSZ Z0 ZL S0 SL OB0 OBL D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 SHO DJO ROB RSOB FRM STRM SSC OUT FOR SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (TDC : bytes_at asegs m da (u32s (fws rdD (Z.to_nat nd)))).
    { eapply bytes_at_transport; [exact TDB| exact MU|]. rewrite u32s_length, fws_length.
      replace (Z.of_nat (4 * Z.to_nat nd)) with (4 * nd) by lia. exact DJTD. }
    pose proof (TDR k HK) as RK.
    pose proof (code_op_range (rdD k)) as ROP. pose proof (code_bits_range (rdD k)) as RCB. pose proof (code_val_range (rdD k)) as RCV.
    apply term_ok_DISTS in TM as (TB & CL).
    pose proof (pow2_40 bits ltac:(lia)) as P40.
    pose proof (code_read_op asegs m da (fws rdD (Z.to_nat nd)) k (rdD k) TDC (f32arr_nth rdD (Z.to_nat nd) k ltac:(lia)) ltac:(lia) RK) as RDOP.
    pose proof (drop_bound hold bits (code_bits (rdD k)) ltac:(lia) HOLD) as HB.
    zs. cbv beta. rewrite (u8_val _ ROP).
    zs. setreg 22 (Z_to_bv 64 (hold / 2 ^ code_bits (rdD k))) ltac:(rewrite srl_div by lia; reflexivity).
    zs. zs. setreg 23 (Z_to_bv 64 (bits - code_bits (rdD k))) ltac:(rewrite swrap32_small by lia; reflexivity).
    destruct CL as [(Hop16 & Hv1 & Hv & Hop29) | (H64 & H16 & H32)].
    -
      pose proof (op_base_tests (code_op (rdD k)) ltac:(lia)) as (T16 & T64 & T32 & T240 & T15 & Tnz).
      rewrite Z.shiftl_1_l in Hv. rewrite T16. zs.
      apply evtF_done. do 8 eexists. exists (hold / 2 ^ code_bits (rdD k)), (bits - code_bits (rdD k)).
      split; [lia|]. split; [lia|]. split; [exact HB|]. left. exists k.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. lia.
    -
      rewrite H16. zs. zs. zs. zbr K1.
      apply evtF_done. do 8 eexists. exists (hold / 2 ^ code_bits (rdD k)), (bits - code_bits (rdD k)).
      split; [lia|]. split; [lia|]. split; [exact HB|]. right. reflexivity.
  Qed.

  Lemma if_decdist : forall (m : amem) (v0 v24 : word) (fo : Z -> Z) (x1 x6 x10 x11 x13 x15 x16 x21 : word) (len ci co hold bits : Z),
    LINV m v0 v24 fo ->
    15 <= bits <= 40 -> 0 <= hold < 2 ^ bits ->
    evtF asegs RNG (decdist_post m len ci co bits) (LST x1 x6 x10 x11 x13 x15 x16 x21 len ci co hold bits 0x96f70 m).
  Proof using All.
    intros until bits. intros INV BITS HOLD. pose proof INV as INV0.
    open_fctx CX. open_finv INV. unfold lst, gms.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL SANE FWR WH WN BO0 LB OSZ Z0 ZL S0 SL OB0 OBL D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 SHO DJO ROB RSOB STRM SSC OUT FOR SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (TDC : bytes_at asegs m da (u32s (fws rdD (Z.to_nat nd)))).
    { eapply bytes_at_transport; [exact TDB| exact MU|]. rewrite u32s_length, fws_length.
      replace (Z.of_nat (4 * Z.to_nat nd)) with (4 * nd) by lia. exact DJTD. }
    pose proof (pow2_40 bits ltac:(lia)) as P40. pose proof (pow2_15 db ltac:(lia)) as PDB.
    pose proof (mod_pow2_bound hold db ltac:(lia)) as RI1.
    remember (hold mod 2 ^ db) as i1 eqn:EI1.
    pose proof (tab_root_entry DISTS rdD db nd i1 TOKD RI1) as (HB1 & _ & HEXT & CASES).
    assert (HK : 0 <= i1 < nd) by lia.
    pose proof (TDR i1 HK) as RK.
    pose proof (code_op_range (rdD i1)) as ROP. pose proof (code_bits_range (rdD i1)) as RCB. pose proof (code_val_range (rdD i1)) as RCV.
    zs.
    zs. setreg 10 (Z_to_bv 64 i1) ltac:(rewrite land_mask_mod by lia; rewrite EI1; reflexivity). clear EI1 FRM.
    zs. setreg 10 (Z_to_bv 64 (4 * i1)) ltac:(rewrite shl2; reflexivity).
    zs.
    pose proof (code_read_bits asegs m da (fws rdD (Z.to_nat nd)) i1 (rdD i1) TDC (f32arr_nth rdD (Z.to_nat nd) i1 ltac:(lia)) ltac:(lia) RK) as RDB.
    zrunb [0x96fa4]. cbv beta. rewrite (u8_val _ RCB). zs.
    destruct CASES as [[NL TM] | (L1 & L2 & L3 & L4 & SUB)].
    -
      eapply (if_dodist m v0 v24 fo _ _ _ _ _ _ len ci co hold bits bits i1 db INV0 HK TM); lia.
    -
      pose proof (op_link_tests (code_op (rdD i1)) ltac:(lia)) as (T16 & T64 & T240 & Tnz).
      pose proof (pow2_15 (code_op (rdD i1)) ltac:(lia)) as HPO.
      pose proof (code_read_op asegs m da (fws rdD (Z.to_nat nd)) i1 (rdD i1) TDC (f32arr_nth rdD (Z.to_nat nd) i1 ltac:(lia)) ltac:(lia) RK) as RDOP.
      pose proof (code_read_val asegs m da (fws rdD (Z.to_nat nd)) i1 (rdD i1) TDC (f32arr_nth rdD (Z.to_nat nd) i1 ltac:(lia)) ltac:(lia) RK) as RDV.
      pose proof (drop_bound hold bits (code_bits (rdD i1)) ltac:(lia) HOLD) as HB.
      remember (hold / 2 ^ code_bits (rdD i1)) as h1 eqn:EH1.
      zs. cbv beta. rewrite (u8_val _ ROP).
      zs. setreg 22 (Z_to_bv 64 h1) ltac:(rewrite srl_div by lia; rewrite EH1; reflexivity). clear EH1.
      zs. rewrite T16.
      zs. setreg 23 (Z_to_bv 64 (bits - code_bits (rdD i1))) ltac:(rewrite swrap32_small by lia; reflexivity).
      zs. zs. rewrite T64. zs.
      zrunb [0x96fdc]. rewrite zx16_small by lia.
      zs. zs. rewrite mask_sllw by lia.
      pose proof (mod_pow2_bound h1 (code_op (rdD i1)) ltac:(lia)) as RJ.
      remember (h1 mod 2 ^ code_op (rdD i1)) as j eqn:EJ.
      pose proof (pow2_40 (bits - code_bits (rdD i1)) ltac:(lia)) as P40'.
      zs. setreg 11 (Z_to_bv 64 j) ltac:(rewrite land_mask_mod by lia; rewrite ?(Z.mod_small h1 18446744073709551616) by lia; rewrite EJ; reflexivity). clear EJ.
      zs. rewrite shl2. zs. rewrite shl2. zs. zs.
      destruct (SUB j RJ) as [NL2 TM2].
      assert (HK2 : 0 <= code_val (rdD i1) + j < nd) by lia.
      remember (code_val (rdD i1) + j) as k2 eqn:EK2.
      setreg 11 (Z_to_bv 64 (da + 4 * k2)) ltac:(f_equal; lia).
      pose proof (TDR _ HK2) as RK2. pose proof (code_bits_range (rdD k2)) as RCB2.
      pose proof (term_ok_bits _ _ _ TM2) as TB2.
      pose proof (code_read_bits asegs m da (fws rdD (Z.to_nat nd)) k2 (rdD k2) TDC (f32arr_nth rdD (Z.to_nat nd) k2 ltac:(lia)) ltac:(lia) RK2) as RDB2.
      assert (F1 : code_bits (rdD k2) <= bits - code_bits (rdD i1)) by lia.
      assert (F2 : bits - (bits - code_bits (rdD i1)) + (15 - db) <= 15) by lia.
      clear EK2 SUB RJ L1 L2 L3 L4 T16 T64 T240 Tnz HPO RDOP RDV RDB HEXT RK ROP RCB RCV NL2 PDB P40 P40' RI1.
      zrunb [0x9701c]. cbv beta. rewrite (u8_val _ RCB2). zs.
      eapply (if_dodist m v0 v24 fo _ _ _ _ _ _ len ci co _ _ bits _ (15 - db) INV0 HK2 TM2); lia.
  Qed.
End P.
End CANSEC1.
End IfA_decdist.

Module IfA_wcopy2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore If_lenbAnd2More.IfA_lit IfA_direct IfA_wcopy.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_f8 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Hypothesis WNZ : wsz <> 0.
  Notation CST := (cst FR fc gp tp SP Zs S D n OB osz lb la da).
  Notation WINV := (winv SP Zs S OB osz Wd wsz whave wnext lb db la da bo fw m1 sd id ni ai no ao msg mode hw bw).
  Notation SRC_OK := (src_ok OB osz Wd).
  Notation AT_LATCH := (at_latch FR fc gp tp SP Zs S D n OB osz Wd wsz whave wnext lb db la da bo m1 sd id ni ai no ao msg mode hw bw).

  Lemma if_w9c : forall (m : amem) (v0 : word) (fo : Z -> Z) (x10 x11 x13 x15 x16 x21 x29 : word) (fa cob rem ci ca hold bits : Z),
    WINV m v0 fo -> 3 <= rem <= 258 -> SRC_OK fa rem -> 0 <= cob -> cob + rem <= osz ->
    evtF asegs RNG (AT_LATCH ci (cob + rem) hold bits) (CST x10 x11 x13 x15 x16 x21 x29 fa cob rem ci ca hold bits 0x97540 m).
  Proof using All.
    intros until bits. intros INV0 REM SRC COB COBR.
    unfold cst, gms.
    zs.
    eapply evtF_cut.
    { eapply (if_c3loop RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                        sd id ni ai no ao msg mode hw bw CX WNZ (Z.to_nat rem) m v0 fo _ _ _ _ _ _ fa cob rem 0 rem ci ca hold bits INV0); try lia. exact SRC. }
    cbv beta. intros ms2 (m2 & y10 & y11 & y15 & y16 & y21 & y29 & fo2 & i2 & rem2 & -> & INV2 & REM2 & IL2 & I3).
    unfold cst, gms.
    zs. zs. setreg 7 (Z_to_bv 64 (OB + (cob + i2))) ltac:(f_equal; lia).
    zs. zbr0 K2.
    + replace (cob + rem) with (cob + i2 + rem2) by lia.
      eapply (if_wtail12 RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                         sd id ni ai no ao msg mode hw bw CX WNZ m2 v0 fo2 _ _ _ _ _ _ _ (fa + i2) (cob + i2) rem2 ci _ hold bits INV2); try lia.
      unfold src_ok in *. destruct SRC as [SRC|SRC]; [left| right]; lia.
    + replace (cob + rem) with (cob + i2) by lia.
      eapply (if_wtail0 RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                        sd id ni ai no ao msg mode hw bw CX WNZ m2 v0 fo2 _ _ _ _ _ _ _ (fa + i2) (cob + i2) rem2 ci _ hold bits INV2); lia.
  Qed.

  Lemma if_w10 : forall (m : amem) (v0 : word) (fo : Z -> Z) (x10 x11 x13 x15 x16 x21 x29 : word) (fa cob rem ci ca hold bits : Z),
    WINV m v0 fo -> 0 <= rem <= 2 -> SRC_OK fa rem -> 0 <= cob -> cob + rem <= osz ->
    evtF asegs RNG (AT_LATCH ci (cob + rem) hold bits) (CST x10 x11 x13 x15 x16 x21 x29 fa cob rem ci ca hold bits 0x974b4 m).
  Proof using All.
    intros until bits. intros INV0 REM SRC COB COBR.
    unfold cst, gms.
    zs. zbr0 K2.
    + replace (cob + rem) with cob by lia.
      eapply (if_wtail0 RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                        sd id ni ai no ao msg mode hw bw CX WNZ m v0 fo _ _ _ _ _ _ _ fa cob rem ci ca hold bits INV0); lia.
    + eapply (if_wtail12 RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                         sd id ni ai no ao msg mode hw bw CX WNZ m v0 fo _ _ _ _ _ _ _ fa cob rem ci ca hold bits INV0); try lia. exact SRC.
  Qed.
End P.
End CANSEC1.
End IfA_wcopy2.

Module IfA_wloop.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore If_lenbAnd2More.IfA_lit IfA_direct IfA_wcopy.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_f8 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Hypothesis WNZ : wsz <> 0.
  Notation GST := (gms SP Zs S D n OB osz lb la da gp tp FR fc).
  Notation WINV := (winv SP Zs S OB osz Wd wsz whave wnext lb db la da bo fw m1 sd id ni ai no ao msg mode hw bw).

  Definition w34 (x7 x10 x16 x21 : word) (fa len dist op cnt ci co hold bits pc : Z) (m : amem) : machine_state :=
    GST (Z_to_bv 64 (Zs + 8)) (Z_to_bv 64 fa) x7 (Z_to_bv 64 len) x10 (Z_to_bv 64 fa) (Z_to_bv 64 op) (Z_to_bv 64 cnt) x16
        (Z_to_bv 64 dist) x21 (Z_to_bv 64 (Zs + 32)) (Z_to_bv 64 (OB + co)) (Z_to_bv 64 (Z.shiftr (Zs + 8) 3 + 2147450880))
        ci co hold bits pc m.

  Definition w34_post (v0 : word) (fa len dist op cnt ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x10 x16 x21 : word) (fo' : Z -> Z),
      ms' = w34 (Z_to_bv 64 (OB + (co + cnt))) x10 x16 x21 (fa + cnt) len dist op 0 ci (co + cnt) hold bits 0x9752c m' /\ WINV m' v0 fo'.

  Lemma if_w34loop : forall (N : nat) (m : amem) (v0 : word) (fo : Z -> Z) (x7 x10 x16 x21 : word) (fa len dist op cnt ci co hold bits pc : Z),
    WINV m v0 fo -> (Z.to_nat cnt <= N)%nat ->
    1 <= cnt -> cnt <= 32768 -> Wd <= fa -> fa + cnt <= Wd + 32768 -> 0 <= co -> co + cnt <= osz ->
    pc = 0x973ac \/ pc = 0x97444 ->
    evtF asegs RNG (w34_post v0 fa len dist op cnt ci co hold bits) (w34 x7 x10 x16 x21 fa len dist op cnt ci co hold bits pc m).
  Proof using All.
    induction N as [|N IH]; intros until pc; intros [INV0 WINC] HN CNT CNT2 FA1 FA2 CO0 COC PC; [lia|].
    open_fctx CX. open_finv INV0. unfold w34, gms.
    destruct (WIN WNZ) as (_ & WD8 & WD0 & WDL & RWD & RSWD & DJW & SHW & DJSW). unfold ifW in DJW, DJSW.
    assert (DWO : Wd + 32768 <= OB \/ OB + osz <= Wd) by (cbn [disjoint_from] in DJW; lia).
    pose proof FWR as FWR0.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD DJW
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (E32 : Z.of_nat 32768 = 32768) by reflexivity.
    remember (OB + co) as C0 eqn:EC0.
    destruct PC as [-> | ->].
    all: first [zrunb [0x973d8] | zrunb [0x97470]]; cbv beta; byte_in b0 RB0 FWR0 FOR;
         out_store OUT FOR co C0 b0 OUT1 FOR1;
         pose proof (fupd8_range fo co b0 osz FOR RB0) as FOR1;
         do 4 zs; rewrite ?swrap32_small by lia; subst C0;
         setreg 17 (Z_to_bv 64 (OB + (co + 1))) ltac:(f_equal; lia);
         (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
            assert (INV' : WINV mx v0 (fupd8 fo co b0)) by (split; [close_finv| eassumption]) end);
         zs; zbr K;
         [ eapply evtF_mono;
           [ eapply (IH _ v0 _ _ _ _ _ (fa + 1) len dist op (cnt + -1) ci (co + 1) hold bits _ INV'); first [lia | left; reflexivity | right; reflexivity]
           | intros ms' HP; unfold w34_post in *;
             replace (fa + 1 + (cnt + -1)) with (fa + cnt) in HP by lia; replace (co + 1 + (cnt + -1)) with (co + cnt) in HP by lia; exact HP ]
         | zs; replace (cnt + -1) with 0 by lia;
           apply evtF_done; eexists; do 3 eexists; eexists;
           split; [unfold w34, gms; replace (fa + cnt) with (fa + 1) by lia; replace (co + cnt) with (co + 1) by lia; reflexivity| exact INV'] ].
  Qed.
End P.
End CANSEC1.
End IfA_wloop.

Module IfA_wcase.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore If_lenbAnd2More.IfA_lit IfA_direct IfA_win IfA_wcopy IfA_wcopy2
  IfA_wloop.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_f8 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Hypothesis WNZ : wsz <> 0.
  Notation GST := (gms SP Zs S D n OB osz lb la da gp tp FR fc).
  Notation WINV := (winv SP Zs S OB osz Wd wsz whave wnext lb db la da bo fw m1 sd id ni ai no ao msg mode hw bw).
  Notation W34 := (w34 FR fc gp tp SP Zs S D n OB osz lb la da).
  Notation AT_LATCH := (at_latch FR fc gp tp SP Zs S D n OB osz Wd wsz whave wnext lb db la da bo m1 sd id ni ai no ao msg mode hw bw).
  Notation KIT9C := (if_w9c RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw CX WNZ).
  Notation KIT10 := (if_w10 RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw CX WNZ).

  Lemma if_w88 : forall (m : amem) (v0 : word) (fo : Z -> Z) (x10 x16 x21 : word) (fa len dist op ci co hold bits : Z),
    WINV m v0 fo -> 1 <= op -> op < len <= 258 -> 1 <= dist -> 0 <= co - dist -> co + (len - op) <= osz ->
    evtF asegs RNG (AT_LATCH ci (co + (len - op)) hold bits)
      (W34 (Z_to_bv 64 (OB + co)) x10 x16 x21 fa len dist op 0 ci co hold bits 0x9752c m).
  Proof using All.
    intros until bits. intros INV0 OP LEN DIST CD COL.
    pose proof INV0 as [INV1 WINC]. open_fctx CX. open_finv INV1. unfold w34, gms.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS SHO DJO.
    zs. rewrite swrap32_small by lia. zs. zs.
    setreg 6 (Z_to_bv 64 (OB + (co - dist))) ltac:(f_equal; lia).
    zs. zs. zbr0 K.
    - eapply (KIT10 m v0 fo _ _ _ _ _ _ _ (OB + (co - dist)) co (len - op) ci co hold bits INV0); try lia. right. lia.
    - eapply (KIT9C m v0 fo _ _ _ _ _ _ _ (OB + (co - dist)) co (len - op) ci co hold bits INV0); try lia. right. lia.
  Qed.

  Lemma if_w00 : forall (m : amem) (v0 : word) (fo : Z -> Z) (x7 x10 x11 x13 x15 x16 x21 x29 : word) (fa len dist ci co hold bits : Z),
    WINV m v0 fo -> 3 <= len <= 258 -> Wd <= fa -> fa + len <= Wd + 32768 -> 0 <= co -> co + len <= osz ->
    evtF asegs RNG (AT_LATCH ci (co + len) hold bits)
      (GST (Z_to_bv 64 (Zs + 8)) (Z_to_bv 64 fa) x7 (Z_to_bv 64 len) x10 x11 x13 x15 x16 (Z_to_bv 64 dist) x21
           (Z_to_bv 64 (Zs + 32)) x29 (Z_to_bv 64 (Z.shiftr (Zs + 8) 3 + 2147450880)) ci co hold bits 0x974a4 m).
  Proof using All.
    intros until bits. intros INV0 LEN FA1 FA2 CO0 COL.
    pose proof INV0 as [INV1 WINC]. open_fctx CX. open_finv INV1. unfold gms.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS SHO DJO.
    zs. zs. zs. zs. zbr K.
    eapply (KIT9C m v0 fo _ _ _ _ _ _ _ fa co len ci co hold bits INV0); try lia. left. lia.
  Qed.

  Notation WST := (wst FR fc gp tp SP Zs S D n OB osz lb la da).
  Notation DINV m v0 fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 (Z_to_bv 64 (Z.shiftr Zs 3 + 2147450880))
                              (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) sd id ni ai no ao msg mode hw bw fo).
  Notation KITLOOP := (if_w34loop RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw CX WNZ).

  Lemma winv_of : forall m v0 fo, DINV m v0 fo -> WINV m v0 fo.
  Proof using CX WNZ.
    intros m v0 fo INV0. split; [exact INV0|].
    open_fctx CX. destruct INV0 as (_ & MU & WM & _). unfold ifW in MU.
    destruct (WIN WNZ) as (WARR & _ & _ & _ & _ & _ & DJW & _). unfold ifW in DJW.
    eapply f8arr_transport; [exact WARR| exact MU| exact WM|]. exact DJW.
  Qed.

  Lemma if_w0 : forall (m : amem) (v0 : word) (fo : Z -> Z) (x1 x6 x10 x15 x16 x21 : word) (len dist op ci co hold bits : Z),
    DINV m v0 fo -> 3 <= len <= 258 -> 1 <= dist -> op = dist - (co - bo) -> 1 <= op <= whave -> wnext = 0 -> bo <= co -> co + 258 <= osz ->
    evtF asegs RNG (AT_LATCH ci (co + len) hold bits)
      (WST x1 x6 x10 (Z_to_bv 64 wnext) x15 x16 x21 len dist op ci co hold bits 0x97380 m).
  Proof using All.
    intros until bits. intros INV0 LEN DIST EOP OP WN0 BCO CO258.
    pose proof (winv_of m v0 fo INV0) as WINV0.
    open_fctx CX. open_finv INV0. unfold wst, gms.
    assert (EW : wsz = 32768) by lia.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS SHO DJO.
    zs. zs. zs. rewrite swrap32_small by lia. zs. zs. rewrite (Z.mod_small _ 4294967296) by lia.
    zs. zs.
    setreg 6 (Z_to_bv 64 (Wd + (wsz - op))) ltac:(f_equal; lia).
    zs. zbr0 K.
    -
      eapply (if_w00 m v0 fo _ _ _ _ _ _ _ _ (Wd + (wsz - op)) len dist ci co hold bits WINV0); lia.
    - zs. zs. zs.
      setreg 11 (Z_to_bv 64 (Wd + (wsz - op))) ltac:(f_equal; lia).
      eapply evtF_cut.
      { eapply (KITLOOP (Z.to_nat op) m v0 fo _ _ _ _ (Wd + (wsz - op)) len dist op op ci co hold bits 0x973ac WINV0); lia. }
      cbv beta. intros ms2 (m2 & y10 & y16 & y21 & fo2 & -> & INV2).
      replace (co + len) with (co + op + (len - op)) by lia.
      eapply (if_w88 m2 v0 fo2 _ _ _ _ len dist op ci (co + op) hold bits INV2); lia.
  Qed.

  Lemma if_wc : forall (m : amem) (v0 : word) (fo : Z -> Z) (x6 x10 x15 x16 x21 : word) (len dist op ci co hold bits : Z),
    DINV m v0 fo -> 3 <= len <= 258 -> 1 <= dist -> op = dist - (co - bo) -> 1 <= op <= whave -> op <= wnext -> bo <= co -> co + 258 <= osz ->
    evtF asegs RNG (AT_LATCH ci (co + len) hold bits)
      (WST (Z_to_bv 64 (Zs + 8)) x6 x10 (Z_to_bv 64 wnext) x15 x16 x21 len dist op ci co hold bits 0x97420 m).
  Proof using All.
    intros until bits. intros INV0 LEN DIST EOP OP WNO BCO CO258.
    pose proof (winv_of m v0 fo INV0) as WINV0.
    open_fctx CX. open_finv INV0. unfold wst, gms.
    assert (EW : wsz = 32768) by lia.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS SHO DJO.
    zs. rewrite swrap32_small by lia. zs. zs. rewrite (Z.mod_small _ 4294967296) by lia.
    zs. zs.
    setreg 6 (Z_to_bv 64 (Wd + (wnext - op))) ltac:(f_equal; lia).
    zs. zbr0 K.
    -
      eapply (if_w00 m v0 fo _ _ _ _ _ _ _ _ (Wd + (wnext - op)) len dist ci co hold bits WINV0); lia.
    - zs. zs. zs.
      setreg 11 (Z_to_bv 64 (Wd + (wnext - op))) ltac:(f_equal; lia).
      eapply evtF_cut.
      { eapply (KITLOOP (Z.to_nat op) m v0 fo _ _ _ _ (Wd + (wnext - op)) len dist op op ci co hold bits 0x97444 WINV0); lia. }
      cbv beta. intros ms2 (m2 & y10 & y16 & y21 & fo2 & -> & INV2).
      replace (co + len) with (co + op + (len - op)) by lia.
      eapply (if_w88 m2 v0 fo2 _ _ _ _ len dist op ci (co + op) hold bits INV2); lia.
  Qed.
End P.
End CANSEC1.
End IfA_wcase.

Module IfA_wwrap.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore If_lenbAnd2More.IfA_lit IfA_direct IfA_win IfA_wcopy IfA_wcopy2
  IfA_wloop IfA_wcase.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_f8 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Hypothesis WNZ : wsz <> 0.
  Notation GST := (gms SP Zs S D n OB osz lb la da gp tp FR fc).
  Notation WINV := (winv SP Zs S OB osz Wd wsz whave wnext lb db la da bo fw m1 sd id ni ai no ao msg mode hw bw).
  Notation AT_LATCH := (at_latch FR fc gp tp SP Zs S D n OB osz Wd wsz whave wnext lb db la da bo m1 sd id ni ai no ao msg mode hw bw).
  Notation WST := (wst FR fc gp tp SP Zs S D n OB osz lb la da).
  Notation DINV m v0 fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 (Z_to_bv 64 (Z.shiftr Zs 3 + 2147450880))
                              (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) sd id ni ai no ao msg mode hw bw fo).
  Notation WINV_OF := (winv_of RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw CX WNZ).

  Notation SH8 := (Z_to_bv 64 (Z.shiftr (Zs + 8) 3 + 2147450880)).
  Definition w1 (x10 x13 x21 : word) (fa len dist opw cnt ci co hold bits pc : Z) (m : amem) : machine_state :=
    GST (Z_to_bv 64 (Zs + 8)) (Z_to_bv 64 fa) (Z_to_bv 64 fa) (Z_to_bv 64 len) x10 (Z_to_bv 64 (OB + co + 1)) x13 (Z_to_bv 64 opw) (Z_to_bv 64 cnt)
        (Z_to_bv 64 dist) x21 (Z_to_bv 64 (Zs + 32)) (Z_to_bv 64 (OB + co)) SH8 ci co hold bits pc m.
  Definition w1_post (v0 : word) (fa len dist opw cnt ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x21 : word) (fo' : Z -> Z),
      ms' = w1 (Z_to_bv 64 (OB + (co + cnt))) (Z_to_bv 64 (OB + (co + cnt))) x21 (fa + cnt) len dist opw 0 ci (co + cnt) hold bits 0x9764c m' /\ WINV m' v0 fo'.

  Lemma if_w1loop : forall (N : nat) (m : amem) (v0 : word) (fo : Z -> Z) (x10 x13 x21 : word) (fa len dist opw cnt ci co hold bits : Z),
    WINV m v0 fo -> (Z.to_nat cnt <= N)%nat ->
    1 <= cnt -> cnt <= 32768 -> Wd <= fa -> fa + cnt <= Wd + 32768 -> 0 <= co -> co + cnt <= osz ->
    evtF asegs RNG (w1_post v0 fa len dist opw cnt ci co hold bits) (w1 x10 x13 x21 fa len dist opw cnt ci co hold bits 0x97160 m).
  Proof using All.
    induction N as [|N IH]; intros until bits; intros [INV0 WINC] HN CNT CNT2 FA1 FA2 CO0 COC; [lia|].
    open_fctx CX. open_finv INV0. unfold w1, gms.
    destruct (WIN WNZ) as (_ & WD8 & WD0 & WDL & RWD & RSWD & DJW & SHW & DJSW). unfold ifW in DJW, DJSW.
    assert (DWO : Wd + 32768 <= OB \/ OB + osz <= Wd) by (cbn [disjoint_from] in DJW; lia).
    pose proof FWR as FWR0.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD DJW
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (E32 : Z.of_nat 32768 = 32768) by reflexivity.
    remember (OB + co) as C0 eqn:EC0.
    zrunb [0x97190]. cbv beta. byte_in b0 RB0 FWR0 FOR.
    out_store OUT FOR co C0 b0 OUT1 FOR1.
    pose proof (fupd8_range fo co b0 osz FOR RB0) as FOR1.
    do 5 zs. rewrite ?swrap32_small by lia. subst C0.
    setreg 17 (Z_to_bv 64 (OB + (co + 1))) ltac:(f_equal; lia).
    setreg 11 (Z_to_bv 64 (OB + (co + 1) + 1)) ltac:(f_equal; lia).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (INV' : WINV mx v0 (fupd8 fo co b0)) by (split; [close_finv| eassumption]) end.
    zs. zbr0 K.
    - eapply evtF_mono.
      + eapply (IH _ v0 _ _ _ _ (fa + 1) len dist opw (cnt + -1) ci (co + 1) hold bits INV'); lia.
      + intros ms' HP. unfold w1_post in *.
        replace (fa + 1 + (cnt + -1)) with (fa + cnt) in HP by lia. replace (co + 1 + (cnt + -1)) with (co + cnt) in HP by lia. exact HP.
    - zs. replace (cnt + -1) with 0 by lia.
      apply evtF_done. eexists. eexists. eexists.
      split; [unfold w1, gms; replace (fa + cnt) with (fa + 1) by lia; replace (co + cnt) with (co + 1) by lia; reflexivity| exact INV'].
  Qed.

  Definition w2 (x6 x7 x11 x21 x29 : word) (fa len dist cnt ci co hold bits pc : Z) (m : amem) : machine_state :=
    GST (Z_to_bv 64 (Zs + 8)) x6 x7 (Z_to_bv 64 len) (Z_to_bv 64 (OB + co)) x11 (Z_to_bv 64 (OB + co)) (Z_to_bv 64 cnt) (Z_to_bv 64 (OB + (fa - OB)))
        (Z_to_bv 64 dist) x21 (Z_to_bv 64 (Zs + 32)) x29 SH8 ci (fa - OB) hold bits pc m.
  Definition w2_post (v0 : word) (fa len dist cnt ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x6 x11 x21 x29 : word) (fo' : Z -> Z),
      ms' = w2 x6 (Z_to_bv 64 (OB + (co + cnt))) x11 x21 x29 (fa + cnt) len dist 0 ci (co + cnt) hold bits 0x976d8 m' /\ WINV m' v0 fo'.

  Lemma if_w2loop : forall (N : nat) (m : amem) (v0 : word) (fo : Z -> Z) (x6 x7 x11 x21 x29 : word) (fa len dist cnt ci co hold bits : Z),
    WINV m v0 fo -> (Z.to_nat cnt <= N)%nat ->
    1 <= cnt -> cnt <= 32768 -> Wd <= fa -> fa + cnt <= Wd + 32768 -> 0 <= co -> co + cnt <= osz ->
    evtF asegs RNG (w2_post v0 fa len dist cnt ci co hold bits) (w2 x6 x7 x11 x21 x29 fa len dist cnt ci co hold bits 0x97660 m).
  Proof using All.
    induction N as [|N IH]; intros until bits; intros [INV0 WINC] HN CNT CNT2 FA1 FA2 CO0 COC; [lia|].
    open_fctx CX. open_finv INV0. unfold w2, gms.
    destruct (WIN WNZ) as (_ & WD8 & WD0 & WDL & RWD & RSWD & DJW & SHW & DJSW). unfold ifW in DJW, DJSW.
    assert (DWO : Wd + 32768 <= OB \/ OB + osz <= Wd) by (cbn [disjoint_from] in DJW; lia).
    pose proof FWR as FWR0.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD DJW
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (E32 : Z.of_nat 32768 = 32768) by reflexivity.
    remember (OB + co) as C0 eqn:EC0.
    zrunb [0x9768c]. cbv beta. byte_in b0 RB0 FWR0 FOR.
    out_store OUT FOR co C0 b0 OUT1 FOR1.
    pose proof (fupd8_range fo co b0 osz FOR RB0) as FOR1.
    do 4 zs. rewrite ?swrap32_small by lia. subst C0.
    setreg 10 (Z_to_bv 64 (OB + (co + 1))) ltac:(f_equal; lia).
    setreg 17 (Z_to_bv 64 (OB + (fa + 1 - OB))) ltac:(f_equal; lia).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (INV' : WINV mx v0 (fupd8 fo co b0)) by (split; [close_finv| eassumption]) end.
    zs. zbr0 K.
    - eapply evtF_mono.
      + eapply (IH _ v0 _ _ _ _ _ _ (fa + 1) len dist (cnt + -1) ci (co + 1) hold bits INV'); lia.
      + intros ms' HP. unfold w2_post in *.
        replace (fa + 1 + (cnt + -1)) with (fa + cnt) in HP by lia. replace (co + 1 + (cnt + -1)) with (co + cnt) in HP by lia. exact HP.
    - zs. replace (cnt + -1) with 0 by lia.
      apply evtF_done. eexists. do 4 eexists. eexists.
      split; [unfold w2, gms; replace (fa + cnt) with (fa + 1) by lia; replace (co + cnt) with (co + 1) by lia; reflexivity| exact INV'].
  Qed.

  Notation KIT9C := (if_w9c RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw CX WNZ).
  Notation KIT10 := (if_w10 RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw CX WNZ).
  Notation KIT00 := (if_w00 RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw CX WNZ).

  Lemma if_ww : forall (m : amem) (v0 : word) (fo : Z -> Z) (x6 x10 x15 x16 x21 : word) (len dist op ci co hold bits : Z),
    DINV m v0 fo -> 3 <= len <= 258 -> 1 <= dist -> op = dist - (co - bo) -> 1 <= op <= whave -> 0 < wnext < op -> bo <= co -> co + 258 <= osz ->
    evtF asegs RNG (AT_LATCH ci (co + len) hold bits)
      (WST (Z_to_bv 64 (Zs + 8)) x6 x10 (Z_to_bv 64 wnext) x15 x16 x21 len dist op ci co hold bits 0x97130 m).
  Proof using All.
    intros until bits. intros INV0 LEN DIST EOP OP WNO BCO CO258.
    pose proof (WINV_OF m v0 fo INV0) as WINV0.
    open_fctx CX. open_finv INV0. unfold wst, gms.
    assert (EW : wsz = 32768) by lia.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS SHO DJO.
    zs. zs. rewrite swrap32_small by lia. zs. zs. rewrite (Z.mod_small _ 4294967296) by lia.
    zs. rewrite swrap32_small by lia. zs. zs.
    zs. zbr0 K.
    -
      eapply (KIT00 m v0 fo _ _ _ _ _ _ _ _ (Wd + (wnext + wsz - op)) len dist ci co hold bits WINV0); lia.
    - zrunb [0x97160].
      eapply evtF_cut.
      { eapply (if_w1loop (Z.to_nat (op - wnext)) m v0 fo _ _ _ (Wd + (wnext + wsz - op)) len dist (op - wnext) (op - wnext) ci co hold bits WINV0); lia. }
      cbv beta. intros ms2 (m2 & y21 & fo2 & -> & INV2).
      clear MI MU WM FRM STRM SSC OUT FOR.
      pose proof INV2 as [INV2' WINC2]. open_finv INV2'. unfold w1, gms.
      remember (co + (op - wnext)) as co2 eqn:ECO2.
      zs. rewrite swrap32_small by lia. zs. zs. zbr0 K2.
      +
        zs. zs. zs. zs. zs. replace (co + len) with (co2 + (len - (op - wnext))) by lia. zbr0 K3.
        * eapply evtF_eq; [| eapply (KIT10 m2 v0 fo2 _ _ _ _ _ _ _ Wd co2 (len - (op - wnext)) ci co2 hold bits INV2); try lia; left; lia].
          unfold cst, gms. reflexivity.
        * zs. eapply evtF_eq; [| eapply (KIT9C m2 v0 fo2 _ _ _ _ _ _ _ Wd co2 (len - (op - wnext)) ci co2 hold bits INV2); try lia; left; lia].
          unfold cst, gms. reflexivity.
      +
        zs. zs.
        setreg 17 (Z_to_bv 64 (OB + (Wd - OB))) ltac:(f_equal; lia).
        eapply evtF_cut.
        { eapply evtF_eq; [| eapply (if_w2loop (Z.to_nat wnext) m2 v0 fo2 _ _ _ _ _ Wd (len - (op - wnext)) dist wnext ci co2 hold bits INV2); lia].
          unfold w2, gms. reflexivity. }
        cbv beta. intros ms3 (m3 & z6 & z11 & z21 & z29 & fo3 & -> & INV3).
        clear MI MU WM FRM STRM SSC OUT FOR.
        pose proof INV3 as [INV3' WINC3]. open_finv INV3'. unfold w2, gms.
        remember (co2 + wnext) as co3 eqn:ECO3.
        zs. zs. rewrite swrap32_small by lia. zs.
        setreg 6 (Z_to_bv 64 (OB + (co3 - dist))) ltac:(f_equal; lia).
        zs. zs. zs. zbr0 K3.
        * replace (co + len) with (co3 + (len - (op - wnext) - wnext)) by lia.
          eapply evtF_eq; [| eapply (KIT9C m3 v0 fo3 _ _ _ _ _ _ _ (OB + (co3 - dist)) co3 (len - (op - wnext) - wnext) ci _ hold bits INV3); try lia; right; lia].
          unfold cst, gms. reflexivity.
        * zs. replace (co + len) with (co3 + (len - (op - wnext) - wnext)) by lia.
          eapply evtF_eq; [| eapply (KIT10 m3 v0 fo3 _ _ _ _ _ _ _ (OB + (co3 - dist)) co3 (len - (op - wnext) - wnext) ci _ hold bits INV3); try lia; right; lia].
          unfold cst, gms. reflexivity.
  Qed.
End P.
End CANSEC1.
End IfA_wwrap.
