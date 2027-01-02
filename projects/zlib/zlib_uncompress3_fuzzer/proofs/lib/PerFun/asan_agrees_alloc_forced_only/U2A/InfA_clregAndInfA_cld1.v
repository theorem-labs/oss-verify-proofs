(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_length.v, SHA-256
   af3a78872b9ebf512ef6938043eef6d387d3c56f7af6acbc9fb0979f20f229ff and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_cld1.v, SHA-256
   78cf9bfc1dac2aeb4194ea81ed4b4cac52e9c282a9e9268289a9585e1099d2b0 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_clreg.v, SHA-256
   4e82673809e19ee28d7aad21b6c0fb91f5ba77e298a79183dd5c8792bc1698af and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_llpost.v, SHA-256
   30286317c052c38a7e0af08c650fb9d424586acbc7aa139852d1621e0745f4a1; 4 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_clregAnd3More.v, SHA-256
   fc99e79b8062340dff849a649a2dda0e8602b5a43327128da3ea1a7d8d27b3f8; 2 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_clregAndInfA_cld1.v, SHA-256
   9c568c944fbfaf1107be2a9d1b34f71226fd8fa66f486f928a0a39a94f266643; with the module paths and addresses of this target.
   *)
(* 2 modules, each named after the file that it was; other files name them InfA_clregAndInfA_cld1.<module>:
   InfA_cld1, InfA_clreg. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals Tac InitMem StoreFast LiaTuning ZifyLit MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells ABase ABytes AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general
  AsanMemset_code_generalAndC8_2_general2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2ABlobAndU2AStore InfAGlue InfPure_entryAnd3More InfPure_type InfPure_w7 InfPure_table
  InfPure_cldAnd2More U2AObj U2GlueAndU2Client U2IfaceAnd2More InfABase InfAKit Inf_uwAnd6More InfA_w7pull
  InfA_garmcAndInfA_garmv InfATables InfA_w7tab InfA_w6kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module InfA_cld1.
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
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_type InfPure_w7
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table
  InfPure_cldAnd2More.InfPure_itab InfPure_cldAnd2More.InfPure_cld.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2IfaceAnd2More.U2AIface InfABase InfAKit Inf_uwAnd6More.InfA_w7base
  Inf_uwAnd6More.InfA_w6base InfA_w7pull InfA_garmcAndInfA_garmv.InfA_garmc.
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

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation VIS cx ly st lf cf wf fo v0 v8 v16 v240 v504 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v240 v504 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).

  Notation GARMC cx ly Lb X := (garmc_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).

  (* CLD_RET re-derived from the 1.4 listing. It is the state at the return of either inflate_table call of the codelens
     DONE block (LENS, DISTS). The callee-saved registers are as CLDONE_MS leaves them, with s6 = (S+160)sh set and s10
     = (S+152)sh; the path between the two calls writes no s register. ra = the return address, a0 = the return value,
     and the caller-saved registers are free (inf_itcall frees them). *)
  Definition CLD_RET (cx : ictx) (ly : ilay) (st : ist) (RA rv : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x23 x28 x29 x30 x31 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 RA) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 x7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) (Z_to_bv 64 rv) x11 x12 x13 x14 x15 x16 x17
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 2147450880)
            (Z_to_bv 64 (Z.shiftr (c_p cx + 160) 3 + 2147450880)) x23 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
            (Z_to_bv 64 (Z.shiftr (c_p cx + 152) 3 + 2147450880)) (Z_to_bv 64 (c_n cx - t_cin st)) x28 x29 x30 x31)
       FR (Z_to_bv 64 RA) fc None m (seg_rom asegs).

  (* the DISTS return. rv = 0: ret := 0, mode := LEN_, reload ra a0 t3 t4 t5 t6 s10, then the LEN_ arm, NOT reloading t2
     and leaving slot 504 = the codelens arm's (S+148)sh: hence GARMC (InfA_garmc), not GARM. rv <> 0: ret := rv, msg :=
     .str.13, mode := BAD, reload t4 t3 t6 t2 -> DISP. VIS: slot 112 (v8) = left (t4 is reloaded from it), slot 488
     (v16) = (S+108)>>3 (the codelens arm never writes it, and LEN reads it), slot 496 (vnext) = next (s10 is reloaded
     from it). *)
  Lemma cld_post2 : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v240 v504 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x23 x28 x29 x30 x31 : word) (m : amem) (rv B : Z),
    GARMC cx ly 0x90cac LEN_ ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = CODELENS -> IDefs.RNG cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) v240 v504 (Z_to_bv 64 (c_q cx + t_cin st)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m ->
    HIDm cx ly m -> KALLB cx ly B ->
    (rv = 0 \/ rv = 1 \/ rv = -1) ->
    (rv = 0 -> sinv cx (st_len_ st) lf cf /\ meas cx (st_len_ st) <= B) ->
    (rv <> 0 -> sinv cx (st_badr st (rv mod 18446744073709551616)) lf cf /\ meas cx (st_badr st (rv mod 18446744073709551616)) < B) ->
    evtF asegs RNG POST (CLD_RET cx ly st 0x900e8 rv x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x23 x28 x29 x30 x31 m).
  Proof.
    intros until B. intros HLEN_ CTX PAYR PLEN MODE RN0 ARR VIS HID KA RET HOK HBAD.
    pose proof KA as (KD & KB & KL & KLV).
    unfold CLD_RET.
    inf_arm_open_rn. subst mode.
    destruct RET as [E|[E|E]]; subst rv.
    -
      destruct (HOK eq_refl) as (SI' & ME'). unfold st_len_ in SI', ME'. icx_cbn.
      zrunb [0x90cac].
      eapply (HLEN_ (IST LEN_ last flags cin cout hold bits out 0 len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact CTX0| exact PAYR| exact PLEN| reflexivity| exact SI'| exact ARR| change LEN_ with 16199; inf_vis_close| inf_hid_close
        | eapply KALL_mono; [| split; [exact KD| split; [exact KB| split; [exact KL| exact KLV]]]]; exact ME'].
    -
      destruct (HBAD ltac:(lia)) as (SI' & ME'). change (1 mod 18446744073709551616) with 1 in SI', ME'. unfold st_badr in SI', ME'. icx_cbn.
      zrunb [0x8e2dc].
      eapply (KD (IST BAD last flags cin cout hold bits out 1 len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact SI'| exact ME'| exact ARR| change BAD with 16209; inf_vis_close| inf_hid_close].
    -
      destruct (HBAD ltac:(lia)) as (SI' & ME'). change ((-1) mod 18446744073709551616) with 18446744073709551615 in SI', ME'. unfold st_badr in SI', ME'. icx_cbn.
      replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply bv_eq; reflexivity).
      zrunb [0x8e2dc].
      eapply (KD (IST BAD last flags cin cout hold bits out 18446744073709551615 len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact SI'| exact ME'| exact ARR| change BAD with 16209; inf_vis_close| inf_hid_close].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
End InfA_cld1.

Module InfA_clreg.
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
Import AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2ABlobAndU2AStore.U2AStore U2IfaceAnd2More.U2AIface InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables
  InfPure_entryAnd3More.InfPure
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_type InfPure_w7
  InfPure_entryAnd3More.InfPure_w7d U2AArrAnd3More.InfAGlue_w7 Inf_uwAnd6More.InfA_w7base InfA_w7tab InfA_w7pull
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfA_w6kit.
Import StepFAndExecF.StepF.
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

Lemma zext32_shift31 : forall x, 0 <= x < 4294967296 ->
  Z.shiftr (Z.shiftl x 32 mod 18446744073709551616) 31 = 2 * x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; lia).
  change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

(* the codelens snippets at 1.4:
   - 1.4 keeps hold in s4 (x20) and the input count in s11 (x27), where 1.3.1 had s10 (x26) and s8 (x24);
   - 1.4 keeps next_in in frame slot 496 and lens in slot 400, so cl_mask, cl_fill_a and the pull steps stop before a
   frame access, which the caller steps with its own memory facts;
   - cl_dec_adv, cl_x17, cl_x18 and cl_padv16/17/18 are the decode loop's tail, the 17 / 18 tails, and the repeat-16 /
   17 / 18 pull bodies. *)
Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variables (RNG : footprint) (POST : machine_state -> Prop).

  (* li a3,-1; sllw a1,a3,a1; not t0,a1; mv t2,s11 *)
  Lemma cl_mask : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lb : Z),
    1 <= lb <= 15 ->
    (forall (x11' x13' : word), evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (2 ^ lb - 1)) x6 x27 x8 x9 x10 x11' x12 x13' x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f57c) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 lb) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f56c) fc None m (seg_rom asegs)).
  Proof.
    intros until lb. intros LB K.
    zs. zs. zs.
    rewrite (mask_sllw lb) by lia.
    zs.
    apply K.
  Qed.

  (* and t4,t0,s4; sll a1,t4,2; add a1,a6,a1; add a1,a1,1 *)
  Lemma cl_idx_a : forall (x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA lb H : Z),
    0 <= H < 18446744073709551616 -> 1 <= lb <= 15 -> 0 <= TA < 140737488355328 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (2 ^ lb - 1)) x6 x7 x8 x9 x10 (Z_to_bv 64 (TA + 4 * (H mod 2 ^ lb) + 1)) x12 x13 x14 x15 (Z_to_bv 64 TA) x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 x27 x28 (Z_to_bv 64 (H mod 2 ^ lb)) x30 x31) FR (Z_to_bv 64 0x8f590) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (2 ^ lb - 1)) x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 TA) x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f580) fc None m (seg_rom asegs)).
  Proof.
    intros until H. intros HH LB TAR K.
    pose proof (pow2_le_15 lb ltac:(lia)) as P15. pose proof (mod_pow2_bound H lb ltac:(lia)) as MR.
    zs. rewrite (root_idx H lb) by lia.
    zs. rewrite shl2.
    zs. zs.
    exact K.
  Qed.

  (* sll t4,t4,2; add a1,a6,t4; add a1,a1,2 *)
  Lemma cl_vaddr : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA i : Z),
    0 <= i < 32768 -> 0 <= TA < 140737488355328 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (TA + 4 * i + 2)) x12 x13 x14 x15 (Z_to_bv 64 TA) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 (Z_to_bv 64 (4 * i)) x30 x31) FR (Z_to_bv 64 0x8f664) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 TA) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 (Z_to_bv 64 i) x30 x31) FR (Z_to_bv 64 0x8f658) fc None m (seg_rom asegs)).
  Proof.
    intros until i. intros HI TAR K.
    zs. rewrite shl2.
    zs. zs.
    exact K.
  Qed.

  (* sll a3,a3,t5; add s4,a3,s4; and t4,t0,s4; sll a3,t4,2; add a3,a6,a3; add a3,a3,1 *)
  Lemma cl_pull_idx : forall (x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 x12 x14 x15 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA lb H B c : Z),
    0 <= c < 256 -> 0 <= B <= 40 -> 0 <= H < 2 ^ B -> 1 <= lb <= 15 -> 0 <= TA < 140737488355328 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (2 ^ lb - 1)) x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 (TA + 4 * ((H + c * 2 ^ B) mod 2 ^ lb) + 1)) x14 x15 (Z_to_bv 64 TA) x17 x18 x19 (Z_to_bv 64 (H + c * 2 ^ B)) x21 x22 x23 x24 x25 x26 x27 x28 (Z_to_bv 64 ((H + c * 2 ^ B) mod 2 ^ lb)) (Z_to_bv 64 B) x31) FR (Z_to_bv 64 0x8f5f4) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (2 ^ lb - 1)) x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 c) x14 x15 (Z_to_bv 64 TA) x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 x27 x28 x29 (Z_to_bv 64 B) x31) FR (Z_to_bv 64 0x8f5dc) fc None m (seg_rom asegs)).
  Proof.
    intros until c. intros HC HB HH LB TAR K.
    pose proof (pow2_le_15 lb ltac:(lia)) as P15. pose proof (pull_bound H B c ltac:(lia) HH HC) as PB. pose proof (pow2_48 (B + 8) ltac:(lia)) as P48.
    pose proof (mod_pow2_bound (H + c * 2 ^ B) lb ltac:(lia)) as MR.
    zs. zs. rewrite (pull_hold H c B) by lia.
    zs. rewrite (root_idx (H + c * 2 ^ B) lb) by lia.
    zs. rewrite shl2.
    zs. zs.
    exact K.
  Qed.

  (* add t5,t5,8; addw t1,t1,8; add a1,a1,1; addw s11,s11,-1 *)
  Lemma cl_dec_adv : forall (x1 x2 x3 x4 x5 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (D n ci B : Z),
    0 <= B <= 40 -> 0 <= ci < n -> n < 67108864 -> 0 <= D < 140737488355328 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 (B + 8)) x7 x8 x9 x10 (Z_to_bv 64 (D + (ci + 1))) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (n - (ci + 1))) x28 x29 (Z_to_bv 64 (B + 8)) x31) FR (Z_to_bv 64 0x8f620) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 (Z_to_bv 64 (D + ci)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (n - ci)) x28 x29 (Z_to_bv 64 B) x31) FR (Z_to_bv 64 0x8f610) fc None m (seg_rom asegs)).
  Proof.
    intros until B. intros HB HC HN HD K.
    zs. zs. zs. zs.
    replace (D + ci + 1) with (D + (ci + 1)) by lia. replace (n - ci + -1) with (n - (ci + 1)) by lia.
    exact K.
  Qed.

  (* addw t4,a7,1; sll a7,a7,32 *)
  Lemma cl_sym_a : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (j : Z),
    0 <= j < 320 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 (Z_to_bv 64 (j * 4294967296)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 (Z_to_bv 64 (j + 1)) x30 x31) FR (Z_to_bv 64 0x8f690) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 (Z_to_bv 64 j) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f688) fc None m (seg_rom asegs)).
  Proof.
    intros until j. intros HJ K.
    zs. zs. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 32) with 4294967296.
    exact K.
  Qed.

  (* srl a1,a7,31 *)
  Lemma cl_sym_b : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (j : Z),
    0 <= j < 320 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (2 * j)) x12 x13 x14 x15 x16 (Z_to_bv 64 (j * 4294967296)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f69c) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 (Z_to_bv 64 (j * 4294967296)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f698) fc None m (seg_rom asegs)).
  Proof.
    intros until j. intros HJ K.
    zs. rewrite Z.shiftr_div_pow2 by lia. replace (j * 4294967296 / 2 ^ 31) with (2 * j) by (change 4294967296 with (2 * 2 ^ 31); rewrite Z.mul_assoc, Z.div_mul by lia; lia).
    exact K.
  Qed.

  (* srl s4,s4,a3; subw s3,t1,a3 *)
  Lemma cl_drop : forall (x1 x2 x3 x4 x5 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (H B hb : Z),
    0 <= H < 2 ^ B -> 0 <= hb <= B -> B <= 40 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 x11 x12 (Z_to_bv 64 hb) x14 x15 x16 x17 x18 (Z_to_bv 64 (B - hb)) (Z_to_bv 64 (H / 2 ^ hb)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f6bc) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 x11 x12 (Z_to_bv 64 hb) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f6b4) fc None m (seg_rom asegs)).
  Proof.
    intros until hb. intros HH HB B40 K.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 B ltac:(lia)) as
      P40.
    zs. rewrite (srl_div H hb) by lia.
    zs.
    exact K.
  Qed.

  (* sll a1,a7,32; srl a1,a1,31 (the caller then loads lens from slot 400 and adds) *)
  Lemma cl_fill_a : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (k : Z),
    0 <= k < 320 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (2 * k)) x12 x13 x14 x15 x16 (Z_to_bv 64 k) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f8c4) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 (Z_to_bv 64 k) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f8bc) fc None m (seg_rom asegs)).
  Proof.
    intros until k. intros HK K.
    zs. zs. rewrite (zext32_shift31 k) by lia.
    exact K.
  Qed.

  (* li t2,0; srl a1,s4,a3; subw s3,t1,a3; and a3,a1,7; srl s4,a1,3; add a3,a3,3; addw s3,s3,-3; j *)
  Lemma cl_x17 : forall (x1 x2 x3 x4 x5 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (H B hb : Z),
    0 <= H < 2 ^ B -> 1 <= hb -> hb + 3 <= B -> B <= 40 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) (Z_to_bv 64 0) x8 x9 x10 (Z_to_bv 64 (H / 2 ^ hb)) x12 (Z_to_bv 64 (H / 2 ^ hb mod 8 + 3)) x14 x15 x16 x17 x18 (Z_to_bv 64 (B - hb - 3)) (Z_to_bv 64 (H / 2 ^ hb / 8)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f8ac) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 x11 x12 (Z_to_bv 64 hb) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f814) fc None m (seg_rom asegs)).
  Proof.
    intros until hb. intros HH HB1 HB B40 K.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 B ltac:(lia)) as
      P40. pose proof (drop_bound H B hb
      ltac:(lia) HH) as DB. pose proof
        (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 (B - hb) ltac:(lia)) as
        P40'.
    zs. zs. rewrite (srl_div H hb) by lia.
    zs. zs. replace (Z.land (H / 2 ^ hb) 7) with (H / 2 ^ hb mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    zs. rewrite (Z.shiftr_div_pow2 (H / 2 ^ hb) 3) by lia. change (2 ^ 3) with 8.
    zs. zs. zs.
    replace (B - hb + -3) with (B - hb - 3) by lia.
    exact K.
  Qed.

  (* li t2,0; srl a1,s4,a3; subw s3,t1,a3; and a3,a1,127; srl s4,a1,7; add a3,a3,11; addw s3,s3,-7 *)
  Lemma cl_x18 : forall (x1 x2 x3 x4 x5 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (H B hb : Z),
    0 <= H < 2 ^ B -> 1 <= hb -> hb + 7 <= B -> B <= 40 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) (Z_to_bv 64 0) x8 x9 x10 (Z_to_bv 64 (H / 2 ^ hb)) x12 (Z_to_bv 64 (H / 2 ^ hb mod 128 + 11)) x14 x15 x16 x17 x18 (Z_to_bv 64 (B - hb - 7)) (Z_to_bv 64 (H / 2 ^ hb / 128)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f8ac) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 x11 x12 (Z_to_bv 64 hb) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f890) fc None m (seg_rom asegs)).
  Proof.
    intros until hb. intros HH HB1 HB B40 K.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 B ltac:(lia)) as
      P40. pose proof (drop_bound H B hb
      ltac:(lia) HH) as DB. pose proof
        (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 (B - hb) ltac:(lia)) as
        P40'.
    zs. zs. rewrite (srl_div H hb) by lia.
    zs. zs. replace (Z.land (H / 2 ^ hb) 127) with (H / 2 ^ hb mod 128) by (change 127 with (Z.ones 7); rewrite Z.land_ones by lia; reflexivity).
    zs. rewrite (Z.shiftr_div_pow2 (H / 2 ^ hb) 7) by lia. change (2 ^ 7) with 128.
    zs. zs.
    replace (B - hb + -7) with (B - hb - 7) by lia.
    exact K.
  Qed.

  (* repeat-16 pull body, next_in kept in t4: add t6,t4,1; add t1,t1,8; add a1,a1,1; sll t4,t5,t3; add t3,t3,8; add
     s4,t4,s4; addw s11,s11,-1; mv t4,t6 (ld t5,448(s1) is the caller's) *)
  Lemma cl_padv16 : forall (x1 x2 x3 x4 x5 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (D n ci H B c : Z),
    0 <= c < 256 -> 0 <= B <= 40 -> 0 <= H < 2 ^ B -> 0 <= ci < n -> n < 67108864 -> 0 <= D < 140737488355328 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 (B + 8)) x7 x8 x9 x10 (Z_to_bv 64 (D + (ci + 1))) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (H + c * 2 ^ B)) x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (n - (ci + 1))) (Z_to_bv 64 (B + 8)) (Z_to_bv 64 (D + (ci + 1))) (Z_to_bv 64 c) (Z_to_bv 64 (D + (ci + 1)))) FR (Z_to_bv 64 0x8f790) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 (Z_to_bv 64 (D + ci)) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (n - ci)) (Z_to_bv 64 B) (Z_to_bv 64 (D + ci)) (Z_to_bv 64 c) x31) FR (Z_to_bv 64 0x8f770) fc None m (seg_rom asegs)).
  Proof.
    intros until c. intros HC HB HH HCI HN HD K.
    pose proof (pull_bound H B c ltac:(lia) HH HC) as PB. pose proof (pow2_48 (B + 8) ltac:(lia)) as P48.
    zs. zs. zs. zs. zs. zs. rewrite (pull_hold H c B) by lia.
    zs. zs.
    replace (D + ci + 1) with (D + (ci + 1)) by lia. replace (n - ci + -1) with (n - (ci + 1)) by lia.
    exact K.
  Qed.

  (* repeat-17 pull body after the byte load: add t4,t4,1; add t1,t1,8; add a1,a1,1; sll t5,t5,t3; add t3,t3,8; add
     s4,t5,s4; addw s11,s11,-1 (sd t4,496(s1) is the caller's) *)
  Lemma cl_padv17 : forall (x1 x2 x3 x4 x5 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (D n ci H B c : Z),
    0 <= c < 256 -> 0 <= B <= 40 -> 0 <= H < 2 ^ B -> 0 <= ci < n -> n < 67108864 -> 0 <= D < 140737488355328 ->
    (forall x30' : word, evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 (B + 8)) x7 x8 x9 x10 (Z_to_bv 64 (D + (ci + 1))) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (H + c * 2 ^ B)) x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (n - (ci + 1))) (Z_to_bv 64 (B + 8)) (Z_to_bv 64 (D + (ci + 1))) x30' x31) FR (Z_to_bv 64 0x8f724) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 (Z_to_bv 64 (D + ci)) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (n - ci)) (Z_to_bv 64 B) (Z_to_bv 64 (D + ci)) (Z_to_bv 64 c) x31) FR (Z_to_bv 64 0x8f708) fc None m (seg_rom asegs)).
  Proof.
    intros until c. intros HC HB HH HCI HN HD K.
    pose proof (pull_bound H B c ltac:(lia) HH HC) as PB. pose proof (pow2_48 (B + 8) ltac:(lia)) as P48.
    zs. zs. zs. zs. zs. zs. rewrite (pull_hold H c B) by lia.
    zs.
    replace (D + ci + 1) with (D + (ci + 1)) by lia. replace (n - ci + -1) with (n - (ci + 1)) by lia.
    apply K.
  Qed.

  (* repeat-18 pull body after the byte load: the same seven instructions as repeat 17 *)
  Lemma cl_padv18 : forall (x1 x2 x3 x4 x5 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (D n ci H B c : Z),
    0 <= c < 256 -> 0 <= B <= 40 -> 0 <= H < 2 ^ B -> 0 <= ci < n -> n < 67108864 -> 0 <= D < 140737488355328 ->
    (forall x30' : word, evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 (B + 8)) x7 x8 x9 x10 (Z_to_bv 64 (D + (ci + 1))) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (H + c * 2 ^ B)) x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (n - (ci + 1))) (Z_to_bv 64 (B + 8)) (Z_to_bv 64 (D + (ci + 1))) x30' x31) FR (Z_to_bv 64 0x8f7f4) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 (Z_to_bv 64 (D + ci)) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (n - ci)) (Z_to_bv 64 B) (Z_to_bv 64 (D + ci)) (Z_to_bv 64 c) x31) FR (Z_to_bv 64 0x8f7d8) fc None m (seg_rom asegs)).
  Proof.
    intros until c. intros HC HB HH HCI HN HD K.
    pose proof (pull_bound H B c ltac:(lia) HH HC) as PB. pose proof (pow2_48 (B + 8) ltac:(lia)) as P48.
    zs. zs. zs. zs. zs. zs. rewrite (pull_hold H c B) by lia.
    zs.
    replace (D + ci + 1) with (D + (ci + 1)) by lia. replace (n - ci + -1) with (n - (ci + 1)) by lia.
    apply K.
  Qed.

  (* srl s4,s4,a3; subw s3,t1,a3 *)
  Lemma cl_x16a : forall (x1 x2 x3 x4 x5 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (H B hb : Z),
    0 <= H < 2 ^ B -> 0 <= hb <= B -> B <= 40 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 x11 x12 (Z_to_bv 64 hb) x14 x15 x16 x17 x18 (Z_to_bv 64 (B - hb)) (Z_to_bv 64 (H / 2 ^ hb)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f844) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 (Z_to_bv 64 B) x7 x8 x9 x10 x11 x12 (Z_to_bv 64 hb) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f83c) fc None m (seg_rom asegs)).
  Proof.
    intros until hb. intros HH HB B40 K.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 B ltac:(lia)) as
      P40.
    zs. rewrite (srl_div H hb) by lia.
    zs.
    exact K.
  Qed.

  (* add a1,a7,-1; sll a1,a1,32; srl a1,a1,31 *)
  Lemma cl_x16b : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (j : Z),
    1 <= j < 320 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (2 * (j - 1))) x12 x13 x14 x15 x16 (Z_to_bv 64 j) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f858) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 (Z_to_bv 64 j) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f84c) fc None m (seg_rom asegs)).
  Proof.
    intros until j. intros HJ K.
    zs. zs. zs. replace (j + -1) with (j - 1) by lia. rewrite (zext32_shift31 (j - 1)) by lia.
    exact K.
  Qed.

  (* and a3,s4,3; add a3,a3,3; srl s4,s4,2; addw s3,s3,-2; j *)
  Lemma cl_x16c : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (H B : Z),
    0 <= H < 2 ^ B -> 2 <= B <= 40 ->
    (evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 (H mod 4 + 3)) x14 x15 x16 x17 x18 (Z_to_bv 64 (B - 2)) (Z_to_bv 64 (H / 4)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f8b0) fc None m (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 B) (Z_to_bv 64 H) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x8f878) fc None m (seg_rom asegs)).
  Proof.
    intros until B. intros HH HB K.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 B ltac:(lia)) as
      P40.
    zs. replace (Z.land H 3) with (H mod 4) by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; reflexivity).
    zs. zs. rewrite (Z.shiftr_div_pow2 H 2) by lia. change (2 ^ 2) with 4.
    zs. zs.
    replace (B + -2) with (B - 2) by lia.
    exact K.
  Qed.
End S.
End CANSEC1.
End InfA_clreg.
