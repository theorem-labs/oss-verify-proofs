(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_cld2.v, SHA-256
   6ad80adc4d32f76eb4e5ef60b6cd7537bd96ea7e250ffac1ba3842c41df55e20 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_cld3.v, SHA-256
   a7722c2e8818e989d2fcfb14775768303812e32dee719074a51a21efd447a7f8 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_lenlensL.v, SHA-256
   d899fbe2d10589d8c43d1daecfd4c456cce05f316280dc5e298610755f7aec95; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_lenlensLAnd2More.v,
   SHA-256 58e0c3c48962100a5baeb3ab2150fe8569267606f7529b1e023e2791ca14ede7; 3 modules of that file joined in this one;
   one lemma that nothing uses left out; repeated notations left out; loads and names of other files brought up to date.
   *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/Inf_lenlensLAnd2More.v,
   SHA-256 40fa7633cd6518c62dfb82b77de5e389e002fa1a08feb73e3bef5a7f838c8116; with the module paths and addresses of this
   target. *)
(* 3 modules, each named after the file that it was; other files name them Inf_lenlensLAnd2More.<module>: InfB_cld2,
   InfB_cld3, InfB_lenlensL. *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general InfB_llfill_general
  AsanMemset_code_generalAndC8_2_general2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2ABlobAndU2AStore InfAGlue InfPure_entryAnd3More InfPure_type InfPure_w7 InfPure_table
  InfPure_cldAnd2More ItAPureAndItBridgeA InfPure_codelensAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2IfaceAnd2More InfBBase InfBKit Inf_uwAnd6More InfB_w6kit InfB_w6garmAndCPostXB InfB_w7pull
  InfB_llfill U2Iface_fit2AndIt_glue InfB_itcall InfB_cld1 U2BKit U2BKit_p04 InfBTraps InfGlueEAnd3More InfB_llcall
  InfB_lenlens InfB_table.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module InfB_cld2.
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
  InfPure_entryAnd3More.InfPure
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_type InfPure_w7
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table
  InfPure_cldAnd2More.InfPure_itab InfPure_cldAnd2More.InfPure_cld U2AArrAnd3More.InfAGlue_w7
  ItAPureAndItBridgeA.ItAPure.
Import InfB_llfill_general.InfB_llfill.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit Inf_uwAnd6More.InfB_w7base
  Inf_uwAnd6More.InfB_w6base InfB_w6kit InfB_w6garmAndCPostXB.InfB_w6garm InfB_w7pull
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B.InfB_llfill
  U2Iface_fit2AndIt_glue.U2BIface_fit2 InfB_itcall InfB_cld1.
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
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.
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
  Variable rng_fs : alayout -> footprint -> Prop.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).
  Notation GARM cx ly Lb X := (garm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).

  Lemma cld_post1 : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x23 x26 x28 x29 x30 x31 : word) (m : amem) (rv B : Z) (r2 : Z * arr * Z * Z * arr),
    itcall_env AI rng_fs L RNG LB tp ly -> GARM cx ly 0x91730 LEN_ ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = CODELENS -> IDefs.RNG cx st lf cf -> inf_arr_ok cx wf fo -> t_nlen st <= 286 -> t_ndist st <= 30 ->
    inf_vis cx ly st lf cf wf fo payload v0 (Z_to_bv 64 (Z.shiftr (c_p cx + 152) 3 + 2147450880)) (Z_to_bv 64 (Z.shiftr (c_p cx + 148) 3 + 2147450880)) v8 (Z_to_bv 64 (t_nlen st))
            (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m ->
    HIDm cx ly m -> KALLB cx ly B ->
    (rv = 0 \/ rv = 1 \/ rv = -1) ->
    (rv <> 0 -> sinv cx (bad_of (st_ret st (rv mod 18446744073709551616))) lf cf /\ meas cx (bad_of (st_ret st (rv mod 18446744073709551616))) < B) ->
    (rv = 0 -> itc DISTS lf (t_nlen st) (t_ndist st) (t_nx st) 6 cf wf /\ r2 = resA DISTS lf (t_nlen st) (t_ndist st) (t_nx st) 6 cf wf
               /\ IDefs.RNG cx (st_itab (st_pre2 st) true (it_bits r2) (it_table r2)) lf (arr_get (it_tbl r2))
               /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (it_work r2) i < 65536)
               /\ (it_ret r2 = 0 -> sinv cx (st_len_ (st_itab (st_pre2 st) true (it_bits r2) (it_table r2))) lf (arr_get (it_tbl r2))
                                    /\ meas cx (st_len_ (st_itab (st_pre2 st) true (it_bits r2) (it_table r2))) <= B)
               /\ (it_ret r2 <> 0 -> sinv cx (st_badr (st_itab (st_pre2 st) true (it_bits r2) (it_table r2)) (it_ret r2 mod 18446744073709551616)) lf (arr_get (it_tbl r2))
                                     /\ meas cx (st_badr (st_itab (st_pre2 st) true (it_bits r2) (it_table r2)) (it_ret r2 mod 18446744073709551616)) < B)) ->
    evtF bsegs RNG POST (CLD_RET gp tp FR fc cx ly st 0x8ff94 rv x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x23 x26 x28 x29 x30 x31 m).
  Proof.
    intros until r2. intros ENV HLEN_ CTX PAYR PLEN MODE RN0 ARR NL286 ND30 VIS HID KA RET HBAD HOK.
    pose proof KA as (KD & KB & KL & KLV).
    unfold CLD_RET.
    revert HOK. inf_arm_open_rn. intros HOK. subst mode.
    destruct RET as [E|[E|E]]; subst rv.
    -
      destruct (HOK eq_refl) as (ITC2 & ER2 & RN2 & RW2 & HOK2 & HBAD2). clear HOK HBAD.
      zrung [0x90c64].
      zrung [0x90c74]. zs. setreg 11 (Z_to_bv 64 (2 * nlen)) ltac:(rewrite shl1_2x; reflexivity).
      zs. setreg 10 (Z_to_bv 64 (18446744073709551615 - (S + 168))) ltac:(rewrite lxor_ones64 by lia; reflexivity).
      zrung [0x96dc0].
      eapply (inf_itcall AI rng_fs L RNG stA LB LBc m0 payload POST (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
                (IST CODELENS last flags cin cout hold bits out ret len offset extra lc (CDyn nx) lb 6 ncode nlen ndist shave nx whave wnext) lf cf wf fo fw)
        with (isd := true) (ty := InflateState.DISTS) (lens_ofs := nlen) (codes := ndist) (bits := 6) (RA := 0x90cb8) (r := r2);
        [exact ENV| exact CTX0| inf_vis_close| inf_hid_close| exact PLEN| reflexivity| exact ITC2| exact ER2| reflexivity| lia| reflexivity| reflexivity
        | reflexivity| icx_cbn; f_equal; lia| reflexivity| reflexivity| reflexivity| reflexivity| ].
      intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' VIS' HID' RET2.
      eapply (cld_post2 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
                (st_itab (IST CODELENS last flags cin cout hold bits out ret len offset extra lc (CDyn nx) lb 6 ncode nlen ndist shave nx whave wnext) true (it_bits r2) (it_table r2))
                lf (arr_get (it_tbl r2)) (arr_get (it_work r2)) fo);
        [exact HLEN_| exact CTX0| exact PAYR| exact PLEN| reflexivity| exact RN2| split; [exact RW2| exact (proj2 ARR)]| exact VIS'| exact HID'
        | split; [exact KD| split; [exact KB| split; [exact KL| exact KLV]]]| exact RET2| exact HOK2| exact HBAD2].
    -
      destruct (HBAD ltac:(lia)) as (SI' & ME'). change (1 mod 18446744073709551616) with 1 in SI', ME'. unfold st_ret, bad_of in SI', ME'. icx_cbn.
      zrung [0x8e5ec].
      eapply (KD (IST 16209 last flags cin cout hold bits out 1 len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact SI'| exact ME'| exact ARR| inf_vis_close| inf_hid_close].
    -
      destruct (HBAD ltac:(lia)) as (SI' & ME'). change ((-1) mod 18446744073709551616) with 18446744073709551615 in SI', ME'. unfold st_ret, bad_of in SI', ME'. icx_cbn.
      replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply bv_eq; reflexivity).
      zrung [0x8e5ec].
      eapply (KD (IST 16209 last flags cin cout hold bits out 18446744073709551615 len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact SI'| exact ME'| exact ARR| inf_vis_close| inf_hid_close].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_cld2.

Module InfB_cld3.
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
  InfPure_entryAnd3More.InfPure
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_type InfPure_w7
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table
  InfPure_cldAnd2More.InfPure_itab InfPure_cldAnd2More.InfPure_cld U2AArrAnd3More.InfAGlue_w7
  ItAPureAndItBridgeA.ItAPure.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit Inf_uwAnd6More.InfB_w7base
  Inf_uwAnd6More.InfB_w6base InfB_w6kit InfB_w6garmAndCPostXB.InfB_w6garm InfB_w7pull
  U2Iface_fit2AndIt_glue.U2BIface_fit2 InfB_itcall InfGlueEAnd3More.InfB_cldone_base InfB_cld1 InfB_cld2.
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
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.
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

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variable rng_fs : alayout -> footprint -> Prop.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation GARM cx ly Lb X := (garm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).

  Theorem cldone_thm : forall cx ly, itcall_env AI rng_fs L RNG LB tp ly -> GARM cx ly 0x91730 LEN_ ->
    cldone_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh.
  Proof.
    intros cx ly ENV HLEN_. unfold cldone_stmtA, CLDONE_MS. intros until m. intros CTX PAYR PLEN MODE SHV SI ARR VIS HID KA.
    pose proof KA as (KD & KB & KL & KLV).
    destruct (ex_intro (fun r0 => r0 = resA InflateState.LENS lf 0 (t_nlen st) 0 9 cf wf) _ eq_refl) as [r1 ER1].
    destruct (ex_intro (fun r0 => r0 = resA DISTS lf (t_nlen st) (t_ndist st) (it_table r1) 6 (arr_get (it_tbl r1)) (arr_get (it_work r1))) _ eq_refl) as [r2 ER2].
    pose proof (cl_exits cx st lf cf wf r1 r2 SI MODE SHV (proj1 ARR) ER1 ER2) as EX. cbv zeta in EX.
    destruct EX as (ITC1 & RN1 & RW1 & NL & ND & HBAD1 & HOK1).
    pose proof (sinv_bad_ofP _ _ lf cf SI) as SIB. pose proof (meas_bad_ofP cx st) as MEB. rewrite MODE in MEB. change (rank CODELENS) with 20 in MEB.
    revert ITC1 RN1 RW1 HBAD1 HOK1 ER1 ER2 SIB MEB.
    inf_arm_open. intros ITC1 RN1 RW1 HBAD1 HOK1 ER1 ER2 SIB MEB. subst mode.
    change CODELENS with 16198 in SSC.
    zrung [0x8ff14].
    pose proof (f16arr_read bsegs _ (S + 168) 320 lf 256 (Z_to_bv 64 (S + 680)) LENS ltac:(clear; lia) ltac:(unfold wa; f_equal; clear; lia)) as RD256.
    pose proof (rng_acc_litZ RNG S 7176 (S + 680) 2%nat 2 RS eq_refl ltac:(clear; lia) ltac:(clear; lia)) as AC256.
    pose proof (R30 256 ltac:(unfold N_LENS; clear; lia)) as LF256.
    zs. cbv beta. rewrite (zx16_small (lf 256)) by (clear - LF256; lia).
    zs. zs. zs. zbr0 K256.
    -
      zrung [0x8e5ec].
      unfold bad_ofP in SIB, MEB. st_norm SIB. st_norm MEB.
      eapply (KD (IST BAD last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact SIB| clear - MEB; lia| exact ARR| change BAD with 16209; inf_vis_close| inf_hid_close].
    -
      zrung [0x96dc0].
      replace (S + 1384) with (S + 1384 + 4 * 0) in SSC by (clear; lia).
      eapply (inf_itcall AI rng_fs L RNG stA LB LBc m0 payload POST (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
                (IST CODELENS last flags cin cout hold bits out ret len offset extra (CDyn 0) dc 9 db ncode nlen ndist shave 0 whave wnext) lf cf wf fo fw)
        with (isd := false) (ty := InflateState.LENS) (lens_ofs := 0) (codes := nlen) (bits := 9) (RA := 0x8ff94) (r := r1);
        [exact ENV| exact CTX0| change CODELENS with 16198; inf_vis_close| inf_hid_close| exact PLEN| reflexivity| exact ITC1| exact ER1| reflexivity| lia| reflexivity| reflexivity
        | reflexivity| icx_cbn; f_equal; lia| reflexivity| reflexivity| reflexivity| reflexivity| ].
      intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' VIS' HID' RET1.
      eapply (cld_post1 AI rng_fs L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
                (st_itab (IST CODELENS last flags cin cout hold bits out ret len offset extra (CDyn 0) dc 9 db ncode nlen ndist shave 0 whave wnext) false (it_bits r1) (it_table r1))
                lf (arr_get (it_tbl r1)) (arr_get (it_work r1)) fo) with (B := meas (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (IST CODELENS last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)) (r2 := r2);
        [exact ENV| exact HLEN_| exact CTX0| exact PAYR| exact PLEN| reflexivity| exact RN1| split; [exact RW1| exact (proj2 ARR)]| exact NL| exact ND| exact VIS'| exact HID'
        | split; [exact KD| split; [exact KB| split; [exact KL| exact KLV]]]| exact RET1| | ].
      + intros NE. destruct (HBAD1 NE) as (SB1 & MB1). split; [exact SB1| exact MB1].
      + intros E0. destruct (HOK1 E0) as (ITC2 & RN2 & RW2 & HOK2 & HBAD2).
        split; [exact ITC2|]. split; [exact ER2|]. split; [exact RN2|]. split; [exact RW2|]. split; [exact HOK2| exact HBAD2].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_cld3.

Module InfB_lenlensL.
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
Import AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_type InfPure_w7
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table
  InfPure_cldAnd2More.InfPure_itab InfPure_codelensAnd2More.InfPure_lenlens ItAPureAndItBridgeA.ItAPure.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit Inf_uwAnd6More.InfB_w7base
  Inf_uwAnd6More.InfB_w6base InfB_w6kit U2Iface_fit2AndIt_glue.U2BIface_fit2 InfB_itcall InfB_llcall
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B.InfB_llfill
    InfB_lenlens.
Import StepFAndExecF.StepF.
Import U2BKit U2BKit_p04 InfBTraps Inf_uwAnd6More.InfB_w6base InfB_w6garmAndCPostXB.InfB_w6garm InfB_table.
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
Local Ltac solve_load_hyp :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] => match goal with HR : ov_read_bytes segs m a n = Some _ |- _ => rewrite HR end
  end; load_post.
Local Ltac solve_load ::= first [ solve_load_hyp | solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variable rng_fs : alayout -> footprint -> Prop.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation GARM2 cx ly Lb X := (garm2_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).

  Notation GARM cx ly Lb X := (garm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).
  Notation LLH N cx ly := (LLHEAD AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh N cx ly).

  Lemma ll_loop : forall (N : nat) (cx : ictx) (ly : ilay),
    itcall_env AI rng_fs L RNG LB tp ly -> GARM2 cx ly 0x8f8d8 CODELENS -> LLH N cx ly.
  Proof.
    induction N as [|N IH]; intros cx ly ENV HCL; unfold LLHEAD; intros until m; intros HN HJN CTX PAYR PLEN MODE SI ARR VIS HID KA; [lia|].
    pose proof KA as (KD & KB & KL & KLV).
    pose proof (IH cx ly ENV HCL) as HEAD.
    inf_arm_open_s.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 bits ltac:(lia))
      as P40.
    zs. zs. zbr0 KB3.
    -
      eapply (ll_body AI rng_fs L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh N (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
                (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cs lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cin hold bits);
        [exact HEAD| exact HN| exact HJN| exact ENV| exact HCL| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| | | | | ]; icx_cbn; lia.
    - zs. zbr0 KAV.
      2: {
        zrung [0x93758].
        replace (Z_to_bv 64 0) with (Z_to_bv 64 (n - cin)) by (f_equal; lia).
        eapply (KLV (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) ret lf cf wf fo);
          [exact SI| exact ARR| inf_vis_close| inf_hid_close]. }
      destruct (unp_check_mu bsegs _ _ _ _ _ (D + cin) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b & RDB & CK).
      zrung [0x8f5d4].
      zs. rewrite sxb_sval.
      ck_branchJ 5 0x8f5dc CK.
      pose proof (pay_read bsegs _ D payload cin PAYB ltac:(lia)) as RDP. fold (bz payload cin) in RDP.
      pose proof (bz_range payload cin PAYR) as BZR.
      zs. cbv beta. rewrite (bz_val payload cin PAYR).
      zrung [0x8f5f8].
      rewrite (lor8_small bits) by lia.
      setreg 23 (Z_to_bv 64 (hold + bz payload cin * 2 ^ bits)) ltac:(rewrite pull_hold by lia; reflexivity).
      pose proof (pullbyte_bound hold bits (bz payload cin) ltac:(lia) ltac:(lia) BZR) as PB.
      replace (D + cin + 1) with (D + (cin + 1)) by lia. replace (n - cin + -1) with (n - (cin + 1)) by lia.
      eapply (ll_body AI rng_fs L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh N (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
                (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cs lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cin + 1) (hold + bz payload cin * 2 ^ bits) (bits + 8));
        [exact HEAD| exact HN| exact HJN| exact ENV| exact HCL| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close_sn| inf_hid_close| exact KA| | | | | ]; icx_cbn; lia.
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Theorem llin_proof : forall cx ly, itcall_env AI rng_fs L RNG LB tp ly -> GARM2 cx ly 0x8f8d8 CODELENS ->
    llin_stmtA AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly.
  Proof.
    intros cx ly ENV HCL. unfold llin_stmtA. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    destruct (ll_mode_facts _ _ _ _ SI MODE) as (NC1 & NC2 & SH0 & SH1 & L7 & RLF).
    inf_arm_open_s.
    zrung [0x8f580].
    zs. zbr0 KHN.
    -
      zrung [0x8f6d8].
      eapply (ll_fill AI rng_fs L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
                (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cs lf cf wf fo);
        [exact ENV| exact HCL| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close_sn| inf_hid_close| exact KA].
    - zrung [0x8f5a8].
      assert (E16 : Z.shiftr (Z.shiftl shave 32 mod 18446744073709551616) 31 = 2 * shave).
      { clear - SH0 SH1 NC2. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
        rewrite Z.mod_small by lia. Z.div_mod_to_equations. lia. }
      rewrite E16.
      eapply (ll_loop (Z.to_nat (ncode - shave)) (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) ENV HCL
                (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cs lf cf wf fo);
        [icx_cbn; lia| icx_cbn; lia| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close_sn| inf_hid_close| exact KA].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Theorem lenlens_garm : forall cx ly, itcall_env AI rng_fs L RNG LB tp ly -> GARM2 cx ly 0x8f8d8 CODELENS -> GARM cx ly 0x8e700 LENLENS.
  Proof.
    intros cx ly ENV HCL. unfold garm_stmtA, GARM_MS. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    pose proof (llin_proof cx ly ENV HCL) as LLIN. unfold llin_stmtA in LLIN.
    destruct (ll_mode_facts _ _ _ _ SI MODE) as (NC1 & NC2 & SH0 & SH1 & L7 & RLF).
    inf_arm_open.
    zrung [0x8f560].
    rewrite ?(sx32_small shave) by lia.
    eapply (LLIN (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cin lf cf wf fo);
      [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close_sn| inf_hid_close| exact KA].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_lenlensL.
