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
   SHA-256 e2b16e3b76f4a8515ada8632cc9af82012e720eb7e99632a26f79aba895f6662; 2 modules of that file joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_dist1AndInfB_dist6.v,
   SHA-256 e08d4ca6c582d0243a054c5d08535ddf9763c20f67c7211a312ad995f6e4ff03; with the module paths and addresses of this
   target. *)
(* 2 modules, each named after the file that it was; other files name them InfB_dist1AndInfB_dist6.<module>:
   InfB_dist1, InfB_dist6. *)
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
  InfB_w7distrAndInfB_match1 Inf_w7lenrAnd2More Inf_dist5And4More U2BKit U2BKit_p04 InfBTraps InfB_distx.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module InfB_dist1.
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
  InfB_w7tabAnd3More.InfB_w7dsrc InfB_w7distrAndInfB_match1.InfB_w7distr Inf_w7lenrAnd2More.InfB_dist2
  Inf_dist5And4More.InfB_dist4 Inf_dist5And4More.InfB_dist5 Inf_dist5And4More.InfB_dist3.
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

  Definition D_L1 (cx : ictx) (ly : ilay) (st : ist) (TA ci H B : Z) (x10 x13 x23 x26 x28 x29 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 (8 * (c_n cx - ci))) (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            x10 (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (H mod 2 ^ t_db st)) x13 (Z_to_bv 64 B) (Z_to_bv 64 TA) (Z_to_bv 64 1) (Z_to_bv 64 B)
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (Z.shiftl (c_n cx - t_cin st) 32)) (Z_to_bv 64 (c_n cx - t_cin st)) (Z_to_bv 64 2147450880) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 H)
            (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) x23 x26 (Z_to_bv 64 (l_F0 ly)) x28 x29 (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 (2 ^ t_db st - 1)))
       FR (Z_to_bv 64 0x91e3c) fc None m (seg_rom bsegs).

  Lemma d_loop1 : forall (N : nat) (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits was pad : word)
      (x10 x13 x23 x26 x28 x29 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (ci H B bk : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits (Z_to_bv 64 bk) was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dist_src (c_p cx) cf TA nd XT NS rd -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    tab_ok DISTS rd (t_db st) nd = true -> nd <= 65536 -> 0 <= bk <= 45 ->
    c_n cx - ci < Z.of_nat N ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> B <= 40 ->
    evtF bsegs RNG POST (D_L1 cx ly st TA ci H B x10 x13 x23 x26 x28 x29 m).
  Proof.
    induction N as [|N IH]; intros until bk; intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA TS XT8 XT0 XTL XTH RXT RTA TAP TAH TOK ND16 HBK HN HC HBE HH HB40; [exfalso; clear - HN HC; lia|].
    pose proof KA as (KD & KB & KL & KLV).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    destruct (tab_ok_root _ _ _ _ TOK) as (DB15 & NDR & ROOT).
    unfold D_L1.
    revert IH. inf_arm_open. intros IH.
    destruct (TS m CODES MI SHS SHDF) as (DT & DT16 & SBT).
    pose proof (pow2_le_15 db ltac:(clear - DB15; lia)) as P15. pose proof (pow2_le_40 B ltac:(clear - HB40 HBE BITS0 HC; lia)) as P40.
    assert (IDX : 0 <= H mod 2 ^ db < 2 ^ db) by (apply mod_pow2_bound; clear - DB15; lia).
    pose proof (ROOT _ IDX) as ROK.
    assert (CBE : 1 <= code_bits (rd (H mod 2 ^ db)) <= 15).
    { destruct (root_term_or_link DISTS rd db nd _ ltac:(clear - DB15; lia) ROK) as [(TERM & _)|(_ & EB & _)].
      - pose proof (term_ok_bits _ _ _ TERM) as TBB. clear - TBB DB15. lia.
      - clear - EB DB15. lia. }
    assert (JND : 0 <= H mod 2 ^ db < nd) by (clear - IDX NDR; lia).
    remember (H mod 2 ^ db) as I0 eqn:EI0. apply w7hide_in in EI0.
    destruct (DT I0 JND) as (RDR & RD0 & RD1 & RD2). pose proof (DT16 I0 JND) as RD16.
    set (c1 := rd I0) in *.
    pose proof (tab_sh0 m XT NS (TA + 4 * I0) SBT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as RDS0.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * I0) RXT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as ACS0.
    pose proof (tab_sh0 m XT NS (TA + 4 * I0 + 3) SBT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as RDS3.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * I0 + 3) RXT XT8 ltac:(clear - JND XTL XTH; lia) ltac:(exact XT0)) as ACS3.
    zs. rewrite shl2. zs.
    zrung [0x91e68].
    pose proof (code_val_range c1) as VALR1.
    assert (LO1 : 0 <= Z.land c1 65535 < 65536) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by (clear; lia); apply Z.mod_pos_bound; clear; lia).
    zs. cbv beta. rewrite (zx16_small (code_val c1)) by (clear - VALR1; lia).
    zs. cbv beta. rewrite (zx16_small (Z.land c1 65535)) by (clear - LO1; lia).
    eapply (dist_join1 RNG POST) with (c := c1); [exact RDR|].
    zs. zbr0 KE.
    -
      apply w7hide_out in EI0.
      eapply (d_root AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh
                (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
        with (TA := TA) (nd := nd) (XT := XT) (NS := NS) (rd := rd) (c1 := c1) (ci := ci) (H := H) (B := B) (bk := bk);
        [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
        | exact TS| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
        | gcbn; exact HC| gcbn; exact HBE| exact HH| clear - KE; lia| exact HB40| exact HBK
        | exact RDR| gcbn; exact DB15| gcbn; subst c1 I0; exact ROK| exact ND16].
    -
      zs. zbr0 KH.
      +
        assert (CIR : 0 <= ci < n) by (clear - CIN0 HC KH; lia).
        destruct (pull_facts RNG _ m m D n payload ci UNP MU DJP RD RSD PAYB PAYR PLEN D16 D1 CIR) as (b & RDB & CK & ACP & RDP & ACB & BZR).
        zrung [0x91ea8].
        zs. zs. zs. rewrite sxb_sval.
        eapply (dist_ck1 RNG POST) with (A := D + ci) (sb := sval b); [clear - D1 CIR DL2; lia| exact CK| intros y].
        zs. cbv beta. rewrite (bz_val payload ci PAYR).
        eapply (dist_root_b RNG POST) with (TA := TA) (db := db) (H := H) (B := B) (bz := bz payload ci) (NX := D + ci) (A4 := B) (T1 := 8 * (n - ci)) (T0 := n - ci) (HV := n - ci);
          [clear - HB40 HBE BITS0 HC; lia| exact HH| exact BZR| exact DB15| clear - TAP TAH NDR P15; lia| clear - D1 CIR DL2; lia| clear - HB40 HBE BITS0 HC; lia
          | clear - CIR NR; lia| clear - CIR NR; lia| clear - CIR NR; lia|].
        pose proof (pull_bound H B (bz payload ci) ltac:(clear - HB40 HBE BITS0 HC; lia) HH BZR) as PB.
        replace (D + ci + 1) with (D + (ci + 1)) by (clear; lia). replace (n - ci + -1) with (n - (ci + 1)) by (clear; lia).
        replace (8 * (n - ci) + -8) with (8 * (n - (ci + 1))) by (clear; lia).
        apply w7hide_out in EI0.
        eapply (IH (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
          with (TA := TA) (nd := nd) (XT := XT) (NS := NS) (rd := rd) (ci := ci + 1) (H := H + bz payload ci * 2 ^ B) (B := B + 8) (bk := bk);
          [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
          | exact TS| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
          | exact TOK| exact ND16| exact HBK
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
End InfB_dist1.

Module InfB_dist6.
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
  InfB_w7tabAnd3More.InfB_w7dsrc InfB_w7distrAndInfB_match1.InfB_w7distr Inf_w7lenrAnd2More.InfB_dist2
  Inf_dist5And4More.InfB_dist4 Inf_dist5And4More.InfB_dist5 Inf_dist5And4More.InfB_dist3 InfB_dist1 InfB_distx.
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
  Notation GARM cx ly Lb X := (garm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).
  Notation DXS cx ly := (DX_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  Lemma dist_entry : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits was pad : word)
      (x6 x7 x10 x11 x12 x13 x14 x16 x19 x21 x22 x23 x26 x28 x29 x30 x31 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (bk : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits (Z_to_bv 64 bk) was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    cp_addrA (c_p cx) (t_dc st) = TA ->
    dist_src (c_p cx) cf TA nd XT NS rd -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    tab_ok DISTS rd (t_db st) nd = true -> nd <= 65536 -> 0 <= bk <= 45 ->
    evtF bsegs RNG POST (GARM_MS cx ly gp tp FR fc 0x91d9c st x6 x7 x10 x11 x12 x13 x14 x16 x19 x21 x22 x23 x26 x28 x29 x30 x31 m).
  Proof.
    intros until bk. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA ETA TS XT8 XT0 XTL XTH RXT RTA TAP TAH TOK ND16 HBK.
    destruct (tab_ok_root _ _ _ _ TOK) as (DB15 & NDR & ROOT).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    unfold GARM_MS.
    inf_arm_open.
    rewrite ETA in SSC.
    zrung [0x91dd8].
    rewrite (zx32_small db) by (clear - DB15; lia).
    pose proof (pow2_le_40 bits ltac:(clear - BITS0; lia)) as P40.
    eapply (dist_root_a RNG POST) with (TA := TA) (db := db) (H := hold) (B0 := bits) (HV0 := n - cin);
      [clear - HOLD0 P40; lia| exact DB15| clear - TAP TAH NDR DB15; pose proof (pow2_le_15 db ltac:(lia)); lia| exact BITS0| clear - CIN0 CINN NR; lia|].
    zs. zs.
    eapply (d_loop1 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (Datatypes.S (Z.to_nat (n - cin)))
              (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo)
      with (TA := TA) (nd := nd) (XT := XT) (NS := NS) (rd := rd) (ci := cin) (H := hold) (B := bits) (bk := bk);
      [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
      | exact TS| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
      | exact TOK| exact ND16| exact HBK
      | gcbn; clear - CINN; lia| gcbn; clear - CIN0 CINN; lia| gcbn; clear; lia| gcbn; exact HOLD0| gcbn; clear - BITS0; lia].
  Qed.

  Theorem dist_garm : forall cx ly, GARM cx ly 0x92318 MATCH -> GARM cx ly 0x91d9c DIST.
  Proof.
    intros cx ly HMATCH. unfold garm_stmtA. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    assert (HDX : DXS cx ly).
    { unfold DX_STMT. intros. eapply (distx_body AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly); eassumption. }
    assert (LIVE : codes_liveP (t_mode st)) by (rewrite MODE; exact codes_live_DIST).
    pose proof CTX as (S16 & SB & _ & _ & _ & _ & _ & _ & _ & RS & RSS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RI & RISH & _).
    pose proof VIS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BKOK0).
    unfold back_ok in BKOK0. destruct BKOK0 as [_ BKD]. destruct (BKD MODE) as (bk & EBK & BKR). subst back.
    pose proof (ablk_lin _ _ SB) as (SB1 & SB2 & SB3 & SB4). unfold AIMG_HI in SB1. change (2 ^ 47) with 140737488355328 in SB4.
    pose proof (proj1 SI) as RN0. unfold IDefs.RNG in RN0.
    assert (CFR : forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) by (repeat (destruct RN0 as [_ RN0]); exact RN0).
    destruct (sinv_tabs_cases _ _ _ _ SI LIVE) as [(o & ELC & EDC & LB15 & DB15 & O0 & ONX & NX & TL & TD)|(ELC & EDC & ELB & EDB & TL & TD)].
    -
      eapply (dist_entry cx ly st lf cf wf fo) with (TA := c_p cx + 1384 + 4 * o) (nd := t_nx st - o) (XT := c_p cx) (NS := 897) (rd := rdc cf (CDyn o)) (bk := bk);
        [exact HDX| exact CTX| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VIS| exact HID| exact KA
        | rewrite EDC; reflexivity
        | apply dist_src_dyn; [exact CFR| lia| lia| lia]
        | clear - S16; Z.div_mod_to_equations; lia| lia| lia| lia| exact RSS
        | eapply rng_sub'; [exact RS| lia] | lia| lia| exact TD| lia| exact BKR].
    -
      eapply (dist_entry cx ly st lf cf wf fo) with (TA := 152160) (nd := 32) (XT := 152160) (NS := 16) (rd := rdc (fun _ => 0) CDistfix) (bk := bk);
        [exact HDX| exact CTX| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VIS| exact HID| exact KA
        | rewrite EDC; reflexivity
        | apply dist_src_fix
        | reflexivity| lia| lia| lia
        | eapply rng_sub'; [exact RISH| cbv; split; discriminate]
        | eapply rng_sub'; [exact RI| cbv; split; discriminate] | lia| lia| rewrite EDB; exact TD| lia| exact BKR].
  Qed.
End S.
End CANSEC1.
End InfB_dist6.
