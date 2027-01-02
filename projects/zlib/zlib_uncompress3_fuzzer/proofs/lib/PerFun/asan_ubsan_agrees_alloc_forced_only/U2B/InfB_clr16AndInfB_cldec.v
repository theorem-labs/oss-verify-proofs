(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_cldec.v, SHA-256
   e6dd6292d9e9bb825760975c1e8745eb9077f23c17c34ff9669b71e48f433b60 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_clr16.v, SHA-256
   be3a704c216cbe84e99d8642ab147e2050500226782cd46ae1a780cce243d671 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_clr17.v, SHA-256
   070e155dfbee52a57a34dd833f9009ec9b12dca943882cbf292d9856dd6fd532 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_clr18.v, SHA-256
   cdb3565a387c63214bb91ba2c458e111351b0d552868b7afbc22be64a76cdcda; 4 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_clr16And3More.v,
   SHA-256 907adbfa5945a51d8983cc5347d02d32854a5920d37a3513219bf31455c0c82a; 2 modules of that file joined in this one;
   loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_clr16AndInfB_cldec.v,
   SHA-256 22e154bc4d8538990af39e5cc7adac0eec20e7c5e7b5eb76b689a1f81e2e9383; with the module paths and addresses of this
   target. *)
(* 2 modules, each named after the file that it was; other files name them InfB_clr16AndInfB_cldec.<module>:
   InfB_cldec, InfB_clr16. *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2ABlobAndU2AStore InfAGlue InfPure_entryAnd3More InfPure_type InfPure_w7 InfPure_w7e InfAGlue_w7b
  InfPure_table InfPure_codelensAnd2More InfPure_cldAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj
  UbFit2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanMemset_code_generalAndC8_2_general2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2IfaceAnd2More InfBBase InfBKit InfBTables Inf_uwAnd6More InfB_w7tabAnd3More InfB_w7pull
  InfB_w6kit InfB_w6garmAndCPostXB InfGlueEAnd3More Inf_clbase2AndInf_clbase InfB_clreg U2BKit U2BKit_p04 InfBTraps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module InfB_cldec.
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
Import BothStatementsAndWalkKit.AMalloc_iface.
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
  InfPure_entryAnd3More.InfPure_w7d InfPure_w7e U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table
  InfPure_codelensAnd2More.InfPure_codelens.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7pull Inf_uwAnd6More.InfB_w6base InfB_w6kit
  InfB_w6garmAndCPostXB.InfB_w6garm InfGlueEAnd3More.InfB_cldone_base Inf_clbase2AndInf_clbase.InfB_clbase
  InfB_w7tabAnd3More.InfB_w7tab16 InfB_clreg.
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
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).
  Notation CLH cx ly N := (clhead_stmt cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh N).
  Notation CLR cx ly N := (clres_stmt cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh N).

  Definition CLDEC_MS (cx : ictx) (ly : ilay) (st : ist) (ci H B : Z) (x10 x14 x19 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (c_p cx + 1384)) (Z_to_bv 64 (Z.shiftl (c_n cx - t_cin st) 32)) (Z_to_bv 64 (2 ^ t_lb st - 1))
            (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            x10 (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (t_lb st)) (Z_to_bv 64 (H mod 2 ^ t_lb st)) x14
            (Z_to_bv 64 (Z.shiftr (c_p cx + 156) 3 + 2147450880)) (Z_to_bv 64 (t_shave st)) (Z_to_bv 64 (t_nlen st + t_ndist st))
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (c_n cx - t_cin st)) x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 1)
            (Z_to_bv 64 H) (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (- B)) (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (c_q cx + t_cin st))
            (Z_to_bv 64 B) (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 B))
       FR (Z_to_bv 64 0x8f9ec) fc None m (seg_rom bsegs).

  Lemma cl_decode : forall (M N : nat) (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z)
      (v0 v8 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x10 x14 x19 : word) (m : amem) (ci H B : Z),
    CLR cx ly N ->
    (Z.to_nat (t_nlen st + t_ndist st - t_shave st) <= S N)%nat -> t_shave st < t_nlen st + t_ndist st ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = CODELENS -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    inf_vis cx ly (st_cin st ci) lf cf wf fo payload v0
        (Z_to_bv 64 (Z.shiftr (c_p cx + 152) 3 + 2147450880)) (Z_to_bv 64 (Z.shiftr (c_p cx + 148) 3 + 2147450880)) v8 (Z_to_bv 64 (t_nlen st))
        (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m ->
    HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    c_n cx - ci < Z.of_nat M ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> B <= 40 ->
    evtF bsegs RNG POST (CLDEC_MS cx ly st ci H B x10 x14 x19 m).
  Proof.
    induction M as [|M IH]; intros until B; intros HRES HN HJN CTX PAYR PLEN MODE SI ARR VIS HID KA HM HC HBE HH HB40; [lia|].
    pose proof KA as (KD & KB & KL & KLV).
    destruct (cl_facts _ _ _ _ SI MODE) as (NL1 & NL2 & ND1 & ND2 & SH0 & SH1 & L15 & LC0 & LB1 & LB15 & NX0 & NX1 & TOK & RLF & RCF).
    assert (CB15 : forall i, 0 <= i < 2 ^ t_lb st -> 1 <= code_bits (rdc cf (CDyn 0) i) <= 15 /\ 2 ^ t_lb st <= t_nx st).
    { intros i Hi. destruct (ctab_bits cf (t_lb st) (t_nx st) i TOK Hi) as (A & C). unfold rdc. rewrite Z.add_0_l. split; [lia| exact C]. }
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    unfold CLDEC_MS.
    revert IH HRES. inf_arm_open_s. intros IH HRES.
    match goal with HA : _ <= ATOP <= _ |- _ => rename HA into ATB end.
    pose proof (pow2_le_15 lb ltac:(clear - LB1 LB15; lia)) as P15.
    assert (IDX0 : 0 <= H mod 2 ^ lb < 2 ^ lb) by (apply mod_pow2_bound; clear - LB1; lia).
    destruct (CB15 _ IDX0) as (CBE & NXR).
    assert (IND0 : 0 <= H mod 2 ^ lb < nx) by (clear - IDX0 NXR; lia).
    remember (H mod 2 ^ lb) as i0 eqn:EI0. apply w7hide_in in EI0.
    pose proof (dtab_dyn m S cf 0 nx CODES RCF ltac:(clear; lia) NX0 ltac:(clear - NX1; lia)) as DT.
    pose proof (dtab16_dyn m S cf 0 nx CODES RCF ltac:(clear; lia) NX0 ltac:(clear - NX1; lia)) as DT16.
    replace (S + 1384 + 4 * 0) with (S + 1384) in DT, DT16 by (clear; lia).
    destruct (DT i0 IND0) as (RDR & RD0 & RD1 & RD2). pose proof (DT16 i0 IND0) as RDL. clear DT DT16.
    pose proof (tab_sh0 m S 897 (S + 1384 + 4 * i0) SHS S8 ltac:(clear - IND0 NX1; lia) ltac:(clear - S1; lia)) as RDS.
    pose proof (tab_sh_acc RNG S 897 (S + 1384 + 4 * i0) RSS S8 ltac:(clear - IND0 NX1; lia) ltac:(clear - S1; lia)) as ACS.
    pose proof (tab_sh0 m S 897 (S + 1384 + 4 * i0 + 3) SHS S8 ltac:(clear - IND0 NX1; lia) ltac:(clear - S1; lia)) as RDS3.
    pose proof (tab_sh_acc RNG S 897 (S + 1384 + 4 * i0 + 3) RSS S8 ltac:(clear - IND0 NX1; lia) ltac:(clear - S1; lia)) as ACS3.
    set (c0 := rdc cf (CDyn 0) i0) in *.
    zs. rewrite shl2. zs.
    setreg 13 (Z_to_bv 64 (S + 1384 + 4 * i0)) ltac:(f_equal; clear; lia).
    zs. zs. zs. zs.
    zs. zs. zs. zs. zs.
    zs. zs.
    pose proof (code_val_range c0) as CVR. pose proof (code_bits_range c0) as CBR.
    assert (LO16 : 0 <= Z.land c0 65535 < 65536) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by (clear; lia); apply Z.mod_pos_bound; clear; lia).
    rewrite !zx16_small by (first [exact CVR | exact LO16]).
    eapply (cl_join RNG POST) with (c := c0); [exact RDR|]. intros x10'.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 B ltac:(clear -
      HB40 HBE HC BITS0; lia)) as P40.
    zs. zbr0 KBB.
    -
      apply w7hide_out in EI0. subst c0 i0.
      eapply (HRES (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m ci H B);
        [exact HN| exact HJN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
        | | | | | ]; clear - HC HBE HH HB40 KBB; gcbn; lia.
    -
      zs. zbr0 KH.
      2: {
        zrung [0x93758].
        assert (ECI : ci = n) by (clear - KH HC NR CIN0; lia). subst ci.
        replace (Z.shiftl (n - cin) 3 + bits) with B by (rewrite Z.shiftl_mul_pow2 by (clear; lia); clear - HBE; lia).
        lazymatch goal with HF : rw_cells bsegs _ SPA _ |- _ =>
          replace (D + cin + (n - cin) mod 4294967296) with (D + n) in HF by (rewrite Z.mod_small by (clear - NR HC CIN0; lia); clear; lia) end.
        replace (Z_to_bv 64 0) with (Z_to_bv 64 (n - n)) by (f_equal; clear; lia).
        destruct (sinv_pull _ _ lf cf n H B SI ltac:(gcbn; clear - HC; lia) ltac:(gcbn; clear; lia) ltac:(clear - HBE HC BITS0; lia) ltac:(exact HB40) ltac:(clear - HH; lia) ltac:(clear - HH; lia)
                    ltac:(gcbn; clear - HBE BLE HC; lia) ltac:(gcbn; clear - HBE; lia)) as (SI1 & _).
        st_norm SI1.
        eapply (KLV (IST mode last flags n cout H B out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) ret lf cf wf fo);
          [exact SI1| exact ARR| inf_vis_close| inf_hid_close]. }
      assert (CIR : 0 <= ci < n) by (clear - CIN0 HC KH; lia).
      destruct (pull_facts RNG _ m m D n payload ci UNP MU DJP RD RSD PAYB PAYR PLEN D16 D1 CIR) as (b & RDB & CK & ACP & RDP & ACB & BZR).
      eapply (cl_pull_g RNG POST) with (A := D + ci) (B := B); [clear - D1 CIR DL2 ATB; lia| clear - HB40 HBE HC BITS0; lia|]. intros x10''.
      zs. zs. zs. rewrite sxb_sval.
      eapply (cl_ck_dec RNG POST) with (A := D + ci) (sb := sval b); [clear - D1 CIR DL2 ATB; lia| exact CK|]. intros y10.
      zs. zs. cbv beta. rewrite (bz_val payload ci PAYR).
      eapply (cl_pull_a RNG POST) with (H := H) (B := B) (c := bz payload ci) (lb := lb) (TA := S + 1384);
        [exact BZR| clear - HB40 HBE HC BITS0; lia| exact HH| clear - LB1 LB15; lia| clear - S1 S2 ATB; lia|]. intros z10.
      pose proof (pull_bound H B (bz payload ci) ltac:(clear - HBE HC BITS0; lia) ltac:(clear - HH; lia) BZR) as PB.
      set (H1 := H + bz payload ci * 2 ^ B) in *.
      assert (IDX1 : 0 <= H1 mod 2 ^ lb < 2 ^ lb) by (apply mod_pow2_bound; clear - LB1; lia).
      zs. zs. zs.
      eapply (cl_pull_b RNG POST) with (B := B) (av := n - ci) (EA := S + 1384 + 4 * (H1 mod 2 ^ lb)) (NX1 := D + ci + 1);
        [clear - HB40 HBE HC BITS0; lia| clear - CIR NR; lia| clear - S1 S2 ATB IDX1 P15; lia|]. intros w10.
      replace (D + ci + 1) with (D + (ci + 1)) by (clear; lia). replace (n - ci - 1) with (n - (ci + 1)) by (clear; lia).
      lazymatch goal with HF : rw_cells bsegs _ SPA _ |- _ => replace (D + ci + 1) with (D + (ci + 1)) in HF by (clear; lia) end.
      apply w7hide_out in EI0. subst c0 i0.
      eapply (IH N (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ci + 1) H1 (B + 8));
        [exact HRES| exact HN| exact HJN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close_sn| inf_hid_close| exact KA
        | | | | | ]; clear - HM HC CIR HBE PB KBB CBE HB40; gcbn; lia.
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Lemma cl_head : forall (N : nat) (cx : ictx) (ly : ilay), CLR cx ly N -> CLH cx ly (S N).
  Proof.
    intros N cx ly HRES. unfold clhead_stmt, CLHEAD_MS. intros until m. intros HN HJN CTX PAYR PLEN MODE SI ARR VIS HID KA.
    destruct (cl_facts _ _ _ _ SI MODE) as (NL1 & NL2 & ND1 & ND2 & SH0 & SH1 & L15 & LC0 & LB1 & LB15 & NX0 & NX1 & TOK & RLF & RCF).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    revert HRES. inf_arm_open. intros HRES.
    match goal with HA : _ <= ATOP <= _ |- _ => rename HA into ATB end.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 bits ltac:(clear
      - BITS0; lia)) as P40.
    eapply (cl_hidx RNG POST) with (H := hold) (lb := lb) (TA := S + 1384);
      [clear - HOLD0 P40; lia| clear - LB1 LB15; lia| clear - S1 S2 ATB; lia|]. intros x11'.
    zs.
    eapply (cl_hregs RNG POST) with (B := bits) (av := n - cin) (NX := D + cin); [clear - BITS0; lia| clear - CIN0 CINN NR; lia|].
    zs. zs.
    eapply (cl_decode (Datatypes.S (Z.to_nat (n - cin))) N (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
              (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cin hold bits);
      [exact HRES| exact HN| exact HJN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close_sn| inf_hid_close| exact KA
      | | | | | ]; clear - CIN0 CINN HOLD0 BITS0; gcbn; lia.
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
End InfB_cldec.

Module InfB_clr16.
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
Import BothStatementsAndWalkKit.AMalloc_iface.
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
  InfPure_entryAnd3More.InfPure_w7d InfPure_w7e U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table
  InfPure_cldAnd2More.InfPure_itab InfPure_codelensAnd2More.InfPure_lenlens InfPure_codelensAnd2More.InfPure_codelens
  InfPure_codelensAnd2More.InfPure_codelens2.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.UbFit2.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7pull Inf_uwAnd6More.InfB_w6base InfB_w6kit
  InfB_w6garmAndCPostXB.InfB_w6garm InfGlueEAnd3More.InfB_cldone_base Inf_clbase2AndInf_clbase.InfB_clbase
  Inf_clbase2AndInf_clbase.InfB_clbase2 InfB_w7tabAnd3More.InfB_w7tab16 InfB_clreg.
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
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation VISC cx ly st cs lf cf wf fo v0 v8 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly (st_cin st cs) lf cf wf fo payload v0
        (Z_to_bv 64 (Z.shiftr (c_p cx + 152) 3 + 2147450880)) (Z_to_bv 64 (Z.shiftr (c_p cx + 148) 3 + 2147450880)) v8 (Z_to_bv 64 (t_nlen st))
        (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).
  Notation CLK cx ly N := (clchk_stmt cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh N).
  Notation CLP cx ly pc N := (clrep_stmt cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh pc N).

  Definition CLX_MS (cx : ictx) (ly : ilay) (st : ist) (ci H B c : Z) (x6 x10 x11 x13 x22 x23 x26 x30 x31 : word) (m : amem) : machine_state :=
    (MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (c_p cx + 1384)) x6 (Z_to_bv 64 (2 ^ t_lb st - 1)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
             x10 x11 (Z_to_bv 64 (t_lb st)) x13 (Z_to_bv 64 (code_bits c))
             (Z_to_bv 64 (Z.shiftr (c_p cx + 156) 3 + 2147450880)) (Z_to_bv 64 (t_shave st)) (Z_to_bv 64 (t_nlen st + t_ndist st))
             (Z_to_bv 64 (l_Zs ly)) x22 (Z_to_bv 64 (Z.shiftr c 8)) (Z_to_bv 64 2147450880) x23
             (Z_to_bv 64 H) (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) x26 (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 B) x30 x31)
        FR (Z_to_bv 64 0x8fd38) fc None m (seg_rom bsegs)).

  Lemma cl_x_chk : forall (N : nat) (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z)
      (v0 v8 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x6 x10 x11 x13 x22 x23 x26 x30 x31 : word) (m : amem) (cs ci H B c : Z),
    CLK cx ly N ->
    (Z.to_nat (t_nlen st + t_ndist st - t_shave st) <= S N)%nat -> t_shave st < t_nlen st + t_ndist st ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = CODELENS -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VISC cx ly st cs lf cf wf fo v0 v8 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m ->
    HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> B <= 40 ->
    0 <= c < 4294967296 -> 1 <= code_bits c <= 15 -> code_bits c + 2 <= B ->
    evtF bsegs RNG POST (CLX_MS cx ly st ci H B c x6 x10 x11 x13 x22 x23 x26 x30 x31 m).
  Proof.
    intros until c. intros HCHK HN HJN CTX PAYR PLEN MODE SI ARR VIS HID KA HC HBE HH HB40 CR HHB HNB.
    pose proof KA as (KD & KB & KL & KLV).
    destruct (cl_facts _ _ _ _ SI MODE) as (NL1 & NL2 & ND1 & ND2 & SH0 & SH1 & L15 & _ & _ & _ & _ & _ & _ & RLF & _).
    pose proof (buf_ok_pulled _ _ _ _ ci H B SI HC HBE HH HB40) as BUF.
    pose proof (buf_ok_drop _ _ ci H B (code_bits c) BUF ltac:(clear - HHB HNB; lia)) as BUF1.
    pose proof (buf_ok_drop _ _ ci (H / 2 ^ code_bits c) (B - code_bits c) 2 BUF1 ltac:(clear - HHB HNB; lia)) as BUF2.
    change (2 ^ 2) with 4 in BUF2.
    pose proof (Z.mod_pos_bound (H / 2 ^ code_bits c) 4 ltac:(clear; lia)) as CPR.
    destruct (sinv_cl_bad _ _ _ _ ci (H / 2 ^ code_bits c) (B - code_bits c) SI MODE BUF1) as (SIB & MEB).
    pose proof BUF1 as (_ & _ & B1L & B1H & H1L & H1H & _).
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 (B - code_bits
      c) ltac:(clear - B1L B1H; lia)) as P40b.
    unfold CLX_MS.
    revert HCHK. inf_arm_open_s. intros HCHK.
    match goal with HA : _ <= ATOP <= _ |- _ => rename HA into ATB end.
    eapply (cl_x16a RNG POST) with (H := H) (B := B) (c := c); [exact CR| exact HHB| exact HH| clear - HHB HNB; lia| exact HB40|]. intros x11'.
    set (hb := code_bits c) in *.
    zs.
    zs. zbr0 KZ.
    2: {
      zrung [0x8e5ec].
      unfold bad_ofP, st_cl in SIB, MEB.
      cbn [t_mode t_last t_flags t_cin t_cout t_hold t_bits t_out t_ret t_length t_offset t_extra t_lc t_dc t_lb t_db t_ncode t_nlen t_ndist t_shave t_nx t_whave t_wnext] in SIB, MEB.
      eapply (KD (IST BAD last flags ci cout (H / 2 ^ hb) (B - hb) out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact SIB| exact MEB| exact ARR| change BAD with 16209; inf_vis_close| inf_hid_close]. }
    eapply (cl_x16b RNG POST) with (j := shave); [clear - KZ SH0 SH1 NL2 ND2; lia|].
    zs. rewrite (lnot64 (S + 168)) by (clear - S1 S2 ATB; lia).
    eapply (cl_x16g RNG POST) with (LA := S + 168) (k := 2 * (shave - 1)); [clear - S1 S2 ATB; lia| clear - KZ SH0 SH1 NL2 ND2; lia|].
    zs. zs. setreg 11 (Z_to_bv 64 (S + 168 + 2 * (shave - 1))) ltac:(f_equal; clear; lia).
    lazymatch type of MU with munch _ _ ?mc =>
      pose proof (shadow_bytes_munch _ _ mc _ _ _ SHS MU DJS) as SHS1;
      pose proof (tab_sh0 mc S 897 (S + 168 + 2 * (shave - 1)) SHS1 S8 ltac:(clear - KZ SH0 SH1 NL2 ND2; lia) ltac:(clear - S1; lia)) as RDS;
      pose proof (tab_sh_acc RNG S 897 (S + 168 + 2 * (shave - 1)) RSS S8 ltac:(clear - KZ SH0 SH1 NL2 ND2; lia) ltac:(clear - S1; lia)) as ACS
    end.
    lazymatch type of LENS with f16arr _ ?mc _ _ _ =>
      pose proof (f16arr_read bsegs mc (S + 168) 320 lf (shave - 1) _ LENS ltac:(clear - KZ SH0 SH1 NL2 ND2; lia) eq_refl) as RDL end.
    pose proof (RLF (shave - 1) ltac:(clear - KZ SH0 SH1 NL2 ND2; lia)) as RL1.
    pose proof (L15 (shave - 1) ltac:(clear - KZ SH0; gcbn; lia)) as RL2.
    zs. zs. zs. zs.
    zs. rewrite (zx16_small (lf (shave - 1))) by (exact RL1).
    eapply (cl_x16c RNG POST) with (H := H / 2 ^ hb); [clear - H1L H1H P40b; subst hb; lia|].
    zs. zs. zs. zs.
    lazymatch goal with HF : rw_cells bsegs _ SPA _ |- _ => replace (B - hb + -2) with (B - hb - 2) in HF by (clear; lia) end.
    eapply (HCHK (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cs ci (H / 2 ^ hb / 4) (B - hb - 2) (H / 2 ^ hb mod 4 + 3) (lf (shave - 1)));
      [exact HN| exact HJN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close_sn| inf_hid_close| exact KA| exact BUF2
      | clear - CPR; lia| clear - RL1 RL2; lia].
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Definition CLPULL_MS (cx : ictx) (ly : ilay) (st : ist) (cs ci H B c : Z) (x6 x10 x23 x26 x28 : word) (m : amem) : machine_state :=
    (MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (c_p cx + 1384)) x6 (Z_to_bv 64 (2 ^ t_lb st - 1)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
             x10 (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (t_lb st)) (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (code_bits c))
             (Z_to_bv 64 (Z.shiftr (c_p cx + 156) 3 + 2147450880)) (Z_to_bv 64 (t_shave st)) (Z_to_bv 64 (t_nlen st + t_ndist st))
             (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (code_bits c + 2)) (Z_to_bv 64 (Z.shiftr c 8)) (Z_to_bv 64 2147450880) x23
             (Z_to_bv 64 H) (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) x26 (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 (l_F0 ly)) x28 (Z_to_bv 64 B) (Z_to_bv 64 (c_n cx - cs)) (Z_to_bv 64 B))
        FR (Z_to_bv 64 0x8fc10) fc None m (seg_rom bsegs)).

  Lemma cl_pull : forall (M N : nat) (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z)
      (v0 v8 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x6 x10 x23 x26 x28 : word) (m : amem) (cs ci H B c : Z),
    CLK cx ly N ->
    (Z.to_nat (t_nlen st + t_ndist st - t_shave st) <= S N)%nat -> t_shave st < t_nlen st + t_ndist st ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = CODELENS -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VISC cx ly st cs lf cf wf fo v0 v8 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m ->
    HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    c_n cx - ci < Z.of_nat M ->
    t_cin st <= cs <= ci -> t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B ->
    0 <= c < 4294967296 -> 1 <= code_bits c <= 15 -> B < code_bits c + 2 ->
    evtF bsegs RNG POST (CLPULL_MS cx ly st cs ci H B c x6 x10 x23 x26 x28 m).
  Proof.
    induction M as [|M IH]; intros until c; intros HCHK HN HJN CTX PAYR PLEN MODE SI ARR VIS HID KA HM HCS HC HBE HH CR HHB HBX; [lia|].
    pose proof KA as (KD & KB & KL & KLV).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    unfold CLPULL_MS.
    revert IH HCHK. inf_arm_open_s. intros IH HCHK.
    match goal with HA : _ <= ATOP <= _ |- _ => rename HA into ATB end.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 B ltac:(clear -
      HBX HHB HBE HC BITS0; lia)) as P40.
    zs. zbr0 KH.
    2: {
      zrung [0x93758].
      assert (ECI : ci = n) by (clear - KH HC NR CIN0; lia). subst ci.
      lazymatch goal with HF : rw_cells bsegs _ SPA _ |- _ =>
        replace (D + cs + (n - cs)) with (D + n) in HF by (clear; lia) end.
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (n - n)) by (f_equal; clear; lia).
      destruct (sinv_pull _ _ lf cf n H B SI ltac:(gcbn; clear - HC; lia) ltac:(gcbn; clear; lia) ltac:(clear - HBE HC BITS0; lia) ltac:(clear - HBX HHB; lia) ltac:(clear - HH; lia) ltac:(clear - HH; lia)
                  ltac:(gcbn; clear - HBE BLE HC; lia) ltac:(gcbn; clear - HBE; lia)) as (SI1 & _).
      st_norm SI1.
      eapply (KLV (IST mode last flags n cout H B out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) ret lf cf wf fo);
        [exact SI1| exact ARR| inf_vis_close| inf_hid_close]. }
    assert (CIR : 0 <= ci < n) by (clear - CIN0 HC KH; lia).
    destruct (pull_facts RNG _ m m D n payload ci UNP MU DJP RD RSD PAYB PAYR PLEN D16 D1 CIR) as (b & RDB & CK & ACP & RDP & ACB & BZR).
    eapply (cl_rg16 RNG POST) with (A := D + ci) (B := B) (av := n - ci); [clear - D1 CIR DL2 ATB; lia| clear - HBX HHB HBE HC BITS0; lia|]. intros x28'.
    zs. zs. zs. rewrite sxb_sval.
    eapply (cl_rck16 RNG POST) with (A := D + ci) (sb := sval b); [clear - D1 CIR DL2 ATB; lia| exact CK|]. intros y26.
    zs. cbv beta. rewrite (bz_val payload ci PAYR).
    eapply (cl_radv16 RNG POST) with (D := D) (n := n) (ci := ci) (H := H) (B := B) (c := bz payload ci);
      [exact BZR| clear - HBX HHB HBE HC BITS0; lia| exact HH| exact CIR| clear - NR; lia| clear - D1 DL2 ATB NR; lia|].
    pose proof (pull_bound H B (bz payload ci) ltac:(clear - HBE HC BITS0; lia) ltac:(clear - HH; lia) BZR) as PB.
    set (H1 := H + bz payload ci * 2 ^ B) in *.
    zs. zbr0 KB2.
    -
      eapply (IH N (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cs (ci + 1) H1 (B + 8) c);
        [exact HCHK| exact HN| exact HJN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
        | | | | | | exact CR| exact HHB| ]; clear - HM HCS HC CIR HBE PB KB2 HBX HHB; gcbn; lia.
    - zs.
      eapply (cl_x_chk N (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cs (ci + 1) H1 (B + 8) c);
        [exact HCHK| exact HN| exact HJN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
        | | | | | exact CR| exact HHB| ]; clear - HC CIR HBE PB KB2 HBX HHB; gcbn; lia.
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Lemma cl_rep16 : forall (N : nat) (cx : ictx) (ly : ilay), CLK cx ly N -> CLP cx ly 0x8fc04 N.
  Proof.
    intros N cx ly HCHK. unfold clrep_stmt, CLREP_MS. intros until c. intros HN HJN CTX PAYR PLEN MODE SI ARR VIS HID KA HC HBE HH HB40 CR HHB HBX.
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    revert HCHK. inf_arm_open_s. intros HCHK.
    zs. zs. zbr0 KNB.
    -
      zs. zs.
      eapply (cl_x_chk N (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m ci ci H B c);
        [exact HCHK| exact HN| exact HJN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
        | exact HC| exact HBE| exact HH| exact HB40| exact CR| exact HHB| clear - KNB; lia].
    - zs.
      eapply (cl_pull (Datatypes.S (Z.to_nat (n - ci))) N (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m ci ci H B c);
        [exact HCHK| exact HN| exact HJN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA
        | clear - HC; gcbn; lia| clear - HC; gcbn; lia| exact HC| exact HBE| exact HH| exact CR| exact HHB| clear - KNB; lia].
  Qed.
End S.
End CANSEC1.
End InfB_clr16.
