(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_dist3.v, SHA-256
   28244b3fcfb59fdd02668ea9d94fbfaec1ec54608eb4a770f4313ed49caca6af and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_dist4.v, SHA-256
   284de93dc033346799dc0c6b048da5a408720311f2d761ab08eef40f98af82fe and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_dist5.v, SHA-256
   2ad5885be58aade6d1afc81b837b0ebe1d457e42a4029575704d7f667836f485 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_dist6.v, SHA-256
   e1b0c54380d3eeef293a0e8a5925bf059018e1a27f2584e7d2472f6a91142a80 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_match3.v, SHA-256
   3f1c75105d4effcea01eba6fb132a2c443163ae37a681f92dc1612b7aabede7d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_match4.v, SHA-256
   69b18cf986764c2722d05a5175eec78121a8a432b20c7e5b51a6a1594f547a89; 6 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_match3And5More.v, SHA-256
   63a0f0076dbb6fba2ea70a43cc7a6a7f0bcb08fa5555e19080f972cb26992ed5; 3 modules of that file joined in this one; repeated
   notations left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_match3And2More.v, SHA-256
   c76d76695d26c7dc9d651af4cbdae76ff4dc4a55566a6030685b2cbc3e9bc39b; with the module paths and addresses of this target.
   *)
(* 3 modules, each named after the file that it was; other files name them InfA_match3And2More.<module>: InfA_dist6,
   InfA_match3, InfA_match4. *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general C8_Iface_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2ABlobAndU2AStore InfAGlue InfPure_entryAnd3More InfPure_w7 U2AObj U2GlueAndU2Client U2IfaceAnd2More
  InfABase InfAKit InfATables Inf_uwAnd6More InfA_w7tab InfPure_w7e InfAGlue_w7b InfA_len2And3More InfA_w7pull
  InfA_distx Inf_w7lenrAnd2More Inf_dist5And4More InfA_garmcAndInfA_garmv InfPure_w7f InfGlueEAnd3More InfPure_w7g
  InfA_match1 InfA_match2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module InfA_dist6.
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
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d U2AArrAnd3More.InfAGlue_w7.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2IfaceAnd2More.U2AIface InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables
  Inf_uwAnd6More.InfA_w7base InfA_w7tab.
Import InfPure_w7e InfAGlue_w7b.
Import InfA_len2And3More.InfA_w7six InfA_w7pull InfA_len2And3More.InfA_w7root InfA_distx InfA_len2And3More.InfA_dist1
  Inf_w7lenrAnd2More.InfA_dist2 Inf_dist5And4More.InfA_dist3 Inf_dist5And4More.InfA_dist4
  Inf_dist5And4More.InfA_dist5.
Import InfA_garmcAndInfA_garmv.InfA_garmv.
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
  Notation VIS cx ly st lf cf wf fo v0 v8 v16 v240 v504 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v240 v504 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).
  (* the DIST / MATCH arms are stated with slot 504 free (garmV) *)
  Notation GARMV cx ly Lb X := (garmv_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).

  Notation DXS cx ly := (DX_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  Lemma d_at_e1 : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x6 x7 x12 x13 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (ci H B : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dtab m TA nd rd -> tab_ok DISTS rd (t_db st) nd = true -> nd <= 65536 ->
    shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> code_bits (rd (H mod 2 ^ t_db st)) <= B -> B <= 40 ->
    evtF asegs RNG POST (D_E1 gp tp FR fc cx ly st TA rd ci H B x6 x7 x12 x13 m).
  Proof.
    intros until B. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA DT TOK ND16 SBT XT8 XT0 XTL XTH RXT RTA TAP TAH HC HBE HH HEB HB40.
    eapply (d_root AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly st lf cf wf fo v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad x6 x7 x12 x13 m TA nd XT NS rd ci H B); try eassumption.
    intros x7' x13' LINKOP.
    destruct (tab_ok_root _ _ _ _ TOK) as (DB15 & NDR & ROOT).
    assert (IDX : 0 <= H mod 2 ^ t_db st < 2 ^ t_db st) by (apply mod_pow2_bound; lia).
    destruct (root_term_or_link DISTS rd (t_db st) nd _ ltac:(lia) (ROOT _ IDX)) as [(_ & NL)|(_ & EB & OPL & VLO & VHI & SUB)]; [exfalso; exact (NL LINKOP)|].
    pose proof (code_val_range (rd (H mod 2 ^ t_db st))) as VALR.
    eapply (d_sub AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly st lf cf wf fo v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad x7' x13' m TA nd XT NS rd); try eassumption; try lia.
    intros j Hj. rewrite EB. exact (proj1 (SUB j Hj)).
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.

  Lemma dist_entry : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x1 x5 x6 x11 x12 x13 x14 x15 x16 x17 x27 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    cp_addrA (c_p cx) (t_dc st) = TA ->
    dtab m TA nd rd -> tab_ok DISTS rd (t_db st) nd = true -> nd <= 65536 ->
    shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    evtF asegs RNG POST (GARM_MS cx ly gp tp FR fc 0x91224 st x1 x5 x6 x11 x12 x13 x14 x15 x16 x17 x27 m).
  Proof.
    intros until rd. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA ETA DT TOK ND16 SBT XT8 XT0 XTL XTH RXT RTA TAP TAH.
    destruct (tab_ok_root _ _ _ _ TOK) as (DB15 & NDR & ROOT).
    pose proof (proj1 (proj1 SI)) as CIN0.
    unfold GARM_MS.
    inf_arm_open.
    rewrite ETA in SSC.
    zrunb [0x91258].
    rewrite (zx32_small db) by lia.
    pose proof (pow2_le_40 bits ltac:(lia)) as P40. pose proof (pow2_le_15 db ltac:(lia)) as P15.
    eapply (root_c RNG POST) with (H := hold) (db := db) (TA := TA); [lia| lia| lia|].
    assert (IDX : 0 <= hold mod 2 ^ db < 2 ^ db) by (apply mod_pow2_bound; lia).
    assert (CBE : 1 <= code_bits (rd (hold mod 2 ^ db)) <= 15).
    { pose proof (ROOT _ IDX) as ROK. destruct (root_term_or_link DISTS rd db nd _ ltac:(lia) ROK) as [(TERM & _)|(_ & EB & _)].
      - pose proof (term_ok_bits _ _ _ TERM). lia.
      - lia. }
    assert (CB15 : forall i, 0 <= i < 2 ^ db -> code_bits (rd i) <= 15).
    { intros i Hi. pose proof (ROOT _ Hi) as ROK. destruct (root_term_or_link DISTS rd db nd _ ltac:(lia) ROK) as [(TERM & _)|(_ & EB & _)].
      - pose proof (term_ok_bits _ _ _ TERM). lia.
      - lia. }
    remember (hold mod 2 ^ db) as i0 eqn:EI0. apply w7hide_in in EI0.
    destruct (DT i0 ltac:(lia)) as (RDR & RD0 & RD1 & RD2).
    pose proof (tab_sh0 m XT NS (TA + 4 * i0 + 1) SBT XT8 ltac:(lia) ltac:(lia)) as RDS.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * i0 + 1) RXT XT8 ltac:(lia) ltac:(lia)) as ACS.
    zs. zs. zs. zs. zs.
    cbv beta.
    rewrite u8_lit by (apply code_bits_range).
    set (hb0 := code_bits (rd i0)) in *.
    zs. zs. zbr0 KNP.
    -
      zrunb [0x91338].
      apply w7hide_out in EI0. subst hb0 i0.
      eapply (d_at_e1 (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m TA nd XT NS rd cin hold bits);
        [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact DT| exact TOK| exact ND16| exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
        | | | | | ]; icx_cbn; lia.
    -
      zrunb [0x912a4].
      apply w7hide_out in EI0. subst hb0 i0.
      eapply (d_loop1 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (Datatypes.S (Z.to_nat (n - cin))) (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m TA nd XT NS rd cin hold bits); (* d_loop1 binds s6 (x22) too *)
        [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact DT| exact DB15| exact NDR| exact CB15| exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
        | | | | | | ]; try (icx_cbn; lia).
      intros ci' H' B' x6' x7' x12' x13' HC' HBE' HH' HEB' HB40'.
      eapply (d_at_e1 (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m TA nd XT NS rd ci' H' B');
        [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact DT| exact TOK| exact ND16| exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
        | | | | | ]; icx_cbn; lia.
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
  Theorem dist_garm : forall cx ly, GARMV cx ly 0x91680 MATCH -> GARMV cx ly 0x91224 DIST.
  Proof.
    intros cx ly HMATCH. unfold garmv_stmtA. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    assert (HDX : DXS cx ly).
    { unfold DX_STMT. intros. eapply (distx_body AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly); eassumption. }
    assert (LIVE : codes_liveP (t_mode st)) by (rewrite MODE; exact codes_live_DIST).
    pose proof CTX as (S16 & SB & _ & _ & _ & _ & _ & _ & _ & RS & RSS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RI & RISH & _).
    pose proof HID as (_ & _ & SHS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SHDF & _).
    pose proof VIS as (_ & _ & _ & _ & _ & CODES & _ & _ & _ & _ & MI & _).
    pose proof (ablk_lin _ _ SB) as (SB1 & SB2 & SB3 & SB4). unfold AIMG_HI in SB1. change (2 ^ 47) with 140737488355328 in SB4.
    pose proof (proj1 SI) as RN0. unfold IDefs.RNG in RN0.
    assert (CFR : forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) by (repeat (destruct RN0 as [_ RN0]); exact RN0).
    destruct (sinv_tabs_cases _ _ _ _ SI LIVE) as [(o & ELC & EDC & LB15 & DB15 & O0 & ONX & NX & TL & TD)|(ELC & EDC & ELB & EDB & TL & TD)].
    -
      eapply (dist_entry cx ly st lf cf wf fo v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad x5 x6 x11 x12 x13 x14 x15 x16 x17 x22 x23 m (c_p cx + 1384 + 4 * o) (t_nx st - o) (c_p cx) 897 (rdc cf (CDyn o)));
        [exact HDX| exact CTX| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VIS| exact HID| exact KA
        | rewrite EDC; reflexivity
        | apply dtab_dyn; [exact CODES| exact CFR| lia| lia| lia]
        | exact TD| lia| exact SHS| clear - S16; Z.div_mod_to_equations; lia| lia| lia| lia| exact RSS
        | eapply rng_sub'; [exact RS| lia] | lia| lia].
    -
      eapply (dist_entry cx ly st lf cf wf fo v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad x5 x6 x11 x12 x13 x14 x15 x16 x17 x22 x23 m 152160 32 152160 16 (rdc (fun _ => 0) CDistfix));
        [exact HDX| exact CTX| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VIS| exact HID| exact KA
        | rewrite EDC; reflexivity
        | exact (dtab_distfix m MI)
        | rewrite EDB; exact TD| lia| exact SHDF| reflexivity| lia| lia| lia
        | eapply rng_sub'; [exact RISH| cbv; split; discriminate]
        | eapply rng_sub'; [exact RI| cbv; split; discriminate] | lia| lia].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
End InfA_dist6.

Module InfA_match3.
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
Import C8_Iface_general.ABase KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2ABlobAndU2AStore.U2AStore U2IfaceAnd2More.U2AIface InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f
  U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b Inf_uwAnd6More.InfA_w7base InfA_w7tab InfA_w7pull.
Import InfGlueEAnd3More.InfAGlue_p04 InfPure_w7g InfA_match1 InfA_match2.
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

  (* the 1.3.1 register homes of M_G, M_J moved to 1.4 (t2>s6 s4>s8 s5>s10 s6>t5 s7>s9 s8>s11 s9>s5 s10>s4 s11>s7 t3>t6 t4>t3 t5>t4 t6>t2) *)
  Definition M_J (cx : ictx) (ly : ilay) (st : ist) (from c : Z) (x1 x5 x6 x7 x11 x12 x15 x16 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 (Z_to_bv 64 (c_p cx + 56)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            (Z_to_bv 64 (l_F0 ly)) x11 x12 (Z_to_bv 64 c) (Z_to_bv 64 from) x15 x16 (Z_to_bv 64 (6336512 + t_cout st))
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 2147450880)
            x7 x1 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
              (* 1.3.1 kept the mode pointer in s11 here; 1.4 keeps it in ra, and the x1 parameter names s7 *)
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) (Z_to_bv 64 (c_p cx + 28)) (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880))
            (Z_to_bv 64 (c_p cx + 108)))
       FR (Z_to_bv 64 0x917d4) fc None m (seg_rom asegs).
  Definition M_G (cx : ictx) (ly : ilay) (st : ist) (from c : Z) (x1 x5 x6 x7 x11 x12 x15 x16 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 (Z_to_bv 64 (c_p cx + 56)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            (Z_to_bv 64 (l_F0 ly)) x11 x12 (Z_to_bv 64 c) (Z_to_bv 64 from) x15 x16 (Z_to_bv 64 (6336512 + t_cout st))
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 2147450880)
            x7 x1 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
              (* 1.3.1 kept the mode pointer in s11 here; 1.4 keeps it in ra, and the x1 parameter names s7 *)
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) (Z_to_bv 64 (c_p cx + 28)) (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880))
            (Z_to_bv 64 (c_p cx + 108)))
       FR (Z_to_bv 64 0x917dc) fc None m (seg_rom asegs).

  Lemma m_after : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf : Z -> Z) (v0 v8 v16 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word) (c : Z),
    inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = MATCH -> sinv cx st lf cf -> KALLB cx ly (meas cx st) ->
    1 <= c <= t_length st -> t_length st < 65536 -> t_cout st + c <= c_osz cx ->
    forall fo' x1' x5' x7' x11 x12 x14 x16 x17 m', inf_arr_ok cx wf fo' ->
      VIS cx ly (st_le st MATCH (t_length st - c) (t_extra st)) lf cf wf fo' v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 (Z_to_bv 64 (c_q cx + t_cin st)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m' -> HIDm cx ly m' ->
      evtF asegs RNG POST (M_A gp tp FR fc cx ly (st_le st MATCH (t_length st - c) (t_extra st)) c x1' x5' x7' x11 x12 x14 x16 x17 m').
  Proof.
    intros until c. intros CTX PLEN MODE SI KA HC LEN16 HCO. intros fo' x1' x5' x7' x11 x12 x14 x16 x17 m' ARR' VIS' HID'.
    pose proof (RNG_len_set _ _ lf cf (t_length st - c) (proj1 SI) ltac:(lia)) as RN1. rewrite MODE in RN1.
    eapply (m_tail AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly (st_le st MATCH (t_length st - c) (t_extra st)) lf cf wf fo'
              v0 v8 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad c (meas cx st)); (* m_tail no longer binds v16 *)
      [exact CTX| exact PLEN| exact RN1| exact ARR'| exact VIS'| exact HID'| exact KA| reflexivity| cbn [st_le t_length]; lia| lia| cbn [st_le t_cout]; exact HCO| lia| ].
    intros md HMD. cbn [st_le t_length] in HMD.
    destruct (sinv_upd cx st lf cf md c (t_length st - c) SI (or_introl MODE) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(destruct HMD as [(-> & NZ)|(-> & _)]; [left; split; [reflexivity| split; [exact MODE| lia]]| right; reflexivity])) as (SI2 & ME2).
    destruct st as [mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext]. exact (conj SI2 ME2).
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
  Lemma m_go_o : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (fi c : Z) (x1 x5 x6 x7 x11 x12 x15 x16 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = MATCH -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 (Z_to_bv 64 (c_q cx + t_cin st)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    0 <= fi <= t_cout st ->
    1 <= c <= t_length st -> c <= c_osz cx - t_cout st ->
    evtF asegs RNG POST (M_G cx ly st (6336512 + fi) c x1 x5 x6 x7 x11 x12 x15 x16 m).
  Proof.
    intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA HFI HC HCL.
    destruct (sinv_match_facts _ _ _ _ SI MODE) as (LEN1 & LEN16 & OFF).
    pose proof (proj1 SI) as RN1. unfold IDefs.RNG in RN1. destruct RN1 as (_ & _ & COUT0 & COUTN & _).
    pose proof (m_after cx ly st lf cf wf v0 v8 v16 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad c CTX PLEN MODE SI KA HC LEN16 ltac:(lia)) as KAFT.
    pose proof (RNG_len_set _ _ lf cf (t_length st - c) (proj1 SI) ltac:(lia)) as RNL. rewrite MODE in RNL.
    unfold M_G. revert KAFT RNL. inf_arm_open. intros KAFT RNL. subst mode.
    clear R13.
    zrunb [0x917f4].
    zs.
    zrunb [0x91804].
    replace (6336512 + fi) with (6336512 + fi + 0) by (clear; lia).
    replace (6336512 + cout) with (6336512 + cout + 0) by (clear; lia).
    replace (Z_to_bv 64 c) with (Z_to_bv 64 (c - 0)) at 2 by (f_equal; clear; lia).
    eapply (m_loop_o AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (Datatypes.S (Z.to_nat c)) (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST MATCH last flags cin cout hold bits out ret (len - c) offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf
              v0 v8 v240 (Z_to_bv 64 (D + cin)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad fi c fo 0);
      [exact CTX0| exact PAYR| exact PLEN| exact RNL| exact ARR| inf_vis_close| inf_hid_close| clear - HFI; lia| clear - HFI; gcbn; lia
      | clear - HCL COUT0; gcbn; lia| clear - LEN16 HC; lia| clear - HC; lia| clear - HC; lia| exact KAFT].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.

  Lemma m_go_w : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (fi c : Z) (x1 x5 x6 x7 x11 x12 x15 x16 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = MATCH -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 (Z_to_bv 64 (c_q cx + t_cin st)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    c_w cx <> 0 -> 0 <= fi -> fi + c <= 32768 ->
    1 <= c <= t_length st -> c <= c_osz cx - t_cout st ->
    evtF asegs RNG POST (M_G cx ly st (c_w cx + fi) c x1 x5 x6 x7 x11 x12 x15 x16 m).
  Proof.
    intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA WNZ HWI0 HWI1 HC HCL.
    destruct (sinv_match_facts _ _ _ _ SI MODE) as (LEN1 & LEN16 & OFF).
    pose proof (proj1 SI) as RN1. unfold IDefs.RNG in RN1. destruct RN1 as (_ & _ & COUT0 & COUTN & _).
    pose proof (m_after cx ly st lf cf wf v0 v8 v16 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad c CTX PLEN MODE SI KA HC LEN16 ltac:(lia)) as KAFT.
    pose proof (RNG_len_set _ _ lf cf (t_length st - c) (proj1 SI) ltac:(lia)) as RNL. rewrite MODE in RNL.
    pose proof HID as (AHW & _ & _ & _ & WINH & _). destruct (WINH WNZ) as (SHW & FW).
    pose proof CTX as (_ & _ & (ps & HPS & _) & (FuW & HFUW & ZSEW & _) & _).
    assert (WFACTS : 6807552 <= c_w cx /\ c_w cx + 32768 <= 140737488355328 /\ c_w cx mod 8 = 0 /\ rng RNG (c_w cx) 32768 /\ rng RNG (Z.shiftr (c_w cx) 3 + 2147450880) 4096
                     /\ (c_w cx + 32768 <= c_p cx \/ c_p cx + 7176 <= c_w cx)).
    { destruct CTX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WDC & _).
      destruct WDC as [W0E|(W16 & WAB & (pw & HPW) & RW & RWS)]; [exfalso; exact (WNZ W0E)|].
      pose proof (ablk_lin _ _ WAB) as (WB1 & _ & _ & WB4). unfold AIMG_HI in WB1. change (2 ^ 47) with 140737488355328 in WB4.
      pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB pw (c_w cx) 32768) (HB ps (c_p cx) 7176) AHW HPW HPS ltac:(intros Y; inversion Y)) as DWS. cbn [ab_addr ab_size] in DWS.
      split; [lia|]. split; [lia|]. split; [clear - W16; Z.div_mod_to_equations; lia|]. split; [exact RW|]. split; [exact RWS| exact DWS]. }
    destruct WFACTS as (WLO & WHI & W8 & RW & RWS & DWS).
    assert (CWS : exists cW : Z, 0 <= cW <= 1 /\ c_w cx + 32768 <= c_p cx + cW * 2 ^ 48 /\ c_p cx + 7176 <= c_w cx + (1 - cW) * 2 ^ 48).
    { destruct CTX as (_ & SBW & _). pose proof (ablk_lin _ _ SBW) as (_ & SW0 & _ & SW4). change (2 ^ 47) with 140737488355328 in SW4.
      destruct DWS as [DW|DW]; [exists 0| exists 1]; lia. }
    destruct CWS as (cW & CW0 & CW1 & CW2). clear DWS.
    unfold M_G. revert KAFT RNL. inf_arm_open. intros KAFT RNL. subst mode.
    clear R13.
    zrunb [0x917f4].
    zs.
    zrunb [0x91804].
    replace (Wd + fi) with (Wd + fi + 0) by (clear; lia).
    assert (DJW : disjoint_from [(lo, SPA + 536); (Zs, Zs + 112); (S, S + 7176); (6336512, 6336512 + osz)] (Z.shiftr Wd 3 + 2147450880) (Z.shiftr Wd 3 + 2147450880 + 4096 - (Z.shiftr Wd 3 + 2147450880))).
    { cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
      clear - WLO WHI LOC ZSE BU0 BU1 BU2 BS0 BS1 BS2 OSZ. pose proof atop_range. Z.div_mod_to_equations. lia. }
    replace (6336512 + cout) with (6336512 + cout + 0) by (clear; lia).
    replace (Z_to_bv 64 c) with (Z_to_bv 64 (c - 0)) at 2 by (f_equal; clear; lia).
    eapply (m_loop_w AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (Datatypes.S (Z.to_nat c)) (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST MATCH last flags cin cout hold bits out ret (len - c) offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf
              v0 v8 v240 (Z_to_bv 64 (D + cin)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad fi c fo 0);
      [exact CTX0| exact PAYR| exact PLEN| exact RNL| exact ARR| inf_vis_close| inf_hid_close| exact FW| exact (sh0_mu _ _ _ _ _ SHW MU DJW)| exact DJW| exact RW| exact RWS| exact W8| exact WLO| exact WHI| exact HWI0| exact HWI1
      | clear - HCL COUT0; gcbn; lia| clear - LEN16 HC; lia| clear - HC; lia| clear - HC; lia| exact KAFT].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
  Lemma m_join_o : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (fi c : Z) (x1 x5 x6 x7 x11 x12 x15 x16 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = MATCH -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 (Z_to_bv 64 (c_q cx + t_cin st)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    0 <= fi <= t_cout st ->
    1 <= c <= t_length st -> 1 <= c_osz cx - t_cout st ->
    evtF asegs RNG POST (M_J cx ly st (6336512 + fi) c x1 x5 x6 x7 x11 x12 x15 x16 m).
  Proof.
    intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA HFI HC HL1.
    destruct (sinv_match_facts _ _ _ _ SI MODE) as (LEN1 & LEN16 & OFF).
    pose proof (proj1 SI) as RN1. unfold IDefs.RNG in RN1. destruct RN1 as (_ & _ & COUT0 & COUTN & _).
    unfold M_J.
    inf_arm_open.
    clear R13.
    zs. zbr0 KC.
    -
      eapply (m_go_o (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fi c);
        [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact HFI| exact HC| clear - KC; gcbn; lia].
    -
      zs.
      eapply (m_go_o (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fi (osz - cout));
        [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact HFI| clear - KC HC HL1; gcbn; lia| clear; gcbn; lia].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.

  Lemma m_join_w : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (fi c : Z) (x1 x5 x6 x7 x11 x12 x15 x16 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = MATCH -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 (Z_to_bv 64 (c_q cx + t_cin st)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    c_w cx <> 0 -> 0 <= fi -> fi + c <= 32768 ->
    1 <= c <= t_length st -> 1 <= c_osz cx - t_cout st ->
    evtF asegs RNG POST (M_J cx ly st (c_w cx + fi) c x1 x5 x6 x7 x11 x12 x15 x16 m).
  Proof.
    intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA WNZ HWI0 HWI1 HC HL1.
    destruct (sinv_match_facts _ _ _ _ SI MODE) as (LEN1 & LEN16 & OFF).
    pose proof (proj1 SI) as RN1. unfold IDefs.RNG in RN1. destruct RN1 as (_ & _ & COUT0 & COUTN & _).
    unfold M_J.
    inf_arm_open.
    clear R13.
    zs. zbr0 KC.
    -
      eapply (m_go_w (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fi c);
        [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact WNZ| exact HWI0| exact HWI1| exact HC| clear - KC; gcbn; lia].
    -
      zs.
      eapply (m_go_w (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fi (osz - cout));
        [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact WNZ| exact HWI0| clear - KC HWI1; gcbn; lia| clear - KC HC HL1; gcbn; lia| clear; gcbn; lia].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
End InfA_match3.

Module InfA_match4.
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
  U2GlueAndU2Client.U2AClient U2ABlobAndU2AStore.U2AStore U2IfaceAnd2More.U2AIface InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f
  U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b Inf_uwAnd6More.InfA_w7base InfA_w7tab InfA_w7pull.
Import InfGlueEAnd3More.InfAGlue_p04 InfPure_w7g InfA_match1 InfA_match2 InfA_match3.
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
Import InfA_garmcAndInfA_garmv.InfA_garmv. (* garmV, slot 504 free down the LEN -> MATCH chain *)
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
  Notation GARM cx ly Lb X := (garmv_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).


  (* the 1.3.1 register homes of M_W moved to 1.4 (t2>s6 s4>s8 s5>s10 s6>t5 s7>s9 s8>s11 s9>s5 s10>s4 s11>s7 t3>t6 t4>t3 t5>t4 t6>t2) *)
  Definition M_W (cx : ictx) (ly : ilay) (st : ist) (wi c : Z) (x1 x5 x7 x12 x14 x15 x16 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x14 (Z_to_bv 64 (c_p cx + 56)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 wi) x12 (Z_to_bv 64 c) (Z_to_bv 64 (c_p cx + 88)) x15 x16
              (* 1.4 holds &state->window in a4 (ld a4,40(s1)); the x14 parameter names t1 *)
              (Z_to_bv 64 (6336512 + t_cout st))
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 2147450880)
            x7 x1 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
              (* 1.3.1 kept the mode pointer in s11 here; 1.4 keeps it in ra, and the x1 parameter names s7 *)
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) (Z_to_bv 64 (c_p cx + 28)) (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880))
            (Z_to_bv 64 (c_p cx + 108)))
       FR (Z_to_bv 64 0x91794) fc None m (seg_rom asegs).

  Lemma m_win : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (wi c : Z) (x1 x5 x7 x12 x14 x15 x16 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = MATCH -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 (Z_to_bv 64 (c_q cx + t_cin st)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    c_w cx <> 0 -> 0 <= wi -> wi + c <= 32768 -> 1 <= c -> 1 <= c_osz cx - t_cout st ->
    evtF asegs RNG POST (M_W cx ly st wi c x1 x5 x7 x12 x14 x15 x16 m).
  Proof.
    intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA WNZ HWI0 HWI1 HC1 HL1.
    destruct (sinv_match_facts _ _ _ _ SI MODE) as (LEN1 & LEN16 & OFF).
    unfold M_W.
    inf_arm_open.
    clear R13.
    zrunb [0x917c0].
    zs. zbr0 KCL.
    -
      zrunb [0x917d4].
      rewrite (Z.mod_small wi 4294967296) by (clear - HWI0 HWI1 HC1; lia).
      eapply (m_join_w AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wi c);
        [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact WNZ| exact HWI0| exact HWI1| clear - KCL HC1; gcbn; lia| exact HL1].
    -
      zrunb [0x917d4].
      rewrite (Z.mod_small wi 4294967296) by (clear - HWI0 HWI1 HC1; lia).
      eapply (m_join_w AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wi len);
        [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact WNZ| exact HWI0| clear - KCL HWI1; lia| clear - LEN1; gcbn; lia| exact HL1].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
  Theorem match_garm : forall cx ly, GARM cx ly 0x91680 MATCH.
  Proof.
    intros cx ly. unfold garmv_stmtA, GARM_MS. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    pose proof KA as (KD & KB & KL & KLV).
    destruct (sinv_match_facts _ _ _ _ SI MODE) as (LEN1 & LEN16 & OFF).
    destruct (sinv_match_win _ _ _ _ SI) as (WIN0 & WIN1).
    pose proof (proj1 SI) as RN1. unfold IDefs.RNG in RN1.
    destruct RN1 as (_ & _ & COUT0 & COUTN & _ & _ & _ & _ & _ & _ & OUT1 & OUT2 & OUT3 & _ & _ & _ & _ & OFF0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WH0 & WN0 & _).
    inf_arm_open.
    clear R13.
    assert (WHB : whave <= 32768 /\ wnext <= 32768) by (clear - WIN0 WIN1 WH0 WN0; destruct (Z.eq_dec Wd 0) as [E|E]; [destruct (WIN0 E); lia| destruct (WIN1 E); lia]).
    assert (OSZ2 : osz <= 262144) by (clear - OSZ; lia).
    zs. zbr0 KLEFT.
    2: {
      zs.
      eapply (KL (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo); [exact SI| exact ARR| exact VISf| exact HID]. }
    zrunb [0x9169c].
    zs. rewrite (zx32_small offset) by (clear - OFF OFF0; lia).
    zrunb [0x916bc].
    zs. zbr0 KOFF.
    -
      zrunb [0x917d4].
      replace (6336512 + cout - offset) with (6336512 + (cout - offset)) by (clear; lia).
      eapply (m_join_o AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cout - offset) len);
        [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close| inf_hid_close| exact KA
        | clear - KOFF OUT3 OFF0; gcbn; lia| clear - LEN1; gcbn; lia| clear - KLEFT COUT0 COUTN; gcbn; lia].
    -
      zrunb [0x916d0].
      zs. zs. zs. zbr0 KWH.
      +
        assert (WNZ : Wd <> 0) by (intros E; destruct (WIN0 E) as (W1 & _); clear - W1 KWH KOFF; lia).
        destruct (WIN1 WNZ) as (WH32 & WN32).
        assert (WSZE : wsz (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) = 32768) by (unfold wsz; cbn [c_w]; destruct (Wd =? 0) eqn:EW; [apply Z.eqb_eq in EW; contradiction| reflexivity]).
        zrunb [0x91760].
        zs. zs. zbr0 KWN.
        *
          zs. zs. (* M_W sits after 1.4's ld a4,40(s1) *)
          eapply (m_win (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wnext - (offset - (out - (osz - cout)))) (offset - (out - (osz - cout))));
            [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close| inf_hid_close| exact KA| exact WNZ
            | clear - KWN; lia| clear - WN32; lia| clear - KOFF; lia| clear - KLEFT COUT0 COUTN; gcbn; lia].
        *
          zrunb [0x9177c]. rewrite WSZE in SSC. zs. rewrite <- WSZE in SSC. zs. zs. zs. zs.
          eapply (m_win (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (32768 - (offset - (out - (osz - cout)) - wnext)) (offset - (out - (osz - cout)) - wnext));
            [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close| inf_hid_close| exact KA| exact WNZ
            | clear - KWH WH32 WN0; lia| clear; lia| clear - KWN; lia| clear - KLEFT COUT0 COUTN; gcbn; lia].
      +
        zrunb [0x9191c].
        pose proof (sinv_bad_ofP _ _ lf cf SI) as SIB.
        pose proof (meas_bad_ofP (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)) as MEB.
        unfold bad_ofP in SIB, MEB. st_norm SIB. st_norm MEB. subst mode. change (rank MATCH) with 14 in MEB.
        eapply (KB (IST MATCH last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
          [exact SIB| unfold bad_of; icx_cbn; clear - MEB; lia| exact ARR| change MATCH with 16204; inf_vis_close| inf_hid_close].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
End InfA_match4.
