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
   63a0f0076dbb6fba2ea70a43cc7a6a7f0bcb08fa5555e19080f972cb26992ed5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_len5And4More.v, SHA-256
   58bb253a02772c5dca90cd2e83d2d082b7f5028416399bd1a68f3e0710b46c88; 5 modules of those files joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/Inf_dist5And4More.v, SHA-256
   02be906dcbd3657552ae0cba68dc2a877129e5e93aa39fc7892d93a523397eee; with the module paths and addresses of this target.
   *)
(* 5 modules, each named after the file that it was; other files name them Inf_dist5And4More.<module>: InfA_dist3,
   InfA_dist4, InfA_dist5, InfA_len1, InfA_len6. *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2AObj U2GlueAndU2Client U2ABlobAndU2AStore U2IfaceAnd2More InfABase InfAKit InfAGlue InfATables
  InfPure_entryAnd3More InfPure_w7 Inf_uwAnd6More InfA_w7tab InfA_len2And3More Inf_w7lenrAnd2More InfAGlue_w7b
  InfA_w7pull InfPure_w7e InfPure_w7f Inf_len5AndInf_len4 InfA_len3 InfA_garmcAndInfA_garmv InfA_lenx.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module InfA_dist3.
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
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d U2AArrAnd3More.InfAGlue_w7
  Inf_uwAnd6More.InfA_w7base InfA_w7tab.
Import InfA_len2And3More.InfA_dist1 Inf_w7lenrAnd2More.InfA_dist2.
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

  Notation DXS cx ly := (DX_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  (* the 1.3.1 register homes of D_E2 moved to 1.4 (t2>s6 s4>s8 s5>s10 s6>t5 s7>s9 s8>s11 s9>s5 s10>s4 s11>s7 t3>t6 t4>t3 t5>t4 t6>t2) *)
  Definition D_E2 (cx : ictx) (ly : ilay) (st : ist) (TA op val rb ci H B : Z) (x7 x13 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 val) (Z_to_bv 64 (c_p cx + 56)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 15) (Z_to_bv 64 op) x13 (Z_to_bv 64 B) (Z_to_bv 64 TA) (Z_to_bv 64 rb) (Z_to_bv 64 (c_q cx + ci))
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 H) (Z_to_bv 64 2147450880)
            x7 (Z_to_bv 64 (c_p cx + 116)) (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) (Z_to_bv 64 (c_p cx + 28)) (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880))
            (Z_to_bv 64 (c_p cx + 108)))
       FR (Z_to_bv 64 0x9136c) fc None m (seg_rom asegs).

  Lemma d_root : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x6 x7 x12 x13 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (ci H B : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dtab m TA nd rd -> tab_ok DISTS rd (t_db st) nd = true ->
    shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> code_bits (rd (H mod 2 ^ t_db st)) <= B -> B <= 40 ->
    (forall x7' x13', 1 <= code_op (rd (H mod 2 ^ t_db st)) <= 15 ->
       evtF asegs RNG POST (D_E2 cx ly st TA (code_op (rd (H mod 2 ^ t_db st))) (code_val (rd (H mod 2 ^ t_db st))) (code_bits (rd (H mod 2 ^ t_db st))) ci H B x7' x13' m)) ->
    evtF asegs RNG POST (D_E1 gp tp FR fc cx ly st TA rd ci H B x6 x7 x12 x13 m).
  Proof.
    intros until B. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA DT TOK SBT XT8 XT0 XTL XTH RXT RTA TAP TAH HC HBE HH HEB HB40 KSUB.
    destruct (tab_ok_root _ _ _ _ TOK) as (DB15 & NDR & ROOT).
    unfold D_E1. unfold D_E2 in KSUB.
    inf_arm_open.
    pose proof (pow2_le_15 db ltac:(lia)) as P15.
    assert (IDX : 0 <= H mod 2 ^ db < 2 ^ db) by (apply mod_pow2_bound; lia).
    pose proof (ROOT _ IDX) as ROK.
    set (e := rd (H mod 2 ^ db)) in *.
    destruct (DT (H mod 2 ^ db) ltac:(lia)) as (RDR & RD0 & RD1 & RD2). fold e in RD0, RD1, RD2, RDR.
    pose proof (code_op_range e) as OPR. pose proof (code_val_range e) as VALR. pose proof (code_bits_range e) as BITR.
    pose proof (tab_sh0 m XT NS (TA + 4 * (H mod 2 ^ db) + 2) SBT XT8 ltac:(lia) ltac:(lia)) as RDS2.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * (H mod 2 ^ db) + 2) RXT XT8 ltac:(lia) ltac:(lia)) as ACS2.
    pose proof (tab_sh0 m XT NS (TA + 4 * (H mod 2 ^ db)) SBT XT8 ltac:(lia) ltac:(lia)) as RDS0.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * (H mod 2 ^ db)) RXT XT8 ltac:(lia) ltac:(lia)) as ACS0.
    zrunb [0x91358].
    zs. cbv beta. rewrite (zx16_small (code_val e)) by lia.
    zrunb [0x91360]. zs. cbv beta. rewrite (u8_lit (code_op e)) by lia.
    zs. zs. zbr0 KOP.
    -
      destruct (root_term_or_link DISTS rd db nd e ltac:(lia) ROK) as [(TERM & _)|(LINK & _)]; [| exfalso; lia].
      destruct (term_dists _ _ TERM) as (TB & TCASE).
      zrunb [0x914e0].
      eapply (d_term AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh
                (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m (code_op e) (code_val e) (code_bits e) ci H B); (* d_term binds s6 (x22) too *)
        [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| | | | | | | | | ]; icx_cbn; first [exact TCASE | lia].
    -
      destruct (root_term_or_link DISTS rd db nd e ltac:(lia) ROK) as [(TERM & _)|(LINK & _)].
      + exfalso. destruct (term_dists _ _ TERM) as (_ & [(O1 & _)|O64]); [lia|].
        apply O64. clear - KOP OPR. assert (C : 0 <= code_op e <= 15) by lia. revert C. generalize (code_op e). intros op C. zcases op 0 15; reflexivity.
      + eapply KSUB. exact LINK.
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
End InfA_dist3.

Module InfA_dist4.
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
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d U2AArrAnd3More.InfAGlue_w7
  Inf_uwAnd6More.InfA_w7base InfA_w7tab.
Import InfA_len2And3More.InfA_dist1 Inf_w7lenrAnd2More.InfA_dist2.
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

  Notation DXS cx ly := (DX_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  (* D_E3 moved to the 1.4 homes from the 1.4 code: s3 = bits (untouched since D_E1), s4 = hold, s5 = SHB, s6 = left (mv
     s6,t4), s7 = S+116, s10 = next, s11 = have, t6 = S+108 *)
  Definition D_E3 (cx : ictx) (ly : ilay) (st : ist) (TA i2 hb2 rb ci H B : Z) (x5 x6 x12 x14 x15 x17 x28 x29 x30 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 (Z_to_bv 64 B) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (TA + 4 * i2)) x12 (Z_to_bv 64 hb2) x14 x15 (Z_to_bv 64 rb) x17
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 H) (Z_to_bv 64 2147450880)
            (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (c_p cx + 116)) (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
            (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (c_n cx - ci)) x28 x29 x30
            (Z_to_bv 64 (c_p cx + 108)))
       FR (Z_to_bv 64 0x9147c) fc None m (seg_rom asegs).

  Lemma d_fin2 : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x5 x6 x12 x14 x15 x17 x28 x29 x30 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (i2 rb ci H B : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dtab m TA nd rd -> 0 <= i2 < nd ->
    shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    t_cin st <= ci <= c_n cx -> 1 <= rb <= 15 -> rb + code_bits (rd i2) <= B -> B <= 40 -> 0 <= H < 2 ^ B -> B <= 8 * ci -> 8 * (c_n cx - ci) + B <= 8 * (c_n cx - t_cin st) + t_bits st ->
    ((16 <= code_op (rd i2) <= 29 /\ 1 <= code_val (rd i2) /\ code_val (rd i2) + 2 ^ (code_op (rd i2) - 16) - 1 <= 32768) \/ Z.land (code_op (rd i2)) 64 <> 0) ->
    evtF asegs RNG POST (D_E3 cx ly st TA i2 (code_bits (rd i2)) rb ci H B x5 x6 x12 x14 x15 x17 x28 x29 x30 m).
  Proof.
    intros until B. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA DT HI2 SBT XT8 XT0 XTL XTH RXT RTA TAP TAH HC HRB HBB HB40 HH HBC HW HTERM.
    unfold D_E3.
    inf_arm_open.
    set (e := rd i2) in *.
    destruct (DT i2 ltac:(lia)) as (RDR & RD0 & RD1 & RD2). fold e in RD0, RD1, RD2, RDR.
    pose proof (code_op_range e) as OPR. pose proof (code_val_range e) as VALR. pose proof (code_bits_range e) as BITR.
    pose proof (tab_sh0 m XT NS (TA + 4 * i2 + 2) SBT XT8 ltac:(lia) ltac:(lia)) as RDS2.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * i2 + 2) RXT XT8 ltac:(lia) ltac:(lia)) as ACS2.
    pose proof (tab_sh0 m XT NS (TA + 4 * i2) SBT XT8 ltac:(lia) ltac:(lia)) as RDS0.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * i2) RXT XT8 ltac:(lia) ltac:(lia)) as ACS0.
    pose proof (pow2_le_40 B ltac:(lia)) as P40.
    pose proof (drop_bound H B rb ltac:(lia) HH) as DB.
    zrunb [0x9149c].
    zs. cbv beta. rewrite (zx16_small (code_val e)) by lia.
    zrunb [0x914bc]. zs. cbv beta. rewrite (u8_lit (code_op e)) by lia.
    zrunb [0x914cc].
    rewrite (srl_div H rb) by lia.
    zrunb [0x914e0].
    eapply (d_term AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh
              (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (code_op e) (code_val e) (code_bits e) ci (H / 2 ^ rb) (B - rb)); (* d_term binds s6 (x22) too *)
      [exact HDX| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close| inf_hid_close| exact KA| | | | | | | | | ]; icx_cbn; first [exact HTERM | lia].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
End InfA_dist4.

Module InfA_dist5.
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
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d U2AArrAnd3More.InfAGlue_w7
  Inf_uwAnd6More.InfA_w7base InfA_w7tab.
Import InfAGlue_w7b InfA_len2And3More.InfA_w7six InfA_w7pull InfA_len2And3More.InfA_dist1
  Inf_w7lenrAnd2More.InfA_dist2 InfA_dist3 InfA_dist4.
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

  Notation DXS cx ly := (DX_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  Notation SIX val rb op H := (H mod 2 ^ (rb + op) / 2 ^ rb + val).

  (* the 1.3.1 register homes of D_L2 moved to 1.4 (t2>s6 s4>s8 s5>s10 s6>t5 s7>s9 s8>s11 s9>s5 s10>s4 s11>s7 t3>t6 t4>t3 t5>t4 t6>t2) *)
  (* D_L2 for the 1.4 second-level pull loop: t2 = t4 = B (bit counts), t3 = the second-level mask, s3 = bits, s6 =
     left, s10 = next, s11 = have, t6 = S+108; t5 is a temporary *)
  Definition D_L2 (cx : ictx) (ly : ilay) (st : ist) (TA : Z) (rd : Z -> Z) (op val rb ci0 B0 ci H B : Z) (x30 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (c_n cx - ci0)) (Z_to_bv 64 val) (Z_to_bv 64 B) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (TA + 4 * SIX val rb op H)) (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (code_bits (rd (SIX val rb op H)))) (Z_to_bv 64 B0) (Z_to_bv 64 TA) (Z_to_bv 64 rb) (Z_to_bv 64 (c_q cx + ci0))
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 H) (Z_to_bv 64 2147450880)
            (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (c_p cx + 116)) (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
            (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 (2 ^ (rb + op) - 1)) (Z_to_bv 64 B) x30
            (Z_to_bv 64 (c_p cx + 108)))
       FR (Z_to_bv 64 0x913cc) fc None m (seg_rom asegs).

  Lemma d_loop2 : forall (N : nat) (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x30 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (op val rb ci0 B0 ci H B : Z),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dtab m TA nd rd ->
    shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    1 <= rb <= 15 -> 1 <= op -> op <= 15 - rb -> 0 <= val -> val + 2 ^ op <= nd -> nd <= 65536 ->
    (forall j, 0 <= j < 2 ^ op -> code_bits (rd (j + val)) <= 15) ->
    (forall ci' H' B' x5 x6 x12 x14 x15 x17 x28 x29 x30', t_cin st <= ci' <= c_n cx -> B' = t_bits st + 8 * (ci' - t_cin st) -> 0 <= H' < 2 ^ B' ->
       rb + code_bits (rd (SIX val rb op H')) <= B' -> B' <= 40 ->
       evtF asegs RNG POST (D_E3 gp tp FR fc cx ly st TA (SIX val rb op H') (code_bits (rd (SIX val rb op H'))) rb ci' H' B' x5 x6 x12 x14 x15 x17 x28 x29 x30' m)) ->
    c_n cx - ci < Z.of_nat N ->
    t_cin st <= ci0 -> ci0 <= ci <= c_n cx -> B0 = t_bits st + 8 * (ci0 - t_cin st) -> B = B0 + 8 * (ci - ci0) -> 0 <= H < 2 ^ B -> B < rb + code_bits (rd (SIX val rb op H)) ->
    evtF asegs RNG POST (D_L2 cx ly st TA rd op val rb ci0 B0 ci H B x30 m).
  Proof.
    induction N as [|N IH]; intros until B; intros CTX PAYR PLEN MODE SI ARR VIS HID KA DT SBT XT8 XT0 XTL XTH RXT RTA TAP TAH RB15 OP1 OP15 V0 VND ND16 CB15 KE3 HN HC0 HC HB0 HBE HH HBX; [lia|].
    pose proof KA as (KD & KB & KL & KLV).
    unfold D_E3 in KE3. unfold D_L2.
    pose proof (proj1 (proj1 SI)) as CIN0.
    inf_arm_open.
    assert (CBE : code_bits (rd (SIX val rb op H)) <= 15) by (apply CB15; apply sidx_range; lia).
    set (hb0 := code_bits (rd (SIX val rb op H))) in *. set (ea0 := TA + 4 * SIX val rb op H) in *. clearbody hb0 ea0.
    pose proof (pow2_le_40 B ltac:(lia)) as P40. pose proof (pow2_le_15 (rb + op) ltac:(lia)) as P15. pose proof (pow2_le_15 rb ltac:(lia)) as PRB.
    zs. zbr0 KH.
    -
      assert (CIR : 0 <= ci < n) by (clear - CIN0 HC0 HC KH; lia).
      destruct (pull_facts RNG _ m m D n payload ci UNP MU DJP RD RSD PAYB PAYR PLEN D16 D1 CIR) as (b & RDB & CK & ACP & RDP & ACB & BZR).
      zs. zs. zs. rewrite sxb_sval.
      ck_branchJc 13 0x913e4 CK.
      zs. cbv beta. rewrite (bz_val payload ci PAYR).
      zs. zs.
      rewrite (pull_hold H (bz payload ci) B) by lia.
      pose proof (pull_bound H B (bz payload ci) ltac:(lia) ltac:(lia) BZR) as PB.
      set (H1 := H + bz payload ci * 2 ^ B) in *.
      assert (PB64 : 0 <= H1 < 18446744073709551616) by (pose proof (pow2_le_40 (B + 8) ltac:(lia)); lia).
      eapply (six_b RNG POST) with (H := H1) (rb := rb) (op := op) (val := val) (TA := TA); [lia| lia| lia| lia| lia| lia|].
      assert (JND : 0 <= SIX val rb op H1 < nd) by (pose proof (sidx_range rb op H1 ltac:(lia) ltac:(lia)); lia).
      assert (CBE1 : code_bits (rd (SIX val rb op H1)) <= 15) by (apply CB15; apply sidx_range; lia).
      remember (SIX val rb op H1) as I1 eqn:EI1. apply w7hide_in in EI1.
      destruct (DT I1 JND) as (RDR & RD0 & RD1 & RD2).
      pose proof (tab_sh0 m XT NS (TA + 4 * I1 + 1) SBT XT8 ltac:(lia) ltac:(lia)) as RDS.
      pose proof (tab_sh_acc RNG XT NS (TA + 4 * I1 + 1) RXT XT8 ltac:(lia) ltac:(lia)) as ACS.
      zs. zs. zs. zs. zs. zs.
      cbv beta.
      rewrite u8_lit by (apply code_bits_range).
      pose proof (code_bits_range (rd I1)) as CBR1.
      set (hb1 := code_bits (rd I1)) in *.
      zrunb [0x9143c].
      replace (D + ci + 1) with (D + (ci + 1)) by lia. replace (n - ci + -1) with (n - (ci + 1)) by lia.
      zs. zbr0 KB2.
      +
        apply w7hide_out in EI1. subst hb1 I1.
        eapply (IH (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m TA nd XT NS rd op val rb ci0 B0 (ci + 1) H1 (B + 8));
          [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact DT| exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
          | exact RB15| exact OP1| exact OP15| exact V0| exact VND| exact ND16| exact CB15| exact KE3| | | | | | | ]; icx_cbn; lia.
      +
        zs.
        apply w7hide_out in EI1. subst hb1 I1.
        eapply (KE3 (ci + 1) H1 (B + 8)); icx_cbn; lia.
    -
      zrunb [0x929cc].
      assert (ECI : ci = n) by lia. subst ci.
      replace (Z.shiftl (n - ci0) 3 + B0) with B by (rewrite Z.shiftl_mul_pow2 by lia; lia).
      replace (D + ci0 + (n - ci0) mod 4294967296) with (D + n) by (rewrite Z.mod_small by lia; lia).
      destruct (sinv_pull _ _ lf cf n H B SI ltac:(icx_cbn; lia) ltac:(icx_cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(icx_cbn; lia) ltac:(icx_cbn; lia)) as (SI1 & _).
      st_norm SI1.
      eapply (KLV (IST mode last flags n cout H B out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) ret lf cf wf fo);
        [exact SI1| exact ARR| inf_vis_close| exact HID].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
  Lemma d_sub : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x7 x13 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (op val rb ci H B : Z),
    DXS cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = DIST -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dtab m TA nd rd ->
    shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> rb <= B -> B <= 40 ->
    1 <= rb <= 15 -> 1 <= op -> op <= 15 - rb -> 0 <= val -> val + 2 ^ op <= nd -> nd <= 65536 ->
    (forall j, 0 <= j < 2 ^ op -> term_ok DISTS (15 - rb) (rd (val + j)) = true) ->
    evtF asegs RNG POST (D_E2 gp tp FR fc cx ly st TA op val rb ci H B x7 x13 m).
  Proof.
    intros until B. intros HDX CTX PAYR PLEN MODE SI ARR VIS HID KA DT SBT XT8 XT0 XTL XTH RXT RTA TAP TAH HC HBE HH HRB HB40 RB15 OP1 OP15 V0 VND ND16 SUB.
    assert (SUBJ : forall j, 0 <= j < 2 ^ op -> term_ok DISTS (15 - rb) (rd (j + val)) = true) by (intros j Hj; replace (j + val) with (val + j) by lia; apply SUB; exact Hj).
    assert (CB15 : forall j, 0 <= j < 2 ^ op -> code_bits (rd (j + val)) <= 15) by (intros j Hj; destruct (term_dists _ _ (SUBJ j Hj)) as (TB & _); lia).
    assert (KE3 : forall ci' H' B' x5 x6 x12 x14 x15 x17 x28 x29 x30', t_cin st <= ci' <= c_n cx -> B' = t_bits st + 8 * (ci' - t_cin st) -> 0 <= H' < 2 ^ B' ->
       rb + code_bits (rd (SIX val rb op H')) <= B' -> B' <= 40 ->
       evtF asegs RNG POST (D_E3 gp tp FR fc cx ly st TA (SIX val rb op H') (code_bits (rd (SIX val rb op H'))) rb ci' H' B' x5 x6 x12 x14 x15 x17 x28 x29 x30' m)).
    { intros ci' H' B' x5 x6 x12 x14 x15 x17 x28 x29 x30' HC' HBE' HH' HBB' HB40'.
      pose proof (sidx_range rb op H' ltac:(lia) ltac:(lia)) as JR'.
      destruct (term_dists _ _ (SUBJ _ JR')) as (_ & TCASE).
      pose proof (proj1 SI) as RN0. unfold IDefs.RNG in RN0. destruct RN0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & BLE & _).
      eapply (d_fin2 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly st lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x5 x6 x12 x14 x15 x17 x28 x29 x30' m TA nd XT NS rd (SIX val rb op H') rb ci' H' B');
        [exact HDX| exact CTX| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VIS| exact HID| exact KA| exact DT| | exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
        | exact HC'| exact RB15| exact HBB'| exact HB40'| exact HH'| | | exact TCASE]; lia. }
    unfold D_E2.
    inf_arm_open.
    pose proof (pow2_le_40 B ltac:(lia)) as P40. pose proof (pow2_le_15 (rb + op) ltac:(lia)) as P15. pose proof (pow2_le_15 rb ltac:(lia)) as PRB.
    eapply (six_a RNG POST) with (H := H) (rb := rb) (op := op) (val := val) (TA := TA); [lia| lia| lia| lia| lia| lia|].
    assert (JND : 0 <= SIX val rb op H < nd) by (pose proof (sidx_range rb op H ltac:(lia) ltac:(lia)); lia).
    assert (CBE0 : code_bits (rd (SIX val rb op H)) <= 15) by (apply CB15; apply sidx_range; lia).
    remember (SIX val rb op H) as I0 eqn:EI0. apply w7hide_in in EI0.
    destruct (DT I0 JND) as (RDR & RD0 & RD1 & RD2).
    pose proof (tab_sh0 m XT NS (TA + 4 * I0 + 1) SBT XT8 ltac:(lia) ltac:(lia)) as RDS.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * I0 + 1) RXT XT8 ltac:(lia) ltac:(lia)) as ACS.
    zs. zs. zs. zs. zs. zs. zs.
    cbv beta.
    rewrite u8_lit by (apply code_bits_range).
    pose proof (code_bits_range (rd I0)) as CBR0.
    set (hb0 := code_bits (rd I0)) in *.
    zs. zs. zbr0 KNP.
    -
      zrunb [0x9147c].
      apply w7hide_out in EI0. subst hb0 I0.
      eapply (KE3 ci H B); icx_cbn; lia.
    -
      zrunb [0x913cc].
      apply w7hide_out in EI0. subst hb0 I0.
      eapply (d_loop2 (Datatypes.S (Z.to_nat (n - ci))) (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m TA nd XT NS rd op val rb ci B ci H B);
        [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact DT| exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
        | exact RB15| exact OP1| exact OP15| exact V0| exact VND| exact ND16| exact CB15| exact KE3| | | | | | | ]; icx_cbn; lia.
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
End InfA_dist5.

Module InfA_len1.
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
Import Inf_w7lenrAnd2More.InfA_w7lenr InfA_len2And3More.InfA_len2 Inf_len5AndInf_len4.InfA_len4
  Inf_len5AndInf_len4.InfA_len5 InfA_len3.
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

  Notation LXB cx ly := (LXB_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).
  Notation LXZ cx ly := (LXZ_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  (* the 1.3.1 register homes of L_L1 moved to 1.4 (t2>s6 s4>s8 s5>s10 s6>t5 s7>s9 s8>s11 s9>s5 s10>s4 s11>s7 t3>t6 t4>t3 t5>t4 t6>t2) *)
  (* L_L1 for the 1.4 LEN first-level loop: t2 = the lenbits mask, t3 = B, t6 = S+108 at the head, s7 = S+116; s6 is the
     arm's free word, named by the x27 parameter *)
  Definition L_L1 (cx : ictx) (ly : ilay) (st : ist) (TA : Z) (rd : Z -> Z) (ci H B : Z) (x11 x13 x27 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (c_q cx + ci)) (Z_to_bv 64 (c_n cx - ci)) (Z_to_bv 64 (2 ^ t_lb st - 1)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
            (Z_to_bv 64 (l_F0 ly)) x11 (Z_to_bv 64 (c_q cx + ci)) x13 (Z_to_bv 64 (Z.shiftr (c_p cx + 7164) 3 + 2147450880)) (Z_to_bv 64 B) (Z_to_bv 64 TA) (Z_to_bv 64 (code_bits (rd (H mod 2 ^ t_lb st))))
            (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 H) (Z_to_bv 64 2147450880)
            x27 (Z_to_bv 64 (c_p cx + 116)) (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) (Z_to_bv 64 B) (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880))
            (Z_to_bv 64 (c_p cx + 108)))
       FR (Z_to_bv 64 0x90ef8) fc None m (seg_rom asegs).

  Lemma l_loop1 : forall (N : nat) (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x11 x13 x27 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z) (ci H B : Z),
    LXB cx ly -> LXZ cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = LEN -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    dtab m TA nd rd -> tab_ok LENS rd (t_lb st) nd = true -> nd <= 65536 ->
    shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    c_n cx - ci < Z.of_nat N ->
    t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> B < code_bits (rd (H mod 2 ^ t_lb st)) ->
    evtF asegs RNG POST (L_L1 cx ly st TA rd ci H B x11 x13 x27 m).
  Proof.
    induction N as [|N IH]; intros until B; intros HLXB HLXZ CTX PAYR PLEN MODE SI ARR VIS HID KA DT TOK ND16 SBT XT8 XT0 XTL XTH RXT RTA TAP TAH HN HC HBE HH HBX; [lia|].
    pose proof KA as (KD & KB & KL & KLV).
    destruct (tab_ok_root _ _ _ _ TOK) as (LB15 & NDR & ROOT).
    assert (CB15 : forall i, 0 <= i < 2 ^ t_lb st -> code_bits (rd i) <= 15).
    { intros i Hi. pose proof (ROOT _ Hi) as ROK. destruct (root_term_or_link InflateState.LENS rd (t_lb st) nd _ ltac:(lia) ROK) as [(TERM & _)|(_ & EB & _)].
      - pose proof (term_ok_bits _ _ _ TERM). lia.
      - lia. }
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    unfold L_L1.
    revert IH. inf_arm_open. intros IH.
    pose proof (pow2_le_15 lb ltac:(lia)) as P15.
    assert (CBE : code_bits (rd (H mod 2 ^ lb)) <= 15) by (apply CB15; apply mod_pow2_bound; lia).
    set (hb0 := code_bits (rd (H mod 2 ^ lb))) in *. clearbody hb0.
    pose proof (pow2_le_40 B ltac:(clear - HBX CBE HBE HC BITS0; lia)) as P40.
    zs. zbr0 KH.
    -
      assert (CIR : 0 <= ci < n) by (clear - CIN0 HC KH; lia).
      destruct (pull_facts RNG _ m m D n payload ci UNP MU DJP RD RSD PAYB PAYR PLEN D16 D1 CIR) as (b & RDB & CK & ACP & RDP & ACB & BZR).
      zs. (* 1.4 saves t4 in t6 first (mv t6,t4) *)
      zs. zs. zs. rewrite sxb_sval.
      ck_branchJc 13 0x90f14 CK.
      zs. cbv beta. rewrite (bz_val payload ci PAYR).
      zs. zs.
      rewrite (pull_hold H (bz payload ci) B) by (clear - HBX CBE HBE HC BITS0; lia).
      pose proof (pull_bound H B (bz payload ci) ltac:(clear - HBE HC BITS0; lia) ltac:(clear - HH; lia) BZR) as PB.
      set (H1 := H + bz payload ci * 2 ^ B) in *.
      assert (PB64 : 0 <= H1 < 18446744073709551616) by (pose proof (pow2_le_40 (B + 8) ltac:(clear - HBX CBE HBE HC BITS0; lia)) as P48; clear - PB P48; lia).
      eapply (len_root_b RNG POST) with (H := H1) (lb := lb) (TA := TA); [exact PB64| exact LB15| clear - TAP TAH NDR P15; lia|].
      assert (IDX1 : 0 <= H1 mod 2 ^ lb < 2 ^ lb) by (apply mod_pow2_bound; clear - LB15; lia).
      assert (CBE1 : code_bits (rd (H1 mod 2 ^ lb)) <= 15) by (apply CB15; exact IDX1).
      assert (IND1 : 0 <= H1 mod 2 ^ lb < nd) by (clear - IDX1 NDR; lia).
      remember (H1 mod 2 ^ lb) as i1 eqn:EI1. apply w7hide_in in EI1.
      destruct (DT i1 IND1) as (RDR & RD0 & RD1 & RD2).
      pose proof (tab_sh0 m XT NS (TA + 4 * i1 + 1) SBT XT8 ltac:(clear - IND1 XTL XTH; lia) ltac:(exact XT0)) as RDS.
      pose proof (tab_sh_acc RNG XT NS (TA + 4 * i1 + 1) RXT XT8 ltac:(clear - IND1 XTL XTH; lia) ltac:(exact XT0)) as ACS.
      zs. zs. zs. zs. zs. zs.
      cbv beta.
      rewrite u8_lit by (apply code_bits_range).
      pose proof (code_bits_range (rd i1)) as CBR1.
      set (hb1 := code_bits (rd i1)) in *.
      zrunb [0x90f60].
      replace (D + ci + 1) with (D + (ci + 1)) by (clear; lia). replace (n - ci + -1) with (n - (ci + 1)) by (clear; lia).
      zs. zbr0 KB2.
      +
        apply w7hide_out in EI1. subst hb1 i1.
        eapply (IH (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m TA nd XT NS rd (ci + 1) H1 (B + 8));
          [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact DT| exact TOK| exact ND16| exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
          | | | | | ]; clear - HN HC CIR HBE PB KB2 HBX CBE; gcbn; lia.
      +
        zrunb [0x90f94].
        apply w7hide_out in EI1. subst hb1 i1.
        eapply (l_root AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh
                  (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m TA nd XT NS rd (ci + 1) H1 (B + 8));
          [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact DT| exact TOK| exact ND16| exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
          | | | | | ]; clear - HN HC CIR HBE PB KB2 HBX CBE; gcbn; lia.
    -
      zrunb [0x929cc].
      assert (ECI : ci = n) by (clear - KH HC; lia). subst ci.
      replace (Z.shiftl (n - cin) 3 + bits) with B by (rewrite Z.shiftl_mul_pow2 by (clear; lia); clear - HBE; lia).
      replace (D + cin + (n - cin) mod 4294967296) with (D + n) by (rewrite Z.mod_small by (clear - NR HC CIN0; lia); clear; lia).
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (n - n)) by (f_equal; clear; lia).
      assert (SPF : cin <= n /\ n <= n /\ 0 <= B /\ B <= 40 /\ 0 <= H /\ H < 2 ^ B /\ B <= 8 * n /\ 8 * (n - n) + B <= 8 * (n - cin) + bits) by (clear - CIN0 CINN BITS0 BLE HC HBE HH HBX CBE; lia).
      destruct (sinv_pull _ _ lf cf n H B SI ltac:(gcbn; tauto) ltac:(gcbn; tauto) ltac:(tauto) ltac:(tauto) ltac:(tauto) ltac:(tauto) ltac:(gcbn; tauto) ltac:(gcbn; tauto)) as (SI1 & _).
      st_norm SI1.
      eapply (KLV (IST mode last flags n cout H B out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) ret lf cf wf fo);
        [exact SI1| exact ARR| inf_vis_close| exact HID].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
End InfA_len1.

Module InfA_len6.
(* inflate_state arrays at their 1.4 offsets (lens 168, work 808, codes 1384, sane 7160; 1.3.1: 152, 792, 1368, 7144) *)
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
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f
  U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2IfaceAnd2More.U2AIface InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables
  Inf_uwAnd6More.InfA_w7base InfA_w7tab InfA_w7pull.
Import InfA_garmcAndInfA_garmv.InfA_garmc InfA_garmcAndInfA_garmv.InfA_garmv.
Import Inf_w7lenrAnd2More.InfA_w7lenr InfA_lenx InfA_len2And3More.InfA_len2 Inf_len5AndInf_len4.InfA_len4
  Inf_len5AndInf_len4.InfA_len5 InfA_len3 InfA_len1.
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
  (* LEN is stated against garmC (t2 and slot 504 free), its DIST
     continuation against garmV (slot 504 free, t2 = S+56) *)
  Notation GARMC cx ly Lb X := (garmc_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).
  Notation GARMV cx ly Lb X := (garmv_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).

  Notation LXB cx ly := (LXB_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).
  Notation LXZ cx ly := (LXZ_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly).

  Definition LFAST_STMT (cx : ictx) (ly : ilay) : Prop :=
    forall (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x23 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = LEN -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    (* 1.4 enters inflate_fast inline, and only when bits <= 7 too *)
    6 <= c_n cx - t_cin st -> 258 <= c_osz cx - t_cout st -> t_bits st <= 7 ->
    (* garmC's state (t2 free); the fast path reloads t2 from slot 480 *)
    evtF asegs RNG POST (GARMC_MS cx ly gp tp FR fc 0x90cdc st x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x23 m).

  Lemma len_entry2 : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x5 x6 x7 x11 x12 x13 x15 x16 x17 x22 x23 : word) (m : amem) (TA nd XT NS : Z) (rd : Z -> Z),
    LXB cx ly -> LXZ cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = LEN -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    cp_addrA (c_p cx) (t_lc st) = TA ->
    dtab m TA nd rd -> tab_ok LENS rd (t_lb st) nd = true -> nd <= 65536 ->
    shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> 0 <= XT -> XT <= TA -> TA + 4 * nd <= XT + 8 * NS ->
    rng RNG (Z.shiftr XT 3 + 2147450880) NS -> rng RNG TA (4 * nd) -> 0 < TA -> TA + 4 * nd < 140737488355328 ->
    (* the 1.4 LEN table lookup starts, after the slow path's state->back = 0 *)
    (* garmC's state (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7; t2 free, written before any read); a4 = the shadow of
       &state->back, which the slow path checks before its store *)
    evtF asegs RNG POST (GARMC_MS cx ly gp tp FR fc 0x90e70 st x5 x6 x7 x11 x12 x13 (Z_to_bv 64 (Z.shiftr (c_p cx + 7164) 3 + 2147450880)) x15 x16 x17 x22 x23 m).
  Proof.
    intros until rd. intros HLXB HLXZ CTX PAYR PLEN MODE SI ARR VIS HID KA ETA DT TOK ND16 SBT XT8 XT0 XTL XTH RXT RTA TAP TAH.
    destruct (tab_ok_root _ _ _ _ TOK) as (LB15 & NDR & ROOT).
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    unfold GARMC_MS.
    inf_arm_open.
    rewrite ETA in SSC.
    zrunb [0x90ea8].
    zs. rewrite (zx32_small lb) by (clear - LB15; lia).
    pose proof (pow2_le_40 bits ltac:(clear - BITS0; lia)) as P40. pose proof (pow2_le_15 lb ltac:(clear - LB15; lia)) as P15.
    eapply (len_root_a RNG POST) with (H := hold) (lb := lb) (TA := TA); [clear - HOLD0 P40; lia| exact LB15| clear - TAP TAH NDR P15; lia|].
    assert (IDX : 0 <= hold mod 2 ^ lb < 2 ^ lb) by (apply mod_pow2_bound; clear - LB15; lia).
    assert (IND : 0 <= hold mod 2 ^ lb < nd) by (clear - IDX NDR; lia).
    remember (hold mod 2 ^ lb) as i0 eqn:EI0. apply w7hide_in in EI0.
    destruct (DT i0 IND) as (RDR & RD0 & RD1 & RD2).
    pose proof (tab_sh0 m XT NS (TA + 4 * i0 + 1) SBT XT8 ltac:(clear - IND XTL XTH; lia) ltac:(exact XT0)) as RDS.
    pose proof (tab_sh_acc RNG XT NS (TA + 4 * i0 + 1) RXT XT8 ltac:(clear - IND XTL XTH; lia) ltac:(exact XT0)) as ACS.
    zs. zs. zs. zs. zs.
    cbv beta.
    rewrite u8_lit by (apply code_bits_range).
    pose proof (code_bits_range (rd i0)) as CBR0.
    set (hb0 := code_bits (rd i0)) in *.
    zs. zbr0 KNP.
    -
      zrunb [0x90f94].
      apply w7hide_out in EI0. subst hb0 i0.
      eapply (l_root AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh
                (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m TA nd XT NS rd cin hold bits);
        [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact DT| exact TOK| exact ND16| exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
        | | | | | ]; clear - CIN0 CINN BITS0 BLE HOLD0 KNP; gcbn; lia.
    -
      zrunb [0x90ef8].
      apply w7hide_out in EI0. subst hb0 i0.
      eapply (l_loop1 AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (Datatypes.S (Z.to_nat (n - cin))) (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m TA nd XT NS rd cin hold bits);
        [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact DT| exact TOK| exact ND16| exact SBT| exact XT8| exact XT0| exact XTL| exact XTH| exact RXT| exact RTA| exact TAP| exact TAH
        | | | | | ]; clear - CIN0 CINN BITS0 BLE HOLD0 KNP; gcbn; lia.
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
  Lemma len_slow : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x23 : word) (m : amem),
    LXB cx ly -> LXZ cx ly ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = LEN -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    (* the 1.4 slow path (have < 6, left < 258 or bits > 7) starts *)
    evtF asegs RNG POST (GARMC_MS cx ly gp tp FR fc 0x90e54 st x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x23 m).
  Proof.
    intros until m. intros HLXB HLXZ CTX PAYR PLEN MODE SI ARR VIS HID KA.
    assert (LIVE : codes_liveP (t_mode st)) by (rewrite MODE; exact codes_live_LEN).
    pose proof (proj1 SI) as RN1. unfold IDefs.RNG in RN1.
    assert (CFR : forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) by (repeat (destruct RN1 as [_ RN1]); exact RN1). clear RN1.
    destruct (sinv_tabs_cases _ _ _ _ SI LIVE) as [(o & ELC & EDC & LB15 & DB15 & O0 & ONX & NX & TL & TD)|(ELC & EDC & ELB & EDB & TL & TD)].
    -
      unfold GARMC_MS.
      inf_arm_open.
      pose proof (ablk_lin _ _ SB) as (SB1 & SB2 & SB3 & SB4). unfold AIMG_HI in SB1. change (2 ^ 47) with 140737488355328 in SB4.
      zrunb [0x90e70].
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (HID1 : HIDm (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) mm) by inf_hid_close end.
      pose proof HID1 as (_ & _ & SHS1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SHLF1 & _).
      eapply (len_entry2 (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (S + 1384 + 4 * 0) o S 897 (rdc cf (CDyn 0)));
        [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close| exact HID1| exact KA
        | gcbn; rewrite ELC; reflexivity
        | apply dtab_dyn; [eassumption| exact CFR| clear; lia| exact O0| clear - ONX NX; lia]
        | exact TL| clear - ONX NX; lia| exact SHS1| exact S8| clear - SB2; lia| clear; lia| clear - ONX NX; lia| exact RSS
        | eapply rng_sub'; [exact RS| clear - O0 ONX NX; lia] | clear - SB1; lia| clear - SB4 ONX NX; lia].
    -
      unfold GARMC_MS.
      inf_arm_open.
      pose proof (ablk_lin _ _ SB) as (SB1 & SB2 & SB3 & SB4). unfold AIMG_HI in SB1. change (2 ^ 47) with 140737488355328 in SB4.
      zrunb [0x90e70].
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (HID1 : HIDm (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) mm) by inf_hid_close end.
      pose proof HID1 as (_ & _ & SHS1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SHLF1 & _).
      eapply (len_entry2 (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 149600 512 149600 256 (rdc (fun _ => 0) CLenfix));
        [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close| exact HID1| exact KA
        | gcbn; rewrite ELC; reflexivity
        | apply dtab_lenfix; eassumption
        | gcbn; rewrite ELB; exact TL| clear; lia| exact SHLF1| reflexivity| clear; lia| clear; lia| clear; lia
        | eapply rng_sub'; [exact RISH| cbv; split; discriminate]
        | eapply rng_sub'; [exact RI| cbv; split; discriminate] | clear; lia| clear; lia].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.

  Theorem len_garm : forall cx ly, GARMV cx ly 0x91224 DIST -> LFAST_STMT cx ly -> GARMC cx ly 0x90cc4 LEN.
  Proof.
    intros cx ly HDIST HFAST.
    assert (HLXB : LXB cx ly) by (unfold LXB_STMT; intros; eapply (lenx_body AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly); eassumption).
    assert (HLXZ : LXZ cx ly) by (unfold LXZ_STMT; intros; eapply (lenx_zero AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly); eassumption).
    unfold garmc_stmtA. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    pose proof (sinv_bits_facts _ _ _ _ SI) as (CIN0 & CINN & BITS0 & BLE & HOLD0).
    pose proof (proj1 SI) as RN0. unfold IDefs.RNG in RN0. destruct RN0 as (_ & _ & COUT0 & COUTN & _).
    unfold GARMC_MS.
    inf_arm_open.
    zs. zs. zbr0 K6.
    - eapply (len_slow (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA].
    - zs. zs. zbr0 K258.
      + eapply (len_slow (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
          [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA].
      + (* 1.4's third test, bits > 7 -> the slow path *)
        zs. zs. zbr0 K7.
        * eapply (len_slow (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
            [exact HLXB| exact HLXZ| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA].
        * eapply (HFAST (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
            [exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| clear - K6; gcbn; lia| clear - K258; gcbn; lia| clear - K7 BITS0 BLE; gcbn; lia].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
End InfA_len6.
