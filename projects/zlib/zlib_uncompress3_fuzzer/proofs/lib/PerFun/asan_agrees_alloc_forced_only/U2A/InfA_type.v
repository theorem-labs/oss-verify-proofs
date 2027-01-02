(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_type.v, SHA-256
   213bc386e96b4f244bdbb6f99ede9114acd0ccbfbd5dc6d88e617a2e5ae08ba6; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_type.v, SHA-256
   c16c58bb3ff53e3f5fd3490e0db8c54f854740d26253bb13b7398b618be52202; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac
  InitMem
  StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
Import C7_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABase.

Import C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanMemset_code_generalAndC8_2_general2.
Import AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2AObj U2GlueAndU2Client U2ABlobAndU2AStore U2IfaceAnd2More InfABase InfAKit InfAGlue
  InfPure_entryAnd3More InfPure_type Inf_uwAnd6More.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2ABlobAndU2AStore.U2AStore U2IfaceAnd2More.U2AIface InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_type
  Inf_uwAnd6More.InfA_w7base U2ABlobAndU2AStore.U2ABlob.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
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

  (* the 1.4 state at typedo_body's two call sites: the 1.4 homes (s3 = bits, s4 = hold, s10 = next_in, s11 = avail), a4
     = S + 12, a5 = S; frame cells v16 / v504 pinned as garm_stmtA pins them, v240 a 1.4 vestige *)
  Lemma typedo_tail : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x5 x6 x12 x13 x16 x17 x22 x23 : word) (m : amem) (cin1 hold1 bits1 : Z),
    inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx ->
    (t_mode st = TYPE \/ t_mode st = TYPEDO) -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 0) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    t_cin st <= cin1 <= c_n cx -> 3 <= bits1 <= 40 -> 0 <= hold1 < 2 ^ bits1 -> bits1 <= 8 * cin1 ->
    8 * (c_n cx - cin1) + bits1 = 8 * (c_n cx - t_cin st) + t_bits st ->
    evtF asegs RNG POST
      (MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 (Z_to_bv 64 (c_p cx + 56)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
               (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (Z.shiftr (c_p cx + 12) 3 + 2147450880)) x12 x13 (Z_to_bv 64 (c_p cx + 12)) (Z_to_bv 64 (c_p cx)) x16 x17
               (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 bits1) (Z_to_bv 64 hold1) (Z_to_bv 64 2147450880)
               x22 x23 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
               (Z_to_bv 64 (c_q cx + cin1)) (Z_to_bv 64 (c_n cx - cin1)) (Z_to_bv 64 (c_p cx + 28)) (Z_to_bv 64 (c_osz cx - t_cout st))
               (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880)) (Z_to_bv 64 (c_p cx + 108)))
          FR (Z_to_bv 64 0x8ee90) fc None m (seg_rom asegs)).
  Proof.
    intros until bits1. intros CTX PLEN MODE SI ARR VIS HID (KD & KB & KL) HC HB HH HBC HW.
    inf_arm_open.
    (* the GOT word and the shadow base inflate_fixed loads *)
    pose proof (AI_rtcells AI _ _ _ _ _ AH) as ART. unfold artcells in ART. destruct ART as (_ & RTG & _ & _ & RTS & _).
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 bits1
      ltac:(lia)) as P40.
    zrunb [0x8eeb8].
    setreg 11 (Z_to_bv 64 ((hold1 / 2) mod 4)) ltac:(rewrite bits2_of_shift by lia; reflexivity).
    assert (TY : 0 <= (hold1 / 2) mod 4 < 4) by (Z.div_mod_to_equations; lia).
    set (ty := (hold1 / 2) mod 4) in *. clearbody ty.
    Local Ltac typedo_close KD SI MODE HC HB HH HBC HW ARR m' fx :=
      lazymatch type of SI with sinv ?cx0 ?st0 ?lf0 ?cf0 =>
        let SI' := fresh "SI'" in let ME' := fresh "ME'" in
        destruct (sinv_typedo cx0 st0 lf0 cf0 m' _ _ _ fx SI MODE HC HB HH HBC HW ltac:(tauto) ltac:(split; intros X; first [discriminate | reflexivity | exfalso; cbv in X; lia])) as (SI' & ME');
        lazymatch type of HH with 0 <= ?h1 < 2 ^ ?b1 => lazymatch type of HC with _ <= ?c1 <= _ =>
          replace (b1 + -3) with (b1 - 3) by lia;
          eapply (KD (typedo_st st0 m' c1 h1 b1 fx) lf0 cf0); [exact SI'| exact ME'| exact ARR| inf_vis_close| inf_hid_close] end end
      end.
    zs. zbr0 K1.
    -
      zs. zs. zbr0 K2.
      +
        zrunb [0x8e2dc].
        typedo_close KD SI MODE HC HB HH HBC HW ARR BAD false.
      +
        zrunb [0x8e2dc].
        typedo_close KD SI MODE HC HB HH HBC HW ARR TABLE false.
    - zs. zbr0 K3.
      +
        (* 1.4 builds the fixed tables in a call to inflate_fixed, whose 16-byte frame (the saved ra) sits just below
           SPA; then mode = 16209 - 10 from frame slot 472 *)
        zrunb [0x8e2dc; 0x96a2c].
        carve_frame 16%nat STK.
        lazymatch goal with H : rw_cells asegs _ (SPA + -16) [CB 16 ?j] |- _ =>
          apply (rw_cells_chop asegs _ (SPA + -16) 16 j (repeat SH8 2)) in H; [| reflexivity];
          cbn [chop chop1 shape_size repeat] in H; chop_names H end.
        zrunb [0x8e2dc; 0x8fc14].
        lazymatch goal with H : rw_cells asegs _ (SPA + -16) _ |- _ => rename H into FRF end.
        release_frame FRF STK SPA.
        zrunb [0x8e2dc].
        typedo_close KD SI MODE HC HB HH HBC HW ARR LEN_ true.
      +
        zrunb [0x8e2dc].
        typedo_close KD SI MODE HC HB HH HBC HW ARR STORED false.
    (* v240 is a vestige binder at 1.4 *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  (* stated at the 1.4 TYPEDO entry state, InfA_w7base's GARM_MS (the 1.4 dispatch homes), with the
     frame cells v16 / v504 pinned as garm_stmtA pins them *)
  Lemma typedo_body : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v240 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x5 x6 x11 x12 x13 x14 x15 x16 x17 x22 x23 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    (t_mode st = TYPE \/ t_mode st = TYPEDO) -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) v240 (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    evtF asegs RNG POST (GARM_MS cx ly gp tp FR fc 0x8edfc st x5 x6 x11 x12 x13 x14 x15 x16 x17 x22 x23 m).
  Proof.
    intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA. unfold GARM_MS.
    pose proof KA as (KD & KB & KL & KLV).
    inf_arm_open.
    pose proof (AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfPure_type.pow2_le_40 bits ltac:(lia))
      as P40.
    zrunb [0x8e2dc].
    zbr KLAST.
    2: {
      zrunb [0x8e2dc].
      destruct (sinv_bytebits _ _ _ _ SI MODE) as (SI' & ME').
      setreg 19 (Z_to_bv 64 (bits - bits mod 8)) ltac:(rewrite land_m8_64 by lia; reflexivity).
      setreg 20 (Z_to_bv 64 (Z.shiftr hold (bits mod 8))) ltac:(first [rewrite srl_land7 by lia | rewrite srl_land7' by lia]; reflexivity).
      eapply (KD (bytebits_st (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen
        ndist shave nx whave wnext)) lf cf wf fo);
        [exact SI'| exact ME'| exact ARR| change CHECK with 16206; inf_vis_close| inf_hid_close]. }
    zs. zs. zbr0 KB2.
    2: {
      zs. zs. zbr0 KH0.
      2: {
        zs.
        eapply (KL (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
          [exact SI| exact ARR| exact VISf| exact HID]. }
      destruct (unp_check_mu asegs _ _ _ _ _ (D + cin) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b & RDB & CK).
      zs. zs. zs. rewrite sxb_sval.
      ck_branchJ 13 0x8ee70 CK.
      pose proof (pay_read asegs _ D payload cin PAYB ltac:(lia)) as RDP. fold (bz payload cin) in RDP.
      pose proof (bz_range payload cin PAYR) as BZR.
      zs. cbv beta. rewrite (bz_val payload cin PAYR).
      zrunb [0x8ee90].
      setreg 19 (Z_to_bv 64 (bits + 8)) ltac:(rewrite lor8_small by lia; reflexivity).
      setreg 20 (Z_to_bv 64 (hold + bz payload cin * 2 ^ bits)) ltac:(rewrite pull_hold by lia; reflexivity).
      replace (D + cin + 1) with (D + (cin + 1)) by lia. replace (n - cin + -1) with (n - (cin + 1)) by lia.
      pose proof (pullbyte_bound hold bits (bz payload cin) ltac:(lia) ltac:(lia) BZR) as PB.
      eapply (typedo_tail (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cin + 1) (hold + bz payload cin * 2 ^ bits) (bits + 8));
        [exact CTX0| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| | | | | ]; icx_cbn; lia. }
    zrunb [0x8ee90].
    eapply (typedo_tail (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cin hold bits);
      [exact CTX0| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| | | | | ]; icx_cbn; lia.
    (* v240 is a vestige binder at 1.4 *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Theorem typedo_garm : forall cx ly, garm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh 0x8edfc TYPEDO.
  Proof.
    intros cx ly. unfold garm_stmtA, GARM_MS. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    eapply typedo_body; [exact CTX| exact PAYR| exact PLEN| right; exact MODE| exact SI| exact ARR| exact VIS| exact HID| exact KA].
  Qed.

  Theorem type_garm : forall cx ly, garm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh 0x8edec TYPE.
  Proof.
    intros cx ly. unfold garm_stmtA, GARM_MS. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
    inf_arm_open.
    zs. zs. zs.
    eapply (typedo_body (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
              (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
      [exact CTX0| exact PAYR| exact PLEN| left; exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA].
  Qed.

  Theorem typedo_arm : forall cx ly, arm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh 0x8edfc TYPEDO.
  Proof. intros cx ly. apply garm_arm. apply typedo_garm. Qed.
  Theorem type_arm : forall cx ly, arm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh 0x8edec TYPE.
  Proof. intros cx ly. apply garm_arm. apply type_garm. Qed.
End S.
End CANSEC1.
