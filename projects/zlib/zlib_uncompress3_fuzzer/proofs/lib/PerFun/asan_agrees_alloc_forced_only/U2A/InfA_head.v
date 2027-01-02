(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_head.v, SHA-256
   329a0410132364776c215e9c05283564d994d2580c2a5eb2345a913603e61a9f; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_head.v, SHA-256
   614798fc8c4faa4998e3540e18a076cfb252f2053a930429089cb2b33343d94f; with the module paths and addresses of this target.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2AObj U2GlueAndU2Client U2ABlobAndU2AStore U2IfaceAnd2More U2ACall InfABase InfAKit InfAGlue
  InfPure_entryAnd3More InfPure_w7.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2ABlobAndU2AStore.U2AStore U2IfaceAnd2More.U2AIface U2ACall InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  U2AArrAnd3More.InfAGlue_w7 InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_head
  U2IfaceAnd2More.AdlUIface.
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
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
  Hypothesis ADLN : adler32_null_stmtU.

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).

  Definition adln_postz (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (SPV lo : Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra (Z_to_bv 64 SPV) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(SPV - 160, SPV)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo SPV.
  Lemma adler32_null_callz : forall (lo : Z) (ra t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (m : amem) (SPV : Z),
    0 <= SPV < 2^64 -> mem_inv asegs m -> stk asegs m lo SPV -> lo <= SPV - 160 -> KHIGH <= lo -> rt_got m -> rt_shbase m ->
    rng_aimg RNG -> rng RNG lo (SPV - lo) ->
    evtF asegs RNG (adln_postz ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SPV lo m)
         (MS (mkR ra (Z_to_bv 64 SPV) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (Z_to_bv 64 A_ADLER32) fc None m (seg_rom asegs)).
  Proof.
    intros until SPV. intros RS MI ST LOS KH GOT SHB RI RSTK.
    eapply evtF_mono; [eapply (ADLN RNG ra (Z_to_bv 64 SPV)); rewrite ?unsigned_lit by lia; try eassumption; reflexivity|].
    cbv beta. unfold adln_postz, ADL_STACK. rewrite !unsigned_lit by lia. intros ms' PO. exact PO.
  Qed.

  (* at 1.4 the zlib-header path reloads the head shadow from frame slot 504 (ld a1,504(s1); 1.3.1 kept it in ra), so
     the frame cells v16 / v504 are pinned to the arm's values; v240 is a 1.4 vestige *)
  Lemma head_main : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x5 x6 x11 x13 x14 x15 x16 x17 x22 : word) (m : amem) (cin1 hold1 bits1 : Z),
    inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = HEAD -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    inf_vis cx ly st lf cf wf fo payload v0 v8 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) (Z_to_bv 64 0) (Z_to_bv 64 (Z.shiftr (c_p cx + 56) 3)) vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m ->
    HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    t_cin st <= cin1 <= c_n cx -> 16 <= bits1 <= 40 -> 0 <= hold1 < 2 ^ bits1 -> bits1 <= 8 * cin1 ->
    8 * (c_n cx - cin1) + bits1 = 8 * (c_n cx - t_cin st) + t_bits st ->
    evtF asegs RNG POST
      (* the 1.4 state: the 1.4 dispatch homes (InfABase's ARM_MS) plus a1 = x11, a3 = x13 free, s3 = bits, s4 = hold,
         s10 = next_in (D + cin), s11 = avail (n - cin) *)
      (MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 (Z_to_bv 64 (c_p cx + 56)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
               (Z_to_bv 64 (l_F0 ly)) x11 (Z_to_bv 64 5) x13 x14 x15 x16 x17
               (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 bits1) (Z_to_bv 64 hold1) (Z_to_bv 64 2147450880)
               x22 (Z_to_bv 64 (-3)) (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
               (Z_to_bv 64 (c_q cx + cin1)) (Z_to_bv 64 (c_n cx - cin1)) (Z_to_bv 64 (c_p cx + 28)) (Z_to_bv 64 (c_osz cx - t_cout st))
               (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880)) (Z_to_bv 64 (c_p cx + 108)))
          FR (Z_to_bv 64 0x8f138) fc None m (seg_rom asegs)).
  Proof.
    intros until bits1. intros CTX PLEN MODE SI ARR VIS HID (KD & KB & KL & KLV) HC HB HH HBC HW.
    pose proof HID as (AH0 & _). pose proof (AI_rtcells AI _ _ _ _ _ AH0) as ART. unfold artcells in ART.
    destruct ART as (_ & RTG & _ & _ & RTS & _).
    inf_arm_open.
    pose proof (pow2_le_40 bits1 ltac:(lia)) as P40.
    zrunb [0x8e2dc; 0x9191c; 0x95bf0].
    lazymatch goal with |- context [Z_to_bv 64 (?e * 17256631552825064415)] => set (g31 := Z_to_bv 64 (e * 17256631552825064415)); clearbody g31 end.
    assert (MLT : (t_mode (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) <? CHECK) = true)
      by (cbn [t_mode]; rewrite MODE; reflexivity).
    Local Ltac gc := cbn [c_u c_p c_q c_n c_ob c_osz c_w c_cin0 c_cout0 c_W0 c_K c_zc
                         t_mode t_last t_flags t_cin t_cout t_hold t_bits t_out t_ret t_length t_offset t_extra
                         t_lc t_dc t_lb t_db t_ncode t_nlen t_ndist t_shave t_nx t_whave t_wnext].
    Local Ltac or_refl := repeat (first [ left; reflexivity | right ]); reflexivity.
    Local Ltac hd_close KD SI MLT ARR MODE m' fl' c1 h1 b1 ar :=
      lazymatch type of SI with sinv ?cx0 ?st0 ?lf0 ?cf0 =>
        let SI' := fresh "SI'" in let ME' := fresh "ME'" in
        assert (SI' : sinv cx0 (hd_st st0 m' fl' c1 h1 b1) lf0 cf0)
          by (apply sinv_hd; [exact SI| exact MLT| or_refl| first [left; reflexivity | right; reflexivity]
                              | intros X; first [right; reflexivity | exfalso; clear - X; lia]| gc; ar| gc; ar| gc; ar| gc; ar| gc; ar]);
        assert (ME' : meas cx0 (hd_st st0 m' fl' c1 h1 b1) < meas cx0 st0)
          by (apply meas_hd; gc; first [left; ar | right; split; [ar| rewrite MODE; vm_compute; reflexivity]]);
        eapply (KD (hd_st st0 m' fl' c1 h1 b1) lf0 cf0); [exact SI'| exact ME'| exact ARR| unfold hd_st; inf_vis_close| inf_hid_close]
      end.
    if_cases K31.
    -
      zrunb [0x8e2dc; 0x9191c; 0x95bf0].
      if_cases KMETH.
      +
        zrunb [0x8e2dc; 0x9191c; 0x95bf0].
        hd_close KD SI MLT ARR MODE BAD flags cin1 hold1 bits1 ltac:(first [exact HC | exact HH | exact HBC | clear - HB HW; lia]).
      +
        zrunb [0x8e2dc; 0x9191c; 0x95bf0].
        assert (SH4 : 0 <= Z.shiftr hold1 4 < 2 ^ (bits1 - 4)).
        { clear - HH HB. rewrite Z.shiftr_div_pow2 by lia. replace (2 ^ bits1) with (2 ^ 4 * 2 ^ (bits1 - 4)) in HH by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
          split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
        assert (L15 : 0 <= Z.land (Z.shiftr hold1 4) 15 <= 15).
        { clear - SH4. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr hold1 4) (2 ^ 4) ltac:(lia)). change (2 ^ 4) with 16 in *. change (Z.ones 4) with 15. lia. }
        zbr0 KWS.
        *
          zrunb [0x8e2dc; 0x9191c; 0x95bf0].
          replace (bits1 + -4) with (bits1 - 4) by lia.
          hd_close KD SI MLT ARR MODE BAD flags cin1 (Z.shiftr hold1 4) (bits1 - 4) ltac:(first [exact HC | exact SH4 | clear - HB HBC HW; lia]).
        *
          zrunb [0x8e2dc; 0x9191c; 0x95bf0].
          callq (adler32_null_callz lo).
          all: lazymatch goal with
               | |- evtF _ _ _ _ => idtac
               | |- stk _ _ _ _ => eassumption
               | |- mem_inv _ _ => eassumption
               | |- rw_cells _ _ _ _ => eassumption
               | |- rng _ ?l _ => first [ constr_eq l lo; eapply rng_sub'; [exact RSTK| lia] | exact RI ]
               | |- _ => unfold KHIGH; lia
               end.
          zrunb [0x8e2dc; 0x9191c; 0x95bf0].
          if_cases KDICT.
          -- zrunb [0x8e2dc; 0x9191c; 0x95bf0].
             hd_close KD SI MLT ARR MODE TYPE 0 cin1 0 0 ltac:(first [exact HC | (clear; cbn; lia) | clear - HB HBC HW; lia]).
          -- zrunb [0x8e2dc; 0x9191c; 0x95bf0].
             hd_close KD SI MLT ARR MODE DICTID 0 cin1 0 0 ltac:(first [exact HC | (clear; cbn; lia) | clear - HB HBC HW; lia]).
    -
      zrunb [0x8e2dc; 0x9191c; 0x95bf0].
      assert (SI' : sinv (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc)
                      (bad_of (hd_st (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) mode flags cin1 hold1 bits1)) lf cf).
      { change (bad_of (hd_st (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) mode flags cin1 hold1 bits1))
          with (hd_st (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) BAD flags cin1 hold1 bits1).
        apply sinv_hd; [exact SI| exact MLT| cbv [HEAD DICTID DICT TYPE TYPEDO STORED CHECK LENGTH DONE BAD]; tauto| left; reflexivity| intros X; right; reflexivity
                        | icx_cbn; lia| lia| lia| lia| icx_cbn; lia]. }
      assert (ME' : meas (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc)
                      (bad_of (hd_st (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) mode flags cin1 hold1 bits1))
                    < meas (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)).
      { change (bad_of (hd_st (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) mode flags cin1 hold1 bits1))
          with (hd_st (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) BAD flags cin1 hold1 bits1).
        apply meas_hd; icx_cbn. right. split; [lia| rewrite MODE; vm_compute; reflexivity]. }
      eapply (KB (hd_st (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) mode flags cin1 hold1 bits1) lf cf wf fo);
        [exact SI'| exact ME'| exact ARR| unfold hd_st; inf_vis_close| inf_hid_close].
    (* v240 is a vestige binder of KDISP / KBADMODE at 1.4 *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.


End S.
End CANSEC1.
