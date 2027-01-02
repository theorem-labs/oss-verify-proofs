(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_fill.v, SHA-256
   56d7ea4c3b9376aad9843e8a95ffad4e861499d482701089326c622941c5a31b; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_fill.v, SHA-256
   fc3d7eccfd0434daf93151619f6dc525abddf700f2c870f7da9d2ab05a87d4dc; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees ItCovMathAnd3More.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ItCovMathAnd3More.ItableModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit ItAKit ItAPureAndItBridgeA.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit ItAKit ItAPureAndItBridgeA.ItAPure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import UbFit2 ItBGlue.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require InfAGlue_w7b.
Import InfAGlue_w7b ItAPureAndItBridgeA.ItBridgeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require LB_WSlot_general.
Import LB_WSlot_general.ItA_base.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require ItBTac
  It_baseAndIt_ldefs ItB_here.
Import ItBTac It_baseAndIt_ldefs.ItB_base It_baseAndIt_ldefs.ItB_ldefs ItB_here.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Lemma zbv8_congr : forall x y, (x - y) mod 256 = 0 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof.
  intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  apply Z.mod_divide in H; [|lia]. destruct H as [q Hq]. replace x with (y + q * 256) by lia. apply Z.mod_add. lia.
Qed.
Lemma entry_bytes : forall opw hb val, 0 <= opw < 65536 -> 0 <= hb < 256 -> 0 <= val < 65536 ->
  cells_bytes [C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 opw))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 hb))); C2 (Z_to_bv 64 val)]
  = le4 (Z_to_bv 64 (code_pack (wrap8 opw) hb val)).
Proof.
  intros opw hb val Ho Hh Hv. unfold code_pack. rewrite !wrap8_mod, wrap16_mod.
  rewrite (Z.mod_small (opw mod 256)) by (apply Z.mod_pos_bound; lia).
  rewrite (Z.mod_small hb 256), (Z.mod_small val 65536) by lia.
  pose proof (Z.mod_pos_bound opw 256 ltac:(lia)) as HM.
  cbn [cells_bytes cbytes app]. unfold le4, le2. rewrite !unsigned_lit by lia.
  cbn [Z_to_le_bytes]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  cbn [app].
  f_equal; [apply zbv8_congr; Z.div_mod_to_equations; lia|].
  f_equal; [apply zbv8_congr; Z.div_mod_to_equations; lia|].
  f_equal; [apply zbv8_congr; Z.div_mod_to_equations; lia|].
  f_equal. apply zbv8_congr; Z.div_mod_to_equations; lia.
Qed.

Lemma swrap32_add_negmod : forall a b, 0 < b < 18446744073709551616 -> -2147483648 <= a - b < 2147483648 ->
  bv_swrap 32 (a + (- b) mod 18446744073709551616) = a - b.
Proof.
  intros a b Hb H. replace ((- b) mod 18446744073709551616) with (18446744073709551616 - b).
  - apply swrap32_sublit. exact H.
  - symmetry. rewrite <- (Z.mod_add (- b) 1 18446744073709551616) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma sllw_m1u : forall k, 0 <= k <= 15 -> bv_swrap 32 (Z.shiftl 18446744073709551615 (k mod 32)) = - 2 ^ k.
Proof.
  intros k Hk. rewrite Z.mod_small by lia. rewrite Z.shiftl_mul_pow2 by lia. pose proof (pow2_le15 k Hk) as P.
  replace (18446744073709551615 * 2 ^ k) with (- 2 ^ k + 4294967296 * (4294967296 * 2 ^ k)) by lia.
  rewrite swrap32_shift. apply swrap32_small. lia.
Qed.

Lemma srlw_small' : forall a b, 0 <= a < 2147483648 -> 0 <= b < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 a) (b mod 32)) = Z.shiftr a b.
Proof. intros a b Ha Hb. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296. apply srlw_small; assumption. Qed.

Ltac cell_of_bytes bs ::= LB_WSlot_general.ItA_fill.cell_of_bytes_of_ItA_fill bs.
Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP SPA S F PB top : Z) (m1 : amem).
  Variables (ty : codetype) (lf wf cf : Z -> Z) (lo codes nx bits : Z).
  Hypothesis CX : itb_ctx RNG SP SPA S F PB top m1.
  Hypothesis C : itc ty lf lo codes nx bits cf wf.

  Notation LP := (S + 168 + 2 * lo).
  Notation mx := (mxA lf lo codes).
  Notation rt := (rootA lf lo codes bits).
  Notation w1 := (arr_get (work1A lf lo codes wf)).
  Notation X := (itm_ctx ty (lensA lf) lo nx rt mx).
  Notation BST := (bst SP SPA S F PB LP (cty ty) gp tp FR fc).
  Notation HERE st := (code_pack (tr_op X st) (tr_hb st) (tr_val X st)).

  Definition FST (st : ItSt) (x6v x11v : Z) (x7 x10 x12 x16 : word) (pc : Z) (m : amem) : machine_state :=
    BST (Z_to_bv 64 (S + 1384 + 4 * t_next st)) (Z_to_bv 64 (t_drop st)) (Z_to_bv 64 (t_len st)) (Z_to_bv 64 x6v) x10 (Z_to_bv 64 x11v) x12
        (Z_to_bv 64 (Z.shiftr PB 3 + 2147450880)) (Z_to_bv 64 rt) (Z_to_bv 64 mx) x16 (Z_to_bv 64 (2 ^ t_curr st)) (Z_to_bv 64 (- 2 ^ tr_hb st))
        x7 (Z_to_bv 64 (t_huff st)) (Z_to_bv 64 (HERE st)) (Z_to_bv 64 1) pc m.

  Definition fill_post (st : ItSt) (t' : arr) (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (cnt of : Z -> Z) (next bitsw : word) : machine_state -> Prop :=
    fun ms' => exists (m : amem) (q6 q11 : Z) (q7 q10 q12 q16 : word),
      ms' = FST st q6 q11 q7 q10 q12 q16 0x97688 m
      /\ itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cnt of lf w1 (arr_get t') next bitsw.

  Lemma it_fill_loop : forall (trips : nat) (st : ItSt) (f : Z) (t : arr) (n : Z) (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (cnt of : Z -> Z) (next bitsw : word)
      (x7 x10 x12 x16 : word),
    f = 2 ^ tr_hb st * Z.of_nat trips -> (1 <= trips)%nat -> Z.of_nat trips <= n ->
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cnt of lf w1 (arr_get t) next bitsw ->
    arr_len t = 1444 ->
    0 <= tr_hb st <= 15 -> 0 <= t_next st -> 0 <= tr_hd st -> f <= 32768 ->
    t_next st + tr_hd st + f - 2 ^ tr_hb st < 1444 ->
    evtF bsegs RNG
      (fill_post st (snd (loopZ n (fill_body (HERE st) (2 ^ tr_hb st) (tr_hd st) (t_next st)) (f, t)))
                 v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cnt of next bitsw)
      (FST st (tr_hd st - 2 ^ tr_hb st + f) f x7 x10 x12 x16 0x97608 m).
  Proof using All.
    induction trips as [|trips IH]; intros st f t n m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cnt of next bitsw
      x7 x10 x12 x16 Hf Htr Hn INV TL Hhb Hnx Hhd Hf2 Hfit; [exfalso; lia|].
    open_ctx CX. open_inv INV. unfold FST, bst.
    pose proof (pow2_le15 (tr_hb st) Hhb) as PI. set (I := 2 ^ tr_hb st) in *.
    pose proof (code_pack_range (tr_op X st) (tr_hb st) (tr_val X st)) as HR. change (2 ^ 32) with 4294967296 in HR.
    set (HW := code_pack (tr_op X st) (tr_hb st) (tr_val X st)) in *.
    assert (Hf1 : I <= f) by (rewrite Hf; rewrite Nat2Z.inj_succ; nia).
    assert (W1 : wrap32 (f - I) = f - I) by (apply wrap32_small; lia).
    zs. zs. setreg 12 (Z_to_bv 64 (4 * (tr_hd st - I + f))) ltac:(rewrite zext32_shift30 by lia; reflexivity).
    zs. zs. ubg.
    zs. seqz0 12. zs. zs.
    zs. zs. zs. setreg 10 (Z_to_bv 64 (S + 1384 + 4 * (t_next st + (tr_hd st + (f - I))))) ltac:(rewrite Z.mod_small by lia; rewrite shl2_4x; f_equal; lia).
    f32_open_at CDS (t_next st + (tr_hd st + (f - I))) D ED CH CC.
    do 4 zs. do 5 zs.
    zs. setreg 11 (Z_to_bv 64 (f - I)) ltac:(rewrite swrap32_add_negmod by lia; reflexivity).
    zs. zs. zs.
    f32_close_at CH CC ED HW CDS; [apply entry_halves; exact HR|]. subst D.
    assert (HIDX : 0 <= t_next st + (tr_hd st + (f - I)) < arr_len t) by (rewrite TL; lia).
    apply (fun H => f32arr_ext bsegs _ _ _ _ (arr_get (arr_set t (t_next st + (tr_hd st + (f - I))) HW)) H
                      (fun j _ => fupd_arr_set t _ _ j HIDX)) in CDS.
    rewrite <- W1 in CDS.
    zs. setreg 7 (Z_to_bv 64 (tr_hd st - I + (f - I))) ltac:(f_equal; lia).
    zs. zbr0 KF.
    -
      rewrite fill_more by first [lia | rewrite W1; exact KF]. rewrite W1 in *.
      eapply (IH st (f - I) _ (n - 1)); [ | | lia | | | exact Hhb | exact Hnx | exact Hhd | lia | lia].
      + rewrite Hf, Nat2Z.inj_succ. fold I. ring.
      + destruct trips; [cbn in Hf; exfalso; lia | lia].
      + close_inv.
      + rewrite arr_len_set. exact TL.
    -
      zs. rewrite fill_last by first [lia | rewrite W1; exact KF]. cbn [snd].
      rewrite W1, KF in CDS.
      apply evtF_done. unfold fill_post. eexists. do 6 eexists. split; [reflexivity|]. close_inv.
  Qed.
  Notation MINV := (fun m st => minv SPA S F PB m1 m ty rt nx bits lf w1 st).

  Definition fill_post1 (st : ItSt) (v0 v8 v16 v128 v136 : word) (of : Z -> Z) : machine_state -> Prop :=
    fun ms' => exists (m : amem) (q6 q11 : Z) (q7 q10 q12 q16 : word),
      ms' = FST st q6 q11 q7 q10 q12 q16 0x97688 m
      /\ MINV m (mkItSt (t_huff st) (t_sym st) (t_len st) (t_next st) (t_curr st) (t_drop st) (t_low st) (t_used st) (t_min st)
                        (t_count st) (tr_tbl1 X st) (t_work st)) v0 v8 v16 (Z_to_bv 64 (Z.shiftl (tr_hb st) 8)) v128 v136 of.

  Lemma it_fill : forall (st : ItSt) (m : amem) (v0 v8 v16 v56 v128 v136 : word) (of : Z -> Z)
      (x5 x7 x11 x16 x29 x30 x31 : word),
    MINV m st v0 v8 v16 v56 v128 v136 of -> arr_len (t_tbl st) = 1444 ->
    1 <= t_len st <= 15 -> 0 <= t_drop st <= t_len st -> t_len st - t_drop st <= t_curr st <= 15 ->
    0 <= t_huff st < 65536 -> 0 <= t_next st ->
    t_next st + Z.shiftr (t_huff st) (t_drop st) + 2 ^ t_curr st - 2 ^ (t_len st - t_drop st) < 1444 ->
    0 <= tr_op X st < 256 -> 0 <= tr_val X st < 65536 ->
    evtF bsegs RNG (fill_post1 st v0 v8 v16 v128 v136 of)
      (BST (Z_to_bv 64 (S + 1384 + 4 * t_next st)) (Z_to_bv 64 (t_drop st)) (Z_to_bv 64 (t_len st)) (Z_to_bv 64 (tr_op X st)) (Z_to_bv 64 (tr_val X st)) x11
           (Z_to_bv 64 (t_len st - t_drop st)) (Z_to_bv 64 (Z.shiftr PB 3 + 2147450880)) (Z_to_bv 64 rt) (Z_to_bv 64 mx) x16
           x5 x31 x7 (Z_to_bv 64 (t_huff st)) x29 x30 0x975c4 m).
  Proof using All.
    intros until x31. intros INV TL Flen Fdrop Fcurr Fhuff Fnext Ffit Rop Rval.
    assert (Ehb : tr_hb st = t_len st - t_drop st) by reflexivity.
    assert (Hhb : 0 <= tr_hb st <= 15) by lia.
    assert (Hhd : 0 <= tr_hd st <= t_huff st).
    { unfold tr_hd. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 (t_drop st) ltac:(lia) ltac:(lia)).
      split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; [lia | nia]]. }
    pose proof (pow2_le15 (tr_hb st) Hhb) as PI. pose proof (pow2_le15 (t_curr st) ltac:(lia)) as PF.
    pose proof (pow2_le15 (t_curr st - tr_hb st) ltac:(lia)) as PQ.
    assert (EQ : 2 ^ t_curr st = 2 ^ tr_hb st * 2 ^ (t_curr st - tr_hb st)).
    { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    assert (NXB : t_next st < 1444) by (unfold tr_hd in Hhd; rewrite <- Ehb in Ffit; nia).
    pose proof INV as INV0. open_ctx CX. unfold minv in INV. open_inv INV. unfold bst.
    rewrite <- Ehb.
    zs. zs. ubg.
    zs. zs. setreg 25 (Z_to_bv 64 (- 2 ^ tr_hb st)) ltac:(rewrite sllw_m1u by lia; reflexivity).
    zs. zs. zs. setreg 17 (Z_to_bv 64 (2 ^ t_curr st)) ltac:(rewrite sllw_1 by lia; reflexivity).
    zs. setreg 11 (Z_to_bv 64 (tr_hd st)) ltac:(unfold tr_hd; rewrite srlw_small' by lia; reflexivity).
    zs. zs. zs. zs. zs. zs.
    setreg 30 (Z_to_bv 64 (HERE st)) ltac:(rewrite (Z.mod_small (Z.shiftl (tr_val X st) 16)), (Z.mod_small (Z.shiftl (tr_hb st) 8)) by (rewrite Z.shiftl_mul_pow2 by lia; lia); rewrite lor_code_pack by lia; reflexivity).
    zs. setreg 7 (Z_to_bv 64 (tr_hd st - 2 ^ tr_hb st + 2 ^ t_curr st)) ltac:(f_equal; lia).
    zs. snez1 31. zs.
    pose proof (it_fill_loop (Z.to_nat (2 ^ (t_curr st - tr_hb st))) st (2 ^ t_curr st) (t_tbl st) (2 ^ t_curr st)) as HL.
    eapply evtF_mono; [eapply HL|]; clear HL.
    - rewrite Z2Nat.id by lia. exact EQ.
    - lia.
    - rewrite Z2Nat.id by lia. apply Z.pow_le_mono_r; lia.
    - unfold itb_inv, itb_W, frm19. do 10 (split; [try eassumption|]); try eassumption.
    - exact TL.
    - exact Hhb.
    - exact Fnext.
    - lia.
    - lia.
    - unfold tr_hd. rewrite Ehb. lia.
    - cbv beta. intros ms' (m' & q6 & q11 & q7 & q10 & q12 & q16 & -> & INV').
      unfold fill_post1. exists m'. do 6 eexists. split; [reflexivity|].
      unfold minv. cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_count t_tbl t_work].
      replace (tr_tbl1 X st) with (snd (loopZ (2 ^ t_curr st) (fill_body (HERE st) (2 ^ tr_hb st) (tr_hd st) (t_next st)) (2 ^ t_curr st, t_tbl st))); [exact INV'|].
      unfold tr_tbl1. rewrite it_fill_eq. unfold tr_incr, tr_fill. rewrite !shl32_1 by lia.
      unfold tr_here. rewrite (wrap8_mod (tr_hb st)), Z.mod_small by lia. reflexivity.
  Qed.
End P.
End CANSEC1.
