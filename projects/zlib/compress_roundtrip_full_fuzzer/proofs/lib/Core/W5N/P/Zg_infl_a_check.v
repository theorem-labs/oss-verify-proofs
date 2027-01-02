(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                         md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                         md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_infl_a_check.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt df802eed12a4dba289d180e1ce221e0f *)
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENGTH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_CHECK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_gz_pure.   (* [N6] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_crc_kit.
  
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.   (* [N6]
  crc32_upd_range, arr_slice_In; qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2C.Crc32Iface.   (* [N6]
  crc32_postS *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [N6] ZL2C's crc32 walk (GzW/S1 S0FuzzBase, FuzzZ) sets this flag to false globally; the proofs here were built with
   it true *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition PC_CHECK_T : Z := (symaddr (Symbols.Plain.s_inflate + 0xfec)%Z).

(** [N6] the zlib case (flags 0) of LENGTH; arm_LENGTH_ok (the file's end) also takes gzip *)
Lemma arm_LENGTH_z : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_LENGTH (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = LENGTH ->
  is_flags (w_s w) = 0 ->
  is_wrap (w_s w) <> 0 ->   (* [N7] raw is the caller's *)
  evt psegs (fun ms' => IPOST X (arm_LENGTH w) ms' /\ PATG X (wof (arm_LENGTH w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM Pf0 HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  rewrite (arm_LENGTH_skip s c r (or_intror Pf0)). unfold done_w.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  clear RH HCORE HMF HWF HWB Rin Pfl PL PHD HREGS.
  iarm_open HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. ifine m.
  unfold PC_LENGTH. do 2 zs. zs. br_false. zs. rewrite Pf0. zs. br_true.
  do 7 zs.
  itr_groups MUf WMf.
  apply evt_done. split; [| cbn [wof]; eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| left; left; exact Pf0| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..|]; exact HISR].
  cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
  apply IMEML_intro; inorm.
  + exists (wz (ir_ret r)), jf. exact FRM.
  + exact STK.
  + exact ZS.
  + constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
  + exact IN.
  + unfold iout. exact OUT.
  + eassumption.
  + exact MU.
  + exact WM.
Qed.

(** [N7] LENGTH at wrap 0 (raw): `if (state->wrap && state->flags)` takes its first beqz (rt292         lw wrap,
             , beqz to        ), then DONE and the leave, as arm_LENGTH_z after its second beqz *)
Lemma arm_LENGTH_raw : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_LENGTH (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = LENGTH ->
  is_wrap (w_s w) = 0 ->
  evt psegs (fun ms' => IPOST X (arm_LENGTH w) ms' /\ PATG X (wof (arm_LENGTH w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (Pfr : FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_LENGTH_skip s c r (or_introl HW0)). unfold done_w.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  clear RH HCORE HMF HWF HWB Rin Pfl PL PHD HREGS.
  iarm_open HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. ifine m.
  unfold PC_LENGTH. do 2 zs. rewrite ?HW0. zs. br_true.
  do 7 zs.
  itr_groups MUf WMf.
  apply evt_done. split; [| cbn [wof]; eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pfr| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..|]; exact HISR].
  cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
  apply IMEML_intro; inorm.
  + exists (wz (ir_ret r)), jf. exact FRM.
  + exact STK.
  + exact ZS.
  + constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
  + exact IN.
  + unfold iout. exact OUT.
  + eassumption.
  + exact MU.
  + exact WM.
Qed.

(** [N7] the model's CHECK at wrap 0: no trailer, mode := LENGTH, then LENGTH's skip *)
Lemma arm_CHECK_raw : forall s c r, is_wrap s = 0 -> arm_CHECK (mkW s c r) = ALeave (done_w (iset_mode s LENGTH) c r).
Proof.
  intros s c r H. unfold arm_CHECK. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_eq _ _) H). cbn [negb].
  mstep1 (@aret_eq bool). mstep1 set_mode_eq.
  apply arm_LENGTH_skip. left. exact H.
Qed.

(** [N7] CHECK at wrap 0 (raw): rt292         lw wrap, beqz to         (mode := LENGTH), beqz (wrap) to        , then
    DONE and the leave *)
Lemma arm_CHECK_raw_ok : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_CHECK (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = CHECK ->
  is_wrap (w_s w) = 0 ->
  evt psegs (fun ms' => IPOST X (arm_CHECK w) ms' /\ PATG X (wof (arm_CHECK w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (Pfr : FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_CHECK_raw s c r HW0). unfold done_w.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  clear RH HCORE HMF HWF HWB Rin Pfl PL PHD HREGS.
  iarm_open HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. ifine m.
  unfold PC_CHECK. zs. rewrite ?HW0. zs. br_true.
  do 2 zs. zs. br_true.
  do 7 zs.
  itr_groups MUf WMf.
  apply evt_done. split; [| cbn [wof]; eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pfr| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..|]; exact HISR].
  cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
  apply IMEML_intro; inorm.
  + exists (wz (ir_ret r)), jf. exact FRM.
  + exact STK.
  + exact ZS.
  + constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
  + exact IN.
  + unfold iout. exact OUT.
  + eassumption.
  + exact MU.
  + exact WM.
Qed.

(** [N6] LENGTH at a gzip stream: the trailer's NEEDBITS 32 (rt292        ..       : check_loop's body, a beqz head),
    then the length check against total's low 32 bits (       ..       ), DONE (       ) or BAD (       ) *)
Definition PC_LEN_NB : Z := (symaddr (Symbols.Plain.s_inflate + 0x105c)%Z).
Definition PC_LEN_L : Z := (symaddr (Symbols.Plain.s_inflate + 0x1068)%Z).
Definition PC_LEN_J : Z := (symaddr (Symbols.Plain.s_inflate + 0x10a0)%Z).

Lemma length_loop : forall f X s c r q v13 ms,
  ILOOPg X (mkW s c r) PC_LEN_L q ms -> sc14 q = wz (ir_bits r) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc13 q = v13 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt psegs (NBG X s c (NEEDBITS_k f 32 (mkW s c r)) PC_LEN_J
               (fun r1 q1 => sc13 q1 = v13 /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  induction f as [|f IH]; intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v13 ms HL E14 E26 E13 XO HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x14 x26 v13.
  pose proof HMEM as ((jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_LEN_L. ix_open XO.
  zs. br_cases K.
  -
    rewrite (NB_dry f 32 s c r) by lia.
    zs.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    do 2 zs.
    pose proof (u8ro_read psegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. do 8 zs. rewrite <- Pin. rewrite !pull_shift by lia. br_cases K3.
    +
      rewrite (NB_pull f 32 s c r) by lia.
      eapply IH; [ eapply ILOOPg_intro; ired; [ireg .. |] | cbn [sc14]; rewrite E6; ireg | cbn [sc26]; rewrite E1; ireg | reflexivity
                 | exact XO | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 32 s c r) by lia. rewrite (NB_done f 32 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPg_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * cbn [sc13 sc26 sc27]. rewrite E1. split; [reflexivity| split; ireg].
Qed.

Lemma length_nb32 : forall X s c r q v13 ms,
  ILOOPg X (mkW s c r) PC_LEN_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc13 q = v13 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  evt psegs (NBG X s c (NEEDBITS 32 (mkW s c r)) PC_LEN_J (fun r1 q1 => sc13 q1 = v13
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v13 ms HL E26 E13 XO HREGS Pin Pin1.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26 v13.
  pose proof HMEM as ((jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_LEN_NB. ix_open XO. rewrite NB_top.
  do 2 zs. br_cases K.
  -
    rewrite (NB_done 8 32 s c r) by lia.
    zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPg_intro; ired; [ireg .. |]. exact HMEM.
    + cbn [sc13 sc26 sc27]. repeat split; reflexivity.
  - zs.
    eapply (length_loop 8%nat X s c r (mkSC x5 x6 x7 x8 (wz 31) x13 (wz (ir_bits r)) x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [ eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO
      | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem_g jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

Lemma length_gz_tail : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_LEN_J q ms -> sc13 q = wz (is_wrap s) -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> GZS (is_flags s) (is_check s) -> 32 <= ir_bits r ->
  is_wrap s <> 0 ->   (* [N7] raw is the caller's *)
  evt psegs (fun ms' => IPOST X (lgz_res s c r) ms' /\ PATG X (wof (lgz_res s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E13 E27 XO HREGS HP GZ HB32 HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|[E|E]]; rewrite E; reflexivity).
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openg HL. subst x13 x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold lgz_res. rewrite WL4. change (negb (4 =? 0)) with true. cbn [andb].
  unfold PC_LEN_J. assert (WL4m : Z.land (Z.land (is_wrap s) 18446744073709551615) 4 = 4) by (destruct Pw as [E|[E|E]]; rewrite E; reflexivity). zs. zs. rewrite WL4m. br_false.
  rd_sub GA 48%nat 0%nat 4%nat. zs. clear RD.
  assert (ET : bv_unsigned (wz (is_total s)) mod 2 ^ 32 = Z.land (is_total s) 4294967295).
  { rewrite Z_to_bv_unsigned. change (bv_wrap 64 (is_total s)) with (is_total s mod 2^64).
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
    rewrite (Z.mod_eq (is_total s) (2^64)) by lia.
    replace (is_total s - 2 ^ 64 * (is_total s / 2 ^ 64)) with (is_total s + (- (2^32 * (is_total s / 2^64))) * 2^32) by ring.
    rewrite Z.mod_add by lia. reflexivity. }
  zs. br_cases K.
  -
    replace (ir_hold r =? Z.land (is_total s) 4294967295) with true by (symmetry; apply Z.eqb_eq; rewrite <- ET; exact K). cbn [negb].
    do 7 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. unfold done_w, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.Z.RefInflateA_HDR.r00. eapply ILEAVE_intro; ired; [ireg .. |].
      apply IMEML_intro; inorm.
      * eexists _, jf. exact FRM.
      * exact STK.
      * eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS.
      * constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
      * exact IN.
      * unfold iout. exact OUT.
      * eassumption.
      * exact MU.
      * exact WM.
    + cbn [wof]. unfold done_w, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.Z.RefInflateA_HDR.r00. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; right; exact GZ| unfold DONE, FLAGS, HCRC; cbn; lia
                                                        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity|]. exact HISR.
  -
    replace (ir_hold r =? Z.land (is_total s) 4294967295) with false by (symmetry; apply Z.eqb_neq; rewrite <- ET; exact K). cbn [negb].
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem_g jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; right; exact GZ| unfold BAD, FLAGS, HCRC; cbn; lia
                                     | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity|]. exact HISR.
Qed.

Lemma arm_LENGTH_gz_ok : forall flush X s c r x12 ms,
  ix_flush X = flush -> ILOOP X (mkW s c r) PC_LENGTH (wz (-3)) x12 ms -> ix_ok X -> WINV (mkW s c r) -> ATY s -> PATG X (mkW s c r) ->
  is_mode s = LENGTH -> GZS (is_flags s) (is_check s) ->
  is_wrap s <> 0 ->   (* [N7] raw is the caller's *)
  evt psegs (fun ms' => IPOST X (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros flush X s c r x12 ms _ HL XO HW _ HP HM GZ HW0.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  rewrite (arm_LENGTH_gz s c r ltac:(lia) ltac:(lia)).
  eapply (evt_cut psegs (NBG X s c (NEEDBITS 32 (mkW s c r)) PC_LEN_J (fun r1 q1 => sc13 q1 = wz (is_wrap s)
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1)))).
  { destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
    pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
    unfold PC_LENGTH. do 2 zs. zs. br_false. zs. zs. br_false.
    eapply (length_nb32 X s c r (mkSC x5 x6 x7 (wz (-3)) _ (wz (is_wrap s)) x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | exact XO | exact HREGS | exact Pin | exact Pin1]. }
  intros ms1 [(r1 & q1 & EN & HJ & E13 & E26 & E27)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulled; [exact HP| exact HPL]. }
  rewrite EN.
  destruct (NEEDBITS_spec c 32 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & HB32 & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  exact (length_gz_tail X s c r1 q1 ms1 HJ E13 E27 XO HREGS1 HP1 GZ HB32 HW0).
Qed.

Definition PC_CHECK_NB : Z := (symaddr (Symbols.Plain.s_inflate + 0x3d8)%Z).
Definition PC_CHECK_J : Z := (symaddr (Symbols.Plain.s_inflate + 0xbb4)%Z).

Definition PC_CHECK_L : Z := (symaddr (Symbols.Plain.s_inflate + 0x3e4)%Z).

Lemma check_loop : forall f X s c r q v13 ms,
  ILOOPg X (mkW s c r) PC_CHECK_L q ms -> sc14 q = wz (ir_bits r) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc13 q = v13 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt psegs (NBG X s c (NEEDBITS_k f 32 (mkW s c r)) PC_CHECK_J
               (fun r1 q1 => sc13 q1 = v13 /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  induction f as [|f IH]; intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v13 ms HL E14 E26 E13 XO HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x14 x26 v13.
  pose proof HMEM as ((jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_CHECK_L. ix_open XO.
  zs. br_cases K.
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    do 2 zs.
    pose proof (u8ro_read psegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. do 8 zs. rewrite <- Pin. rewrite !pull_shift by lia. br_cases K3.
    +
      rewrite (NB_pull f 32 s c r) by lia.
      eapply IH; [ eapply ILOOPg_intro; ired; [ireg .. |] | cbn [sc14]; rewrite E6; ireg | cbn [sc26]; rewrite E1; ireg | reflexivity
                 | exact XO | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 32 s c r) by lia. rewrite (NB_done f 32 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPg_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * cbn [sc13 sc26 sc27]. rewrite E1. split; [reflexivity| split; ireg].
  -
    rewrite (NB_dry f 32 s c r) by lia.
    do 2 zs.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

Lemma check_nb32 : forall X s c r q v13 ms,
  ILOOPg X (mkW s c r) PC_CHECK_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc13 q = v13 ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) ->
  evt psegs (NBG X s c (NEEDBITS 32 (mkW s c r)) PC_CHECK_J (fun r1 q1 => sc13 q1 = v13
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v13 ms HL E26 E13 XO HREGS HP.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26 v13.
  pose proof HMEM as ((jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  unfold PC_CHECK_NB. ix_open XO. rewrite NB_top.
  do 2 zs. br_cases K.
  -
    rewrite (NB_done 8 32 s c r) by lia.
    zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPg_intro; ired; [ireg .. |]. exact HMEM.
    + cbn [sc13 sc26 sc27]. repeat split; reflexivity.
  - zs.
    eapply (check_loop 8%nat X s c r (mkSC x5 x6 x7 x8 (wz 31) x13 (wz (ir_bits r)) x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [ eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO
      | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Definition chk_ov (s : inflate_state) (c : icall) (r : iregs) : option Z :=
  if chk_out r =? 0 then None
  else Some (UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ir_put r - chk_out r) (chk_out r))).

(** [N6] LENGTH at a gzip stream from         (the trailer's NEEDBITS 32), entered by LENGTH's arm and by CHECK's
    fall-through (       ..       ) *)
Lemma length_gz_from_nb : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_LEN_NB q ms -> sc13 q = wz (is_wrap s) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> GZS (is_flags s) (is_check s) ->
  is_wrap s <> 0 ->   (* [N7] raw is the caller's *)
  evt psegs (fun ms' => IPOST X (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r q ms HL E13 E26 XO HREGS HP GZ HW0.
  pose proof HP as (Pw & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  rewrite (arm_LENGTH_gz s c r ltac:(lia) ltac:(lia)).
  eapply (evt_cut psegs (NBG X s c (NEEDBITS 32 (mkW s c r)) PC_LEN_J (fun r1 q1 => sc13 q1 = wz (is_wrap s)
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1)))).
  { exact (length_nb32 X s c r q (wz (is_wrap s)) ms HL E26 E13 XO HREGS Pin Pin1). }
  intros ms1 [(r1 & q1 & EN & HJ & E13' & E26' & E27)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulled; [exact HP| exact HPL]. }
  rewrite EN.
  destruct (NEEDBITS_spec c 32 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & HB32 & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  exact (length_gz_tail X s c r1 q1 ms1 HJ E13' E27 XO HREGS1 HP1 GZ HB32 HW0).
Qed.

Section Check.
Hypothesis ADLER32 : adler32_stmt.

Lemma adler32_call : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (adler B len lo : Z) (d : list byte),
  0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
  bytes_at psegs m B d -> mem_inv psegs m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 -> (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  len = Z.of_nat (length d) ->
  evt psegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_spec adler B d) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ADLER32) fc None m (seg_rom psegs)).
Proof. intros. subst. apply ADLER32; assumption. Qed.

(* [N6] the ILOOPg at PC_CHECK_T after check_mid's two paths (the totals; with output, the check and strm->adler) *)
Local Ltac close_chk cc jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  eapply ILOOPg_intro; ired;
  [ ireg ..
  | apply IMEM_intro; inorm;
    [ exists jf; exact FRM | exact STK
    | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; rewrite ?wz_wrap64; close_cells ZS
    | constructor; inorm; [unfold isA, isA_cells; inorm; rewrite ?wz_wrap64; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
    | exact IN
    | unfold iout; first [exact OUT | rewrite (iout_bytes_ext _ _ cc) by reflexivity; exact OUT]
    | eassumption | exact MU | exact WM ] ].

(** [N6] CHECK's middle at the wraps 5..7 and both checks (rt292        ..       ): the totals, then with output
    written the check update, adler32 (flags 0, jal at        ) or crc32 (gzip, jal at        , then          );
            reloads wrap into a3 *)
Lemma check_mid : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_CHECK_J q ms -> sc13 q = wz (is_wrap s) ->
  sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> FL0 (is_flags s) (is_check s) -> (is_flags s = 0 -> adler_canon (is_check s)) ->
  ir_out r = arr_len (ic_outbuf c) ->
  is_wrap s <> 0 ->   (* [N7] raw is the caller's *)
  evt psegs (fun ms' => exists q', ILOOPg X (mkW (chk_s3 s r (chk_ov s c r)) (chk_c3 c r (chk_ov s c r)) r) PC_CHECK_T q' ms'
                                   /\ sc13 q' = wz (is_wrap s) /\ sc14 q' = wz 4 /\ sc27 q' = wz (il_NI (ix_L X) + ir_next r)) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E13 E27 XO HREGS HP Pf0 HCK HOUT HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & [POB POW]). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WL4m : Z.land (Z.land (is_wrap s) 18446744073709551615) 4 = 4) by (destruct Pw as [E|[E|E]]; rewrite E; reflexivity).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|[E|E]]; rewrite E; reflexivity).
  assert (ECO : chk_out r = ir_put r).
  { unfold chk_out. rewrite HOUT, <- Rpl. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity. }
  assert (RPUT : 0 <= ir_put r < 2^31) by lia.
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openg HL. subst x13 x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_CHECK_J. do 6 zs. replace (ir_out r - ir_left r) with (ir_put r) by lia. rewrite land_u32_small by lia.
  do 6 zs. rewrite ?WL4m, ?WL4. br_false. zs. br_cases K.
  -
    assert (EP : ir_put r = 0) by lia.
    assert (EOV : chk_ov s c r = None) by (unfold chk_ov; rewrite ECO, EP; reflexivity).
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.
    itr_groups MUf WMf.
    apply evt_done. eexists. split.
    { close_chk c jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM. }
    cbn [sc13 sc14 sc27]. repeat split; reflexivity.
  -
    assert (EP : 0 < ir_put r) by lia.
    pose proof (iout_prefix_bytes _ (ix_L X) (ix_rest0 X) c (ir_put r) OUT ltac:(lia)) as BY.
    pose proof (av8_zlength (ic_outbuf c) (ir_put r) ltac:(lia)) as LAV.
    assert (E224 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -224)) = bv_unsigned (ix_sp X) + -224) by (apply unsigned_lit; lia).
    destruct Pf0 as [Pf0|GZ].
    + (* zlib: adler32 *)
      destruct (HCK Pf0) as (CK1 & CK2 & CK3).
      assert (EOV : chk_ov s c r = Some (adler32_z_spec (is_check s) (il_NO (ix_L X)) (av8 (ic_outbuf c) (ir_put r)))).
      { unfold chk_ov. rewrite ECO. replace (ir_put r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). f_equal.
        unfold UPDATE_CHECK_bytes. rewrite Pf0. cbn [Z.eqb negb]. unfold iadler32_upd.
        rewrite (adler32_z_spec_any (is_check s) (il_NO (ix_L X)) _ (conj CK1 (conj CK2 CK3))) by lia.
        rewrite bZ_av8 by (first [lia | intros i Hi; apply POB; lia]). rewrite Z.sub_diag. reflexivity. }
      rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.
      zs. zs. rewrite Pf0. do 3 zs. br_true. replace (il_NO (ix_L X) + ir_put r + - ir_put r) with (il_NO (ix_L X)) by lia. zs.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply evt_cut;
        [ eapply adler32_call; [lia| lia| rewrite LAV; lia| rewrite LAV; lia| exact BY| eassumption| rewrite E224; exact STK| rewrite E224; lia| rewrite E224; lia
                              | rewrite LAV; lia| rewrite LAV; reflexivity]
        | cbv beta; unfold adler32_postS; rewrite ?E224; post_call psegs mm ] end.
      try clear STK. match goal with H : stk psegs _ (ix_lo X) _ |- _ => rename H into STK end.
      zs. zs. destruct Pw as [EW|[EW|EW]]; rewrite EW; do 8 zs.
      all: itr_groups MUf WMf.
      all: apply evt_done; eexists; split;
             [ close_chk c jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM
             | cbn [sc13 sc14 sc27]; repeat split; reflexivity ].
    + (* [N6] gzip: crc32 (UPDATE_CHECK with the flags set), the output below the stack *)
      destruct GZ as ((GZ1 & GZ2 & GZ3) & CKR).
      assert (EOV : chk_ov s c r = Some (crc32_upd (is_check s) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZChkAdl.bZ (av8 (ic_outbuf c) (ir_put r))))).
      { unfold chk_ov. rewrite ECO. replace (ir_put r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). f_equal.
        unfold UPDATE_CHECK_bytes. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
        rewrite bZ_av8 by (first [lia | intros i Hi; apply POB; lia]). rewrite Z.sub_diag. reflexivity. }
      rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.
      zs. zs. do 3 zs. br_false. replace (il_NO (ix_L X) + ir_put r + - ir_put r) with (il_NO (ix_L X)) by lia. zs.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply evt_cut;
        [ eapply crc32_callK; [lia| lia| rewrite LAV; lia| rewrite LAV; lia| exact BY| eassumption| rewrite E224; exact STK| rewrite E224; lia| rewrite E224; lia
                              | left; rewrite LAV; lia| reflexivity| rewrite LAV; reflexivity]
        | cbv beta; unfold crc32_postS; rewrite ?E224; post_call psegs mm ] end.
      try clear STK. match goal with H : stk psegs _ (ix_lo X) _ |- _ => rename H into STK end.
      zs. zs. zs. destruct Pw as [EW|[EW|EW]]; rewrite EW; do 8 zs.
      all: itr_groups MUf WMf.
      all: apply evt_done; eexists; split;
             [ close_chk c jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM
             | cbn [sc13 sc14 sc27]; repeat split; reflexivity ].
Qed.

Local Ltac close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** [N6] CHECK's tail at a zlib stream (flags 0), every wrap 5..7: ZSWAP32 (hold) against the adler32 check *)
Lemma check_tail_z : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_CHECK_T q ms -> sc13 q = wz (is_wrap s) -> sc14 q = wz 4 -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_flags s = 0 -> adler_canon (is_check s) ->
  is_wrap s <> 0 ->   (* [N7] raw is the caller's *)
  evt psegs (fun ms' => IPOST X (chk_tail s c r (is_wrap s) (ZSWAP32 (ir_hold r))) ms'
                        /\ PATG X (wof (chk_tail s c r (is_wrap s) (ZSWAP32 (ir_hold r))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E13 E14 E27 XO HREGS HP Pf0 HCK HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|[E|E]]; rewrite E; reflexivity).
  destruct HCK as (CK1 & _).
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openg HL. subst x13 x14 x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_CHECK_T. zs. br_false. zs. rewrite Pf0. do 2 zs. br_false.
  do 14 zs. rewrite zswap_clang by lia.
  pose proof (ZSWAP32_range (ir_hold r)) as RZ.
  zs. br_cases K.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false. replace (ZSWAP32 (ir_hold r) =? is_check s) with false by (symmetry; apply Z.eqb_neq; exact K).
    cbn [negb andb]. unfold chk_r3.
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; left; exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity|]. exact HISR.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false. replace (ZSWAP32 (ir_hold r) =? is_check s) with true by (symmetry; apply Z.eqb_eq; exact K).
    cbn [negb andb]. rewrite (arm_LENGTH_skip (iset_mode s LENGTH) c _ (or_intror Pf0)). unfold done_w, chk_r3.
    do 6 zs. zs. br_false. zs. rewrite Pf0. zs. br_true. do 7 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
      apply IMEML_intro; inorm.
      * eexists _, jf. exact FRM.
      * exact STK.
      * eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS.
      * constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
      * exact IN.
      * unfold iout. exact OUT.
      * eassumption.
      * exact MU.
      * exact WM.
    + cbn [wof]. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; left; exact Pf0| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity|]. exact HISR.
Qed.

(** [N6] CHECK's tail at a gzip stream (rt292        ..       ): hold against the crc32 check, no ZSWAP32 (inflate.c
    `state->flags ? hold : ZSWAP32(hold)`); BAD (       ), or LENGTH from         (length_gz_from_nb) *)
Lemma check_tail_gz : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_CHECK_T q ms -> sc13 q = wz (is_wrap s) -> sc14 q = wz 4 -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> GZS (is_flags s) (is_check s) ->
  is_wrap s <> 0 ->   (* [N7] raw is the caller's *)
  evt psegs (fun ms' => IPOST X (chk_tail s c r (is_wrap s) (ir_hold r)) ms' /\ PATG X (wof (chk_tail s c r (is_wrap s) (ir_hold r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E13 E14 E27 XO HREGS HP GZ HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|[E|E]]; rewrite E; reflexivity).
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  assert (REGS4 : REGS c (irset_bits (irset_hold (chk_r3 r) 0) 0)).
  { unfold chk_r3, REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  pose proof XO as XO0.
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openg HL. subst x13 x14 x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_CHECK_T. zs. br_false. do 3 zs. br_true. do 2 zs. br_cases K.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false. replace (ir_hold r =? is_check s) with false by (symmetry; apply Z.eqb_neq; exact K).
    cbn [negb andb]. unfold chk_r3.
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; right; exact GZ| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity|]. exact HISR.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false. replace (ir_hold r =? is_check s) with true by (symmetry; apply Z.eqb_eq; exact K).
    cbn [negb andb].
    do 6 zs. zs. br_false. zs. zs. br_false.
    itr_groups MUf WMf.
    eapply (length_gz_from_nb X (iset_mode s LENGTH) c (irset_bits (irset_hold (chk_r3 r) 0) 0)
              (mkSC _ _ _ _ _ (wz (is_wrap s)) _ _ _ _ (wz (il_NI (ix_L X) + ir_next r)) _ _ _)).
    + unfold chk_r3. eapply ILOOPg_intro; ired; [ireg .. |].
      close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + reflexivity.
    + reflexivity.
    + exact XO0.
    + exact REGS4.
    + eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; right; exact GZ| unfold LENGTH, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| unfold chk_r3; ired; lia| reflexivity|]. exact HISR.
    + exact GZ.
    + exact HW0.   (* [N7] *)
Qed.

(** [N6] arm_CHECK past its NEEDBITS at every wrap 5..7 *)
Lemma arm_CHECK_run : forall s c r r1,
  5 <= is_wrap s <= 7 -> NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_CHECK (mkW s c r) = chk_tail (chk_s3 s r1 (chk_ov s c r1)) (chk_c3 c r1 (chk_ov s c r1)) r1 (is_wrap s) (chk_v s r1).
Proof.
  intros s c r r1 Hw HN. unfold chk_ov.
  assert (W4 : Z.land (is_wrap s) 4 <> 0).
  { assert (E : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct E as [E|[E|E]]; rewrite E; discriminate. }
  destruct (Z.eqb_spec (chk_out r1) 0) as [E0|NE0].
  - rewrite (arm_CHECK_run_noupd s c r r1 ltac:(lia) HN (or_intror E0)). reflexivity.
  - rewrite (arm_CHECK_run_upd s c r r1 ltac:(lia) HN W4 NE0). reflexivity.
Qed.

Lemma arm_CHECK_of : forall flush, arm_stmtg flush CHECK PC_CHECK arm_CHECK.
Proof.
  intros flush X [s c r] x12 ms EF HL XO HW HA HP HM.
  destruct (Z.eq_dec (is_wrap s) 0) as [W0|HW0].
  { exact (arm_CHECK_raw_ok flush X (mkW s c r) x12 ms EF HL XO HW HA HP HM W0). }   (* [N7] raw *)
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (Pf0 : FL0 (is_flags s) (is_check s))   (* [N7] FLW's raw case is wrap 0 *)
    by (destruct Pfl as [[Pf|(W0' & _)]|(Pf & [E|E] & _)]; [exact Pf| exfalso; exact (HW0 W0')| |]; rewrite HM in E; discriminate E).
  assert (WR : 5 <= is_wrap s <= 7) by (unfold WRAPR, WRAPOK in Pw; lia).
  assert (HISR : ISR s) by (split; assumption).
  rewrite HM in HMF, HWF. unfold MF, WF in HMF, HWF. cbn in HMF, HWF. destruct HMF as [_ HCK].

  eapply (evt_cut psegs (NBG X s c (NEEDBITS 32 (mkW s c r)) PC_CHECK_J (fun r1 q1 => sc13 q1 = wz (is_wrap s)
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1)))).
  { destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
    pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
    unfold PC_CHECK. zs. zs. br_false.
    eapply (check_nb32 X s c r (mkSC x5 x6 x7 (wz (-3)) x12 (wz (is_wrap s)) x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | exact XO | exact HREGS | exact HP]. }
  intros ms1 [(r1 & q1 & EN & HJ & E13 & E26 & E27)|(r1 & EN & HLV)].
  2:{
      rewrite (arm_CHECK_dry s c r _ ltac:(lia) EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulled; [exact HP| exact HPL]. }
  rewrite (arm_CHECK_run s c r r1 WR EN).

  destruct (NEEDBITS_spec c 32 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  assert (HOUT1 : ir_out r1 = arr_len (ic_outbuf c)) by (rewrite EOUT; exact HWF).
  pose proof HP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB1 & _)). cbn [w_s w_c w_r] in POB1.
  pose proof HREGS1 as (_ & _ & _ & Rp1 & Rl1 & Rpl1 & _ & _ & _ & Rlo1).
  assert (ECO1 : chk_out r1 = ir_put r1).
  { unfold chk_out. rewrite HOUT1, <- Rpl1. replace (ir_put r1 + ir_left r1 - ir_left r1) with (ir_put r1) by lia. rewrite wrap32_id by lia. reflexivity. }

  eapply evt_cut; [exact (check_mid X s c r1 q1 ms1 HJ E13 E27 XO HREGS1 HP1 Pf0 HCK HOUT1 HW0)|].
  intros ms2 (q2 & HJ2 & E13' & E14' & E27').
  destruct (chk_c3_facts c r1 (chk_ov s c r1)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
  destruct (chk_s3_eq s r1 (chk_ov s c r1)) as (t & ck & ES3 & Rt & Eck).
  assert (REGS3 : REGS (chk_c3 c r1 (chk_ov s c r1)) r1) by (unfold REGS in *; rewrite F5, F6; exact HREGS1).
  assert (EW3 : is_wrap (chk_s3 s r1 (chk_ov s c r1)) = is_wrap s) by (rewrite ES3; reflexivity).
  rewrite <- EW3 in E13'. rewrite <- EW3.
  destruct Pf0 as [Pz|GZ].
  - assert (EV : chk_v s r1 = ZSWAP32 (ir_hold r1)) by (unfold chk_v; rewrite Pz; reflexivity).
    rewrite EV.
    apply (check_tail_z X _ _ r1 q2 ms2 HJ2 E13' E14' E27' XO REGS3).
    + rewrite ES3. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| left; left; exact Pz| cbn; rewrite HM; unfold CHECK, FLAGS, HCRC; lia| reflexivity| exact F5| exact F6| reflexivity| reflexivity| reflexivity| reflexivity| cbn [is_mode iset_check iset_total]; rewrite HM; reflexivity|]. exact HISR.
    + rewrite ES3. exact Pz.
    + rewrite ES3. cbn [is_check iset_check]. rewrite Eck. unfold chk_ov. destruct (chk_out r1 =? 0); [exact (HCK Pz)|].
      unfold UPDATE_CHECK_bytes. rewrite Pz. cbn [Z.eqb negb]. apply adler32_model_canon.
    + rewrite EW3. exact HW0.   (* [N7] *)
  - assert (EV : chk_v s r1 = ir_hold r1).
    { unfold chk_v. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; destruct GZ as ((GZ1 & _) & _); lia). reflexivity. }
    assert (GZ3s : GZS (is_flags s) ck).
    { destruct GZ as (GF & CKR). split; [exact GF|]. rewrite Eck. unfold chk_ov. destruct (chk_out r1 =? 0); cbv beta iota; [exact CKR|].
      unfold UPDATE_CHECK_bytes. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; destruct GF as (GF1 & _); lia). cbn [negb].
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros b Hb.
      eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact Hb].
      intros i Hi. apply POB1. lia. }
    rewrite EV.
    apply (check_tail_gz X _ _ r1 q2 ms2 HJ2 E13' E14' E27' XO REGS3).
    + rewrite ES3. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| left; right; exact GZ3s| cbn; rewrite HM; unfold CHECK, FLAGS, HCRC; lia| reflexivity| exact F5| exact F6| reflexivity| reflexivity| reflexivity| reflexivity| cbn [is_mode iset_check iset_total]; rewrite HM; reflexivity|]. exact HISR.
    + rewrite ES3. exact GZ3s.
    + rewrite EW3. exact HW0.   (* [N7] *)
Qed.
End Check.

(** [N6] LENGTH at every flags value: zlib (0) and gzip (GZF) *)
Lemma arm_LENGTH_ok : forall flush, arm_stmtg flush LENGTH PC_LENGTH arm_LENGTH.
Proof.
  intros flush X [s c r] x12 ms EF HL XO HW HA HP HM.
  destruct (Z.eq_dec (is_wrap s) 0) as [W0|HW0].
  { exact (arm_LENGTH_raw flush X (mkW s c r) x12 ms EF HL XO HW HA HP HM W0). }   (* [N7] raw *)
  pose proof HP as (_ & _ & _ & Pfl & _). cbn [w_s w_r] in Pfl, HM.
  assert (Pf0 : FL0 (is_flags s) (is_check s))   (* [N7] FLW's raw case is wrap 0 *)
    by (destruct Pfl as [[Pf|(W0' & _)]|(Pf & [E|E] & _)]; [exact Pf| exfalso; exact (HW0 W0')| |]; rewrite HM in E; discriminate E).
  destruct Pf0 as [Pf0|GZ].
  - exact (arm_LENGTH_z flush X (mkW s c r) x12 ms EF HL XO HW HA HP HM Pf0 HW0).
  - exact (arm_LENGTH_gz_ok flush X s c r x12 ms EF HL XO HW HA HP HM GZ HW0).
Qed.
