                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_infl_a_codelens1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 (through its copy projects/zlib/example_large_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U/Z_infl_a_codelens1.v, which carries no licence lines), with its numbers changed for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: 4 local tactics that no proof uses are taken out; files of
   asan_agrees_alloc_forced_only are loaded in place of their namesakes in plain_halts_any_exit; 4 lemmas that no
   proof uses are taken out; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkStore.v are loaded. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Z_infl_pure Z_infl_pure2 Zh_kit Z_ukit Z_infl_iface Z_infl_c_pure Z_infl_c_tab Z_infl_t_iface Z_itab_kit Z_infl_a_dist1 Z_infl_a_lenlens1 Z_infl_a_lenlens.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateArms Inflate
  Inftrees ItableModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD
  RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_LENLENS1 RefInflateA_CODELENS1 RefInflateA_CODELENS11
  RefInflateSafeA5 RefInflateSafeOK RefInflateSafeOK2 RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkStore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Opaque inflate_table.
Definition PC_CL_B : Z := 0x1fee8.
Definition PC_CL_J : Z := 0x1ffd0.
Definition PC_CL_X : Z := 0x20280.
Definition CLK (X : ictx) (s : inflate_state) (q : iscrh) : Prop :=
  h11 q = wz (is_nlen s + is_ndist s) /\ h12 q = wz (is_nlen s) /\ h13 q = wz (is_lenbits s)
  /\ h14 q = wz (cp_addr (ix_L X) (is_lencode s)) /\ h15 q = wz (Z.ones (is_lenbits s)).
Definition CLB (X : ictx) (s : inflate_state) (r : iregs) (hv : Z) (q : iscrh) : Prop :=
  CLK X s q /\ h16 q = wz hv /\ h17 q = wz (il_NI (ix_L X) + ir_next r) /\ h31 q = wz (ir_have r) /\ HCC X r q.
Definition CLX (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop := h12 q = wz (is_nlen s) /\ HCC X r q.
Lemma cl_entry : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_CODELENS_E q ms -> HCC X r q ->
  0 <= is_have s <= 320 -> 257 <= is_nlen s <= 286 -> 1 <= is_ndist s <= 30 -> 0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  evt usegs (fun ms' => exists q',
     if is_have s <? is_nlen s + is_ndist s
     then ILOOPh X (mkW s c r) PC_CL_B q' ms' /\ CLB X s r (is_have s) q'
     else ILOOPh X (mkW s c r) PC_CL_X q' ms' /\ CLX X s r q') ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ Rh Rnl Rnd Rlb CPO.
  unfold HCC, HC in HQ. hred_in HQ. destruct HQ as ((E9 & E18 & E22 & E24 & E25) & E10).
  destruct HL as (m & -> & HMEM). hred. subst x9 x18 x22 x24 x25 x10.
  pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s w_c w_r] in *.
  unfold PC_CODELENS_E.
  do 4 zs. zstep. br_cases K.
  - replace (is_have s <? is_nlen s + is_ndist s) with false by (symmetry; apply Z.ltb_ge; lia).
    apply evt_done. eexists. split; [eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|].
    unfold CLX, HCC, HC. hred. repeat split; ireg.
  - replace (is_have s <? is_nlen s + is_ndist s) with true by (symmetry; apply Z.ltb_lt; lia).
    rd_sub GA 120%nat 0%nat 4%nat. do 7 zs. rewrite clang_mask32 by lia.
    apply evt_done. eexists. split; [eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|].
    unfold CLB, CLK, HCC, HC. hred. repeat split; ireg.
Qed.
Definition cl_QJ (X : ictx) (s : inflate_state) (r r1 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h23 q = wz (code_w e) /\ h30 q = wz (code_bits e) /\ h29 q = wz (code_w e ≫ 8)
  /\ h7 q = wz (ir_bits r1) /\ h5 q = wz (ir_bits r1) /\ h19 q = wz (- ir_bits r1) /\ h22 q = wz (ir_hold r1)
  /\ h6 q = wz (ir_have r1) /\ h24 q = wz (ir_have r1) /\ h25 q = wz (il_NI (ix_L X) + ir_next r1) /\ h28 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h16 q = wz (is_have s) /\ CLK X s q /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h18 q = wz (ir_bits r).
Lemma code_w_sh20 : forall v, code_w v ≫ 20 = code_val v ≫ 4.
Proof.
  intros v. unfold code_w. pose proof (code_lo_range v) as RL. pose proof (code_val_range v) as RV.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 20) with (65536 * 16). change (2 ^ 4) with 16.
  rewrite <- Z.div_div by lia. rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. rewrite (Z.div_small (code_lo v)) by lia.
  rewrite Z.add_0_r. reflexivity.
Qed.
Lemma code_w_sl48 : forall v, Z.land (code_w v ≪ 48) 18446744073709551615 ≫ 56 = code_bits v.
Proof.
  intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  unfold code_w, code_lo. pose proof (code_op_range v) as RO. pose proof (code_bits_range v) as RB. pose proof (code_val_range v) as RV.
  replace ((code_op v + 256 * code_bits v + 65536 * code_val v) * 2 ^ 48) with ((code_op v + 256 * code_bits v) * 2 ^ 48 + code_val v * 2 ^ 64)
    by (change (2 ^ 64) with (65536 * 2 ^ 48); lia).
  rewrite Z.mod_add by lia. rewrite Z.mod_small by (change (2 ^ 64) with (65536 * 2 ^ 48); lia).
  change (2 ^ 56) with (2 ^ 48 * 2 ^ 8). rewrite <- Z.div_div by lia. rewrite Z.div_mul by lia. change (2 ^ 8) with 256.
  rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
Qed.
Definition cl_pcx (val : Z) : Z := if val =? 16 then 0x20198 else if val =? 17 then 0x20164 else 0x201fc.
Definition cl_QN (X : ictx) (s : inflate_state) (r r1 r2 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h5 q = wz (ir_bits r2) /\ h7 q = wz (ir_bits r2) /\ h17 q = wz (il_NI (ix_L X) + ir_next r2) /\ h28 q = wz (il_NI (ix_L X) + ir_next r2)
  /\ h22 q = wz (ir_hold r2) /\ h24 q = wz (ir_have r2)
  /\ h30 q = wz (code_bits e) /\ h29 q = wz (code_w e ≫ 8) /\ h23 q = wz (code_w e)
  /\ h16 q = wz (is_have s) /\ CLK X s q /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2).
Definition NBJc (X : ictx) (s : inflate_state) (c : icall) (r r1 : iregs) (n pcx : Z) : machine_state -> Prop :=
  fun ms' =>
    (exists r2 q', NEEDBITS n (mkW s c r1) = ARun tt (mkW s c r2)
                   /\ ((r2 = r1 /\ n <= ir_bits r1) \/ (r2 = pullr c r1 /\ 0 < ir_have r1 /\ ir_bits r1 < n <= ir_bits r1 + 8))
                   /\ ILOOPh X (mkW s c r) pcx q' ms' /\ cl_QN X s r r1 r2 q')
    \/ (exists r2, NEEDBITS n (mkW s c r1) = ALeave (mkW s c r2) /\ (r2 = r1 \/ r2 = pullr c r1) /\ ILEAVE X (mkW s c r2) ms').
Definition PC_CL_R : Z := 0x20240.
Definition PC_CL_RX : Z := 0x20270.
Definition CLR (X : ictx) (s : inflate_state) (r : iregs) (i cnt v : Z) (q : iscrh) : Prop :=
  h16 q = wz i /\ h5 q = wz cnt /\ h6 q = wz v /\ h7 q = wz 320 /\ h17 q = wz (il_NI (ix_L X) + ir_next r)
  /\ CLK X s q /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2)
  /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r) /\ h24 q = wz (ir_have r).
