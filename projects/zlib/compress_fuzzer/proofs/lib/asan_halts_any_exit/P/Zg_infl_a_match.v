(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 6 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_ikit Z_infl_defs Z_infl_defs2 Zg_infl_defs Z_infl_pure Z_infl_pure2 Zh_kit Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_MATCH RefInflateSafeOK RefInflateSafeOK2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition from_ok (win ob : arr) (put0 n : Z) (from : fromptr) : Prop :=
  match from with
  | FWin i => 0 <= i /\ i + n <= arr_len win /\ (forall t, 0 <= t < arr_len win -> 0 <= arr_get win t < 256)
  | FOut i => 0 <= i < put0
  end.

Lemma mc_src_typed : forall win ob put0 n from k,
  from_ok win ob put0 n from -> (forall t, 0 <= t < put0 -> 0 <= arr_get ob t < 256) -> 0 <= k < n ->
  0 <= mc_src win ob put0 from k < 256.
Proof.
  intros win ob put0 n [i|i] k FOK TOB Hk; cbn [from_ok mc_src] in *.
  - apply FOK. lia.
  - apply TOB. pose proof (Z.mod_pos_bound k (put0 - i) ltac:(lia)). lia.
Qed.

Lemma mc_obn_typed : forall win ob put0 n from j t,
  from_ok win ob put0 n from -> (forall t, 0 <= t < put0 -> 0 <= arr_get ob t < 256) -> 0 <= put0 -> Z.of_nat j <= n ->
  put0 + n <= arr_len ob -> 0 <= t < put0 + Z.of_nat j -> 0 <= arr_get (mc_obn win ob put0 from j) t < 256.
Proof.
  intros win ob put0 n from j t FOK TOB Hp Hj Hn Ht.
  rewrite mc_obn_get by lia.
  destruct (Z.leb_spec put0 t); destruct (Z.ltb_spec t (put0 + Z.of_nat j)); cbn [andb]; try (apply TOB; lia).
  apply (mc_src_typed win ob put0 n from); [exact FOK| exact TOB| lia].
Qed.

Definition PC_MATCH_T : Z := 0x1eb40.
Definition PC_MT_L : Z := 0x1eb5c.
Definition PC_MT_X : Z := 0x1eb74.

Definition mt_base (X : ictx) (from : fromptr) : Z :=
  match from with FWin i => il_Aw (ix_L X) + i | FOut i => il_NO (ix_L X) + i end.

Definition mtw (s1 : inflate_state) (c : icall) (r : iregs) (from : fromptr) (j : nat) : iw :=
  mkW s1 (icset_outbuf c (mc_obn (is_window s1) (ic_outbuf c) (ir_put r) from j)) (irset_put r (ir_put r + Z.of_nat j)).

Local Ltac mt_trip_tail IH :=
  zs;
  let SOK := fresh "SOK" in let OUT2 := fresh "OUT2" in let LOB2 := fresh "LOB2" in let K := fresh "K" in
  lazymatch goal with
  | OUT : u8arr _ ?m0 (il_NO (ix_L ?X)) (iout_bytes _ (icset_outbuf ?c ?obj) (?put0 + Z.of_nat ?j)), RV : 0 <= ?v < 256 |- _ =>
    pose proof (u8arr_store_ok psegs _ _ _ (put0 + Z.of_nat j) (wa (il_NO (ix_L X) + (put0 + Z.of_nat j))) OUT ltac:(lia) eq_refl) as SOK;
    zs; rewrite le1_wz_byte by exact RV;
    pose proof (u8arr_write psegs _ _ _ (put0 + Z.of_nat j) (Z_to_bv 8 v) OUT ltac:(lia)) as OUT2; clear OUT;
    store_done;
    rewrite iout_bytes_store in OUT2 by (cbn [ic_outbuf icset_outbuf]; lia); cbn [ic_outbuf icset_outbuf] in OUT2;
    replace (put0 + Z.of_nat j + 1) with (put0 + Z.of_nat (S j)) in OUT2 by lia;
    pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set obj (put0 + Z.of_nat j) v)) (put0 + Z.of_nat (S j)) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB2;
    apply (f_equal Z.of_nat) in LOB2;
    do 3 zs; br_cases K
  end.

Local Ltac mt_close jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK | exact ZS
  | constructor; inorm; [exact GA| exact GT| exact Gl| exact Gw| exact Gc
                        | first [exact Gwin | unfold iwin; inorm; lazymatch goal with |- match ?wb with _ => _ end => destruct wb; [exact Gwin| exact I] end]
                        | unfold iarrs in *; inorm; rewrite ?arr_len_set, ?mc_obn_len; exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

Definition mt_res (s : inflate_state) (c : icall) (r : iregs) (from : fromptr) (n : Z) : ares unit :=
  let s1 := iset_length s (is_length s - n) in
  let c1 := mt_c s c r from n in
  let r1 := irset_put (irset_left r (ir_left r - n)) (ir_put r + n) in
  if is_length s - n =? 0 then ARun tt (mkW (iset_mode s1 LEN) c1 r1) else ARun tt (mkW s1 c1 r1).

Lemma PATG_mt : forall X s c r s' from n,
  PATG X (mkW s c r) -> is_mode s = MATCH -> ir_out r = arr_len (ic_outbuf c) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = is_flags s ->
  is_window_blk s' = is_window_blk s -> is_window s' = is_window s -> is_last s' = is_last s -> is_havedict s' = is_havedict s ->
  (is_mode s' = MATCH \/ is_mode s' = LEN) ->
  0 <= ir_put r -> 0 < n <= ir_left r -> ir_put r + ir_left r = arr_len (ic_outbuf c) ->
  from_ok (is_window s) (ic_outbuf c) (ir_put r) n from ->
  PATG X (mkW s' (mt_c s c r from n) (irset_put (irset_left r (ir_left r - n)) (ir_put r + n))).
Proof.
  intros X s c r s' from n HP HM HOUT Ew Ewb Ehd Efl Ewk Ewn Ela Ehv Hmd Hp Hn Hpl FOK.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)). cbn [w_s w_c w_r] in *.
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  unfold PATG, OBYT, ISR, mt_c. ired. rewrite Ew, Ewb, Ehd, Efl, Ewk, Ewn, Ela, Ehv, mc_obn_len.
  split; [exact Pw|]. split; [exact Pwb|]. split; [exact Phd|]. split; [left; exact Pf0|].
  split; [unfold LEN, MATCH, FLAGS, HCRC in *; lia|].
  split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
  split; [split; assumption|].
  split; [intros i Hi; apply (mc_obn_typed (is_window s) (ic_outbuf c) (ir_put r) n from); try assumption; rewrite ?Z2Nat.id by lia; lia|].
  split; [exact POW|]. split; [lia|].
  split; [| exact PHW].
  unfold NOPUTb. destruct Hmd as [E|E]; rewrite E; reflexivity.
Qed.

Lemma sx32u_lt_small' : forall x y, 0 <= x < 2^32 -> 0 <= y < 2^31 -> (Z.land (bv_swrap 32 x) 18446744073709551615 < y <-> x < y).
Proof. intros x y Hx Hy. rewrite land_swrap32 by exact Hx. destruct (Z.ltb_spec x 2147483648); lia. Qed.

Local Ltac close_memT jf FRM STK ZS GA GT padT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| unfold isT, isT_cells; exists padT; inorm; close_cells GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
Local Ltac fin_cut HMEM :=
  apply evt_done; eexists; split; [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM]|];
  cbn [sc12 sc13 sc14 sc26 mt_base mt_clamp]; repeat split; ireg.

Definition PC_MT_W : Z := 0x1eb1c.
Definition lminw (s : inflate_state) (x : Z) : Z := if is_length s <? x then is_length s else x.
