(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_dparams.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 590 of its 758 lines of code are new or changed and 295 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_tr_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit
  Z_ukit F_memset Z_fw_model Z_fw_kit Z_fw_slide Z_defl_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UW_Par_defs UW_Par_kit UW_Par_stmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** The table half of the level change *)
Definition dpU_tbl_st (X : deflate_state) (level strategy : Z) : deflate_state :=
  let '(good, lazy, nice, chain) := configuration_table level in
  set_strategy (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level X level) lazy) good) nice)
    chain) strategy.

(** The hash half of the level change (level 0 with matches) *)
Definition dpU_pre (X : deflate_state) : deflate_state :=
  if (ds_level X =? 0) && negb (ds_matches X =? 0) then set_matches (if ds_matches X =? 1 then slide_hash X else clear_hash X) 0
  else X.

Lemma dpU_set_level_eq : forall X level strategy,
  set_strategy (dparams_set_level X level) strategy = dpU_tbl_st (dpU_pre X) level strategy.
Proof.
  intros X level strategy. unfold dparams_set_level, dpU_tbl_st, dpU_pre.
  destruct ((ds_level X =? 0) && negb (ds_matches X =? 0)); [destruct (ds_matches X =? 1)|];
    destruct (configuration_table level) as [[[g l] n] c]; reflexivity.
Qed.

Lemma u16s_zeroU : forall ws, Forall (fun w => w = wz 0) ws -> u16s ws = repeat (Z_to_bv 8 0) (2 * length ws).
Proof.
  induction ws as [|w ws IH]; intros H; [reflexivity|].
  inversion H; subst. cbn [u16s length]. rewrite IH by assumption.
  replace (2 * S (length ws))%nat with (S (S (2 * length ws))) by lia. reflexivity.
Qed.

Lemma av16_zeroU : forall a n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) -> Forall (fun w => w = wz 0) (av16 a n).
Proof.
  intros a n Hn H. apply Forall_forall. intros w Hw. apply In_nth_error in Hw. destruct Hw as [k Hk].
  assert (Hkl : (k < length (av16 a n))%nat) by (apply nth_error_Some; rewrite Hk; discriminate).
  rewrite av16_length in Hkl.
  pose proof (av16_nth a n (Z.of_nat k) ltac:(lia)) as E. rewrite Nat2Z.id in E. rewrite E in Hk. injection Hk as <-.
  rewrite H by lia. reflexivity.
Qed.

Lemma clear_hash_headU : forall X, ds_hash_size X = 32768 -> arr_len (ds_head X) = 32768 ->
  u16s (av16 (ds_head (clear_hash X)) 32768) = repeat (Z_to_bv 8 0) (Z.to_nat 65536).
Proof.
  intros X HS HL. unfold clear_hash. dsred. rewrite HS.
  rewrite u16s_zeroU; [rewrite av16_length; f_equal; lia|].
  apply av16_zeroU; [lia|]. intros i Hi. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, HL.
  destruct (Z_lt_le_dec i 32767).
  - replace ((0 <=? i) && (i <? 0 + Z.max 0 (32768 - 1)) && ((0 <=? i) && (i <? 32768))) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
  - replace ((0 <=? i) && (i <? 0 + Z.max 0 (32768 - 1)) && ((0 <=? i) && (i <? 32768))) with false
      by (symmetry; rewrite !andb_false_iff, ?Z.ltb_ge; lia).
    rewrite arr_get_set. replace (32768 - 1 =? i) with true by (symmetry; apply Z.eqb_eq; lia).
    unfold arr_inb. rewrite HL. replace ((0 <=? 32768 - 1) && (32768 - 1 <? 32768)) with true by reflexivity. reflexivity.
Qed.

Lemma u16s_skipnU : forall k ws, skipn (2 * k) (u16s ws) = u16s (skipn k ws).
Proof.
  induction k as [|k IH]; intros ws; [reflexivity|].
  destruct ws as [|w ws]; [rewrite skipn_nil; reflexivity|].
  replace (2 * S k)%nat with (S (S (2 * k))) by lia. cbn [u16s skipn app]. unfold le2, Z_to_le_bytes. cbn. apply IH.
Qed.

Lemma av16_last0U : forall a, arr_len a = 32768 ->
  skipn (Z.to_nat 65534) (u16s (av16 (arr_set a (32768 - 1) 0) 32768)) = [Z_to_bv 8 0; Z_to_bv 8 0].
Proof.
  intros a HL. replace (Z.to_nat 65534) with (2 * Z.to_nat 32767)%nat by lia. rewrite u16s_skipnU.
  pose proof (av16_length (arr_set a (32768 - 1) 0) 32768) as LN.
  pose proof (av16_nth (arr_set a (32768 - 1) 0) 32768 32767 ltac:(lia)) as NT.
  rewrite arr_get_set in NT. replace (32768 - 1 =? 32767) with true in NT by reflexivity. unfold arr_inb in NT. rewrite HL in NT.
  replace ((0 <=? 32768 - 1) && (32768 - 1 <? 32768)) with true in NT by reflexivity. cbn [andb] in NT.
  remember (av16 (arr_set a (32768 - 1) 0) 32768) as ws eqn:Ews. clear Ews.
  rewrite <- (firstn_skipn (Z.to_nat 32767) ws) in NT. rewrite nth_error_app2 in NT by (rewrite length_firstn; lia).
  rewrite length_firstn in NT. replace (Z.to_nat 32767 - Nat.min (Z.to_nat 32767) (length ws))%nat with 0%nat in NT by lia.
  pose proof (length_skipn (Z.to_nat 32767) ws) as LS. rewrite LN in LS.
  destruct (skipn (Z.to_nat 32767) ws) as [|w [|w' l]]; cbn in LS; try lia.
  cbn in NT. injection NT as ->. reflexivity.
Qed.

(** UBSan's signed-overflow checks (slt through the sign-bit xor) after deflate(Z_BLOCK): unlike U.Z_slow_kit's
    [sub_guard], block_start may exceed strstart here *)
Lemma lxor63_lo : forall y, 0 <= y < 9223372036854775808 -> Z.lxor y 9223372036854775808 = y + 9223372036854775808.
Proof.
  intros y Hy. change 9223372036854775808 with (2^63). rewrite <- Z.add_nocarry_lxor; [reflexivity|].
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec n 63) as [->|NE].
  - rewrite (proj2 (Z.testbit_false y 63 ltac:(lia))); [reflexivity|]. rewrite Z.div_small by lia. reflexivity.
  - rewrite Z.pow2_bits_false by lia. apply Bool.andb_false_r.
Qed.

Lemma lxor63_hi : forall y, 9223372036854775808 <= y < 18446744073709551616 ->
  Z.lxor y 9223372036854775808 = y - 9223372036854775808.
Proof.
  intros y Hy. pose proof (lxor63_lo (y - 9223372036854775808) ltac:(lia)) as E.
  replace (y - 9223372036854775808 + 9223372036854775808) with y in E by lia.
  rewrite <- E at 1. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
Qed.

Lemma lxor63_signed : forall v, - 9223372036854775808 <= v < 9223372036854775808 ->
  Z.lxor (v mod 18446744073709551616) 9223372036854775808 = v + 9223372036854775808.
Proof.
  intros v Hv. destruct (Z_lt_le_dec v 0) as [N|NN].
  - replace (v mod 18446744073709551616) with (v + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    rewrite lxor63_hi by lia. lia.
  - rewrite Z.mod_small by lia. apply lxor63_lo. lia.
Qed.

Lemma sub_guard_gen : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs < 2 ^ 62 ->
  Z.b2z (9223372036854775808 <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808)
  = Z.b2z (Z.lxor ((ss - bs mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808
           <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs.
  rewrite (lxor63_signed bs) by lia.
  replace ((ss - bs mod 18446744073709551616) mod 18446744073709551616) with ((ss - bs) mod 18446744073709551616)
    by (Z.div_mod_to_equations; lia).
  rewrite (lxor63_signed (ss - bs)) by lia. rewrite (lxor63_lo ss) by lia.
  destruct (Z.ltb_spec 9223372036854775808 (bs + 9223372036854775808));
    destruct (Z.ltb_spec (ss - bs + 9223372036854775808) (ss + 9223372036854775808)); cbn [Z.b2z]; lia.
Qed.

Lemma add_guard_gen : forall ss bs la, 0 <= ss < 2 ^ 32 -> - 2 ^ 62 <= bs < 2 ^ 62 -> 0 <= la < 2 ^ 32 ->
  Z.b2z (Z.lxor la 9223372036854775808 <? 9223372036854775808)
  = Z.b2z (Z.lxor ((ss - bs mod 18446744073709551616 + la) mod 18446744073709551616) 9223372036854775808
           <? Z.lxor ((ss - bs mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808).
Proof.
  intros ss bs la Hss Hbs Hla.
  rewrite (lxor63_lo la) by lia.
  replace ((ss - bs mod 18446744073709551616 + la) mod 18446744073709551616)
    with ((ss - bs + la) mod 18446744073709551616) by (Z.div_mod_to_equations; lia).
  replace ((ss - bs mod 18446744073709551616) mod 18446744073709551616) with ((ss - bs) mod 18446744073709551616)
    by (Z.div_mod_to_equations; lia).
  rewrite (lxor63_signed (ss - bs + la)) by lia. rewrite (lxor63_signed (ss - bs)) by lia.
  destruct (Z.ltb_spec (la + 9223372036854775808) 9223372036854775808);
    destruct (Z.ltb_spec (ss - bs + la + 9223372036854775808) (ss - bs + 9223372036854775808)); cbn [Z.b2z]; lia.
Qed.

Definition ZU_DP_EPI : Z := 0x1ff54.
Definition ZU_DP_TRAP : Z := 0x2015c.

Section DPU.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Variable P : list Z -> Z -> deflate_state * Z -> deflate_state -> Prop.
Hypothesis HDEFL : deflate_in_stmtg4P P.
Hypothesis HSLH : slide_hash_stmtU.
Hypothesis CTX_lo : lo <= bv_unsigned (r_sp r) - (64 + Z_DEFLATE_IN_STACK).
Hypothesis CTX_sp16 : bv_unsigned (r_sp r) mod 16 = 0.
Hypothesis CTX_lay : dlay_ok L.
Hypothesis CTX_bel : dlay_below L lo (bv_unsigned (r_sp r)).
Hypothesis CTX_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis CTX_relro : relro_clean me.
Hypothesis CTX_din : din me L inp.

(** In the body: the state, the output window, the 64-byte frame, the stack below it, and what has changed so far *)
Definition DPIU (fj : list byte) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -64)
       [CB 8 fj; C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)]
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -64)
  /\ munch (defl_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

(** The epilogue 0x1f678 with the final state [X] and return code [rc]: s0..s5 are whatever the body left *)
Definition KEU (rc : Z) (X : deflate_state) : Prop :=
  forall (fj : list byte) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 : word)
         (m' : mem),
    DPIU fj X m' ->
    evt usegs (deflate_in_post (r_ra r) (r_sp r) (r_gp r) (r_tp r) (r_s0 r) (r_s1 r) (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r)
                 (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) F fc L X rc inp rest0 lo me)
      (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz rc) y11 y12 y13 y14 y15 y16 y17
                y18 y19 y20 y21 (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
          F (wz ZU_DP_EPI) fc None m' (seg_rom usegs)).

Lemma dpU_epi : forall rc X, - 2^31 <= rc < 2^31 -> KEU rc X.
Proof using CTX_din CTX_relro CTX_io CTX_bel CTX_lay CTX_sp16 CTX_lo.
  intros rc X Rrc. unfold KEU. intros until m'. intros (DR & DOUT & _ & FR & STK & MU & WM & MI). unfold ZU_DP_EPI.
  unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in CTX_lo.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (DCTX : defl_ctx L inp rest0 lo r me).
  { constructor; [unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK; lia| exact CTX_sp16| exact CTX_lay| exact CTX_bel| exact CTX_io
                 | exact CTX_relro| exact CTX_din]. }
  pose proof (defl_din L inp rest0 lo r me DCTX m' MU) as DIN. unfold defl_W in MU.
  do 7 zs. release_frame FR STK (bv_unsigned (r_sp r)). zs. zs.
  apply evt_done. unfold deflate_in_post. do 14 eexists. exists m'.
  split; [rewrite ?Z_to_bv_mod64; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact STK|]. split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.

(** A join point inside the body at [pc]: s0 = the state, s1 = strm, a0 = [a0v], a1 = level, a2 = strategy,
    s2 = configuration_table, s3 = its UBSan bound; s4 / s5 still the caller's *)
Definition KATU (Q : machine_state -> Prop) (pc : Z) (level strategy : Z) (a0v : word) (X : deflate_state) : Prop :=
  forall (fj : list byte) (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DPIU fj X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) a0v
                         (wz level) (wz strategy) y13 y14 y15 y16 y17 (wz ZU_CFG_TABLE) (wz (18446744073709551615 - ZU_CFG_TABLE))
                         (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

(** The epilogue towards any [Q] *)
Definition KEPU (Q : machine_state -> Prop) (rc : Z) (X : deflate_state) : Prop :=
  forall (fj : list byte) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 : word)
         (m' : mem),
    DPIU fj X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz rc) y11 y12 y13 y14 y15
                         y16 y17 y18 y19 y20 y21 (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                    F (wz ZU_DP_EPI) fc None m' (seg_rom usegs)).

Definition ZU_DP_LV : Z := 0x20008.
Definition ZU_DP_FL : Z := 0x20054.

Lemma dpU_front : forall Q level strategy d t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  DREP me L d -> dout me L rest0 (ds_strm d) -> Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  stk usegs me lo (bv_unsigned (r_sp r)) -> mem_inv usegs me ->
  (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) ->
  - 2^31 <= level < 2^31 -> - 2^31 <= strategy < 2^31 ->
  0 <= ds_level d <= 9 -> 0 <= ds_strategy d < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  (~ dp_valid level strategy -> KEPU Q (-2) d) ->
  (dp_valid level strategy -> dparams_flushes d (dp_level level) strategy = false ->
     KATU Q ZU_DP_LV (dp_level level) strategy (wz (ds_level d)) d) ->
  (dp_valid level strategy -> dparams_flushes d (dp_level level) strategy = true ->
     KATU Q ZU_DP_FL (dp_level level) strategy (wz (ds_level d)) d) ->
  evt usegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz level) (wz strategy)
                       a3 a4 a5 a6 a7 (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r)
                       (r_s11 r) t3 t4 t5 t6)
                  F (wz ZU_DEFLATEPARAMS) fc None me (seg_rom usegs)).
Proof using CTX_din CTX_relro CTX_io CTX_bel CTX_lay CTX_sp16 CTX_lo inp.
  intros until t6. intros DR DOUT ROOM STK MI HST RLI RSI RLV RSG RLF KBAD KLV KFL. unfold ZU_DEFLATEPARAMS.
  unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in CTX_lo.
  pose proof (lo_S L CTX_lay) as (LS0 & LS8 & LS63).
  assert (AS8 : dl_As L mod 8 = 0) by (pose proof (lo_s _ CTX_lay) as BS; unfold blk_ok in BS; clear - BS; Z.div_mod_to_equations; lia).
  pose proof DR as DR0. destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA. pose proof CTX_lay as LAY. lay_open LAY. pose proof CTX_bel as BEL. below_open BEL.
  pose proof CTX_io as I0. io_open I0.
  unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl (defl_W L rest0 lo r) me) as MU. unfold defl_W in MU. pose proof (wmono_refl usegs me) as WM.
  pose proof (munch_refl [(lo, bv_unsigned (r_sp r))] me) as MUf. pose proof (wmono_refl usegs me) as WMf.
  assert (RST : - 2^31 <= ds_status d < 2^31) by lia.
  assert (RLV' : - 2^31 <= ds_level d < 2^31) by lia. assert (RSG' : - 2^31 <= ds_strategy d < 2^31) by lia.
  assert (RLF' : - 2^31 <= ds_last_flush d < 2^31) by lia.
  carve_frame 64%nat STK.
  uwalk 0x1ff78 ZU_DP_TRAP.
  if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia; [exfalso; lia|].
  uwalk 0x1ff78 ZU_DP_TRAP.
  if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; [exfalso; lia|].
  uwalk 0x1ff78 ZU_DP_TRAP.
  if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia|].
  uwalk 0x1ff78 ZU_DP_TRAP.
  if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia; [exfalso; lia|].
  uwalk 0x1ff78 ZU_DP_TRAP.
  if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia; [| exfalso; lia].
  clear K1 K2 K3 K4 K5.
  at_pc 0x1ff78.
  name_mem mP.
  assert (DCTX : defl_ctx L inp rest0 lo r me).
  { constructor; [unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK; lia| exact CTX_sp16| exact CTX_lay| exact CTX_bel| exact CTX_io
                 | exact CTX_relro| exact CTX_din]. }
  assert (RLP : relro_clean mP) by (apply (defl_relro L inp rest0 lo r me DCTX); unfold defl_W; exact MU).
  lazymatch type of FR with rw_cells _ _ _ (CB 8 ?x :: _) => set (fj := x) in FR end.
  assert (DIP : DPIU fj d mP).
  { split; [| split; [| split; [exact ROOM| split; [exact FR| split; [exact STK| split; [exact MU| split; [exact WM| eassumption]]]]]]].
    - apply (DREP_agree me mP L d DR0).
      + eapply ag_blocks_munch; [exact LAY1| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      + apply (agree_on_of_munch [(lo, bv_unsigned (r_sp r))]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia].
    - apply (dout_munch _ me mP L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia. }
  (* 0x1f6c0: the -1 mapping, then the parameter checks *)
  assert (C74 : forall (x13 x14 x15 : word),
    evt usegs Q (MS (mkR (r_ra r) (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_S L))
                         (wz (-2)) (wz level) (wz strategy) x13 x14 x15 a6 a7 (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r)
                         (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                    F (wz 0x1ff9c) fc None mP (seg_rom usegs))).
  { intros x13 x14 x15.
    (* 0x1f6cc: the parameter checks on lv (the level after the mapping) *)
    assert (C80 : forall (lv : Z) (y11 : word), lv = dp_level level -> y11 = wz lv ->
      evt usegs Q (MS (mkR (r_ra r) (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_S L))
                           (wz (-2)) y11 (wz strategy) (wz (-1)) x14 x15 a6 a7 (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r)
                           (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                      F (wz 0x1ffa8) fc None mP (seg_rom usegs))).
    { intros lv y11 Elv ->.
      assert (RLV2 : - 2^31 <= lv < 2^31) by (rewrite Elv; unfold dp_level; destruct (level =? Z_DEFAULT_COMPRESSION); lia).
      zs. zstep. if_cases K7; zify_cond K7.
      - (* strategy outside 0..4: Z_STREAM_ERROR *)
        assert (NV : ~ dp_valid level strategy).
        { unfold dp_valid, Z_FIXED. intros [_ HS']. clear - K7 HS' RSI. Z.div_mod_to_equations. lia. }
        eapply (KBAD NV fj). exact DIP.
      - zs. zstep. if_cases K8; zify_cond K8.
        + (* level outside 0..9: Z_STREAM_ERROR *)
          assert (NV : ~ dp_valid level strategy).
          { unfold dp_valid. rewrite <- Elv. intros [HL' _]. clear - K8 HL' RLV2. Z.div_mod_to_equations. lia. }
          eapply (KBAD NV fj). exact DIP.
        + assert (RS1 : 0 <= strategy <= 4) by (clear - K7 RSI; Z.div_mod_to_equations; lia).
          assert (RL9 : 0 <= lv <= 9) by (clear - K8 RLV2; Z.div_mod_to_equations; lia).
          assert (HV : dp_valid level strategy) by (unfold dp_valid, Z_FIXED; rewrite <- Elv; lia).
          specialize (KLV HV). specialize (KFL HV). rewrite <- Elv in KLV, KFL. clear K7 K8 KBAD.
          uwalk 0x1ffd8 ZU_DP_TRAP.
          replace (bv_ltu (wz 18446744073709351839) (wz (ds_level d ≪ 4))) with false
            by (symmetry; unfold bv_ltu; rewrite Z.shiftl_mul_pow2 by lia; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia).
          cbv iota.
          uwalk 0x1ffd8 ZU_DP_TRAP. at_pc 0x1ffd8.
          pose proof (cfunc_addrU_cases (ds_level d)) as CA1. pose proof (cfunc_addrU_cases lv) as CA2.
          unfold ZU_DEFLATE_STORED, ZU_DEFLATE_FAST, ZU_DEFLATE_SLOW in CA1, CA2.
          (* 0x1f720: the function or the strategy changes: flush unless last_flush = -2 *)
          assert (C_CC0 : (strategy <> ds_strategy d \/ cfunc_addrU (ds_level d) <> cfunc_addrU lv) ->
            forall (y13 y14 y15 : word),
            evt usegs Q (MS (mkR (r_ra r) (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L))
                                 (wz (dl_S L)) (wz (ds_level d)) (wz lv) (wz strategy) y13 y14 y15 a6 a7 (wz 199776)
                                 (wz 18446744073709351839) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r)
                                 (r_s11 r) t3 t4 t5 t6)
                            F (wz 0x1fffc) fc None mP (seg_rom usegs))).
          { intros HCH y13 y14 y15.
            zs. zs. zstep. if_cases KLF; zify_cond KLF; rewrite ?signed_wz, ?unsigned_lit in KLF by lia.
            - (* last_flush <> -2: deflate(Z_BLOCK) first *)
              unfold KATU, ZU_DP_FL, ZU_CFG_TABLE in KFL. eapply KFL; [| exact DIP].
              unfold dparams_flushes. replace (ds_last_flush d =? -2) with false
                by (symmetry; apply Z.eqb_neq; first [lia | clear - KLF RLF'; Z.div_mod_to_equations; lia]).
              cbn [negb andb].
              rewrite <- cfunc_addrU_eqb. destruct HCH as [NE|NE].
              + replace (strategy =? ds_strategy d) with false by (symmetry; apply Z.eqb_neq; exact NE). reflexivity.
              + replace (cfunc_addrU (ds_level d) =? cfunc_addrU lv) with false by (symmetry; apply Z.eqb_neq; exact NE).
                rewrite Bool.orb_true_r. reflexivity.
            - (* last_flush = -2: no flush *)
              unfold KATU, ZU_DP_LV, ZU_CFG_TABLE in KLV. eapply KLV; [| exact DIP].
              unfold dparams_flushes. replace (ds_last_flush d =? -2) with true
                by (symmetry; apply Z.eqb_eq; first [lia | clear - KLF RLF'; Z.div_mod_to_equations; lia]).
              rewrite Bool.andb_false_r. reflexivity. }
          zs. zstep. if_cases KST; zify_cond KST; rewrite ?signed_wz, ?unsigned_lit in KST by lia.
          * (* the strategy changes *) apply C_CC0. left. lia.
          * (* the same strategy: compare configuration_table[s->level].func with [lv]'s *)
            pose proof (cfgU_func mP (ds_level d) RLP ltac:(lia)) as CF1. pose proof (cfgU_func mP lv RLP ltac:(lia)) as CF2.
            unfold ZU_CFG_TABLE in CF1, CF2.
            zs. zstep.
            replace (bv_ltu (wz 18446744073709351839) (wz (lv ≪ 4))) with false
              by (symmetry; unfold bv_ltu; rewrite Z.shiftl_mul_pow2 by lia; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia).
            cbv iota.
            rewrite (Z.shiftl_mul_pow2 lv 4), (Z.shiftl_mul_pow2 (ds_level d) 4) by lia. change (2^4) with 16.
            replace (199776 + 16 * ds_level d + 8) with (199776 + ds_level d * 16 + 8) in CF1 by lia.
            replace (199776 + 16 * lv + 8) with (199776 + lv * 16 + 8) in CF2 by lia.
            zs. zs. zs. zs.
            zstep. if_cases KFN; zify_cond KFN; rewrite ?unsigned_lit in KFN by lia.
            -- (* the same function: no flush *)
              unfold KATU, ZU_DP_LV, ZU_CFG_TABLE in KLV. eapply KLV; [| exact DIP].
              unfold dparams_flushes. rewrite <- cfunc_addrU_eqb.
              replace (strategy =? ds_strategy d) with true by (symmetry; apply Z.eqb_eq; lia).
              replace (cfunc_addrU (ds_level d) =? cfunc_addrU lv) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
            -- apply C_CC0. right. lia. }
    zs. zstep. if_cases K6; zify_cond K6.
    - (* level <> -1 *)
      assert (NE1 : level <> -1) by (clear - K6 RLI; Z.div_mod_to_equations; lia).
      eapply (C80 level); [| reflexivity]. unfold dp_level.
      replace (level =? Z_DEFAULT_COMPRESSION) with false; [reflexivity|]. symmetry. apply Z.eqb_neq.
      unfold Z_DEFAULT_COMPRESSION. exact NE1.
    - (* level = -1: 6 *)
      assert (E1 : level = -1) by (clear - K6 RLI; Z.div_mod_to_equations; lia).
      zs. eapply (C80 6); [| reflexivity]. rewrite E1. reflexivity. }
  (* the status test: 57..113 through the bitmask, 42 and 666 by compares *)
  destruct HST as [E|[E|[E|E]]]; rewrite E in *;
    do 4 (try (uwalk 0x1ff9c ZU_DP_TRAP; try closed_br)); at_pc 0x1ff9c; apply C74.
Qed.

(** 0x1f840: s->level := level, the four configuration_table fields, then (0x1f870) the strategy and rc 0 *)
Lemma dpU_tbl : forall (Q : machine_state -> Prop) (level strategy : Z) (X : deflate_state),
  0 <= level <= 9 -> 0 <= strategy <= 4 ->
  (forall fj y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 m',
     DPIU fj (dpU_tbl_st X level strategy) m' ->
     evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15
                          y16 y17 y18 y19 y20 y21 (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz ZU_DP_EPI) fc None m' (seg_rom usegs))) ->
  forall (fj : list byte) (y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31 : word) (m' : mem),
    DPIU fj X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 (wz level)
                         (wz strategy) y13 y14 y15 y16 y17 (wz 199776) (wz 18446744073709351839) y20 y21 (r_s6 r) (r_s7 r)
                         (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                    F (wz 0x20120) fc None m' (seg_rom usegs)).
Proof using CTX_din CTX_relro CTX_io CTX_bel CTX_lay CTX_sp16 CTX_lo inp.
  intros Q level strategy X RL9 RS1 KEP0. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in CTX_lo.
  assert (DCTX : defl_ctx L inp rest0 lo r me).
  { constructor; [unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK; lia| exact CTX_sp16| exact CTX_lay| exact CTX_bel| exact CTX_io
                 | exact CTX_relro| exact CTX_din]. }
  assert (RLP : relro_clean m') by (apply (defl_relro L inp rest0 lo r me DCTX); exact MU).
  destruct (configuration_table level) as [[[good lazy] nice] chain] eqn:ECT.
  assert (RT : 0 <= good < 65536 /\ 0 <= lazy < 65536 /\ 0 <= nice < 65536 /\ 0 <= chain < 65536).
  { assert (C : level = 0 \/ level = 1 \/ level = 2 \/ level = 3 \/ level = 4 \/ level = 5 \/ level = 6 \/ level = 7
                \/ level = 8 \/ level = 9) by lia.
    destruct C as [E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]; rewrite E in ECT; cbn in ECT; injection ECT as <- <- <- <-; lia. }
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA.
  pose proof CTX_lay as LAY. lay_open LAY. pose proof CTX_bel as BEL. below_open BEL. pose proof CTX_io as I0. io_open I0.
  unfold defl_W in MU.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  zs. zs. zstep.
  replace (bv_ltu (wz 18446744073709351839) (wz (level ≪ 4))) with false
    by (symmetry; unfold bv_ltu; rewrite Z.shiftl_mul_pow2 by lia; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia).
  cbv iota.
  name_mem m1.
  pose proof (cfgU_row m1 level (defl_relro L inp rest0 lo r me DCTX m1 MU) RL9) as ROW.
  unfold ZU_CFG_TABLE, cfg_row_cellsU in ROW. rewrite ECT in ROW. cbv beta iota in ROW.
  rewrite (Z.shiftl_mul_pow2 level 4) by lia. change (2^4) with 16.
  replace (199776 + 16 * level) with (199776 + level * 16) in ROW by lia.
  zs.
  pose proof (rw_cells_read_at usegs m1 (199776 + level * 16) [C2 (wz good); C2 (wz lazy); C2 (wz nice); C2 (wz chain)]
                6%nat (C2 (wz chain)) 2 (wz (199776 + level * 16 + 6)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR3.
  pose proof (rw_cells_read_at usegs m1 (199776 + level * 16) [C2 (wz good); C2 (wz lazy); C2 (wz nice); C2 (wz chain)]
                2%nat (C2 (wz lazy)) 2 (wz (199776 + level * 16 + 2)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR1.
  pose proof (rw_cells_read_at usegs m1 (199776 + level * 16) [C2 (wz good); C2 (wz lazy); C2 (wz nice); C2 (wz chain)]
                0%nat (C2 (wz good)) 2 (wz (199776 + level * 16)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR0.
  pose proof (rw_cells_read_at usegs m1 (199776 + level * 16) [C2 (wz good); C2 (wz lazy); C2 (wz nice); C2 (wz chain)]
                4%nat (C2 (wz nice)) 2 (wz (199776 + level * 16 + 4)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR2.
  zs. zs. zs. zs. clear HR0 HR1 HR2 HR3.
  rewrite ?(zx16_small good), ?(zx16_small lazy), ?(zx16_small nice), ?(zx16_small chain) by lia.
  zs. zs. zs. zs. zs. zs. name_mem mB. zs.
  tr_groups MUf WMf.
  apply (KEP0 fj). unfold dpU_tbl_st. rewrite ECT.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt
                 | exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
  - split; [dsred; apply (dout_munch _ m' mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
    split; [dsred; exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [ZU_DP_LV] (0x1f72c): the level test; at a level change from 0 with matches, slide_hash (matches = 1) or
    CLEAR_HASH, then the table *)
(** A join point with s4 / s5 free (after the Z_BLOCK flush they hold level / strategy) *)
Definition KATU2 (Q : machine_state -> Prop) (pc : Z) (level strategy : Z) (a0v : word) (X : deflate_state) : Prop :=
  forall (fj : list byte) (y1 y5 y6 y7 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31 : word) (m' : mem),
    DPIU fj X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) a0v
                         (wz level) (wz strategy) y13 y14 y15 y16 y17 (wz ZU_CFG_TABLE) (wz (18446744073709551615 - ZU_CFG_TABLE))
                         y20 y21 (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

Lemma dpU_lv_eq : forall (Q : machine_state -> Prop) (level strategy : Z) (X : deflate_state)
    (KE0 : deflate_state -> Prop),
  0 <= level <= 9 -> 0 <= strategy <= 4 -> 0 <= ds_level X <= 9 -> 0 <= ds_matches X < 2^31 ->
  (ds_level X <> level -> ds_level X = 0 -> ds_matches X <> 0 ->
     ds_w_size X = 32768 /\ ds_hash_size X = 32768
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head X) i < 65536)
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev X) i < 65536)) ->
  (forall Y, KE0 Y -> forall fj y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 m',
     DPIU fj Y m' ->
     evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15
                          y16 y17 y18 y19 y20 y21 (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz ZU_DP_EPI) fc None m' (seg_rom usegs))) ->
  (ds_level X = level -> KE0 (set_strategy X strategy)) ->
  (ds_level X <> level -> KE0 (set_strategy (dparams_set_level X level) strategy)) ->
  ds_level X = level ->
  KATU2 Q 0x20150 level strategy (wz (ds_level X)) X.
Proof using CTX_io CTX_bel CTX_lay CTX_lo inp.
  intros Q level strategy X KE0 RL9 RS1 RLX RMX HF KEX KEQ KNE HLV. unfold KATU2. intros until m'. intros DI.
  pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI). unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in CTX_lo.
  pose proof DR as DR0. destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1]. open_A GA. open_D GD.
  pose proof CTX_lay as LAY. lay_open LAY. pose proof CTX_bel as BEL. below_open BEL. pose proof CTX_io as I0. io_open I0.
  unfold defl_W in MU.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (RLX' : - 2^31 <= ds_level X < 2^31) by lia. assert (RMX' : - 2^31 <= ds_matches X < 2^31) by lia.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 65536);
                          (dl_Ah L, dl_Ah L + 65536)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] m') as MUh.
  pose proof (wmono_refl usegs m') as WMh.
  (* the same level: only the strategy (0x1f870) *)
    clear MUf WMf MUh WMh. pose proof (munch_refl [(dl_As L, dl_As L + 212)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
    zs. zs. name_mem mB. zs.
    tr_groups MUf WMf.
    apply (KEX _ (KEQ ltac:(lia)) fj).
    split; [split|].
    + exact ZS.
    + constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| do 5 eexists;
                    unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    + split; [dsred; apply (dout_munch _ m' mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
      split; [dsred; exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma dpU_lv_ne : forall (Q : machine_state -> Prop) (level strategy : Z) (X : deflate_state)
    (KE0 : deflate_state -> Prop),
  0 <= level <= 9 -> 0 <= strategy <= 4 -> 0 <= ds_level X <= 9 -> 0 <= ds_matches X < 2^31 ->
  (ds_level X <> level -> ds_level X = 0 -> ds_matches X <> 0 ->
     ds_w_size X = 32768 /\ ds_hash_size X = 32768
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head X) i < 65536)
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev X) i < 65536)) ->
  (forall Y, KE0 Y -> forall fj y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 m',
     DPIU fj Y m' ->
     evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15
                          y16 y17 y18 y19 y20 y21 (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz ZU_DP_EPI) fc None m' (seg_rom usegs))) ->
  (ds_level X = level -> KE0 (set_strategy X strategy)) ->
  (ds_level X <> level -> KE0 (set_strategy (dparams_set_level X level) strategy)) ->
  ds_level X <> level ->
  KATU2 Q 0x2000c level strategy (wz (ds_level X)) X.
Proof using CTX_din CTX_relro CTX_io CTX_bel CTX_lay CTX_sp16 CTX_lo HSLH inp.
  intros Q level strategy X KE0 RL9 RS1 RLX RMX HF KEX KEQ KNE HLV. unfold KATU2. intros until m'. intros DI.
  pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI). unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in CTX_lo.
  pose proof DR as DR0. destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1]. open_A GA. open_D GD.
  pose proof CTX_lay as LAY. lay_open LAY. pose proof CTX_bel as BEL. below_open BEL. pose proof CTX_io as I0. io_open I0.
  unfold defl_W in MU.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (RLX' : - 2^31 <= ds_level X < 2^31) by lia. assert (RMX' : - 2^31 <= ds_matches X < 2^31) by lia.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 65536);
                          (dl_Ah L, dl_Ah L + 65536)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] m') as MUh.
  pose proof (wmono_refl usegs m') as WMh.
  specialize (KNE ltac:(lia)). rewrite dpU_set_level_eq in KNE.
    (* the table, after any hash work *)
    assert (TBL : forall Xp fj' (y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31 : word) (mm : mem),
      Xp = dpU_pre X -> DPIU fj' Xp mm ->
      evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 (wz level)
                           (wz strategy) y13 y14 y15 y16 y17 (wz 199776) (wz 18446744073709351839) y20 y21 (r_s6 r) (r_s7 r)
                           (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                      F (wz 0x20120) fc None mm (seg_rom usegs))).
    { intros Xp fj'. intros until mm. intros EXp DIp. subst Xp.
      eapply (dpU_tbl Q level strategy (dpU_pre X) RL9 RS1 (KEX _ KNE)). exact DIp. }
    zstep. if_cases KL0; zify_cond KL0; rewrite ?signed_wz, ?unsigned_lit in KL0 by lia.
    + (* the old level is not 0 *)
      eapply (TBL (dpU_pre X) fj); [reflexivity|].
      unfold dpU_pre. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb]. exact DI.
    + (* the old level is 0 *)
      zs. zs. zs. zs. zstep. if_cases KM0; zify_cond KM0; rewrite ?signed_wz, ?unsigned_lit in KM0 by lia.
      * eapply (TBL (dpU_pre X) fj); [reflexivity|].
        unfold dpU_pre. replace (ds_matches X =? 0) with true by (symmetry; apply Z.eqb_eq; lia). rewrite Bool.andb_false_r.
        exact DI.
      * destruct (HF ltac:(lia) ltac:(lia) ltac:(lia)) as (WS & HS & RH & RP).
        assert (EPRE : dpU_pre X = set_matches (if ds_matches X =? 1 then slide_hash X else clear_hash X) 0).
        { unfold dpU_pre. replace (ds_level X =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
          replace (ds_matches X =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
        zs. zstep. if_cases KM1; zify_cond KM1; rewrite ?signed_wz, ?unsigned_lit in KM1 by lia.
        -- (* matches > 1: CLEAR_HASH *)
          replace (ds_matches X =? 1) with false in EPRE by (symmetry; apply Z.eqb_neq; lia).
          pose proof (ln_head _ LENS) as Lhead. open_u16 Ghead.
          assert (AH8 : dl_Ah L mod 8 = 0)
            by (pose proof (lo_h _ CTX_lay) as BH; unfold blk_ok in BH; clear - BH; Z.div_mod_to_equations; lia).
          zs. rewrite HS. uwalk 0x20104 ZU_DP_TRAP.
          st16 Ghead (ds_head X) 32768 (dl_Ah L) (32768 - 1) 0 ltac:(reflexivity).
          name_mem m1.
          assert (LHB : Z.of_nat (length (u16s (av16 (arr_set (ds_head X) (32768 - 1) 0) 32768))) = 65536)
            by (rewrite u16s_length, av16_length; lia).
          destruct (u8arr_split3 _ (dl_Ah L) _ (Z.to_nat 0) (Z.to_nat 65534) Ghead ltac:(lia)) as (_ & O2 & O3). clear Ghead.
          rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia. rewrite Z.add_0_r in O2.
          assert (LO3 : Z.of_nat (length (skipn (Z.to_nat 0 + Z.to_nat 65534) (u16s (av16 (arr_set (ds_head X) (32768 - 1) 0)
                          32768)))) = 2) by (rewrite length_skipn; lia).
          clear MUf WMf.
          zs. zstep.
          lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
            eapply evt_cut; [eapply memset_callZ with (D := dl_Ah L) (C := 0) (N := 65534);
                             [exact O2| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
          name_mem m2.
          replace (Z.to_nat 0 + Z.to_nat 65534)%nat with (Z.to_nat 65534) in O3 by lia.
          rewrite (av16_last0U (ds_head X) Lhead) in O3.
          change (Z_to_bv 8 (0 mod 256)) with (Z_to_bv 8 0) in POST.
          replace (dl_Ah L + 0 + 65534) with (dl_Ah L + 65534) in O3 by lia.
          pose proof (u8arr_join2z m2 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534)) [Z_to_bv 8 0; Z_to_bv 8 0] 65534
                        ltac:(rewrite repeat_length; lia) POST O3) as HD. clear POST O3.
          replace (repeat (Z_to_bv 8 0) (Z.to_nat 65534) ++ [Z_to_bv 8 0; Z_to_bv 8 0]) with (repeat (Z_to_bv 8 0) (Z.to_nat 65536))
            in HD by (replace (Z.to_nat 65536) with (Z.to_nat 65534 + 2)%nat by lia; rewrite repeat_app; reflexivity).
          rewrite <- (clear_hash_headU X HS Lhead) in HD.
          assert (L16H : Z.of_nat (length (u16s (av16 (ds_head (clear_hash X)) 32768))) = 2 * 32768)
            by (rewrite u16s_length, av16_length; lia).
          zs. zs. zs. name_mem m3.
          tr_groups MUh WMh.
          zs. eapply (TBL (dpU_pre X) fj); [reflexivity|]. rewrite EPRE.
          split; [split; [exact ZS|]|].
          ++ constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| do 5 eexists;
                           unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap
                          | exact Gdep| exact Gwin| exact Gprev| unfold dhead, u16arr; dsred; exact HD| exact Gpend| | exact LAY1].
             destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
             constructor; dsred; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9|exact l10
                                 |exact l11| unfold clear_hash; dsred; rewrite arr_len_fill, arr_len_set; exact l12| exact l13].
          ++ split; [dsred; rewrite strm_clear_hashU; apply (dout_munch _ m' m3 L rest0 _ DOUT ROOM MUh WMh);
                     cbn [disjoint_from]; slia|].
             split; [dsred; rewrite strm_clear_hashU; exact ROOM|]. split; [exact FR|]. split; [eassumption|].
             split; [exact MU|]. split; [exact WM| eassumption].
        -- (* matches = 1: slide_hash *)
          replace (ds_matches X =? 1) with true in EPRE by (symmetry; apply Z.eqb_eq; lia).
          pose proof DR0 as [_ ST0]. clear MUh WMh.
          uwalk 0x20038 ZU_DP_TRAP. at_pc 0x20038. zs.
          call (HSLH L X).
          1:{ exact ST0. } 1:{ eassumption. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact RH. } 1:{ exact RP. } 1:{ reflexivity. }
          name_mem m2. rename POST into ST2.
          pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m2) as MUg. pose proof (wmono_refl usegs m2) as WMg.
          destruct ST2 as [GA2 GB2 GC2 GD2 Glt2 Gdt2 Gbt2 Gblc2 Gheap2 Gdep2 Gwin2 Gprev2 Ghead2 Gpend2 LENS2 LAY2].
          (* 1.4: slide_hash stores 1 to S+5960 inside dsD's range, so dsD comes from its post, not by transport *)
          try clear GD. rename GD2 into GD. open_D GD.
          zs. zs. zs. zs. name_mem m3.
          tr_groups MUg WMg. tr_groups MUf WMf.
          eapply (TBL (dpU_pre X) fj); [reflexivity|]. rewrite EPRE.
          split; [split; [exact ZS|]|].
          ++ constructor; [exact GA2| exact GB2| exact GC2| do 5 eexists; unfold dsD_cells; dsred; close_cells GD| exact Glt2
                          | exact Gdt2| exact Gbt2| exact Gblc2| exact Gheap2| exact Gdep2
                          | exact Gwin2| exact Gprev2| exact Ghead2| exact Gpend2| close_lens LENS2 | exact LAY2].
          ++ split; [dsred; rewrite strm_slide_hashU; apply (dout_munch _ m' m3 L rest0 _ DOUT ROOM MUf WMf);
                     cbn [disjoint_from]; slia|].
             split; [dsred; rewrite strm_slide_hashU; exact ROOM|]. split; [exact FR|]. split; [eassumption|].
             split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma dpU_lv : forall (Q : machine_state -> Prop) (level strategy : Z) (X : deflate_state)
    (KE0 : deflate_state -> Prop),
  0 <= level <= 9 -> 0 <= strategy <= 4 -> 0 <= ds_level X <= 9 -> 0 <= ds_matches X < 2^31 ->
  (ds_level X <> level -> ds_level X = 0 -> ds_matches X <> 0 ->
     ds_w_size X = 32768 /\ ds_hash_size X = 32768
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head X) i < 65536)
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev X) i < 65536)) ->
  (forall Y, KE0 Y -> forall fj y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 m',
     DPIU fj Y m' ->
     evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15
                          y16 y17 y18 y19 y20 y21 (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz ZU_DP_EPI) fc None m' (seg_rom usegs))) ->
  (ds_level X = level -> KE0 (set_strategy X strategy)) ->
  (ds_level X <> level -> KE0 (set_strategy (dparams_set_level X level) strategy)) ->
  KATU Q ZU_DP_LV level strategy (wz (ds_level X)) X.
Proof using CTX_din CTX_relro CTX_io CTX_bel CTX_lay CTX_sp16 CTX_lo HSLH inp.
  intros Q level strategy X KE0 RL9 RS1 RLX RMX HF KEX KEQ KNE. unfold KATU, ZU_DP_LV. intros until m'. intros DI.
  zstep. if_cases KLE; zify_cond KLE; rewrite ?signed_wz in KLE by lia.
  - eapply (dpU_lv_eq Q level strategy X KE0 RL9 RS1 RLX RMX HF KEX KEQ KNE ltac:(lia)). exact DI.
  - eapply (dpU_lv_ne Q level strategy X KE0 RL9 RS1 RLX RMX HF KEX KEQ KNE ltac:(lia)). exact DI.
Qed.

(** The two halves together (the join after deflate(Z_BLOCK), 0x1f7e0) *)
Lemma dpU_lv2 : forall (Q : machine_state -> Prop) (level strategy : Z) (X : deflate_state)
    (KE0 : deflate_state -> Prop),
  0 <= level <= 9 -> 0 <= strategy <= 4 -> 0 <= ds_level X <= 9 -> 0 <= ds_matches X < 2^31 ->
  (ds_level X <> level -> ds_level X = 0 -> ds_matches X <> 0 ->
     ds_w_size X = 32768 /\ ds_hash_size X = 32768
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head X) i < 65536)
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev X) i < 65536)) ->
  (forall Y, KE0 Y -> forall fj y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 m',
     DPIU fj Y m' ->
     evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15
                          y16 y17 y18 y19 y20 y21 (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz ZU_DP_EPI) fc None m' (seg_rom usegs))) ->
  (ds_level X = level -> KE0 (set_strategy X strategy)) ->
  (ds_level X <> level -> KE0 (set_strategy (dparams_set_level X level) strategy)) ->
  (ds_level X = level -> KATU2 Q 0x20150 level strategy (wz (ds_level X)) X)
  /\ (ds_level X <> level -> KATU2 Q 0x2000c level strategy (wz (ds_level X)) X).
Proof using CTX_din CTX_relro CTX_io CTX_bel CTX_lay CTX_sp16 CTX_lo HSLH inp.
  intros Q level strategy X KE0 RL9 RS1 RLX RMX HF KEX KEQ KNE. split; intros HLV.
  - exact (dpU_lv_eq Q level strategy X KE0 RL9 RS1 RLX RMX HF KEX KEQ KNE HLV).
  - exact (dpU_lv_ne Q level strategy X KE0 RL9 RS1 RLX RMX HF KEX KEQ KNE HLV).
Qed.

(** [ZU_DP_FL] (0x1f778): deflate(strm, Z_BLOCK) (s4 / s5 keep level / strategy), then Z_STREAM_ERROR out, Z_BUF_ERROR
    if input is left; UBSan checks the signed strstart - block_start + lookahead (trap 0x1f87c), Z_BUF_ERROR if it is
    not 0; else (0x1f7e0) the level test's two halves, 0x1f730 (a new level) or 0x1f870 (the same) *)
Lemma dpU_flush : forall (Q : machine_state -> Prop) (level strategy : Z) (a0v : word) (d : deflate_state),
  0 <= level <= 9 -> 0 <= strategy <= 4 ->
  P inp 5 (deflate_core d 5) d ->
  (let X1 := fst (deflate_core d 5) in
   0 <= cs_avail_in (ds_strm X1) < 2^31 /\ 0 <= ds_strstart X1 < 2^32 /\ 0 <= ds_lookahead X1 < 2^32
   /\ - 2^62 <= ds_block_start X1 < 2^62
   /\ Box (length (cs_out_rev (ds_strm X1)) <= length rest0)%nat /\ - 5 <= snd (deflate_core d 5) <= 1) ->
  (snd (deflate_core d 5) = -2 -> KEPU Q (-2) (fst (deflate_core d 5))) ->
  (snd (deflate_core d 5) <> -2 ->
     (cs_avail_in (ds_strm (fst (deflate_core d 5))) <> 0
      \/ (ds_strstart (fst (deflate_core d 5)) - ds_block_start (fst (deflate_core d 5)))
         + ds_lookahead (fst (deflate_core d 5)) <> 0) ->
     KEPU Q (-5) (fst (deflate_core d 5))) ->
  (snd (deflate_core d 5) <> -2 -> cs_avail_in (ds_strm (fst (deflate_core d 5))) = 0 ->
     (ds_strstart (fst (deflate_core d 5)) - ds_block_start (fst (deflate_core d 5)))
       + ds_lookahead (fst (deflate_core d 5)) = 0 ->
     0 <= ds_level (fst (deflate_core d 5)) <= 9
     /\ (ds_level (fst (deflate_core d 5)) = level ->
         KATU2 Q 0x20150 level strategy (wz (ds_level (fst (deflate_core d 5)))) (fst (deflate_core d 5)))
     /\ (ds_level (fst (deflate_core d 5)) <> level ->
         KATU2 Q 0x2000c level strategy (wz (ds_level (fst (deflate_core d 5)))) (fst (deflate_core d 5)))) ->
  KATU Q ZU_DP_FL level strategy a0v d.
Proof using CTX_din CTX_relro CTX_io CTX_bel CTX_lay CTX_sp16 CTX_lo HDEFL.
  intros Q level strategy a0v d RL9 RS1 PATH FACTS KM2 KM5 KOK. cbv zeta in FACTS.
  destruct FACTS as (RAI1 & RSS1 & RLA1 & RBS1 & ROOM1 & RRC).
  unfold KATU, ZU_DP_FL. intros until m'. intros DI. pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in CTX_lo.
  assert (DCTX : defl_ctx L inp rest0 lo r me).
  { constructor; [unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK; lia| exact CTX_sp16| exact CTX_lay| exact CTX_bel| exact CTX_io
                 | exact CTX_relro| exact CTX_din]. }
  assert (RLP : relro_clean m') by (apply (defl_relro L inp rest0 lo r me DCTX); exact MU).
  pose proof (defl_din L inp rest0 lo r me DCTX m' MU) as DIN.
  pose proof CTX_lay as LAY. lay_open LAY. pose proof CTX_bel as BEL. below_open BEL. pose proof CTX_io as I0. io_open I0.
  unfold defl_W in MU.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  zs. zs. zs. zs.
  zstep. call (HDEFL L d 5 inp rest0 lo).
  1:{ exact DR. } 1:{ exact DIN. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RLP. } 1:{ rewrite ESP. exact STK. }
  1:{ rewrite ESP. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. }
  1:{ rewrite ESP. below_close. }
  1:{ exact CTX_io. } 1:{ unfold Z_BLOCK. lia. } 1:{ exact PATH. } 1:{ exact (unbox _ ROOM1). } 1:{ reflexivity. }
  1:{ reflexivity. }
  name_mem mA.
  lazymatch goal with H : stk usegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
  lazymatch goal with H : DREP mA L _ |- _ => rename H into DRA end.
  lazymatch goal with H : dout mA L _ _ |- _ => rename H into DOA end.
  revert RAI1 RSS1 RLA1 RBS1 ROOM1 RRC KM2 KM5 KOK DRA DOA. generalize (snd (deflate_core d 5)) as rc.
  generalize (fst (deflate_core d 5)) as X1.
  intros X1 rc RAI1 RSS1 RLA1 RBS1 ROOM1 RRC KM2 KM5 KOK DRA DOA.
  assert (DIA : DPIU fj X1 mA).
  { split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOM1|]. split; [exact FR|]. split; [exact STKA|].
    split; [exact MU|]. split; [exact WM| eassumption]. }
  pose proof DRA as [ZSA STA].
  destruct STA as [GAA GBA GCA GDA GltA GdtA GbtA GblcA GheapA GdepA GwinA GprevA GheadA GpendA LENSA LAYA].
  open_zs ZSA. open_A GAA.
  rewrite Z_to_bv_mod64.
  zs. zs. zstep. if_cases KRC; zify_cond KRC; rewrite ?signed_wz, ?unsigned_lit in KRC by lia.
  - (* Z_STREAM_ERROR from deflate *)
    assert (E2 : rc = -2) by (first [lia | clear - KRC RRC; Z.div_mod_to_equations; lia]).
    unfold KEPU in KM2. eapply (KM2 E2). exact DIA.
  - assert (N2 : rc <> -2) by (first [lia | clear - KRC RRC; Z.div_mod_to_equations; lia]).
    zs. zs. zstep. if_cases KAI; zify_cond KAI; rewrite ?signed_wz, ?unsigned_lit in KAI by lia.
    + (* input left: Z_BUF_ERROR *)
      unfold KEPU in KM5. eapply (KM5 N2 ltac:(left; lia)). exact DIA.
    + (* strstart - block_start + lookahead, UBSan-checked *)
      uwalk 0x200ac ZU_DP_TRAP.
      rewrite (sub_guard_gen (ds_strstart X1) (ds_block_start X1)) by lia.
      gdecide_false.
      uwalk 0x200ac ZU_DP_TRAP.
      rewrite (add_guard_gen (ds_strstart X1) (ds_block_start X1) (ds_lookahead X1)) by lia.
      gdecide_false.
      uwalk 0x200ac ZU_DP_TRAP. at_pc 0x200ac.
      zstep. if_cases KSUM; zify_cond KSUM; rewrite ?unsigned_lit in KSUM by lia.
      * (* a window's worth left: Z_BUF_ERROR *)
        unfold KEPU in KM5.
        eapply (KM5 N2 ltac:(right; clear - KSUM RSS1 RLA1 RBS1; first [lia | Z.div_mod_to_equations; lia])). exact DIA.
      * assert (S0 : (ds_strstart X1 - ds_block_start X1) + ds_lookahead X1 = 0)
          by (clear - KSUM RSS1 RLA1 RBS1; first [lia | Z.div_mod_to_equations; lia]).
        destruct (KOK N2 ltac:(lia) S0) as (RLX1 & KEQ1 & KNE1).
        assert (RLX1' : - 2^31 <= ds_level X1 < 2^31) by lia.
        zs. zs. zs.
        zstep. if_cases KLE; zify_cond KLE; rewrite ?signed_wz, ?unsigned_lit in KLE by lia.
        -- (* a new level: 0x1f730 *)
          unfold KATU2 in KNE1. eapply (KNE1 ltac:(lia) fj). exact DIA.
        -- (* the same level: 0x1f870 *)
          zs. unfold KATU2 in KEQ1. eapply (KEQ1 ltac:(lia) fj). exact DIA.
Qed.
End DPU.

(** ** deflateParams on gzio's UBSan link, from deflate() (rows 13 / 14's statement over the path premise [P]; [P]
    keeps deflate's output so far, as plain's [defl_pathg4] does by its [ole] conjunct) and slide_hash *)
Theorem deflateParams_specP : forall P : list Z -> Z -> deflate_state * Z -> deflate_state -> Prop,
  (forall inp flush R d, P inp flush R d ->
     (length (cs_out_rev (ds_strm d)) <= length (cs_out_rev (ds_strm (fst R))))%nat) ->
  deflate_in_stmtg4P P -> slide_hash_stmtU -> deflateParams_in_stmtg4P P.
Proof.
  intros P HOLE HDEFL HSLH. unfold deflateParams_in_stmtg4P. intros until m.
  intros DR DIN DOUT MI RL STK LO SP16 BEL IO PATH ROOM -> -> ->.
  destruct PATH as (HST & RLV & RSG & RLF & RLI & RSI & PV).
  pose proof (dsc_ok d HST) as DSC.
  revert PV ROOM. generalize (deflateParams_core_bad d level strategy DSC) as EBAD.
  generalize (deflateParams_core d level strategy) as R. intros R EBAD PV ROOM.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (st_lay _ _ _ _ (proj2 DR)) as LAY. unfold ZU_DPARAMS_STACK in LO.
  change sp with (r_sp r) in LO, SP16, BEL, STK.
  set (Q := deflate_in_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (fst R) (snd R) inp rest0 lo m).
  (* the returns *)
  assert (KX : forall X rc, R = (X, rc) -> - 2^31 <= rc < 2^31 -> KEPU L rest0 lo r F fc m Q rc X).
  { intros X rc ER Rrc. unfold KEPU. intros until m'. intros DI. subst Q. rewrite ER. cbn [fst snd].
    exact (dpU_epi L inp rest0 lo r F fc m LO SP16 LAY BEL IO RL DIN rc X Rrc fj y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15
             y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 m' DI). }
  (* the level change, from the front (0x1f72c) and after deflate(Z_BLOCK) (0x1f730 / 0x1f870) *)
  assert (KLV : forall lv X, 0 <= lv <= 9 -> 0 <= strategy <= 4 -> dparams_lvU lv strategy R X ->
    KATU L rest0 lo r F fc m Q ZU_DP_LV lv strategy (wz (ds_level X)) X).
  { intros lv X RL9 RS4 (RLX & RMX & E1 & E2).
    apply (dpU_lv L inp rest0 lo r F fc m HSLH LO SP16 LAY BEL IO RL DIN Q lv strategy X (fun Y => R = (Y, 0)) RL9 RS4
             RLX RMX).
    - intros NL L0 M0. exact (proj1 (E2 NL) L0 M0).
    - intros Y EY. exact (KX Y 0 EY ltac:(lia)).
    - intros EL. exact (E1 EL).
    - intros NL. exact (proj2 (E2 NL)). }
  assert (KLV2 : forall lv X, 0 <= lv <= 9 -> 0 <= strategy <= 4 -> dparams_lvU lv strategy R X ->
    0 <= ds_level X <= 9
    /\ (ds_level X = lv -> KATU2 L rest0 lo r F fc m Q 0x20150 lv strategy (wz (ds_level X)) X)
    /\ (ds_level X <> lv -> KATU2 L rest0 lo r F fc m Q 0x2000c lv strategy (wz (ds_level X)) X)).
  { intros lv X RL9 RS4 (RLX & RMX & E1 & E2). split; [exact RLX|].
    apply (dpU_lv2 L inp rest0 lo r F fc m HSLH LO SP16 LAY BEL IO RL DIN Q lv strategy X (fun Y => R = (Y, 0)) RL9 RS4
             RLX RMX).
    - intros NL L0 M0. exact (proj1 (E2 NL) L0 M0).
    - intros Y EY. exact (KX Y 0 EY ltac:(lia)).
    - intros EL. exact (E1 EL).
    - intros NL. exact (proj2 (E2 NL)). }
  apply (dpU_front L inp rest0 lo r F fc m LO SP16 LAY BEL IO RL DIN Q level strategy d t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6
           DR DOUT);
    [| exact STK| exact MI| exact HST| exact RLI| exact RSI| exact RLV| exact RSG| exact RLF| | |].
  - (* the room for the output so far *)
    constructor. destruct (dp_valid_dec level strategy) as [HV|NV].
    + destruct (PV HV) as [PFL PNF].
      destruct (dparams_flushes d (dp_level level) strategy) eqn:EF.
      * destruct (PFL eq_refl) as (PG & _ & _ & _ & _ & OLE1 & _).
        pose proof (HOLE _ _ _ _ PG) as OLE0.
        eapply Nat.le_trans; [exact OLE0|]. eapply Nat.le_trans; [exact OLE1| exact ROOM].
      * destruct (PNF eq_refl) as (_ & _ & E1 & E2). destruct (Z.eq_dec (ds_level d) (dp_level level)) as [EL|NL].
        -- rewrite (E1 EL) in ROOM. exact ROOM.
        -- destruct (E2 NL) as [_ ER]. rewrite ER in ROOM. cbn [fst] in ROOM. rewrite dparams_strmU in ROOM. exact ROOM.
    + rewrite (EBAD NV) in ROOM. exact ROOM.
  - intros NV. exact (KX d (-2) (EBAD NV) ltac:(lia)).
  - intros HV EF. destruct (PV HV) as [_ PNF]. unfold dp_valid, Z_FIXED in HV.
    exact (KLV (dp_level level) d ltac:(lia) ltac:(lia) (PNF EF)).
  - intros HV EF. destruct (PV HV) as [PFL _]. pose proof HV as HV'. unfold dp_valid, Z_FIXED in HV'.
    destruct (PFL EF) as (PG & RAI1 & RSS1 & RLA1 & RBS1 & OLE1 & RRC & EM2 & EM5 & LVP).
    apply (dpU_flush L inp rest0 lo r F fc m P HDEFL LO SP16 LAY BEL IO RL DIN Q (dp_level level) strategy
             (wz (ds_level d)) d ltac:(lia) ltac:(lia) PG).
    + cbv zeta. split; [exact RAI1|]. split; [exact RSS1|]. split; [exact RLA1|]. split; [exact RBS1|].
      split; [| exact RRC]. constructor. eapply Nat.le_trans; [exact OLE1| exact ROOM].
    + intros E. exact (KX _ _ (EM2 E) ltac:(lia)).
    + intros NE HC. exact (KX _ _ (EM5 NE HC) ltac:(lia)).
    + intros NE A0 S0. exact (KLV2 (dp_level level) _ ltac:(lia) ltac:(lia) (LVP NE A0 S0)).
Qed.
