(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 12 lemmas that no proof uses are taken out, and so is what is left of the
   section Phases. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_ikit Zh_kit Z_infl_iface Z_itab_kit Z_itab_defs Z_itab_pure Z_itab_ldefs Z_itab_exit
     Z_itab_offs Z_itab_sort Z_itab_init Z_itab_kraft Z_itab_max Z_itab_nosym Z_itab_lx.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inftrees ItableModel ItableModel2 ItableModel3 RefInflateSafeTY.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].


Record ITCM (X : itx) (low ofsc : list cell) (cnt wk tb : arr) (m : mem) : Prop := mkITCM {
  cm_low : rw_cells psegs m (bv_unsigned (tx_sp X) + -192) low;
  cm_ofs : rw_cells psegs m (bv_unsigned (tx_sp X) + -166) ofsc;
  cm_cnt : u8arr psegs m (bv_unsigned (tx_sp X) + -136) (u16s (av16 cnt 16));
  cm_sav : rw_cells psegs m (bv_unsigned (tx_sp X) + -104) (it_saved X);
  cm_stk : stk psegs m (tx_lo X) (bv_unsigned (tx_sp X) + -192);
  cm_work : u8arr psegs m (il_As (tx_L X) + 808) (u16s (av16 wk 288));
  cm_codes : u32arr psegs m (il_As (tx_L X) + 1384) (av32 tb 1444);
  cm_lens : u8arr psegs m (il_As (tx_L X) + 168) (u16s (av16 (tx_lens X) 320));
  cm_mi : mem_inv psegs m;
  cm_mu : munch (tx_W1 X) (tx_m0 X) m;
  cm_wm : wmono psegs (tx_m0 X) m }.

Definition low_shape (low : list cell) : Prop := exists j1 ja jb j2, low = [CB 8 j1; CB 8 ja; CB 8 jb; CB 2 j2].
Definition ofs_shape (ofsc : list cell) : Prop :=
  exists o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15, ofsc = ofs_junk o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15.

Definition cnt_post (X : itx) (low ofsc : list cell) (wk tb : arr) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    : machine_state -> Prop :=
  fun ms' => exists x6 x7 m',
    ms' = MS (mkR x1 (wz (bv_unsigned (tx_sp X) + -192)) (tx_gp X) (tx_tp X) (wz (tx_lensA X + 2 * tx_codes X)) x6 x7 x8 x9 (wz (ity_code (tx_ty X)))
                 (wz (tx_lensA X)) (wz (tx_codes X)) (wz (il_As (tx_L X) + 160)) (wz (tx_bitsA X)) (wz (il_As (tx_L X) + 808))
                 (wz (tx_lensA X + 2 * tx_codes X)) (wz (bv_unsigned (tx_sp X) + -136))
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) (tx_F X) (wz PC_IT_CNTX) (tx_fc X) None m' (seg_rom psegs)
    /\ ITCM X low ofsc (itm_count_k (tx_lens X) (tx_lofs X) (tx_codes X)) wk tb m'.

Lemma itab_count_loop : forall n X low ofsc cnt wk tb m (k : Z) (x1 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ITCM X low ofsc cnt wk tb m -> cnt = itm_count_k (tx_lens X) (tx_lofs X) k ->
  Z.of_nat (cells_size low) = 26 -> Z.of_nat (cells_size ofsc) = 30 ->
  itx_ok X -> ty16 (tx_lens X) -> (forall i, 0 <= i < tx_codes X -> arr_get (tx_lens X) (tx_lofs X + i) <= 15) ->
  0 <= k < tx_codes X -> tx_codes X - k <= Z.of_nat n -> arr_len wk = 288 -> arr_len tb = 1444 ->
  evt psegs (cnt_post X low ofsc wk tb x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
    (MS (mkR x1 (wz (bv_unsigned (tx_sp X) + -192)) (tx_gp X) (tx_tp X) (wz (tx_lensA X + 2 * k)) x6 x7 x8 x9 (wz (ity_code (tx_ty X)))
             (wz (tx_lensA X)) (wz (tx_codes X)) (wz (il_As (tx_L X) + 160)) (wz (tx_bitsA X)) (wz (il_As (tx_L X) + 808))
             (wz (tx_lensA X + 2 * tx_codes X)) (wz (bv_unsigned (tx_sp X) + -136))
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) (tx_F X) (wz PC_IT_CNT) (tx_fc X) None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros until x31; intros CM Ec SZ SZO XO TYL L15 Rk Rn LW LT; [lia|].
  pose proof XO as XO'. destruct XO as [XLO XAS XWIN XCO ARRS LAY]; unfold Z_ITABLE_STACK in XLO.
  destruct CM as [LOW OFSC CNT SAV ST Gw Gc Gl MI MU WM]. unfold tx_W1 in MU. pose proof (it_saved_bound _ m SAV) as BSP.
  pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w.
  pose proof (av32_zlength tb 1444 ltac:(lia)) as L32. pose proof (av16_zlength (tx_lens X) 320 ltac:(lia)) as L16l.
  assert (RLA : 0 < tx_lensA X /\ tx_lensA X + 2 * tx_codes X < 2 ^ 62) by (unfold tx_lensA; lia).
  assert (LC : arr_len cnt = 16) by (rewrite Ec; apply itm_count_k_len).
  assert (TYC : ty16 cnt) by (intros i; rewrite Ec; apply itm_count_k_range).
  pose proof (L15 k ltac:(lia)) as Rl. pose proof (TYL (tx_lofs X + k)) as Rl0. set (len := arr_get (tx_lens X) (tx_lofs X + k)) in *.
  pose proof (TYC len) as Rc. set (c := arr_get cnt len) in *.
  unfold PC_IT_CNT.
  pose proof (u16arr_read psegs _ (il_As (tx_L X) + 168) (av16 (tx_lens X) 320) (tx_lofs X + k) _ (wa (tx_lensA X + 2 * k)) Gl
                (av16_nth (tx_lens X) 320 (tx_lofs X + k) ltac:(lia)) ltac:(lia) ltac:(unfold tx_lensA; f_equal; lia)) as RD.
  zs. rewrite zx16_small by lia. clear RD. fold len.
  zs. zs. zs.
  pose proof (u16arr_read psegs _ (bv_unsigned (tx_sp X) + -136) (av16 cnt 16) len (wz c) (wa (bv_unsigned (tx_sp X) + -136 + 2 * len)) CNT (av16_nth cnt 16 len ltac:(lia)) ltac:(lia) eq_refl) as RD.
  zs. clear RD. zs. rewrite (shl1 len).
  st16 CNT cnt 16 (bv_unsigned (tx_sp X) + -136) len (wrap16 (c + 1)) ltac:(rewrite le2_swrap16_add by lia; reflexivity).
  assert (Ec' : arr_set cnt len (wrap16 (c + 1)) = itm_count_k (tx_lens X) (tx_lofs X) (k + 1)).
  { rewrite itm_count_k_step by lia. cbv zeta. rewrite <- Ec. reflexivity. }
  zs. br_cases K.
  -
    replace (tx_lensA X + 2 * k + 2) with (tx_lensA X + 2 * (k + 1)) by lia.
    eapply (IH X low ofsc _ wk tb _ (k + 1)); [| exact Ec'| exact SZ| exact SZO| exact XO'| exact TYL| exact L15| lia| lia| exact LW| exact LT].
    split; assumption.
  -
    apply evt_done. unfold cnt_post, PC_IT_CNTX. do 3 eexists.
    replace (tx_lensA X + 2 * k + 2) with (tx_lensA X + 2 * tx_codes X) by lia. split; [reflexivity|].
    replace (tx_codes X) with (k + 1) by lia. rewrite <- Ec'. split; assumption.
Qed.
