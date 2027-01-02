(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_cnt.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_cnt.v,
  source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_itab_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.Inftrees ubsan_halts.Z.ItableModel ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_itab_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dkit.slia_P_Z_dkit. (* slia pin (        applier):
  winner P/Z_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Record ITCM (X : itxA) (loc ofsc : list cell) (cnt wk tb : arr) (m : mem) : Prop := mkITCM {
  cm_loc : rw_cells asegs m (tx_spa X + 8) loc;
  cm_ofs : rw_cells asegs m (tx_Fr X + 98) ofsc;
  cm_cnt : u8arr asegs m (tx_Fr X + 32) (u16s (av16 cnt 16));
  cm_work : u8arr asegs m (il_As (tx_L X) + 808) (u16s (av16 wk 288));
  cm_codes : u32arr asegs m (il_As (tx_L X) + 1384) (av32 tb 1444);
  cm_lens : u8arr asegs m (il_As (tx_L X) + 168) (u16s (av16 (tx_lens X) 320));
  cm_zc : zsh asegs m (tx_Fr X + 32) 4;
  cm_zo : zsh asegs m (tx_Fr X + 96) 4;
  cm_mi : mem_inv asegs m;
  cm_mu : munch (tx_W1 X) (tx_m0 X) m;
  cm_wm : wmono asegs (tx_m0 X) m }.

Lemma shl1 : forall x, x ≪ 1 = 2 * x.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Section CNT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Definition cnt_regs (X : itxA) (k : Z) (x1 x5 x6 x7 x11 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) (wz (tx_lensA X + 2 * k)) x11 (wz (tx_codes X - k))
      (wz (tx_lensA X + 2 * k)) x14 x15 x16 x17 (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X))
      (wz (tx_Fr X + 32)) (wz (ity_code (tx_ty X))) (wz (tx_codes X)) (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31.

Definition cnt_post (X : itxA) (loc ofsc : list cell) (wk tb : arr) (x1 x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) : machine_state -> Prop :=
  fun ms' => exists x11 x14 m',
    ms' = MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) (wz (tx_lensA X + 2 * tx_codes X)) x11 (wz 0)
                 (wz (tx_lensA X + 2 * tx_codes X)) x14 x15 x16 x17 (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X))
                 (wz (tx_Fr X + 32)) (wz (ity_code (tx_ty X))) (wz (tx_codes X)) (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
             (tx_F X) (wz PC_IT_MAX0) (tx_fc X) None m' (seg_rom asegs)
    /\ ITCM X loc ofsc (itm_count_k (tx_lens X) (tx_lofs X) (tx_codes X)) wk tb m'.

Lemma itab_count_loop : forall n X loc ofsc cnt wk tb m (k : Z) (x1 x5 x6 x7 x11 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  ITCM X loc ofsc cnt wk tb m -> cnt = itm_count_k (tx_lens X) (tx_lofs X) k ->
  Z.of_nat (cells_size loc) = 88 -> Z.of_nat (cells_size ofsc) = 30 ->
  itx_okA X -> itx_rtA RT Σ X -> ty16 (tx_lens X) -> (forall i, 0 <= i < tx_codes X -> arr_get (tx_lens X) (tx_lofs X + i) <= 15) ->
  0 <= k < tx_codes X -> tx_codes X - k <= Z.of_nat n -> arr_len wk = 288 -> arr_len tb = 1444 ->
  evt asegs (cnt_post X loc ofsc wk tb x1 x5 x6 x7 x15 x16 x17 x28 x29 x30 x31)
    (MS (cnt_regs X k x1 x5 x6 x7 x11 x14 x15 x16 x17 x28 x29 x30 x31) (tx_F X) (wz PC_IT_CNT) (tx_fc X) None m (seg_rom asegs)).
Proof using AF.
  induction n as [|n IH]; intros until x31; intros CM Ec SZ SZO XO XR TYL L15 Rk Rn LW LT; [lia|].
  pose proof XO as XO'. destruct XO as [XSPA XLO XFR XAS _ XSH XSF XSEPH XSA XCO ARRS LAY]. unfold cnt_regs.
  destruct CM as [LOC OFSC CNT Gw Gc Gl ZC ZO MI MU WM]. unfold tx_W1 in MU. itx_am AF XR.
  pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w.
  pose proof (av32_zlength tb 1444 ltac:(lia)) as L32. pose proof (av16_zlength (tx_lens X) 320 ltac:(lia)) as L16l.
  assert (ELA : tx_lensA X = il_As (tx_L X) + 168 + 2 * tx_lofs X) by reflexivity.
  assert (RLA : 0 < tx_lensA X /\ tx_lensA X + 2 * tx_codes X < 2 ^ 47) by (unfold tx_lensA; lia).
  assert (LC : arr_len cnt = 16) by (rewrite Ec; apply itm_count_k_len).
  assert (TYC : ty16 cnt) by (intros i; rewrite Ec; apply itm_count_k_range).
  pose proof (L15 k ltac:(lia)) as Rl. pose proof (TYL (tx_lofs X + k)) as Rl0. set (len := arr_get (tx_lens X) (tx_lofs X + k)) in *.
  pose proof (TYC len) as Rc. set (c := arr_get cnt len) in *.
  unfold PC_IT_CNT.

  zs. zs. zs. zs. if_false.

  pose proof (u16arr_read asegs _ (il_As (tx_L X) + 168) (av16 (tx_lens X) 320) (tx_lofs X + k) _ (wa (tx_lensA X + 2 * k)) Gl
                (av16_nth (tx_lens X) 320 (tx_lofs X + k) ltac:(lia)) ltac:(lia) ltac:(unfold tx_lensA; f_equal; lia)) as RD.
  zs. rewrite zx16_small by lia. clear RD. fold len.
  zs. rewrite (shl1 len). zs.

  zs. zs. zs. zs. if_false.

  pose proof (u16arr_read asegs _ (tx_Fr X + 32) (av16 cnt 16) len (wz c) (wa (tx_Fr X + 32 + 2 * len)) CNT (av16_nth cnt 16 len ltac:(lia)) ltac:(lia) eq_refl) as RD.
  zs. clear RD. zs. zs. zs.
  pose proof (u16arr_store_ok asegs _ (tx_Fr X + 32) (av16 cnt 16) len (wa (tx_Fr X + 32 + 2 * len)) CNT ltac:(rewrite av16_length; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      pose proof (av16_write asegs m0 (tx_Fr X + 32) cnt 16 len w (wrap16 (c + 1)) CNT ltac:(lia) ltac:(lia) ltac:(rewrite le2_swrap16_add by lia; reflexivity)) as CNT';
      unfold u16arr in CNT'; clear CNT; store_done; try clear SOK; rename CNT' into CNT
  end.
  pose proof (av16_zlength (arr_set cnt len (wrap16 (c + 1))) 16 ltac:(lia)) as L16c'.
  assert (Ec' : arr_set cnt len (wrap16 (c + 1)) = itm_count_k (tx_lens X) (tx_lofs X) (k + 1)).
  { rewrite itm_count_k_step by lia. cbv zeta. rewrite <- Ec. reflexivity. }
  zs. zs. br_cases K.
  -
    replace (tx_lensA X + 2 * k + 2) with (tx_lensA X + 2 * (k + 1)) by lia.
    replace (tx_codes X - k + -1) with (tx_codes X - (k + 1)) by lia.
    eapply (IH X loc ofsc _ wk tb _ (k + 1)); [| exact Ec'| exact SZ| exact SZO| exact XO'| exact XR| exact TYL| exact L15| lia| lia| exact LW| exact LT].
    split; first [assumption | unfold tx_W1; assumption].
  -
    zs. apply evt_done. unfold cnt_post, PC_IT_MAX0, cnt_regs. do 3 eexists.
    replace (tx_lensA X + 2 * k + 2) with (tx_lensA X + 2 * tx_codes X) by lia.
    replace (tx_codes X - k + -1) with 0 by lia. split; [reflexivity|].
    replace (tx_codes X) with (k + 1) by lia. rewrite <- Ec'. split; first [assumption | unfold tx_W1; assumption].
Qed.
End CNT.
