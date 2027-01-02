(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (                  , the UBSan bridge, my gzip-header family). NEW:        's W5N/P/Zn_infl_a_head0.v
   (md5 of record in                     ) on the 1.3.1 UBSan round-trip image (ZL2W/RtImageU), the U register
   shapes (ILOOP / ILOOPh / HDQ of W5W/U/Zg_infl_a_head) and the U PATG0 (bk_ok last). inflate's HEAD arm when the
   stream's window bits are 0 (PATG0's HEAD case): the zlib header's `if (state->wbits == 0) state->wbits = len`
   taken (U                  taken,         sw), then len > 15 / len > wbits; the gzip magic at wrap 6 / 7 takes
   `if (state->wbits == 0) state->wbits = 15` (                 taken,         li / sw). Post LINV. And BAD at
   PATG0 (U PC_BAD = PC_LEAVE: no step). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_infl_pure3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_HDR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_HEAD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_a_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_a_term.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_head0_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_gz_kit.      (* CRC2's
  bytes, the U frame merge *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5W.GzUW.UCrc_kit.          (*
  crc32_stmtU, Z_CRC32 =         *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5W.GzUW.UCrc_top.          (*
  crc32_specU, crc32_null_specU *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
(*          W5W's slia back over the W5U / W5V re-definitions (see W5W/U/Zg_infl_a_head.v) *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast
    | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I |
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast
                    | k1_zsep_fast | lia
                        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.isep |
                          zsep ] ]
        | lia ].


(** Zg_infl_a_head.head_nb16 with the input facts in place of PATG *)
Lemma head_nb16_0 : forall X s c r x26 x12 ms,
  ILOOP X (mkW s c r) PC_HEAD x26 x12 ms -> ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  WRAPOK (is_wrap s) ->
  evt usegs (NBGq X s c (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (HDQ X (wz (is_wrap s)) r)) ms.
Proof.
  intros X s c r x26 x12 ms HL XO HREGS Pin Pin1 Pw.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & jf & FRM) & _ & [_ ST] & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  open_IST ST. open_isA GA. cbn [w_s] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  unfold PC_HEAD. ix_open XO. rewrite NB_top.
  zs. zs. br_false.
  do 2 zs. br_cases K.
  -
    rewrite (NB_done 8 16 s c r) by lia.
    do 3 zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPh_intro; ired; [ireg .. |]. exact HMEM.
    + unfold HDQ. hred. repeat split; ireg.
  - do 5 zs.
    eapply (head_loop 8%nat X s c r r);
      [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HDL; hred; repeat split; ireg | exact XO
      | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem0 j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM NWB :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc
      | first [exact Gwin | unfold iwin; cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; exact I]
      | first [exact ARRS | destruct ARRS as (A1 & A2 & A3 & _); split; [exact A1|]; split; [exact A2|]; split; [exact A3|];
               cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; intros NE; exfalso; apply NE; reflexivity]
      | first [exact LAY | destruct LAY as (L1 & _); split; [exact L1|];
               cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; intros NE; exfalso; apply NE; reflexivity]]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(* [N4b] like close_mem0, the frame's junk cell given by unification (CRC2 rewrote two of its bytes) *)
Local Ltac close_memE0 FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM NWB :=
  apply IMEM_intro; inorm;
  [ eexists _, _; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc
      | first [exact Gwin | unfold iwin; cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; exact I]
      | first [exact ARRS | destruct ARRS as (A1 & A2 & A3 & _); split; [exact A1|]; split; [exact A2|]; split; [exact A3|];
               cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; intros NE; exfalso; apply NE; reflexivity]
      | first [exact LAY | destruct LAY as (L1 & _); split; [exact L1|];
               cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; intros NE; exfalso; apply NE; reflexivity]]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** PATG0 across a register change that keeps put / out / left, with the header link at the new registers *)
Lemma PATG0_regs : forall X s c r r1, PATG0 X (mkW s c r) ->
  ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_left r1 = ir_left r -> (is_mode s = HEAD -> HDR0 X (mkW s c r1)) ->
  PATG0 X (mkW s c r1).
Proof.
  intros X s c r r1 (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10) E1 E2 E3 HD.
  unfold PATG0. cbn [w_s w_c w_r] in *.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [rewrite E1; exact P4|]. split; [rewrite E2, E3; exact P5|].
  split; [exact P6|]. split; [exact P7|]. split; [exact P8|].
  split. { destruct P9 as [(M & W & _)|B]; [left; split; [exact M| split; [exact W| exact (HD M)]]| right; exact B]. }
  unfold OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3. exact P10.
Qed.

(** [N4b] the zlib header at the header window 0 from         (state->head is NULL), every wrap 5..7: wrap 6 allows no
    zlib header (BAD, incorrect header check, wbits still 0); wrap 5 / 7 with the wbits := len store *)
Lemma head_zpath0 : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HEAD_Z q ms -> HDQ X (wz (is_wrap s)) r r q ->
  ix_ok X -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> 16 <= ir_bits r ->
  (BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X) ->
  evt usegs (fun ms' => IPOST X (hd_zres0 s c r) ms' /\ LINV X (wof (hd_zres0 s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HWB0 HB16 HLEN.
  unfold HDQ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (Pw & Phd & Pfl & HPUT0 & Pout0 & Pwbk & Phasw & Pws & _ & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  unfold hd_zres0. cbv zeta.
  rewrite (hd_x_spec (ir_hold r) RH64).
  clear RH Rin PL PHD HREGS.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HEAD_Z. zs. rewrite Phd. zs. br_true.
  zs. rewrite ?WLm.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 1) 0) as [W1|W1].
  { (* wrap 6 *)
    rewrite W1. do 2 zs. zs. br_true. change (0 =? 0) with true. cbn [orb].
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem0 j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
    + cbn [wof]. right; left. eapply PATG0_bad; [exact HP| reflexivity| left; exact HWB0| reflexivity ..| exact HISR| bk_keep]. }
  assert (W1' : Z.land (is_wrap s) 1 = 1).
  { destruct Pw as [E|[E|E]]; rewrite E in W1 |- *; [reflexivity| exfalso; apply W1; reflexivity| reflexivity]. }
  rewrite W1'. do 2 zs. zs. br_false. change (1 =? 0) with false. cbn [orb].
  do 12 zs. br_cases K; rewrite hd_x_clang in K by lia; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia.
  1:{
      assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = false) by (apply Z.eqb_neq; intros E0; apply (proj2 (mod31_clang _ (hd_x_range _ RH64))) in E0; lia).
      rewrite E31. cbn [negb].
      do 8 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      + cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem0 j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
      + cbn [wof]. right; left. eapply PATG0_bad; [exact HP| reflexivity| left; exact HWB0| reflexivity ..| exact HISR| bk_keep]. }
  assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (mod31_clang _ (hd_x_range _ RH64))); lia).
  rewrite E31. cbn [negb]. clear K E31.
  assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.
  do 4 zs. br_cases K.
  -
    replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
    do 13 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem0 j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
    + cbn [wof]. right; left. eapply PATG0_bad; [exact HP| reflexivity| left; exact HWB0| reflexivity ..| exact HISR| bk_keep].
  - replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].
    (* [14] pc-inflate 11-11: the 1.4 HEAD tests len > 15 first (route Z's walk); the wbits == 0 test and the store
       state->wbits = len come after it, in the len <= 15 branch *)
    rewrite ?HWB0. do 4 zs.
    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4). rewrite (EB4 _ RS4) in HLEN.
    set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *.
    try change (is_wbits (iset_wbits s (l4 + 8))) with (l4 + 8).
    br_cases K2.   (* [14] len > 15, the first test at 1.4 *)
    +
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      do 14 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. eexists _, _. unfold drop4. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem0 j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
      * cbn [wof]. right; left. eapply PATG0_bad; [exact HP| reflexivity
                                           | first [ (left; cbn [is_wbits iset_mode iset_wbits]; first [exact HWB0 | lia])
                                                   | (right; cbn [is_wbits iset_mode iset_wbits]; lia) ]   (* [14] wbits is still 0 here *)
                                           | reflexivity ..| exact HISR| bk_keep].
    + replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
      rewrite ?HWB0. cbn [Z.eqb]. try rewrite Z.ltb_irrefl. cbn [orb].
      (* [14] the wbits == 0 test (wbits is 0: the store state->wbits = len runs), then len > wbits (len = len) *)
      (* stepped to the adler32 entry, every branch decided (wbits is 0, then len <= len), as in Zg_infl_a_head *)
      let v := eval cbv in Z_ADLER32 in
      repeat (lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) =>
                tryif constr_eq pc (wz v) then fail else (rewrite ?HWB0; first [zs | br_true | br_false]) end).
      try change (is_wbits (iset_wbits s (l4 + 8))) with (l4 + 8) in *.
      remember (wz (bv_unsigned (ix_sp X) + -256)) as spw eqn:Espw.
      assert (ESP : bv_unsigned spw = bv_unsigned (ix_sp X) + -256) by (rewrite Espw; apply unsigned_lit; lia).
      call (adler32_null_spec (ix_lo X)).
      1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
      1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. unfold ADLER32_FRAME. lia. }
      lazymatch goal with H : stk usegs _ _ (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK end.
      subst spw.
      do 4 zs. zs. br_cases K3.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (fdict_clang _ RH64); exact K3). cbn [negb].
        do 11 zs.
        itr_groups MUf WMf. rewrite dmax_clang in GA by lia.
        apply evt_done. split.
        -- cbn [IPOST]. eexists _, _. unfold hd_ok_s, r00, iadler32_init. eapply ILOOP_intro; ired; [ireg .. |].
           close_mem0 j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
        -- cbn [wof]. left. unfold hd_ok_s, r00. eapply PATG_of_PATG0; [exact HP| reflexivity| exact (HLEN ltac:(lia))| reflexivity| reflexivity
                                                                     | unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..| exact HISR| bk_keep].
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false by (symmetry; apply Z.eqb_neq; intros E0; apply (fdict_clang _ RH64) in E0; lia). cbn [negb].
        do 12 zs.
        itr_groups MUf WMf. rewrite dmax_clang in GA by lia.
        apply evt_done. split.
        -- cbn [IPOST]. eexists _, _. unfold hd_ok_s, r00, iadler32_init. eapply ILOOP_intro; ired; [ireg .. |].
           close_mem0 j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
        -- cbn [wof]. left. unfold hd_ok_s, r00. eapply PATG_of_PATG0; [exact HP| reflexivity| exact (HLEN ltac:(lia))| reflexivity| reflexivity
                                                                     | unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| |exact HISR| bk_keep].
           ired. rewrite HPUT0. reflexivity.
Qed.

(** [N4b] HEAD's gzip branch at the header window 0 (       ..: lw wbits, bnez not taken, li 15 / sw = the store
    `state->wbits = 15`, then Zg_infl_a_head.head_gz's walk: crc32(0, Z_NULL, 0), CRC2 of the magic at sp + 148, INITBITS,
    mode := FLAGS). Post PATGz at window bits 15, the call's (ix_wb X = 15 by PATG0's HDR0). Needs the U crc32 contract. *)
Lemma head_gz0 : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HEAD_G q ms -> HDQ X (wz (is_wrap s)) r r q ->
  ix_ok X -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> (is_wrap s = 6 \/ is_wrap s = 7) ->
  ir_hold r = 35615 -> ix_wb X = 15 -> 16 <= ir_bits r ->
  evt usegs (fun ms' => IPOST X (ARun tt (mkW (iset_mode (hd_gz_s (iset_wbits s 15) (ir_hold r)) FLAGS) c (r00 r))) ms'
                        /\ PATGz X (mkW (iset_mode (hd_gz_s (iset_wbits s 15) (ir_hold r)) FLAGS) c (r00 r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HWB0 HW67 HH HX15 HB16.
  unfold HDQ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (Pw & Phd & Pfl & HPUT0 & Pout0 & Pwbk & Phasw & Pws & _ & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (ECK : icrc32_upd icrc32_init [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] = 4142483145) by (rewrite HH; vm_compute; reflexivity).
  clear RH Rin PL PHD HREGS.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HEAD_G. zs. rewrite ?HWB0. zs. br_false.   (* [N4b] wbits == 0 *)
  zs. zs.   (* [N4b] state->wbits = 15 *)
  do 3 zs. zs.                          (* li a0..a2 0; jal crc32 *)
  remember (wz (bv_unsigned (ix_sp X) + -256)) as spw eqn:Espw.
  assert (ESP : bv_unsigned spw = bv_unsigned (ix_sp X) + -256) by (rewrite Espw; apply unsigned_lit; lia).
  call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.GzUW.UCrc_top.crc32_null_specU 0 0
    (ix_lo X)).
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  lazymatch goal with H : stk usegs _ _ (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK end.
  subst spw.
  zs. zs.
  zs. change (le1 (wz 31)) with (le1 (zxb (Z_to_bv 8 31))). mem_after_store.
  zs. zs.
  zs. br_true.
  zs. zs. change (le1 (wz 139)) with (le1 (zxb (Z_to_bv 8 139))). mem_after_store.
  zs. zs. zs.
  assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
  rewrite ?E256.
  rd_sub FRM 148%nat 0%nat 1%nat. rename RD into RD0. rd_sub FRM 149%nat 0%nat 1%nat. rename RD into RD1.
  pose proof (bytes_at_rd2 _ (bv_unsigned (ix_sp X) + -256) 148 _ _ ltac:(lia) ltac:(lia) RD0 RD1) as BY. rewrite ?E256.
  replace (bv_unsigned (ix_sp X) + -256 + 148) with (bv_unsigned (ix_sp X) + -108) in BY by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut;
    [ eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.GzUW.UCrc_top.crc32_specU with (d
      := [Z_to_bv 8 31; Z_to_bv 8 139]);
        [lia| lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| exact BY
        | eassumption| rewrite E256; exact STK| rewrite E256; lia| rewrite E256; lia| right; rewrite E256; lia]
    | cbv beta; unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_adler32_iface.adler32_postS; rewrite
      ?E256; post_call usegs mm ] end.
  try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
  lazymatch goal with |- context [crc32_upd 0 ?l] => replace (crc32_upd 0 l) with 4142483145 by (vm_compute; reflexivity) end.
  do 14 zs.
  frame_merge4u FRM.
  itr_groups MUf WMf.
  apply evt_done. split.
  + cbn [IPOST]. eexists _, _. unfold hd_gz_s, r00. eapply ILOOP_intro; ired; [ireg .. |].
    rewrite ECK. close_memE0 FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
  + cbn [wof]. unfold PATGz, OBYT, hd_gz_s, r00. ired. rewrite ECK.
    split; [exact HW67|]. split; [rewrite HX15; reflexivity|]. split; [exact Phd|].
    split; [left; unfold FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [lia|].
    split; [exact HPUT0|]. split; [lia|].
    split; [intros NE; exfalso; exact (NE Pwbk)|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact HISR|]. split; [| split; [intros _; left; reflexivity| generalize PBK; bk_keep]].   (* FLAGS with no bits *)
    split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [reflexivity| exact PHW].
Qed.

(** [N4b] HEAD past its NEEDBITS at the header window 0, every wrap 5..7 (       ..       ), as
    Zg_infl_a_head.head_core: with wrap & 2 and the gzip magic, head_gz0 (PATGz at 15), else head_zpath0. The header
    link HDRe is PATG0's HDR0 at these registers (Zn_head0_pure.hd_len0) *)
Lemma head_core0 : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HEAD_J q ms -> HDQ X (wz (is_wrap s)) r r q ->
  ix_ok X -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> 16 <= ir_bits r ->
  (if negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r =? 35615) then 15
   else if BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <=? 15 then BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 else 15) = ix_wb X ->
  evt usegs (fun ms' => IPOST X (hd_res0 s c r) ms' /\ LINV X (wof (hd_res0 s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HWB0 HB16 HDRe.
  unfold HDQ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (Pw & _). cbn [w_s] in Pw.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  pose proof (REGS_hold64 c r HREGS) as RH64.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred.
  unfold hd_res0. unfold PC_HEAD_J.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 2) 0) as [W2|W2].
  - (* wrap 5: no gzip header *)
    cbn [negb andb] in HDRe.
    assert (HLEN : BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X)
      by (intros Hle; rewrite (proj2 (Z.leb_le _ _) Hle) in HDRe; exact HDRe).
    cbn [negb andb].
    zs. rewrite ?WLm, W2. zs. br_true.
    eapply evt_mono.
    + eapply (head_zpath0 X s c r);
        [eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HDQ; hred; repeat split; ireg
        | exact XO | exact HREGS | exact HP | exact HM | exact HWB0 | exact HB16 | exact HLEN].
    + intros ms' (H1 & H2). split; [exact H1| exact H2].
  - (* wrap 6 / 7 *)
    assert (W2' : Z.land (is_wrap s) 2 = 2).
    { destruct Pw as [E|[E|E]]; rewrite E in W2 |- *; [exfalso; apply W2; reflexivity| reflexivity| reflexivity]. }
    assert (W67 : is_wrap s = 6 \/ is_wrap s = 7).
    { destruct Pw as [E|[E|E]]; [rewrite E in W2'; discriminate W2'| left; exact E| right; exact E]. }
    cbn [negb andb].
    zs. rewrite ?WLm, W2'. zs. br_false. do 3 zs. br_cases KM.
    + (* not the magic: the zlib path *)
      rewrite (proj2 (Z.eqb_neq _ _) KM) in HDRe. cbn [negb andb] in HDRe.
      assert (HLEN : BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X)
        by (intros Hle; rewrite (proj2 (Z.leb_le _ _) Hle) in HDRe; exact HDRe).
      replace (ir_hold r =? 35615) with false by (symmetry; apply Z.eqb_neq; exact KM).
      eapply evt_mono.
      * eapply (head_zpath0 X s c r);
          [eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HDQ; hred; repeat split; ireg
          | exact XO | exact HREGS | exact HP | exact HM | exact HWB0 | exact HB16 | exact HLEN].
      * intros ms' (H1 & H2). split; [exact H1| exact H2].
    + (* the gzip magic 1f 8b *)
      rewrite (proj2 (Z.eqb_eq _ _) KM) in HDRe. cbn [negb andb] in HDRe.
      assert (HX15 : ix_wb X = 15) by (symmetry; exact HDRe).
      replace (ir_hold r =? 35615) with true by (symmetry; apply Z.eqb_eq; exact KM).
      eapply evt_mono.
      * eapply (head_gz0 X s c r);
          [eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HDQ; hred; repeat split; ireg
          | exact XO | exact HREGS | exact HP | exact HM | exact HWB0 | exact W67 | exact KM | exact HX15 | exact HB16].
      * intros ms' (H1 & H2). split; [exact H1| right; right; exact H2].
Qed.

(** the HEAD arm at PATG0 (the header window 0), with arm_stmtg's shape and LINV's post ([N4b] every wrap 5..7) *)
Lemma arm_HEAD0_ok : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_HEAD (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG0 X w -> is_mode (w_s w) = HEAD ->
  evt usegs (fun ms' => IPOST X (arm_HEAD ivar_ref w) ms' /\ LINV X (wof (arm_HEAD ivar_ref w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Phd & Pfl & Pput & Pout0 & Pwbk & Phasw & Pws & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POB & PBK). cbn [w_s w_c w_r] in *.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct P9 as [(_ & HWB0 & HDR)|(EB & _)].
  2:{ exfalso. rewrite HM in EB. unfold HEAD, BAD in EB. lia. }
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF. destruct HWF as [HOUT HPUT0].
  rewrite (arm_HEAD_eq0 s c r HWB0).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  eapply evt_cut; [exact (head_nb16_0 X s c r _ x12 ms HL XO HREGS Pin Pin1 Pw)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof]. right; left.
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & HB1 & HH1).
      destruct (pulled_eqs _ _ HPL) as (E1 & E2 & _ & E4 & _).
      eapply PATG0_regs; [exact HP| assumption..|]. intros _.
      unfold HDR0. rewrite NB_top, NB_dry by lia. exact I. }
  rewrite EN.
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & HB16 & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  (* the header link at the pulled registers: hd_len0 reads the model's NEEDBITS, which is r1 *)
  unfold HDR0, hd_len0 in HDR. rewrite EN in HDR. cbv beta iota zeta in HDR.
  assert (HDR1 : HDR0 X (mkW s c r1)).
  { assert (EN1 : NEEDBITS 16 (mkW s c r1) = ARun tt (mkW s c r1)) by (rewrite NB_top; apply NB_done; lia).
    unfold HDR0, hd_len0. rewrite EN1. exact HDR. }
  destruct (pulled_eqs _ _ HPL) as (E1 & E2 & _ & E4 & _).
  assert (HP1 : PATG0 X (mkW s c r1)) by (eapply PATG0_regs; [exact HP| assumption..| intros _; exact HDR1]).
  assert (HQ1 : HDQ X (wz (is_wrap s)) r1 r1 q1) by (unfold HDQ in *; rewrite E1; exact HQ).
  exact (head_core0 X s c r1 q1 ms1 HJ HQ1 XO HREGS1 HP1 HM HWB0 HB16 HDR).   (* [N4b] the whole link *)
Qed.

(** BAD at PATG0: Zg_infl_a_term.arm_BAD_ok's walk (U PC_BAD is PC_LEAVE: no step) *)
Lemma arm_BAD0_ok : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_BAD (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG0 X w -> is_mode (w_s w) = BAD ->
  evt usegs (fun ms' => IPOST X (arm_BAD w) ms' /\ LINV X (wof (arm_BAD w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM. rewrite arm_BAD_eq.
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  apply evt_done. split.
  2:{ cbn [wof]. right; left. eapply PATG0_regs; [exact HP| reflexivity| reflexivity| reflexivity|].
      intros M. exfalso. rewrite HM in M. unfold HEAD, BAD in M. lia. }
  cbn [IPOST]. eapply ILEAVE_intro; ired; try ireg.
  eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.
