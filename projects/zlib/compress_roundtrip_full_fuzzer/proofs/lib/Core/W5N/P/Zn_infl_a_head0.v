(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N4 part 2: the header window 0). NEW. inflate's HEAD arm when the stream's window bits are
   0 (PATG0's HEAD case): the zlib header's wbits := len, then the check len > 15 (Zn_head0_pure.arm_HEAD_eq0). The walk
   is Zg_infl_a_head.head_core's with the machine's `if (state->wbits == 0) state->wbits = len` taken (the store).
   The post is LINV: PATG at the header's len (= ix_wb X by PATG0's HDR0), or PATG0 (BAD, or too little input).
   Also BAD at PATG0 (a failed header with wbits 0 or the header's 16..23): Zg_infl_a_term.arm_BAD_ok's walk.
   [N4b] (                  , inflateInit2_ windowBits 16 / 32): every wrap 5..7, as Zg_infl_a_head.head_core: wrap 6
   without the gzip magic is BAD (head_zpath0), and the gzip magic at wrap 6 / 7 takes the machine's
   `if (state->wbits == 0) state->wbits = 15` (head_gz0, Zg_infl_a_head.head_gz with the store), post PATGz at 15. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_infl_pure3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zh_kit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zg_infl_a_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zg_infl_a_term.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zn_head0_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_crc_kit.   (* [N4b]
  crc32_callK *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_gz_kit.   (* [N4b] CRC2
  bytes, the frame merge *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2C.Crc32Null
  ubsan_halts.ZL2C.Crc32Iface.   (* [N4b] crc32_null_spec, crc32_postS *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [N4b] as Zg_infl_a_head: ZL2C's crc32 walk sets this flag false globally; the proofs here were built with it true *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

(** Zg_infl_a_head.head_nb16 with the input facts in place of PATG *)
Lemma head_nb16_0 : forall X s c r q v12 ms,
  ILOOPg X (mkW s c r) PC_HEAD_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc12 q = v12 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  evt psegs (NBG X s c (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (fun r1 q1 => sc12 q1 = v12
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v12 ms HL E26 E12 XO HREGS Pin Pin1.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26 v12.
  pose proof HMEM as ((jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_HEAD_NB. ix_open XO. rewrite NB_top.
  do 2 zs. br_cases K.
  -
    rewrite (NB_done 8 16 s c r) by lia.
    zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPg_intro; ired; [ireg .. |]. exact HMEM.
    + cbn [sc12 sc26 sc27]. repeat split; reflexivity.
  - zs.
    eapply (head_loop 8%nat X s c r (mkSC x5 x6 x7 x8 x12 (wz (ir_bits r)) x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [ eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO
      | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM NWB :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc
                                                          | first [exact Gwin | unfold iwin; cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; exact I]
                                                          | first [exact ARRS | destruct ARRS as (A1 & A2 & A3 & _); split; [exact A1|]; split; [exact A2|]; split; [exact A3|]; cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; intros NE; exfalso; apply NE; reflexivity] | first [exact LAY | destruct LAY as (L1 & _); split; [exact L1|]; cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; intros NE; exfalso; apply NE; reflexivity]]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(* [N4b] like close_mem, the frame's junk cell given by unification (CRC2 rewrote two of its bytes) *)
Local Ltac close_memE0 FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM NWB :=
  apply IMEM_intro; inorm;
  [ eexists; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc
                                                          | first [exact Gwin | unfold iwin; cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; exact I]
                                                          | first [exact ARRS | destruct ARRS as (A1 & A2 & A3 & _); split; [exact A1|]; split; [exact A2|]; split; [exact A3|]; cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; intros NE; exfalso; apply NE; reflexivity] | first [exact LAY | destruct LAY as (L1 & _); split; [exact L1|]; cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax]; rewrite NWB; intros NE; exfalso; apply NE; reflexivity]]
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

(** [N4b] the zlib header at the header window 0 from rt292         (state->head is NULL), every wrap 5..7: wrap 6
    allows no zlib header (BAD, incorrect header check, wbits still 0); wrap 5 / 7 the N4 walk (was head_core0 at wrap 5) *)
Lemma head_zpath0 : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HEAD_Z q ms -> sc12 q = wz (is_wrap s) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> 16 <= ir_bits r ->
  (BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X) ->
  evt psegs (fun ms' => IPOST X (hd_zres0 s c r) ms' /\ LINV X (wof (hd_zres0 s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E12 E26 E27 XO HREGS HP HM HWB0 HB16 HLEN.
  pose proof HP as (Pw & Phd & Pfl & HPUT0 & Pout0 & Pwbk & Phasw & Pws & _ & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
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
  iarm_openg HL. subst x12 x26 x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HEAD_Z. zs. rewrite Phd. zs. br_true. zs. rewrite ?WLm.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 1) 0) as [W1|W1].
  { (* wrap 6 *)
    rewrite W1. zs. br_true. change (0 =? 0) with true. cbn [orb].
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
    + cbn [wof]. right; left. eapply PATG0_bad; [exact HP| reflexivity| left; exact HWB0| reflexivity ..| exact HISR]. }
  assert (W1' : Z.land (is_wrap s) 1 = 1).
  { destruct Pw as [E|[E|E]]; rewrite E in W1 |- *; [reflexivity| exfalso; apply W1; reflexivity| reflexivity]. }
  rewrite W1'. zs. br_false. change (1 =? 0) with false. cbn [orb].
  do 12 zs. br_cases K; rewrite hd_x_clang in K by lia; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia.
  2:{
      assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = false) by (apply Z.eqb_neq; intros E0; apply (proj2 (mod31_clang _ (hd_x_range _ RH64))) in E0; lia).
      rewrite E31. cbn [negb].
      do 8 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
      + cbn [wof]. right; left. eapply PATG0_bad; [exact HP| reflexivity| left; exact HWB0| reflexivity ..| exact HISR]. }
  assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (mod31_clang _ (hd_x_range _ RH64))); exact K).
  rewrite E31. cbn [negb]. clear K E31.
  assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.
  do 4 zs. br_cases K.
  -
    replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
    do 14 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
    + cbn [wof]. right; left. eapply PATG0_bad; [exact HP| reflexivity| left; exact HWB0| reflexivity ..| exact HISR].
  - replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].
    (* [14] zlib 1.4 (rt14        ..       ): the window-size check comes FIRST: bltu at         (len > 15, BAD with
       wbits still 0); then lw wbits, addi len, beqz wbits (taken at wbits 0) to        , bnez wbits (not taken), the
       store sw wbits := len, then dmax / flags (       ..       ) and the adler32 call at         *)
    zs.
    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4). rewrite (EB4 _ RS4) in HLEN.
    set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *.
    repeat (tryif br_cases K2 then fail else zs). br_cases K2.   (* [14] step to the len > 15 branch (            ) *)
    +
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      do 16 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. eexists. unfold drop4. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
      * cbn [wof]. right; left. eapply PATG0_bad; [exact HP| reflexivity| left; exact HWB0   (* [14] wbits stays 0 *)
                                           | reflexivity ..| exact HISR].
    + replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
      (* [14] bltu (not taken), lw wbits, addi len; beqz wbits taken; bnez wbits not taken; the store; 7 to the call *)
      zs. zs. zs. rewrite ?HWB0. br_true. zs. br_false. zs. zs.
      do 7 zs.
      call (adler32_null_spec).
      1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
      do 5 zs. zs. br_cases K3.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (fdict_clang _ RH64); exact K3). cbn [negb].
        do 14 zs.
        itr_groups MUf WMf. rewrite dmax_clang in GA by lia.
        apply evt_done. split.
        -- cbn [IPOST]. eexists. unfold hd_ok_s, r00, iadler32_init. eapply ILOOP_intro; ired; [ireg .. |].
           close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
        -- cbn [wof]. left. unfold hd_ok_s, r00. eapply PATG_of_PATG0; [exact HP| reflexivity| exact (HLEN ltac:(lia))| reflexivity| reflexivity
                                                                     | unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact HISR.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false by (symmetry; apply Z.eqb_neq; intros E0; apply (fdict_clang _ RH64) in E0; lia). cbn [negb].
        do 15 zs.
        itr_groups MUf WMf. rewrite dmax_clang in GA by lia.
        apply evt_done. split.
        -- cbn [IPOST]. eexists. unfold hd_ok_s, r00, iadler32_init. eapply ILOOP_intro; ired; [ireg .. |].
           close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
        -- cbn [wof]. left. unfold hd_ok_s, r00. eapply PATG_of_PATG0; [exact HP| reflexivity| exact (HLEN ltac:(lia))| reflexivity| reflexivity
                                                                     | unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| |exact HISR].
           ired. rewrite HPUT0. reflexivity.
Qed.

(** [N4b] HEAD's gzip branch at the header window 0 (rt292        ..       , then         to the dispatch): the
    machine's `if (state->wbits == 0) state->wbits = 15` (       ..       ) is taken, then Zg_infl_a_head.head_gz's
    walk: check := crc32(0, Z_NULL, 0), CRC2 of the magic, INITBITS, mode := FLAGS. The post is PATGz at window bits 15,
    the call's (ix_wb X = 15 by PATG0's HDR0) *)
Lemma head_gz0 : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HEAD_G q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> (is_wrap s = 6 \/ is_wrap s = 7) ->
  ir_hold r = 35615 -> ix_wb X = 15 -> 16 <= ir_bits r ->
  evt psegs (fun ms' => IPOST X (ARun tt (mkW (iset_mode (hd_gz_s (iset_wbits s 15) (ir_hold r)) FLAGS) c (r00 r))) ms'
                        /\ PATGz X (mkW (iset_mode (hd_gz_s (iset_wbits s 15) (ir_hold r)) FLAGS) c (r00 r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 E27 XO HREGS HP HM HWB0 HW67 HH HX15 HB16.
  pose proof HP as (Pw & Phd & Pfl & HPUT0 & Pout0 & Pwbk & Phasw & Pws & _ & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (ECK : icrc32_upd icrc32_init [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] = 4142483145) by (rewrite HH; vm_compute; reflexivity).
  clear RH Rin PL PHD HREGS.
  iarm_openg HL. subst x26 x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HEAD_G. do 3 zs. rewrite ?HWB0. br_false.   (* [N4b] wbits == 0 *)
  zs. zs.   (* [N4b] state->wbits = 15 *)
  do 3 zs. zs.
  call (crc32_null_spec). 1:{ eassumption. }
  zs. zs. zs.
  zs. change (le1 (wz 31)) with (le1 (zxb (Z_to_bv 8 31))). mem_after_store.   (* sb a1,116(sp): zs leaves le1 of a word *)
  zs. change (le1 (wz 139)) with (le1 (zxb (Z_to_bv 8 139))). mem_after_store.
  zs. zs. zs.
  assert (E224 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -224)) = bv_unsigned (ix_sp X) + -224) by (apply unsigned_lit; lia). rewrite ?E224.
  rd_sub FRM 116%nat 0%nat 1%nat. rename RD into RD0. rd_sub FRM 117%nat 0%nat 1%nat. rename RD into RD1.
  pose proof (bytes_at_rd2 _ (bv_unsigned (ix_sp X) + -224) 116 _ _ ltac:(lia) ltac:(lia) RD0 RD1) as BY. rewrite ?E224.
  replace (bv_unsigned (ix_sp X) + -224 + 116) with (bv_unsigned (ix_sp X) + -108) in BY by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut;
    [ eapply crc32_callK with (d := [Z_to_bv 8 31; Z_to_bv 8 139]); [lia| lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| exact BY
                          | eassumption| rewrite E224; exact STK| rewrite E224; lia| rewrite E224; lia
                          | right; rewrite E224; lia| reflexivity| reflexivity]
    | cbv beta; unfold crc32_postS; rewrite ?E224; post_call psegs mm ] end.
  try clear STK. match goal with H : stk psegs _ (ix_lo X) _ |- _ => rename H into STK end.
  lazymatch goal with |- context [crc32_upd 0 ?l] => replace (crc32_upd 0 l) with 4142483145 by (vm_compute; reflexivity) end.
  do 14 zs.
  frame_merge4 FRM.
  itr_groups MUf WMf.
  apply evt_done. split.
  + cbn [IPOST]. eexists. unfold hd_gz_s, r00. eapply ILOOP_intro; ired; [ireg .. |].
    rewrite ECK. close_memE0 FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM Pwbk.
  + cbn [wof]. unfold PATGz, OBYT, hd_gz_s, r00. ired. rewrite ECK.
    split; [exact HW67|]. split; [rewrite HX15; reflexivity|]. split; [exact Phd|].
    split; [left; unfold FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [lia|].
    split; [exact HPUT0|]. split; [lia|].
    split; [intros NE; exfalso; exact (NE Pwbk)|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact HISR|]. split; [| intros _; left; reflexivity].   (* FLAGS with no bits *)
    split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [reflexivity| exact PHW].
Qed.

(** [N4b] HEAD past its NEEDBITS at the header window 0, every wrap 5..7 (rt292        ..       ), as
    Zg_infl_a_head.head_core: with wrap & 2 and the gzip magic, head_gz0 (PATGz at 15), else head_zpath0. The header
    link HDRe is PATG0's HDR0 at these registers (Zn_head0_pure.hd_len0) *)
Lemma head_core0 : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HEAD_J q ms -> sc12 q = wz (is_wrap s) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> 16 <= ir_bits r ->
  (if negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r =? 35615) then 15
   else if BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <=? 15 then BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 else 15) = ix_wb X ->
  evt psegs (fun ms' => IPOST X (hd_res0 s c r) ms' /\ LINV X (wof (hd_res0 s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E12 E26 E27 XO HREGS HP HM HWB0 HB16 HDRe.
  pose proof HP as (Pw & _). cbn [w_s] in Pw.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  pose proof (REGS_hold64 c r HREGS) as RH64.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x12 x26 x27.
  unfold hd_res0. unfold PC_HEAD_J.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 2) 0) as [W2|W2].
  - (* wrap 5: no gzip header *)
    cbn [negb andb] in HDRe.
    assert (HLEN : BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X)
      by (intros Hle; rewrite (proj2 (Z.leb_le _ _) Hle) in HDRe; exact HDRe).
    cbn [negb andb].
    zs. rewrite ?WLm, W2. zs. br_true.
    eapply evt_mono.
    + eapply (head_zpath0 X s c r (mkSC x5 x6 x7 x8 (wz (is_wrap s)) _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) (wz (il_NI (ix_L X) + ir_next r)) x28 x30));
        [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact HWB0 | exact HB16 | exact HLEN].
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
      * eapply (head_zpath0 X s c r (mkSC x5 x6 x7 x8 (wz (is_wrap s)) _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) (wz (il_NI (ix_L X) + ir_next r)) x28 x30));
          [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact HWB0 | exact HB16 | exact HLEN].
      * intros ms' (H1 & H2). split; [exact H1| exact H2].
    + (* the gzip magic 1f 8b *)
      rewrite (proj2 (Z.eqb_eq _ _) KM) in HDRe. cbn [negb andb] in HDRe.
      assert (HX15 : ix_wb X = 15) by (symmetry; exact HDRe).
      replace (ir_hold r =? 35615) with true by (symmetry; apply Z.eqb_eq; exact KM).
      eapply evt_mono.
      * eapply (head_gz0 X s c r (mkSC x5 x6 x7 x8 (wz (is_wrap s)) _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) (wz (il_NI (ix_L X) + ir_next r)) x28 x30));
          [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact HWB0 | exact W67 | exact KM | exact HX15 | exact HB16].
      * intros ms' (H1 & H2). split; [exact H1| right; right; exact H2].
Qed.

(** the HEAD arm at PATG0 (the header window 0), with arm_stmtg's shape and LINV's post ([N4b] every wrap 5..7) *)
Lemma arm_HEAD0_ok : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_HEAD (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG0 X w -> is_mode (w_s w) = HEAD ->
  evt psegs (fun ms' => IPOST X (arm_HEAD ivar_ref w) ms' /\ LINV X (wof (arm_HEAD ivar_ref w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Phd & Pfl & Pput & Pout0 & Pwbk & Phasw & Pws & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POB). cbn [w_s w_c w_r] in *.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct P9 as [(_ & HWB0 & HDR)|(EB & _)].
  2:{ exfalso. rewrite HM in EB. unfold HEAD, BAD in EB. lia. }
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF. destruct HWF as [HOUT HPUT0].
  rewrite (arm_HEAD_eq0 s c r HWB0).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  eapply (evt_cut psegs (NBG X s c (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (fun r1 q1 => sc12 q1 = wz (is_wrap s)
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1)))).
  { destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
    pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
    unfold PC_HEAD. zs. zs. br_false.
    eapply (head_nb16_0 X s c r (mkSC x5 x6 x7 (wz (-3)) (wz (is_wrap s)) x13 x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | exact XO | exact HREGS | exact Pin | exact Pin1]. }
  intros ms1 [(r1 & q1 & EN & HJ & E12 & E26 & E27)|(r1 & EN & HLV)].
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
  exact (head_core0 X s c r1 q1 ms1 HJ E12 E26 E27 XO HREGS1 HP1 HM HWB0 HB16 HDR).   (* [N4b] the whole link *)
Qed.

(** BAD at PATG0: Zg_infl_a_term.arm_BAD_ok's walk *)
Lemma arm_BAD0_ok : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_BAD (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG0 X w -> is_mode (w_s w) = BAD ->
  evt psegs (fun ms' => IPOST X (arm_BAD w) ms' /\ LINV X (wof (arm_BAD w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM. rewrite arm_BAD_eq.
  destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  apply evt_done. split.
  2:{ cbn [wof]. right; left. eapply PATG0_regs; [exact HP| reflexivity| reflexivity| reflexivity|].
      intros M. exfalso. rewrite HM in M. unfold HEAD, BAD in M. lia. }
  cbn [IPOST]. eapply ILEAVE_intro; ired; try ireg.
  eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.
