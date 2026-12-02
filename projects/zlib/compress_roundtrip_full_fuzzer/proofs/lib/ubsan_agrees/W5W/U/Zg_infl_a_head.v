(* W5W at 1.4 (pc-inflate           , DEV, route Z): the world's (r7 w14u8rw) text with its 4 pc Definitions moved
   rt131 -> rt14 by the linked map                                  (                       ; N1EQ / N2EQ pairs only,
   0 unresolved), for the 1.4 W5W kits (u14/ovl-w1: ILOOPh with the 1.4 registers, h-fields unchanged). The pcs in the
   comments below are the 1.3.1 ones. *)
(* W5W (                  , the UBSan bridge, my gzip-header family): inflate's HEAD arm on the 1.3.1 UBSan
   round-trip image (ZL2W/RtImageU, ELF         ) at every wrap: raw 0 (head_raw), zlib 5, gzip 6, auto 7 (W5N's N6 /
   N7 decomposition of        's W5N/P/Zg_infl_a_head.v md5                                 , restated on the U
   register shapes ILOOP / ILOOPh / iscrh). Replaces frz-w1's text (md5                                 ), whose
   head_zpath / head_gz / head_core / head_raw stated the DEV shim's plain ILOOPg.
   U pcs (inflate at        ; jump table        ): HEAD         (lw wrap; beqz ->         raw), the NEEDBITS loop
          , past it         (wrap & 2, the 1f 8b compare), the zlib path         (state->head, wrap & 1, % 31, method,
   window, adler32), the gzip path         (wbits, crc32(0,0,0), CRC2 at sp + 148, mode := FLAGS).
   The walks of head_loop / head_nb16 / head_zpath follow the U walks of the same code in the 1.3.1 UBSan dict tree
   (grade-infra                                              U/Zg_infl_a_head.v md5                , the same inflate
   relocated by -0xd74), with W5N's N4 / N6 / N7 case splits. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_HDR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_HEAD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_gz_kit.      (* CRC2's bytes, the U frame merge *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.          (* crc32_stmtU, Z_CRC32 =         *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.          (* crc32_specU, crc32_null_specU *)
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
(*          the W5U / W5V modules loaded above (Z_infl_pure*, Z_adler32, Zh_kit, Z_ukit pull in W5U's / W5V's
   Z_infl_defs and Z_dkit) re-define Lib.Step.slia for THEIR ix_ok, so itr_groups's side goals on the state's tail
   (isT / ilens / iwork / icodes / iwin vs the output buffer, xo_os) failed here. Put back W5W's slia (Z_infl_defs),
   whose isep reads W5W's ix_ok. *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast | lia
                        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep | zsep ] ]
        | lia ].

(* kitfix4 alias stage: Module CRK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit expanded *)
(* kitfix4 alias stage: Module CRU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top expanded *)

Definition PC_HEAD_J : Z := (symaddr (Symbols.Ubsan.s_inflate + 0xf0c)%Z).   (* past HEAD's NEEDBITS(16): and a1,a4,2 *)
Definition PC_HEAD_L : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1c8)%Z).   (* HEAD's NEEDBITS loop head: bnez s10 *)
Definition PC_HEAD_Z : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1038)%Z).   (* the zlib path: ld a1,48(s11) (state->head) *)
Definition PC_HEAD_G : Z := (symaddr (Symbols.Ubsan.s_inflate + 0xf20)%Z).   (* the gzip path: lw a0,56(s11) (state->wbits) *)

(** the registers at PC_HEAD_J: a4 (x14) holds the wrap word v14 (lw of state->wrap at        ) *)
Definition HDQ (X : ictx) (v14 : word) (r r1 : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h14 q = v14
  /\ h19 q = wz (il_NI (ix_L X) + ir_next r1) /\ h26 q = wz (ir_have r1) /\ h12 q = wz (ir_bits r1) /\ h22 q = wz (ir_hold r1).

Definition HDL (X : ictx) (v14 : word) (r0 r : iregs) (q : iscrh) : Prop :=
  h26 q = wz (ir_have r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h16 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h12 q = wz (ir_bits r) /\ h15 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r) /\ h14 q = v14
  /\ h24 q = wz (ir_have r0) /\ h25 q = wz (il_NI (ix_L X) + ir_next r0) /\ h18 q = wz (ir_bits r0)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

Lemma head_loop : forall f X s c r0 r q v14 ms,
  ILOOPh X (mkW s c r) PC_HEAD_L q ms -> HDL X v14 r0 r q ->
  ix_ok X -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt usegs (NBGq X s c (NEEDBITS_k f 16 (mkW s c r)) PC_HEAD_J (HDQ X v14 r0)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] v14 ms HL HQ XO HREGS HPL0 HAV0 HB0 Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). unfold HDL in HQ. hred_in HQ. cbn [w_s w_c w_r] in HMEM.
  destruct HQ as (E26 & E11 & E16 & E12 & E15 & E22 & E14 & E24 & E25 & E18 & E9 & E10). subst. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  pose proof (pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (pulled_eqs r0 r HPL0) as (PE1 & PE2 & PE3 & PE4 & PE5).
  assert (HAV : ir_have r < 2^31) by lia.
  unfold PC_HEAD_L. ix_open XO.
  zs. br_cases K.
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    pose proof (pulled_trans r0 r (RefInflateArmLib.pullr c r) HB0 HPL0 HPL1) as HPL01.
    pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    do 3 zs. gT. zs. zs. clear RD. do 7 zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    +
      rewrite (NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity
                 | unfold HDL; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPh_intro; try reflexivity. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * unfold HDQ. hred. rewrite E1, E2, E5, E6. repeat split; ireg.
  -
    rewrite (NB_dry f 16 s c r) by lia.
    do 12 zs. rewrite land_ones32, shl3 by lia.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

(** HEAD's NEEDBITS(16) from the arm's entry at wrap 5..7 (        lw wrap, beqz not taken, then 16 bits or the loop) *)
Lemma head_nb16 : forall X s c r x26 x12 ms,
  ILOOP X (mkW s c r) PC_HEAD x26 x12 ms -> ix_ok X -> REGS c r -> PATG X (mkW s c r) -> WRAPOK (is_wrap s) ->
  evt usegs (NBGq X s c (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (HDQ X (wz (is_wrap s)) r)) ms.
Proof.
  intros X s c r x26 x12 ms HL XO HREGS HP Pw.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & jf & FRM) & _ & [_ ST] & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  open_IST ST. open_isA GA. cbn [w_s] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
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

Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** [N6] the zlib header from         (state->head is NULL), every wrap 5..7: wrap 6 allows no zlib header
    (inflate.c `!(state->wrap & 1)`), BAD incorrect header check; wrap 5 / 7 the 1.3.1 walk, with [N4]'s window check *)
Lemma head_zpath : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HEAD_Z q ms -> HDQ X (wz (is_wrap s)) r r q ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> 16 <= ir_bits r -> ir_put r = 0 ->
  is_wrap s <> 0 ->
  evt usegs (fun ms' => IPOST X (hd_zres s c r) ms' /\ PATG X (wof (hd_zres s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HB16 HPUT0 HW0.
  unfold HDQ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  unfold hd_zres. cbv zeta.
  rewrite (hd_x_spec (ir_hold r) RH64).
  clear RH Rin Pfl PL PHD HREGS.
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
      close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR| bk_keep]. }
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
        close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR| bk_keep]. }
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
      close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR| bk_keep].
  - replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].
    (* [14] pc-inflate 11-11: the 1.4 HEAD tests len > 15 before it reads wbits (route Z's walk, l.169-176) *)
    rewrite ?Pwb. do 4 zs.
    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4).
    set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *.
    br_cases K2.
    +
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      do 14 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. eexists _, _. unfold drop4. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR| bk_keep].
    + replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
      (* [14] then the wbits == 0 test (wbits = ix_wb >= 8: not taken) and the shift check, as route Z's l.186 *)
      zs. rewrite ?Pwb. zs. zs. first [br_false | br_true | (zs; first [br_false | br_true])].
      zs. br_cases KW.
      (* [14] the 1.4 test is `bgeu wbits, len` (taken = OK), so the BAD case is the second goal *)
      2:{ (* [N4] len > wbits: the stream's window is larger than this inflate's; BAD, invalid window size *)
        match goal with |- context [?w <? l4 + 8] => replace (w <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia) end.
        do 14 zs.
        itr_groups MUf WMf.
        apply evt_done. split.
        - cbn [IPOST]. eexists _, _. unfold drop4. eapply ILOOP_intro; ired; [ireg .. |].
          close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        - cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR| bk_keep]. }
      match goal with |- context [?w <? l4 + 8] => replace (w <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia) end.
      cbn [orb].   (* [N4] *)
      (* [14] to the adler32 entry: route Z's `zs. br_true.` (a second wbits != 0 test) and its 8 steps, with the
         symbolic window bits; stepped until the pc is Z_ADLER32 *)
      let v := eval cbv in Z_ADLER32 in
      repeat (lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) =>
                tryif constr_eq pc (wz v) then fail else first [zs | br_true | br_false] end).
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
           close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| left; left; reflexivity| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..| exact HISR| bk_keep].
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false by (symmetry; apply Z.eqb_neq; intros E0; apply (fdict_clang _ RH64) in E0; lia). cbn [negb].
        do 12 zs.
        itr_groups MUf WMf. rewrite dmax_clang in GA by lia.
        apply evt_done. split.
        -- cbn [IPOST]. eexists _, _. unfold hd_ok_s, r00, iadler32_init. eapply ILOOP_intro; ired; [ireg .. |].
           close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| left; left; reflexivity| unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| |exact HISR| bk_keep].
           ired. rewrite HPUT0. reflexivity.
Qed.

(* [N6] like close_mem, the frame's junk cell given by unification (CRC2 rewrote two of its bytes) *)
Local Ltac close_memE FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ eexists _, _; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** [N6] HEAD's gzip branch (       ..       , then         to the dispatch): the window bits are kept (not 0),
    check := crc32(0, Z_NULL, 0) = 0, CRC2 of the magic at sp + 148 (with UBSan's pointer-overflow check of sp + 148),
    INITBITS, mode := FLAGS (ra - 28). The check is the crc32 of 1f 8b, 4142483145. The two crc32 calls (       ) need
    a crc32 contract on RtImageU, which this bed does not have yet (ClsA3/U's GzW crc32 is the donor). *)
Lemma head_gz : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HEAD_G q ms -> HDQ X (wz (is_wrap s)) r r q ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> (is_wrap s = 6 \/ is_wrap s = 7) -> ir_hold r = 35615 ->
  16 <= ir_bits r -> ir_put r = 0 ->
  evt usegs (fun ms' => IPOST X (ARun tt (mkW (iset_mode (hd_gz_s s (ir_hold r)) FLAGS) c (r00 r))) ms'
                        /\ PATGz X (mkW (iset_mode (hd_gz_s s (ir_hold r)) FLAGS) c (r00 r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HW67 HH HB16 HPUT0.
  unfold HDQ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & PBK). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (ECK : icrc32_upd icrc32_init [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] = 4142483145) by (rewrite HH; vm_compute; reflexivity).
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HEAD_G. zs. zs. br_true.   (* lw wbits; bnez: the window bits are the call's, not 0 *)
  do 3 zs. zs.                          (* li a0..a2 0; jal crc32 *)
  remember (wz (bv_unsigned (ix_sp X) + -256)) as spw eqn:Espw.
  assert (ESP : bv_unsigned spw = bv_unsigned (ix_sp X) + -256) by (rewrite Espw; apply unsigned_lit; lia).
  call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.crc32_null_specU 0 0 (ix_lo X)).
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  lazymatch goal with H : stk usegs _ _ (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK end.
  subst spw.
  zs. zs.                               (* li a1,31; li a2,-1 *)
  zs. change (le1 (wz 31)) with (le1 (zxb (Z_to_bv 8 31))). mem_after_store.   (* sb a1,148(sp) *)
  zs. zs.                               (* add a1,sp,148; sd a0,32(s11) (check := 0) *)
  zs. br_true.                          (* UBSan: sp + 148 is not the all-ones pointer *)
  zs. zs. change (le1 (wz 139)) with (le1 (zxb (Z_to_bv 8 139))). mem_after_store.   (* li a1,139; sb a1,149(sp) *)
  zs. zs. zs.                           (* add a1,sp,148; li a2,2; jal crc32 *)
  assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
  rewrite ?E256.
  rd_sub FRM 148%nat 0%nat 1%nat. rename RD into RD0. rd_sub FRM 149%nat 0%nat 1%nat. rename RD into RD1.
  pose proof (bytes_at_rd2 _ (bv_unsigned (ix_sp X) + -256) 148 _ _ ltac:(lia) ltac:(lia) RD0 RD1) as BY. rewrite ?E256.
  replace (bv_unsigned (ix_sp X) + -256 + 148) with (bv_unsigned (ix_sp X) + -108) in BY by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut;
    [ eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.crc32_specU with (d := [Z_to_bv 8 31; Z_to_bv 8 139]);
        [lia| lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| exact BY
        | eassumption| rewrite E256; exact STK| rewrite E256; lia| rewrite E256; lia| right; rewrite E256; lia]
    | cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.adler32_postS; rewrite ?E256; post_call usegs mm ] end.
  try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
  lazymatch goal with |- context [crc32_upd 0 ?l] => replace (crc32_upd 0 l) with 4142483145 by (vm_compute; reflexivity) end.
  do 14 zs.
  frame_merge4u FRM.
  itr_groups MUf WMf.
  apply evt_done. split.
  + cbn [IPOST]. eexists _, _. unfold hd_gz_s, r00. eapply ILOOP_intro; ired; [ireg .. |].
    rewrite ECK. close_memE FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  + cbn [wof]. unfold PATGz, OBYT, hd_gz_s, r00. ired. rewrite ECK.
    split; [exact HW67|]. split; [exact Pwb|]. split; [exact Phd|].
    split; [left; unfold FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [lia|].
    split; [exact HPUT0|]. split; [lia|].
    split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact HISR|]. split; [| split; [intros _; left; reflexivity| generalize PBK; bk_keep]].   (* FLAGS with no bits *)
    split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [reflexivity| exact PHW].
Qed.

(** [N6] HEAD past its NEEDBITS at every wrap 5..7 (       ..       ): with wrap & 2 and the gzip magic, head_gz
    (PATGz), else head_zpath (PATG) *)
Lemma head_core : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HEAD_J q ms -> HDQ X (wz (is_wrap s)) r r q ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> 16 <= ir_bits r -> ir_put r = 0 ->
  is_wrap s <> 0 ->
  evt usegs (fun ms' => IPOST X (hd_res s c r) ms' /\ LINV X (wof (hd_res s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HB16 HPUT0 HW0.
  unfold HDQ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (Pw & _). cbn [w_s] in Pw.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  pose proof (REGS_hold64 c r HREGS) as RH64.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred.
  unfold hd_res. unfold PC_HEAD_J.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 2) 0) as [W2|W2].
  - (* wrap 5: no gzip header *)
    cbn [negb andb].
    zs. rewrite ?WLm, W2. zs. br_true.
    eapply evt_mono.
    + eapply (head_zpath X s c r);
        [eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HDQ; hred; repeat split; ireg
        | exact XO | exact HREGS | exact HP | exact HM | exact HB16 | exact HPUT0 | exact HW0].
    + intros ms' (H1 & H2). split; [exact H1| left; exact H2].
  - (* wrap 6 / 7 *)
    assert (W2' : Z.land (is_wrap s) 2 = 2).
    { destruct Pw as [E|[E|E]]; rewrite E in W2 |- *; [exfalso; apply W2; reflexivity| reflexivity| reflexivity]. }
    assert (W67 : is_wrap s = 6 \/ is_wrap s = 7).
    { destruct Pw as [E|[E|E]]; [rewrite E in W2'; discriminate W2'| left; exact E| right; exact E]. }
    cbn [negb andb].
    zs. rewrite ?WLm, W2'. zs. br_false. do 3 zs. br_cases KM.
    + (* not the magic: the zlib path *)
      replace (ir_hold r =? 35615) with false by (symmetry; apply Z.eqb_neq; exact KM).
      eapply evt_mono.
      * eapply (head_zpath X s c r);
          [eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HDQ; hred; repeat split; ireg
          | exact XO | exact HREGS | exact HP | exact HM | exact HB16 | exact HPUT0 | exact HW0].
      * intros ms' (H1 & H2). split; [exact H1| left; exact H2].
    + (* the gzip magic 1f 8b *)
      replace (ir_hold r =? 35615) with true by (symmetry; apply Z.eqb_eq; exact KM).
      eapply evt_mono.
      * eapply (head_gz X s c r);
          [eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HDQ; hred; repeat split; ireg
          | exact XO | exact HREGS | exact HP | exact HM | exact W67 | exact KM | exact HB16 | exact HPUT0].
      * intros ms' (H1 & H2). split; [exact H1| right; right; exact H2].
Qed.

(** [N7] HEAD at wrap 0 (raw, inflateInit2_ windowBits -15..-9):         lw wrap, beqz to        : mode := TYPEDO
    (ra - 17), sw mode,           (the dispatch). No NEEDBITS, no header; the flags stay -1 (FLW's raw case) *)
Lemma head_raw : forall X s c r x26 x12 ms,
  ILOOP X (mkW s c r) PC_HEAD x26 x12 ms ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> is_wrap s = 0 ->
  evt usegs (fun ms' => IPOST X (ARun tt (mkW (iset_mode s TYPEDO) c r)) ms' /\ PATG X (mkW (iset_mode s TYPEDO) c r)) ms.
Proof.
  intros X s c r x26 x12 ms HL XO HREGS HP HM HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  clear RH Rin PL PHD HREGS.
  iarm_open HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HEAD. zs. rewrite HW0. zs. br_true.
  do 3 zs.   (* add a2,ra,-17; sw a2,8(s11);           *)
  itr_groups MUf WMf.
  apply evt_done. split.
  + cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
    close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  + eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| idtac| unfold TYPEDO, FLAGS, HCRC; cbn; lia| reflexivity ..| exact HISR| bk_keep].
    cbn [is_wrap is_flags is_check iset_mode]. destruct Pfl as [F|(F & _)]; [exact F| right; split; [exact HW0| exact F]].
Qed.

(** [N6] the HEAD arm at PATG, every wrap 5..7, with LINV's post (the gzip magic goes to FLAGS, PATGz); [N7] and raw's
    wrap 0 (head_raw) *)
Lemma arm_HEADg_ok : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_HEAD (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = HEAD ->
  evt usegs (fun ms' => IPOST X (arm_HEAD ivar_ref w) ms' /\ LINV X (wof (arm_HEAD ivar_ref w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  rewrite (arm_HEAD_eq s c r ltac:(rewrite Pwb; pose proof (xo_wb _ XO); lia)).
  destruct Pw as [W0|Pw].
  { (* [N7] raw *)
    rewrite (proj2 (Z.eqb_eq _ _) W0). cbv iota.
    eapply evt_mono.
    - exact (head_raw X s c r _ x12 ms HL XO HREGS HP HM W0).
    - intros ms' (H1 & H2). split; [exact H1| left; exact H2]. }
  assert (HW0 : is_wrap s <> 0) by (destruct Pw as [E|[E|E]]; lia).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF. destruct HWF as [HOUT HPUT0].
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  eapply evt_cut; [exact (head_nb16 X s c r _ x12 ms HL XO HREGS HP Pw)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof]. left.
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulled; [exact HP| exact HPL]. }
  rewrite EN.
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & HB16 & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & EIN & EOUT & ERET).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  assert (HQ1 : HDQ X (wz (is_wrap s)) r1 r1 q1) by (unfold HDQ in *; rewrite EPUT; exact HQ).
  exact (head_core X s c r1 q1 ms1 HJ HQ1 XO HREGS1 HP1 HM HB16 ltac:(rewrite EPUT; exact HPUT0) HW0).
Qed.
