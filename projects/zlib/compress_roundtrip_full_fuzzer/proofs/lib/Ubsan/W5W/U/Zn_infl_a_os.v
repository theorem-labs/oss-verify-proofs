(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (                  , the UBSan bridge, my gzip-header family): inflate's OS arm on the 1.3.1 UBSan round-trip
   image (ZL2W/RtImageU), at PATGz (       's W5N/P/Zn_infl_a_os.v md5          decomposition, restated on the U
   register shapes ILOOPh / iscrh). U code:
   -         li 15; bgeu bits to the NEEDBITS(16) entry        , else           (the tail);
   -        : a2 = next, a4 = have, a5 = a7 = next, t0 = bits; the loop         (bnez have, else           the leave
     stub B (reads a2 / a4 / s2); the UBSan next + 1 check; one byte; s9 / s8 written every byte, a1 = flush, a3 = s0);
   -        : head is NULL; flags byte 1 & 2 (FHCRC) and wrap & 4: CRC2 of hold at sp + 148 (       , the U crc32
     contract; UBSan's sp + 148 check);
   -        : INITBITS, mode := EXLEN (ra - 25), FEXTRA: bnez to EXLEN's NEEDBITS(16) entry         (el_lp), else
     EXLEN's skip         (el_skip) (W5W/U/Zn_infl_a_exlen).
   The model: W5N/P/Zn_gzh_model.arm_OS_* . *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_gzh_model.   (* image-free:
  os_s1, arm_OS_* *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_loop0.  (* PC_OS *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_gz_kit.      (*
  zx8_lit, zx32_lit, bytes_at_rd2, frame_merge4u *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_gzh_kit.     (* byte1_eq,
  land_ones64, land_pow2' *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_crc_kit.     (*
  crc32_callU *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_exlen. (* el_skip,
  el_lp, le1_wz_any, byte_wrap8, icrc32_upd_eq, wrap8_range *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.   (* crc32_upd_range;
  qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
(*          W5W's slia back over the W5U / W5V re-definitions (see W5W/U/Zg_infl_a_head.v) *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast | lia
                        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.isep | zsep ] ]
        | lia ].

Definition PC_OS_NB : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x12e0)%Z).   (* the NEEDBITS(16) entry: mv a2,s9 *)
Definition PC_OS_L : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x12f4)%Z).    (* its loop head: bnez s8 (have) *)
Definition PC_OS_T : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x133c)%Z).    (* past it: ld a2,48(s11) (head) *)
Definition PC_OS_F : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x13c4)%Z).    (* INITBITS, mode := EXLEN, the FEXTRA test *)

(** the loop's registers: s8 have, s9 / a5 / a7 next, t0 bits, s6 hold; a4 / a2 / s2 the loop's start (stub B's) *)
Definition OSL (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h24 q = wz (ir_have r) /\ h25 q = wz (il_NI (ix_L X) + ir_next r) /\ h15 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h17 q = wz (il_NI (ix_L X) + ir_next r) /\ h5 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h14 q = wz (ir_have r0) /\ h12 q = wz (il_NI (ix_L X) + ir_next r0) /\ h18 q = wz (ir_bits r0)
  /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X)) /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

(** at PC_OS_T: s8 have, s9 next, s6 hold, a1 flush, a3 s0 (s2 is not the bits: INITBITS follows) *)
Definition OST (X : ictx) (r0 r1 : iregs) (q : iscrh) : Prop :=
  h24 q = wz (ir_have r1) /\ h25 q = wz (il_NI (ix_L X) + ir_next r1) /\ h22 q = wz (ir_hold r1)
  /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X)) /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

(** at PC_OS_F *)
Definition OSF (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h24 q = wz (ir_have r) /\ h25 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X)) /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2).

Lemma os_loop : forall f X s c r0 r q ms,
  ILOOPh X (mkW s c r) PC_OS_L q ms -> OSL X r0 r q ->
  ix_ok X -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt usegs (NBGq X s c (NEEDBITS_k f 16 (mkW s c r)) PC_OS_T (OST X r0)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms
    HL HQ XO HREGS HPL0 HAV0 HB0 Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). unfold OSL in HQ. hred_in HQ. cbn [w_s w_c w_r] in HMEM.
  destruct HQ as (E24 & E25 & E15 & E17 & E5 & E22 & E14 & E12 & E18 & E11 & E13 & E9 & E10). subst. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  pose proof (pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (pulled_eqs r0 r HPL0) as (PE1 & PE2 & PE3 & PE4 & PE5).
  assert (HAV : ir_have r < 2^31) by lia.
  unfold PC_OS_L. ix_open XO.
  zs. br_cases K.                     (* bnez s8 (have) *)
  - (* have > 0: one byte *)
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    pose proof (pulled_trans r0 r (RefInflateArmLib.pullr c r) HB0 HPL0 HPL1) as HPL01.
    pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    do 2 zs. zs. br_true.             (* add a5,a5,1; li a1,2; bgeu a5,a1 (UBSan: next + 1 does not wrap) *)
    do 2 zs. clear RD.                (* mv a6,t0; lbu a1,0(a7) *)
    do 9 zs. rewrite <- Pin. rewrite !pull_shift by lia.   (* add s9; addw s8; li t1; sll a1; add s6; add t0; mv a7; ld a1; mv a3 *)
    zs. br_cases K3.                  (* bltu a6,t1 *)
    +
      rewrite (NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity
                 | unfold OSL; hred; rewrite ?E1, ?E2, ?E5, ?E6; repeat split; ireg
                 | exact XO | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPh_intro; try reflexivity. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * unfold OST. hred. rewrite ?E1, ?E2, ?E5, ?E6. repeat split; ireg.
  - (* have 0:          , the leave stub B *)
    rewrite (NB_dry f 16 s c r) by lia.
    do 8 zs. rewrite ?land_ones32, ?shl3 by lia.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

(** NEEDBITS(16) from its entry         (bits below 16) *)
Lemma os_nb16 : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_OS_NB q ms -> hhome X r q ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 ->
  evt usegs (NBGq X s c (NEEDBITS 16 (mkW s c r)) PC_OS_T (OST X r)) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS Pin Pin1 HB.
  unfold hhome in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->).
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  unfold PC_OS_NB. ix_open XO. rewrite NB_top.
  do 5 zs.                            (* mv a2,s9; mv a4,s8; mv a5,s9; mv t0,s2; mv a7,s9 *)
  eapply (os_loop 8%nat X s c r r);
    [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold OSL; hred; repeat split; ireg | exact XO
    | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** from        : INITBITS, mode := EXLEN, then EXLEN's skip (       ) or its NEEDBITS(16) entry (       ) *)
Lemma os_fin : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_OS_F q ms -> OSF X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 ->
  evt usegs (fun ms' => IPOST X (arm_EXLEN (mkW (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXLEN (mkW (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HLEN.
  unfold OSF in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (L1024 : Z.land (is_flags s) 1024 = 0 \/ Z.land (is_flags s) 1024 = 1024)
    by (rewrite (land_pow2' (is_flags s) 10 1024) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 10); auto).
  pose proof XO as XO0.
  clear RH PL PHD.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_OS_F. do 6 zs. rewrite ?zx32_lit by lia. rewrite ?(Z.mod_small (is_flags s) (2^32)) by lia.
  (* li s2,0; li s6,0; lwu a2,24(s11); add a4,ra,-25; and a5,a2,1024; sw mode *)
  destruct L1024 as [H0|H1].
  - (* FEXTRA off: EXLEN's skip (       ) *)
    rewrite H0. zs. try br_false.
    itr_groups MUf WMf.
    eapply (el_skip X (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0)).
    + eapply ILOOPh_intro; try reflexivity. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + unfold hhome. hred. ired. repeat split; ireg.
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXLEN, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
    + reflexivity.
    + exact H0.
    + exact HLEN.
  - (* FEXTRA on: EXLEN's NEEDBITS(16) entry (       ) *)
    assert (F1 : Z.land (is_flags s) 1024 <> 0) by (rewrite H1; discriminate).
    rewrite H1. zs. try br_true.
    itr_groups MUf WMf.
    eapply (el_lp X (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0)).
    + eapply ILOOPh_intro; try reflexivity. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + unfold hhome. hred. ired. repeat split; ireg.
    + hred. cbn [is_flags iset_mode]. first [rewrite zx32_lit by lia; apply Z.mod_small; lia | rewrite unsigned_lit by lia; reflexivity].
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXLEN, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
    + reflexivity.
    + exact F1.
    + cbn [ir_bits irset_bits irset_hold]. lia.
Qed.

(** past NEEDBITS 16, from        : state->head is NULL; with the header crc on, CRC2 of hold; then os_fin *)
Lemma os_tl : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_OS_T q ms -> OST X r r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 ->
  evt usegs (fun ms' => IPOST X (arm_EXLEN (mkW (iset_mode (os_s1 s (ir_hold r)) EXLEN) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXLEN (mkW (iset_mode (os_s1 s (ir_hold r)) EXLEN) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HLEN.
  unfold OST in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
  pose proof XO as XO0.
  iarm_openh_keep HL HMEM. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_OS_T. zs. rewrite Phd. zs. try br_true.   (* ld a2,48(s11) (head); beqz *)
  rd_sub GA 28%nat 1%nat 1%nat. zs. clear RD.         (* lbu a2,25(s11) *)
  zs. rewrite ?(land_ones64 (is_flags s)) by lia. rewrite ?(unsigned_lit (is_flags s)) by lia.
  rewrite (byte1_eq (is_flags s) 1 2 512) by (reflexivity || lia).   (* and a2,a2,2 *)
  unfold os_s1, hcrc_on. rewrite W4.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb Z.eqb].
  - (* no header crc: beqz to         *)
    zs. try br_true.
    eapply (os_fin X s c r);
      [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold OSF; hred; repeat split; ireg
      | exact XO0 | exact HREGS | exact HP | exact HM | exact HLEN ].
  - (* the header crc (wrap & 4 is on): CRC2 of hold at sp + 148 (       ..       ) *)
    zs. try br_false.
    rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.       (* lbu a2,16(s11) *)
    zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. try br_false.   (* and 4; beqz *)
    zs. zs.                           (* li a0,-1; add a1,sp,148 *)
    zs. rewrite le1_wz_any. mem_after_store.   (* sb s6,148(sp) *)
    zs. br_true.                      (* bne a1,a0 (UBSan: sp + 148 is not the all-ones pointer) *)
    zs. zs.                           (* ld a0 check; srl a1,s6,8 *)
    zs. rewrite le1_wz_any. mem_after_store.   (* sb a1,149(sp) *)
    zs. zs. zs.                       (* add a1,sp,148; li a2,2; jal crc32 *)
    assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
    rewrite ?E256.
    rd_sub FRM 148%nat 0%nat 1%nat. rename RD into RD0. rd_sub FRM 149%nat 0%nat 1%nat. rename RD into RD1.
    pose proof (bytes_at_rd2 _ (bv_unsigned (ix_sp X) + -256) 148 _ _ ltac:(lia) ltac:(lia) RD0 RD1) as BY. rewrite ?E256.
    replace (bv_unsigned (ix_sp X) + -256 + 148) with (bv_unsigned (ix_sp X) + -108) in BY by lia.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut;
      [ eapply crc32_callU with (d := [Z_to_bv 8 (ir_hold r); Z_to_bv 8 (Z.shiftr (ir_hold r) 8)]);
          [lia| lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| exact BY
          | eassumption| rewrite E256; exact STK| rewrite E256; lia| rewrite E256; lia
          | right; rewrite E256; lia| reflexivity]
      | cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_adler32_iface.adler32_postS; rewrite ?E256; post_call usegs mm ] end.
    try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
    lazymatch goal with |- context [DeflateLz.crc32_upd ?k ?l] =>
      replace (DeflateLz.crc32_upd k l) with (DeflateLz.crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
        by (cbn [map]; rewrite !byte_wrap8; reflexivity) end.
    do 6 zs.                          (* ld ra,80(sp); mv a1,a0; li a0,-2; sd check; ld a1,136(sp); mv a3,s0 *)
    frame_merge4u FRM.
    itr_groups MUf WMf.
    rewrite icrc32_upd_eq.
    eapply (os_fin X (iset_check s (DeflateLz.crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])) c r).
    + eapply ILOOPh_intro; try reflexivity.
      apply IMEM_intro; inorm;
        [ eexists _, _; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + unfold OSF. hred. repeat split; ireg.
    + exact XO0.
    + exact HREGS.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; cbn [is_mode iset_check]; rewrite HM; unfold OS, FLAGS, HCRC; lia
        | right; right; exact GZ| | reflexivity..| exact HISR| bk_keep].
      cbn [is_check iset_check].
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_range.
    + cbn [is_mode iset_check]. exact HM.
    + cbn [is_length iset_check]. exact HLEN.
Qed.

(** from the NEEDBITS(16) entry         (the dispatch's, or TIME's fall-through), at PATGz *)
Lemma os_lp : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_OS_NB q ms -> hhome X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 -> ir_bits r < 16 ->
  evt usegs (fun ms' => IPOST X (arm_OS (mkW s c r)) ms' /\ LINV X (wof (arm_OS (mkW s c r)))) ms.
Proof.
  intros X s c r q ms HL HQ XO HREGS HP HM HLEN HB.
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  eapply evt_cut.
  { exact (os_nb16 X s c r q ms HL HQ XO HREGS Pin Pin1 HB). }
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_OS_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      eapply PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]. }
  rewrite (arm_OS_run s c r r1 EN).
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATGz X (mkW s c r1))
    by (eapply PATGz_regs; [exact HP| assumption| assumption| assumption| intros E; rewrite HM in E; discriminate E]).
  assert (HQ2 : OST X r1 r1 q1) by (unfold OST in *; rewrite EPUT; exact HQ1).
  exact (os_tl X s c r1 q1 ms1 HJ HQ2 XO HREGS1 HP1 HM HLEN).
Qed.

(** the OS arm from         at the canonical registers (hhome), at PATGz *)
Lemma os_core : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_OS q ms -> hhome X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 ->
  evt usegs (fun ms' => IPOST X (arm_OS (mkW s c r)) ms' /\ LINV X (wof (arm_OS (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HLEN.
  unfold hhome in HQ. hred_in HQ. destruct HQ as (E9 & E10 & E11 & E13 & E18 & E22 & E24 & E25).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred. subst x9 x10 x11 x13 x18 x22 x24 x25.
  unfold PC_OS. zs. zs. br_cases KB; rewrite ?unsigned_lit in KB by lia.   (* li a2,15; bgeu a2,s2 *)
  - (* bits <= 15: the NEEDBITS(16) entry (       ) *)
    eapply (os_lp X s c r);
      [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold hhome; hred; repeat split; ireg
      | exact XO | exact HREGS | exact HP | exact HM | exact HLEN | lia ].
  - (* bits > 15:          , the tail *)
    zs.
    assert (EN : NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r)) by (rewrite NB_top; apply NB_done; lia).
    rewrite (arm_OS_run s c r r EN).
    eapply (os_tl X s c r);
      [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold OST; hred; repeat split; ireg
      | exact XO | exact HREGS | exact HP | exact HM | exact HLEN ].
Qed.

(** the OS arm from its dispatch entry, at PATGz *)
Lemma arm_OS_okz : forall flush, arm_stmtz flush OS PC_OS arm_OS.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  destruct (ILOOPh_of_ILOOP X (mkW s c r) PC_OS _ x12 ms HL) as (q & HLh & _ & _ & HH).
  exact (os_core X s c r q ms HLh HH XO HREGS HP HM HLEN).
Qed.
