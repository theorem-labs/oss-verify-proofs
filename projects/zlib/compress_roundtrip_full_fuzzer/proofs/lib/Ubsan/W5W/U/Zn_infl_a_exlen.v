(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (                  , the UBSan bridge, my gzip-header family): inflate's EXLEN arm on the 1.3.1 UBSan
   round-trip image (ZL2W/RtImageU), at PATGz (       's W5N/P/Zn_infl_a_exlen.v md5          decomposition, restated
   on the U register shapes ILOOPh / iscrh). U code:
   -         lwu flags (a2, kept to the tail); and 1024 (FEXTRA); beqz to         (head is NULL; mode := EXTRA
     (ra - 24,        ) and on into EXTRA        ); li 15; bgeu bits to the NEEDBITS(16) entry        , else          ;
   -        : a3 = a5 = next, a7 = bits, a1 = have; the loop         (bnez have, else           the leave stub; the
     UBSan next + 1 check; one byte); its exit: s9, s8 written back, a1 = flush, a3 = s0 (s2 is not: INITBITS follows);
   -        : head is NULL; length := hold (sw); with the header crc on (flags & 0x200, wrap & 4) CRC2 of hold at
     sp + 148 (       , the U crc32 contract; UBSan's sp + 148 check), then        ; INITBITS, mode := EXTRA, EXTRA.
   OS's tail falls into         /         (el_skip / el_lp). The model: W5N/P/Zn_gzh_model.arm_EXLEN_* . *)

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
  el_s1, arm_EXLEN_* *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_loop0.  (* PC_EXLEN,
  PC_EXTRA *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_gz_kit.      (*
  zx8_lit, zx32_lit, le1_byte, bytes_at_rd2, frame_merge4u *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_gzh_kit.     (* land_pow2'
  *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_crc_kit.     (*
  crc32_callU *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_extra. (* ex_core *)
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

(** W5N's image-free helpers: sb of a register stores its low byte; sw its low word *)
Lemma le1_wz_any : forall z, le1 (wz z) = [Z_to_bv 8 z].
Proof.
  intros z. rewrite le1_byte. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  Z.div_mod_to_equations. lia.
Qed.

Lemma le4_wrap32 : forall z, le4 (wz z) = le4 (wz (wrap32 z)).
Proof.
  intros z. apply le4_wz_mod. rewrite Z_to_bv_unsigned, wrap32_mod.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma byte_wrap8 : forall z, bv_unsigned (Z_to_bv 8 z) = wrap8 z.
Proof.
  intros z. rewrite Z_to_bv_unsigned. unfold wrap8, bv_wrap, bv_modulus. cbn [Z.of_N].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma wrap32_range : forall z, 0 <= wrap32 z < 2^32.
Proof. intros z. rewrite wrap32_mod. apply Z.mod_pos_bound. lia. Qed.

(** stated over an abstract buffer, so no conversion runs crc32_model on a concrete list *)
Lemma icrc32_upd_eq : forall c buf, icrc32_upd c buf = DeflateLz.crc32_upd c buf.
Proof. reflexivity. Qed.

Lemma wrap8_range : forall z, 0 <= wrap8 z < 256.
Proof.
  intros z. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). lia.
Qed.

Definition PC_EL_SK : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x13e0)%Z).   (* FEXTRA off: ld a2,48(s11) (head) *)
Definition PC_EL_NB : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1404)%Z).   (* the NEEDBITS(16) entry: mv a3,s9 *)
Definition PC_EL_L : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1414)%Z).    (* its loop head: bnez a1 (have) *)
Definition PC_EL_T : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1464)%Z).    (* past it: ld a4,48(s11) (head) *)

(** the loop's registers: a1 have, a3 / a5 next, a7 bits, s6 hold, a2 the flags (v12); s8 / s9 / s2 the loop's start *)
Definition ELL (X : ictx) (v12 : word) (r0 r : iregs) (q : iscrh) : Prop :=
  h11 q = wz (ir_have r) /\ h13 q = wz (il_NI (ix_L X) + ir_next r) /\ h15 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h17 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h24 q = wz (ir_have r0) /\ h25 q = wz (il_NI (ix_L X) + ir_next r0) /\ h18 q = wz (ir_bits r0)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2) /\ h12 q = v12.

(** at PC_EL_T: s9 next, s8 have, s6 hold, a1 flush, a3 s0, a2 the flags (s2 is not the bits: INITBITS follows) *)
Definition ELT (X : ictx) (v12 : word) (r0 r1 : iregs) (q : iscrh) : Prop :=
  h25 q = wz (il_NI (ix_L X) + ir_next r1) /\ h24 q = wz (ir_have r1) /\ h22 q = wz (ir_hold r1)
  /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X))
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2) /\ h12 q = v12.

Lemma el_loop : forall f X s c r0 r q v12 ms,
  ILOOPh X (mkW s c r) PC_EL_L q ms -> ELL X v12 r0 r q ->
  ix_ok X -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt usegs (NBGq X s c (NEEDBITS_k f 16 (mkW s c r)) PC_EL_T (ELT X v12 r0)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] v12 ms
    HL HQ XO HREGS HPL0 HAV0 HB0 Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). unfold ELL in HQ. hred_in HQ. cbn [w_s w_c w_r] in HMEM.
  destruct HQ as (E11 & E13 & E15 & E17 & E22 & E24 & E25 & E18 & E9 & E10 & E12). subst. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  pose proof (pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (pulled_eqs r0 r HPL0) as (PE1 & PE2 & PE3 & PE4 & PE5).
  assert (HAV : ir_have r < 2^31) by lia.
  unfold PC_EL_L. ix_open XO.
  zs. br_cases K.                     (* bnez a1 (have) *)
  - (* have > 0: one byte *)
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    pose proof (pulled_trans r0 r (RefInflateArmLib.pullr c r) HB0 HPL0 HPL1) as HPL01.
    pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    do 2 zs. zs. br_true.             (* add a3,a3,1; li a6,2; bgeu a3,a6 (UBSan: next + 1 does not wrap) *)
    do 2 zs. clear RD.                (* mv a4,a7; lbu a7,0(a5) *)
    do 7 zs. rewrite <- Pin. rewrite !pull_shift by lia.   (* add a6; addw a1; li t0; sll a5; add s6; add a7; mv a5 *)
    zs. br_cases K3.                  (* bltu a4,t0 *)
    +
      rewrite (NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity
                 | unfold ELL; hred; rewrite ?E1, ?E2, ?E5, ?E6; repeat split; ireg
                 | exact XO | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      do 4 zs.                        (* mv s9,a6; mv s8,a1; ld a1,136(sp); mv a3,s0 *)
      apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPh_intro; try reflexivity. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * unfold ELT. hred. rewrite ?E1, ?E2, ?E5, ?E6. repeat split; ireg.
  - (* have 0:          , the leave stub *)
    rewrite (NB_dry f 16 s c r) by lia.
    do 12 zs. rewrite land_ones32, shl3 by lia.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

(** NEEDBITS(16) from its entry         (bits below 16) *)
Lemma el_nb16 : forall X s c r q v12 ms,
  ILOOPh X (mkW s c r) PC_EL_NB q ms -> hhome X r q -> h12 q = v12 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 ->
  evt usegs (NBGq X s c (NEEDBITS 16 (mkW s c r)) PC_EL_T (ELT X v12 r)) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] v12 ms HL HQ E12 XO HREGS Pin Pin1 HB.
  unfold hhome in HQ. hred_in HQ. hred_in E12. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->). subst x12.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  unfold PC_EL_NB. ix_open XO. rewrite NB_top.
  do 4 zs.                            (* mv a3,s9; mv a7,s2; mv a1,s8; mv a5,s9 *)
  eapply (el_loop 8%nat X s c r r);
    [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold ELL; hred; repeat split; ireg | exact XO
    | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** FEXTRA off, from        : state->head is NULL, mode := EXTRA (       ), into EXTRA *)
Lemma el_skip : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_EL_SK q ms -> hhome X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> Z.land (is_flags s) 1024 = 0 -> 0 <= is_length s < 2^32 ->
  evt usegs (fun ms' => IPOST X (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM F0 HLEN.
  unfold hhome in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  rewrite (arm_EXLEN_skip_run s c r F0).
  pose proof XO as XO0.
  clear RH PL PHD.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_EL_SK. zs. rewrite Phd. zs. try br_true.   (* ld a2,48(s11) (head); beqz *)
  do 2 zs.                            (* add a2,ra,-24; sw mode *)
  itr_groups MUf WMf.
  eapply (ex_core X (iset_mode s EXTRA) c r).
  - eapply ILOOPh_intro; try reflexivity. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  - unfold hhome. hred. repeat split; ireg.
  - exact XO0.
  - exact HREGS.
  - eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
      | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
  - reflexivity.
  - exact HLEN.
Qed.

(** past NEEDBITS 16, from        : length := hold; with the header crc on, CRC2 of hold at sp + 148; INITBITS,
    mode EXTRA, into EXTRA *)
Lemma el_tl : forall X s c r q v12 ms,
  ILOOPh X (mkW s c r) PC_EL_T q ms -> ELT X v12 r r q -> bv_unsigned v12 = is_flags s ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN ->
  evt usegs (fun ms' => IPOST X (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] v12 ms HL HQ E12 XO HREGS HP HM.
  unfold ELT in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (L512 : Z.land (is_flags s) 512 = 0 \/ Z.land (is_flags s) 512 = 512)
    by (rewrite (land_pow2' (is_flags s) 9 512) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 9); auto).
  pose proof XO as XO0.
  clear RH PL PHD.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_EL_T. zs. rewrite Phd.    (* ld a4,48(s11) (head) *)
  zs.                                 (* sw s6,92(s11): length := hold *)
  zs. try br_true.                    (* beqz a4 *)
  zs. rewrite ?E12.                   (* and a2,a2,512 *)
  unfold el_s1, hcrc_on. rewrite W4.
  destruct L512 as [H0|H1].
  - (* no header crc:        , INITBITS, mode EXTRA, into EXTRA *)
    rewrite H0. cbn [Z.eqb negb andb]. zs. try br_true.
    do 4 zs.                          (* li s6,0; li s2,0; add a2,ra,-24; sw mode *)
    itr_groups MUf WMf.
    eapply (ex_core X (iset_mode (iset_length s (wrap32 (ir_hold r))) EXTRA) c (irset_bits (irset_hold r 0) 0)).
    + eapply ILOOPh_intro; try reflexivity.
      apply IMEM_intro; inorm;
        [ exists j0, jf; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA; first [apply le4_wrap32| symmetry; apply le4_wrap32]| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + unfold hhome. hred. ired. repeat split; ireg.
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
    + reflexivity.
    + apply wrap32_range.
  - (* the header crc (wrap & 4 is on): CRC2 of hold at sp + 148 (       ..       ) *)
    rewrite H1. cbn [Z.eqb negb andb]. zs. try br_false.   (* beqz a2 *)
    rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.            (* lbu a2,16(s11) *)
    zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. try br_true.   (* and 4; bnez *)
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
    (* the crc as the model's wrap8 list, by a REWRITE (icrc32_upd_eq) below, never by conversion (W5N's note: at a
       concrete list the kernel unfolds crc32_model and its xt towers grow exponentially) *)
    lazymatch goal with |- context [DeflateLz.crc32_upd ?k ?l] =>
      replace (DeflateLz.crc32_upd k l) with (DeflateLz.crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
        by (cbn [map]; rewrite !byte_wrap8; reflexivity) end.
    do 12 zs.   (* ld ra; mv a1,a0; li a0,-2; li s6,0; li s2,0; sd check;          ; ld a1,136(sp); mv a3,s0;          ; add a2,ra,-24; sw mode *)
    frame_merge4u FRM.
    itr_groups MUf WMf.
    change (is_check (iset_length s (wrap32 (ir_hold r)))) with (is_check s).
    rewrite icrc32_upd_eq.
    eapply (ex_core X _ c (irset_bits (irset_hold r 0) 0)).
    + eapply ILOOPh_intro; try reflexivity.
      apply IMEM_intro; inorm;
        [ eexists _, _; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA; first [apply le4_wrap32| symmetry; apply le4_wrap32]
                              | exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + unfold hhome. hred. ired. repeat split; ireg.
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| | reflexivity..| exact HISR| bk_keep].
      cbn [is_check iset_mode iset_check iset_length].
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_range.
    + reflexivity.
    + cbn [is_length iset_mode iset_check iset_length]. exact (wrap32_range (ir_hold r)).
Qed.

(** FEXTRA on, from the NEEDBITS(16) entry         (the dispatch's, or OS's fall-through), at PATGz *)
Lemma el_lp : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_EL_NB q ms -> hhome X r q -> bv_unsigned (h12 q) = is_flags s ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> Z.land (is_flags s) 1024 <> 0 -> ir_bits r < 16 ->
  evt usegs (fun ms' => IPOST X (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r q ms HL HQ E12 XO HREGS HP HM F1 HB.
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  eapply evt_cut.
  { exact (el_nb16 X s c r q (h12 q) ms HL HQ eq_refl XO HREGS Pin Pin1 HB). }
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_EXLEN_leave s c r _ F1 EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      eapply PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]. }
  rewrite (arm_EXLEN_run s c r r1 F1 EN).
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATGz X (mkW s c r1))
    by (eapply PATGz_regs; [exact HP| assumption| assumption| assumption| intros E; rewrite HM in E; discriminate E]).
  assert (HQ2 : ELT X (h12 q) r1 r1 q1) by (unfold ELT in *; rewrite EPUT; exact HQ1).
  exact (el_tl X s c r1 q1 (h12 q) ms1 HJ HQ2 E12 XO HREGS1 HP1 HM).
Qed.

(** the EXLEN arm from         at the canonical registers (hhome), at PATGz *)
Lemma el_core : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_EXLEN q ms -> hhome X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 ->
  evt usegs (fun ms' => IPOST X (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HLEN.
  pose proof HQ as HQ0.
  unfold hhome in HQ. hred_in HQ. destruct HQ as (E9 & E10 & E11 & E13 & E18 & E22 & E24 & E25).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (L1024 : Z.land (is_flags s) 1024 = 0 \/ Z.land (is_flags s) 1024 = 1024)
    by (rewrite (land_pow2' (is_flags s) 10 1024) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 10); auto).
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred. subst x9 x10 x11 x13 x18 x22 x24 x25.
  pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
  unfold PC_EXLEN. zs. zs. rewrite ?zx32_lit by lia. rewrite ?(Z.mod_small (is_flags s) (2^32)) by lia.   (* lwu a2; and a4 *)
  destruct L1024 as [H0|H1].
  - (* FEXTRA off:         *)
    rewrite H0. zs. try br_true.
    eapply (el_skip X s c r);
      [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold hhome; hred; repeat split; ireg
      | exact XO | exact HREGS | exact HP | exact HM | exact H0 | exact HLEN ].
  - assert (F1 : Z.land (is_flags s) 1024 <> 0) by (rewrite H1; discriminate).
    rewrite H1. zs. try br_false.
    zs. zs. br_cases KB; rewrite ?unsigned_lit in KB by lia.   (* li a4,15; bgeu a4,s2 *)
    + (* bits <= 15: the NEEDBITS(16) entry (       ) *)
      eapply (el_lp X s c r);
        [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold hhome; hred; repeat split; ireg
        | hred; first [rewrite zx32_lit by lia; apply Z.mod_small; lia | rewrite unsigned_lit by lia; reflexivity]
        | exact XO | exact HREGS | exact HP | exact HM | exact F1 | lia ].
    + (* bits > 15:          , the tail *)
      zs.
      assert (EN : NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r)) by (rewrite NB_top; apply NB_done; lia).
      rewrite (arm_EXLEN_run s c r r F1 EN).
      eapply (el_tl X s c r).
      * eapply ILOOPh_intro; try reflexivity. exact HMEM.
      * unfold ELT. hred. repeat split; ireg.
      * first [rewrite zx32_lit by lia; apply Z.mod_small; lia | rewrite unsigned_lit by lia; reflexivity].
      * exact XO.
      * exact HREGS.
      * exact HP.
      * exact HM.
Qed.

(** the EXLEN arm from its dispatch entry, at PATGz *)
Lemma arm_EXLEN_okz : forall flush, arm_stmtz flush EXLEN PC_EXLEN arm_EXLEN.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  destruct (ILOOPh_of_ILOOP X (mkW s c r) PC_EXLEN _ x12 ms HL) as (q & HLh & _ & _ & HH).
  exact (el_core X s c r q ms HLh HH XO HREGS HP HM HLEN).
Qed.
