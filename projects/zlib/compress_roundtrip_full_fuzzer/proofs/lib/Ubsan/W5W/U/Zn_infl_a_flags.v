(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (                  , the UBSan bridge, my gzip-header family): inflate's FLAGS arm on the 1.3.1 UBSan
   round-trip image (ZL2W/RtImageU), at PATGz (       's W5N/P/Zn_infl_a_flags.v md5          decomposition, restated
   on the U register shapes ILOOPh / iscrh), and BAD at PATGz. U code:
   -         li 15; bltu bits to        : cannot happen (PATGz: FLAGS has 0 or 8 bits);        : a1 = a6 = next,
     a2 = a5 = bits, s3 = have; the NEEDBITS(16) loop         (bnez s3, else           the leave stub D (reads s8 /
     s9 / s2); the UBSan next + 1 check; one byte; s10 next, s3 have, a2 bits, a3 = s0); its exit          , so it
     ends at exactly 16 bits and hold < 2^16;
   -         (fl_ck): flags := hold (sw); a1 = flush; method byte not 8: BAD unknown compression method (       );
     flags & 0xe000: BAD unknown header flags set (       ); both through         (msg, mode BAD (ra), s9 / s8 / s2
     written back) to the dispatch;
   -        : state->head is NULL; with the header crc on (hold & 0x200, wrap & 4), CRC2 of hold at sp + 148
     (       , UBSan's sp + 148 check, the U crc32 contract);
   -         (fl_fin): INITBITS, mode := TIME (ra - 27), s8 = s3, into TIME's NEEDBITS(32) entry         with s9 stale
     (W5W/U/Zn_infl_a_time.tm_lp at TMN, which does not read s9).
   The model: W5N/P/Zn_gzh_model.arm_FLAGS_* . The crc's model list becomes the machine's by rewrite (icrc32_upd_eq). *)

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
  fl_s1, fl_s2, arm_FLAGS_* *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_loop0.  (* PC_FLAGS,
  PC_BAD *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_gz_kit.      (*
  zx8_lit, bytes_at_rd2, frame_merge4u *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_gzh_kit.     (* land_pow2'
  *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_crc_kit.     (*
  crc32_callU *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_exlen. (* le1_wz_any,
  byte_wrap8, icrc32_upd_eq, wrap8_range *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_time. (* TMN, tm_lp
  *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_a_term.   (*
  arm_BAD_eq *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.   (* crc32_upd_range;
  qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.SymEx2Expr.     (* land_upper;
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
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast
    | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I |
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast
                    | k1_zsep_fast | lia
                        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.isep |
                          zsep ] ]
        | lia ].

Definition PC_FL_L : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x3fc)%Z).    (* the NEEDBITS(16) loop head: bnez s3 (have) *)
Definition PC_FL_C : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x7b4)%Z).    (* past it: zext.b a4,s6 (the method byte) *)
Definition PC_FL_F : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x11c0)%Z).    (* INITBITS, mode := TIME *)

(** the loop's registers: s3 have, a6 / a1 next, a5 / a2 bits, s6 hold; s8 / s9 / s2 the loop's start (stub D's) *)
Definition FLL (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h19 q = wz (ir_have r) /\ h16 q = wz (il_NI (ix_L X) + ir_next r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h15 q = wz (ir_bits r) /\ h12 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h24 q = wz (ir_have r0) /\ h25 q = wz (il_NI (ix_L X) + ir_next r0) /\ h18 q = wz (ir_bits r0)
  /\ h13 q = wz (il_S (ix_L X)) /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

(** at PC_FL_C: s10 next, s3 have, a2 bits, s6 hold, a3 s0 *)
Definition FLT (X : ictx) (r0 r1 : iregs) (q : iscrh) : Prop :=
  h26 q = wz (il_NI (ix_L X) + ir_next r1) /\ h19 q = wz (ir_have r1) /\ h12 q = wz (ir_bits r1) /\ h22 q = wz (ir_hold r1)
  /\ h13 q = wz (il_S (ix_L X)) /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

(** at PC_FL_F: s3 have, s10 next, a1 flush, a3 s0 *)
Definition FLF (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h19 q = wz (ir_have r) /\ h26 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X)) /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2).

Lemma fl_loop : forall f X s c r0 r q ms,
  ILOOPh X (mkW s c r) PC_FL_L q ms -> FLL X r0 r q ->
  ix_ok X -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt usegs (NBGq X s c (NEEDBITS_k f 16 (mkW s c r)) PC_FL_C (FLT X r0)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms
    HL HQ XO HREGS HPL0 HAV0 HB0 Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). unfold FLL in HQ. hred_in HQ. cbn [w_s w_c w_r] in HMEM.
  destruct HQ as (E19 & E16 & E11 & E15 & E12 & E22 & E24 & E25 & E18 & E13 & E9 & E10). subst. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  pose proof (pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (pulled_eqs r0 r HPL0) as (PE1 & PE2 & PE3 & PE4 & PE5).
  assert (HAV : ir_have r < 2^31) by lia.
  unfold PC_FL_L. ix_open XO.
  zs. br_cases K.                     (* bnez s3 (have) *)
  - (* have > 0: one byte *)
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    pose proof (pulled_trans r0 r (RefInflateArmLib.pullr c r) HB0 HPL0 HPL1) as HPL01.
    pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    do 2 zs. zs. br_true.             (* add a1,a1,1; li a3,2; bgeu a1,a3 (UBSan: next + 1 does not wrap) *)
    do 3 zs. clear RD.                (* mv a4,a5; add s10,a6,1; lbu a3,0(a6) *)
    do 8 zs. rewrite <- Pin. rewrite !pull_shift by lia.   (* addw s3; add a5; li a7; sll a3; add s6; addw a2; mv a6; mv a3 *)
    zs. br_cases K3.                  (* bltu a4,a7 *)
    +
      rewrite (NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity
                 | unfold FLL; hred; rewrite ?E1, ?E2, ?E5, ?E6; repeat split; ireg
                 | exact XO | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs.                             (*           *)
      apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPh_intro; try reflexivity. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * unfold FLT. hred. rewrite ?E1, ?E2, ?E5, ?E6. repeat split; ireg.
  - (* have 0:          , the leave stub D *)
    rewrite (NB_dry f 16 s c r) by lia.
    do 10 zs. rewrite ?land_ones32, ?shl3 by lia.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

(** NEEDBITS(16) from the arm's entry         (bits below 16) *)
Lemma fl_nb16 : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_FLAGS q ms -> hhome X r q ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 ->
  evt usegs (NBGq X s c (NEEDBITS 16 (mkW s c r)) PC_FL_C (FLT X r)) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS Pin Pin1 HB.
  unfold hhome in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->).
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  unfold PC_FLAGS. ix_open XO. rewrite NB_top.
  zs. zs. br_false.                   (* li a1,15; bltu a1,s2: the bits are below 16 *)
  do 5 zs.                            (* mv a1,s9; mv a2,s2; mv a5,s2; mv s3,s8; mv a6,s9 *)
  eapply (fl_loop 8%nat X s c r r);
    [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold FLL; hred; repeat split; ireg | exact XO
    | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** from        : INITBITS, mode := TIME, s8 = s3, into TIME's NEEDBITS(32) entry (       ). s is the state with
    flags := hold and the check FLAGS's crc left; its PATGz is stated at mode TIME (at FLAGS it would need 0 / 8 bits) *)
Lemma fl_fin : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_FL_F q ms -> FLF X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW (iset_mode s TIME) c r) -> 0 <= is_length s < 2^32 ->
  evt usegs (fun ms' => IPOST X (arm_TIME (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_TIME (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HLEN.
  unfold FLF in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  (* the facts about s itself (the window transport after the mode store looks for is_window_blk s) *)
  ired_in P1. ired_in Pwb. ired_in Phd. ired_in P4. ired_in P5. ired_in P6. ired_in Pwin. ired_in PL. ired_in PHD.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (HP0 : PATGz X (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0)))
    by (eapply PATGz_regs; [exact HP| reflexivity| reflexivity| reflexivity| intros E; discriminate E]).
  pose proof XO as XO0.
  clear RH.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_FL_F. do 5 zs.            (* li s2,0; li s6,0; add a2,ra,-27; sw mode; mv s8,s3 *)
  itr_groups MUf WMf.
  eapply (tm_lp X (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0)).
  - eapply ILOOPh_intro; try reflexivity. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  - unfold TMN. hred. ired. repeat split; ireg.
  - exact XO0.
  - exact REGS0.
  - exact HP0.
  - reflexivity.
  - exact HLEN.
  - cbn [ir_bits irset_bits irset_hold]. lia.
Qed.

(** past NEEDBITS 16 (exactly 16 bits) *)
Definition fl_res (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
  if negb (Z.land (swrap32 (ir_hold r1)) 255 =? Z_DEFLATED)
  then ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_compression_method) r1)
  else if negb (Z.land (swrap32 (ir_hold r1)) 57344 =? 0)
  then ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_header_flags_set) r1)
  else arm_TIME (mkW (iset_mode (fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)).

Lemma arm_FLAGS_res : forall s c r r1, NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> arm_FLAGS (mkW s c r) = fl_res s c r1.
Proof.
  intros s c r r1 HN. unfold fl_res.
  destruct (Z.eqb_spec (Z.land (swrap32 (ir_hold r1)) 255) Z_DEFLATED) as [M|M]; cbn [negb].
  - destruct (Z.eqb_spec (Z.land (swrap32 (ir_hold r1)) 57344) 0) as [F|F]; cbn [negb].
    + apply arm_FLAGS_run; assumption.
    + apply arm_FLAGS_bad2; assumption.
  - apply arm_FLAGS_bad1; assumption.
Qed.

(** from         past NEEDBITS 16 (hold < 2^16): the method byte, the reserved flags, then the header crc and fl_fin.
    r0 is a register file at which PATGz holds (the pre-NEEDBITS one; at FLAGS r itself has 16 bits) *)
Lemma fl_ck : forall X s c r0 r q ms,
  ILOOPh X (mkW s c r) PC_FL_C q ms -> FLT X r r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r0) -> ir_put r = ir_put r0 -> ir_out r = ir_out r0 -> ir_left r = ir_left r0 ->
  is_mode s = FLAGS -> 0 <= is_length s < 2^32 -> ir_hold r < 65536 ->
  evt usegs (fun ms' => IPOST X (fl_res s c r) ms' /\ LINV X (wof (fl_res s c r))) ms.
Proof.
  intros X s c r0 r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms
    HL HQ XO HREGS HP EPUT EOUT ELEFT HM HLEN HH.
  unfold FLT in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  rewrite <- EPUT in P7. rewrite <- EOUT, <- ELEFT in P8.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
  assert (SW : swrap32 (ir_hold r) = ir_hold r) by (apply swrap32_id; lia).
  assert (L255 : 0 <= Z.land (ir_hold r) 255 < 256) by exact (wrap8_range (ir_hold r)).
  unfold fl_res, fl_s2, fl_s1. rewrite !SW.
  pose proof XO as XO0.
  clear RH PL PHD.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_FL_C. do 4 zs.            (* zext.b a4,s6; li a5,8; sw s6,24(s11) (flags := hold); ld a1,136(sp) *)
  zs. br_cases KM; rewrite ?unsigned_lit in KM by lia.   (* bne a4,a5 *)
  - (* the method byte is not 8: BAD unknown compression method (       ,        , back to the dispatch) *)
    replace (Z.land (ir_hold r) 255 =? Z_DEFLATED) with false by (symmetry; apply Z.eqb_neq; unfold Z_DEFLATED; exact KM).
    cbn [negb].
    do 8 zs.                          (* auipc / add a4 (msg); sd msg; sw ra (mode BAD); mv s9,s10; mv s8,s3; mv s2,a2;           *)
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. right; right.
      eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| right; reflexivity| right; left; reflexivity| exact P6
        | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact HISR| bk_keep].
  - replace (Z.land (ir_hold r) 255 =? Z_DEFLATED) with true by (symmetry; apply Z.eqb_eq; unfold Z_DEFLATED; exact KM).
    cbn [negb].
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.SymEx2Expr.land_upper (ir_hold r)
      57344 ltac:(lia)) as L57.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.SymEx2Expr.land_upper (ir_hold r)
      512 ltac:(lia)) as L512r.
    zs. zs.                           (* lui a4,0xe; and a4,s6,a4 *)
    zs. br_cases KF; rewrite ?unsigned_lit in KF by lia.   (* beqz a4 *)
    + (* no reserved flags: state->head is NULL (       ), then the header crc (hold & 0x200, wrap & 4) *)
      replace (Z.land (ir_hold r) 57344 =? 0) with true by (symmetry; apply Z.eqb_eq; exact KF).
      cbn [negb].
      assert (GZH : GZF (ir_hold r)).
      { unfold GZF. split; [|split; [exact KM| exact KF]].
        destruct (Z.eq_dec (ir_hold r) 0) as [E|E]; [rewrite E in KM; discriminate KM| lia]. }
      unfold hcrc_on.
      change (is_flags (iset_flags s (ir_hold r))) with (ir_hold r).
      change (is_wrap (iset_flags s (ir_hold r))) with (is_wrap s).
      rewrite W4.
      assert (L512 : Z.land (ir_hold r) 512 = 0 \/ Z.land (ir_hold r) 512 = 512)
        by (rewrite (land_pow2' (ir_hold r) 9 512) by (reflexivity || lia); destruct (Z.testbit (ir_hold r) 9); auto).
      zs. rewrite Phd. zs. try br_true.   (* ld a2,48(s11) (head); beqz *)
      zs.                             (* and a2,s6,512 *)
      destruct L512 as [H0|H1].
      * (* no header crc: on to         *)
        rewrite H0. cbn [Z.eqb negb andb]. zs. try br_true.
        itr_groups MUf WMf.
        eapply (fl_fin X (iset_flags s (ir_hold r)) c r).
        -- eapply ILOOPh_intro; try reflexivity. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        -- unfold FLF. hred. repeat split; ireg.
        -- exact XO0.
        -- exact HREGS.
        -- eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold TIME, FLAGS, HCRC; cbn; lia
             | right; right; exact GZH| exact P6
             | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact HISR| bk_keep].
        -- exact HLEN.
      * (* the header crc (wrap & 4 is on): CRC2 of hold at sp + 148 (       ..       ) *)
        rewrite H1. cbn [Z.eqb negb andb]. zs. try br_false.
        rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.               (* lbu a2,16(s11) *)
        zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. try br_false.   (* and 4; beqz *)
        zs. zs.                       (* li a0,-1; add a1,sp,148 *)
        zs. rewrite le1_wz_any. mem_after_store.   (* sb s6,148(sp) *)
        zs. br_true.                  (* bne a1,a0 (UBSan: sp + 148 is not the all-ones pointer) *)
        zs. zs.                       (* ld a0 check; srl a1,s6,8 *)
        zs. rewrite le1_wz_any. mem_after_store.   (* sb a1,149(sp) *)
        zs. zs. zs.                   (* add a1,sp,148; li a2,2; jal crc32 *)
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
          | cbv beta; unfold
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_adler32_iface.adler32_postS;
            rewrite ?E256; post_call usegs mm ] end.
        try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
        lazymatch goal with |- context [DeflateLz.crc32_upd ?k ?l] =>
          replace (DeflateLz.crc32_upd k l) with (DeflateLz.crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
            by (cbn [map]; rewrite !byte_wrap8; reflexivity) end.
        do 6 zs.                      (* ld ra,80(sp); mv a1,a0; li a0,-2; sd check; ld a1,136(sp); mv a3,s0 *)
        frame_merge4u FRM.
        itr_groups MUf WMf.
        rewrite icrc32_upd_eq.
        eapply (fl_fin X (iset_check (iset_flags s (ir_hold r)) (DeflateLz.crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])) c r).
        -- eapply ILOOPh_intro; try reflexivity.
           apply IMEM_intro; inorm;
             [ eexists _, _; exact FRM | exact STK
             | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
             | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
             | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
        -- unfold FLF. hred. repeat split; ireg.
        -- exact XO0.
        -- exact HREGS.
        -- eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold TIME, FLAGS, HCRC; cbn; lia
             | right; right; exact GZH|
             | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact HISR| bk_keep].
           cbn [is_check iset_mode iset_check iset_flags].
           apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range.
             intros b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_range.
        -- cbn [is_length iset_check iset_flags]. exact HLEN.
    + (* reserved flags set: BAD unknown header flags set (       ,        , back to the dispatch) *)
      replace (Z.land (ir_hold r) 57344 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KF).
      cbn [negb].
      do 9 zs.                        (* auipc / add a4 (msg);          ; sd msg; sw ra; mv s9; mv s8; mv s2;           *)
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * cbn [wof]. right; right.
        eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| right; reflexivity| right; left; reflexivity| exact P6
          | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact HISR| bk_keep].
Qed.

(** from the arm's entry         at the canonical registers (hhome), at PATGz (FLAGS: 0 or 8 bits) *)
Lemma fl_lp : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_FLAGS q ms -> hhome X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = FLAGS -> 0 <= is_length s < 2^32 ->
  evt usegs (fun ms' => IPOST X (arm_FLAGS (mkW s c r)) ms' /\ LINV X (wof (arm_FLAGS (mkW s c r)))) ms.
Proof.
  intros X s c r q ms HL HQ XO HREGS HP HM HLEN.
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & _ & _ & _ & _ & PFB & _). cbn [w_s w_c w_r] in *.
  assert (HB : ir_bits r = 0 \/ ir_bits r = 8) by exact (PFB HM).
  eapply evt_cut.
  { exact (fl_nb16 X s c r q ms HL HQ XO HREGS Pin Pin1 ltac:(lia)). }
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_FLAGS_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & HB1 & _).
      eapply PATGz_pulled16; [exact HP| exact HPL| exact HB1]. }
  rewrite (arm_FLAGS_res s c r r1 EN).
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & HB16 & HB24)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & Hk & _ & _ & _ & EB & _ & HH & EPUT & ELEFT & _ & EOUT & _).
  assert (B16 : ir_bits r1 = 16) by lia.
  assert (HH16 : ir_hold r1 < 65536) by (rewrite B16 in HH; change (2^16) with 65536 in HH; lia).
  assert (HQ2 : FLT X r1 r1 q1) by (unfold FLT in *; rewrite EPUT; exact HQ1).
  exact (fl_ck X s c r r1 q1 ms1 HJ HQ2 XO HREGS1 HP EPUT EOUT ELEFT HM HLEN HH16).
Qed.

(** the FLAGS arm from its dispatch entry, at PATGz *)
Lemma arm_FLAGS_okz : forall flush, arm_stmtz flush FLAGS PC_FLAGS arm_FLAGS.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  destruct (ILOOPh_of_ILOOP X (mkW s c r) PC_FLAGS _ x12 ms HL) as (q & HLh & _ & _ & HH).
  exact (fl_lp X s c r q ms HLh HH XO HREGS HP HM HLEN).
Qed.

(** BAD at PATGz: Zg_infl_a_term.arm_BAD_ok's (U PC_BAD is PC_LEAVE: no step) *)
Lemma arm_BAD_okz : forall flush, arm_stmtz flush BAD PC_BAD arm_BAD.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM. rewrite arm_BAD_eq.
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  apply evt_done. split; [| cbn [wof]; right; right; exact HP].
  cbn [IPOST]. eapply ILEAVE_intro; ired; try ireg.
  eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.
