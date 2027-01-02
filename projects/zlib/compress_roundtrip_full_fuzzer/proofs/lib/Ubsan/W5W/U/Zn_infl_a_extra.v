(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (                  , the UBSan bridge, my gzip-header family): inflate's EXTRA arm on the 1.3.1 UBSan
   round-trip image (ZL2W/RtImageU), at PATGz (       's W5N/P/Zn_infl_a_extra.v md5          decomposition, restated
   on the U register shapes ILOOPh / iscrh). U code:
   -         lwu flags; and 1024 (FEXTRA); bnez to        . Off: a2 = next,           (length := 0, mode := NAME
     (ra - 23), next = a2) and on into NAME (       );
   -        : a4 = length (lw, sign-extended), s10 = a4, bltu a4,have keeps it, else s10 = have: copy = min;
   -        : copy 0: a2 = next,          : length not 0 leaves (                                     ), else NAME;
   - head is NULL (                       ); with the header crc on (flags & 0x200 in a2, wrap & 4) check =
     crc32(check, next, copy) (Zn_crc_kit.crc32_callU);
   -        : a2 = next + copy (three UBSan checks), have -= copy, length -= copy (subw, sw), a1 = flush, a3 = s0,
     bnez length to the leave        , else length := 0, mode := NAME, next = a2, into NAME (Zn_infl_a_name.nm_core).
   The model: W5N/P/Zn_gzh_model.arm_EXTRA_* (image-free, live). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_gzh_model.   (* image-free:
  ex_copy, ex_s1, arm_EXTRA_* *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_loop0.  (* PC_EXTRA,
  PC_NAME *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_gz_kit.      (*
  zx8_lit, zx32_lit *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_gzh_kit.     (* land_pow2',
  sx32_small / big, iin_slice_bytes *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_crc_kit.     (*
  crc32_callU, map_unsigned_bytes *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_hcrc. (* HCT *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_name. (* nm_core *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.   (* crc32_upd_range,
  arr_slice_In; qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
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
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast | lia
                        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.isep | zsep ] ]
        | lia ].

(** lw length (sign-extended), subw copy: the stored word and the zero test (W5N's, image-free) *)
Lemma len_cell : forall L n, 0 <= L < 2^32 -> le4 (wz (bv_swrap 32 (bv_unsigned (sx32 (wz L)) - n))) = le4 (wz (L - n)).
Proof.
  intros L n HL. apply le4_wz_mod. unfold sx32. rewrite (unsigned_lit L) by lia. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296 in *.
  Z.div_mod_to_equations. lia.
Qed.

Lemma len_sub_zero : forall L n, 0 <= L < 2^32 -> 0 <= L - n < 2^32 ->
  (Z.land (bv_swrap 32 (bv_unsigned (sx32 (wz L)) - n)) 18446744073709551615 = 0 <-> L - n = 0).
Proof.
  intros L n HL HN. unfold sx32. rewrite (unsigned_lit L) by lia. rewrite !Z_to_bv_unsigned.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296 in *.
  split; intros E; Z.div_mod_to_equations; lia.
Qed.

Definition PC_EX_C : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x14d0)%Z).    (* beqz s10 (copy) *)
Definition PC_EX_N : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1748)%Z).    (* the counts: sll a1,s10,32 *)

Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** the counts (       ..       : next + copy with its UBSan checks, have -= copy, length -= copy, a1 flush, a3 s0),
    then the length test (       ): the leave (       ), or length := 0, mode := NAME, into NAME. s is the state with
    the check the header crc left *)
Lemma ex_cnt : forall X s c r q ms C,
  ILOOPh X (mkW s c r) PC_EX_N q ms -> HCT X r q -> h26 q = wz C ->
  1 <= C <= ir_have r -> C <= is_length s ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXTRA -> 0 <= is_length s < 2^32 ->
  evt usegs (fun ms' =>
    IPOST X (if negb (is_length (iset_length s (wrap32 (is_length s - C))) =? 0)
             then ALeave (mkW (iset_length s (wrap32 (is_length s - C))) c (cm_r1 r C))
             else arm_NAME (mkW (iset_mode (iset_length (iset_length s (wrap32 (is_length s - C))) 0) NAME) c (cm_r1 r C))) ms'
    /\ LINV X (wof (if negb (is_length (iset_length s (wrap32 (is_length s - C))) =? 0)
                    then ALeave (mkW (iset_length s (wrap32 (is_length s - C))) c (cm_r1 r C))
                    else arm_NAME (mkW (iset_mode (iset_length (iset_length s (wrap32 (is_length s - C))) 0) NAME) c (cm_r1 r C))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms C
    HL HQ E26 HC HCL XO HREGS HP HM HLEN.
  unfold HCT in HQ. hred_in HQ. hred_in E26. subst x26.
  destruct HQ as (-> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof Rnh as Rnh'. rewrite Pin in Rnh'.
  assert (HISR : ISR s) by (split; assumption).
  assert (REGS1 : REGS c (cm_r1 r C)).
  { unfold cm_r1, REGS. ired. rewrite wrap32_id by lia.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [split; assumption|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  pose proof XO as XO0.
  clear RH PL PHD.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  rewrite (wrap32_id (is_length s - C)) by lia.
  unfold PC_EX_N. zs. zs. rewrite ?land_ones32 by lia.   (* sll / srl a1: copy, zext *)
  zs.                                  (* add a2,a1,s9 *)
  zs. br_true.                         (* bgeu a2,s9 (UBSan) *)
  zs. br_true.                         (* bnez s9 (UBSan) *)
  zs. br_true.                         (* bnez a2 (UBSan) *)
  do 6 zs.                             (* lw a1,92; subw s8; subw a4; sw a4,92; ld a1,136(sp); mv a3,s0 *)
  zs. br_cases KL.                     (* bnez a4 *)
  - (* length not 0: the leave (       ) *)
    assert (L0 : is_length s - C <> 0) by (intros E; apply KL; apply (proj2 (len_sub_zero (is_length s) C HLEN ltac:(lia))); exact E).
    change (is_length (iset_length s (is_length s - C))) with (is_length s - C).
    replace (negb (is_length s - C =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact L0). cbv iota.
    do 3 zs.                           (* mv s9,a2; ld s10,64(sp); j PC_LEAVE *)
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. unfold cm_r1. eapply ILEAVE_intro; ired; [ireg .. |].
      apply IMEML_intro; inorm;
        [ eexists _, j0, jf; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA; apply len_cell; lia| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + cbn [wof]. right; right. eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; ired; rewrite HM; unfold EXTRA, FLAGS, HCRC; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
  - (* length 0: length := 0, mode := NAME (       ), next = a2, into NAME *)
    assert (L0 : is_length s - C = 0) by (apply (proj1 (len_sub_zero (is_length s) C HLEN ltac:(lia))); exact KL).
    change (is_length (iset_length s (is_length s - C))) with (is_length s - C).
    replace (negb (is_length s - C =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact L0). cbv iota.
    do 4 zs.                           (* sw zero,92; add a4,ra,-23; sw mode; mv s9,a2 *)
    itr_groups MUf WMf.
    eapply (nm_core X (iset_mode (iset_length (iset_length s (is_length s - C)) 0) NAME) c (cm_r1 r C)).
    + eapply ILOOPh_intro; try reflexivity. unfold cm_r1. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + unfold hhome, cm_r1. hred. ired. repeat split; ireg.
    + exact XO0.
    + exact REGS1.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
    + reflexivity.
Qed.

(** at        : s10 the copy, a2 the flags (lwu), a4 the sign-extended length; the canonical registers *)
Definition EXC (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  h26 q = wz (ex_copy s r) /\ bv_unsigned (h12 q) = is_flags s /\ (bv_unsigned (h14 q) = 0 <-> is_length s = 0) /\ hhome X r q.

(** from        , s10 = copy = min (length, have): copy 0 goes to the length test (       ); else the header crc
    over the copy bytes (       ..       ) and the counts (ex_cnt) *)
Lemma ex_tail : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_EX_C q ms -> EXC X s r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXTRA -> 0 <= is_length s < 2^32 -> Z.land (is_flags s) 1024 <> 0 ->
  evt usegs (fun ms' => IPOST X (arm_EXTRA (mkW s c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HLEN F1.
  unfold EXC, hhome in HQ. hred_in HQ.
  destruct HQ as (E26 & E12 & E14 & E9 & E10 & E11 & E13 & E18 & E22 & E24 & E25).
  subst x26 x9 x10 x11 x13 x18 x22 x24 x25.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  assert (CR : 0 <= ex_copy s r <= ir_have r) by (unfold ex_copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
  assert (CRL : ex_copy s r <= is_length s) by (unfold ex_copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
  pose proof XO as XO0.
  iarm_openh_keep HL HMEM. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_EX_C. zs. br_cases KZ; rewrite ?unsigned_lit in KZ by lia.   (* beqz s10 *)
  - (* copy 0: a2 = next, the length test (       ) *)
    rewrite (arm_EXTRA_zero_run s c r F1 KZ).
    do 2 zs.                           (* mv a2,s9;           *)
    zs. br_cases KL.                   (* bnez a4 (length) *)
    + (* length not 0: the leave (       ) *)
      assert (L0 : is_length s <> 0) by (intros E; apply E14 in E; apply KL; exact E).
      replace (negb (is_length s =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact L0). cbv iota.
      do 3 zs.
      apply evt_done. split; [| cbn [wof]; right; right; exact HP].
      eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
    + (* length 0: length := 0, mode := NAME (       ), into NAME *)
      assert (L0 : is_length s = 0) by (apply E14; exact KL).
      replace (negb (is_length s =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact L0). cbv iota.
      do 4 zs.
      itr_groups MUf WMf.
      eapply (nm_core X (iset_mode (iset_length s 0) NAME) c r).
      * eapply ILOOPh_intro; try reflexivity. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * unfold hhome. hred. repeat split; ireg.
      * exact XO0.
      * exact HREGS.
      * eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
      * reflexivity.
  - (* copy > 0: state->head is NULL (       ), the header crc, then the counts (ex_cnt) *)
    rewrite (arm_EXTRA_copy_run s c r F1 KZ). unfold ex_s1.
    assert (CR1 : 1 <= ex_copy s r) by lia.
    assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
    assert (L512 : Z.land (is_flags s) 512 = 0 \/ Z.land (is_flags s) 512 = 512)
      by (rewrite (land_pow2' (is_flags s) 9 512) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 9); auto).
    assert (CKR : 0 <= is_check (cm_s1 s c r (ex_copy s r)) < 2^32).
    { unfold cm_s1. destruct (hcrc_on s); [|exact P6]. cbn [is_check iset_check].
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros b Hb.
      eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact Hb]. intros i _. exact (Rin i). }
    zs. rewrite Phd. zs. try br_true.  (* ld a3,48(s11) (head); beqz *)
    zs. rewrite ?E12.                  (* and a1,a2,512 *)
    destruct L512 as [H0|H1].
    + (* no header crc: beqz to the counts (       ) *)
      assert (ECS : cm_s1 s c r (ex_copy s r) = s) by (unfold cm_s1, hcrc_on; rewrite H0; reflexivity).
      rewrite ECS. rewrite H0. zs. try br_true.
      eapply (ex_cnt X s c r).
      * eapply ILOOPh_intro; try reflexivity. exact HMEM.
      * unfold HCT. hred. repeat split; ireg.
      * hred. ireg.
      * lia.
      * exact CRL.
      * exact XO0.
      * exact HREGS.
      * exact HP.
      * exact HM.
      * exact HLEN.
    + (* the header crc (wrap & 4 is on): check = crc32(check, next, copy) over the input (       ..       ) *)
      rewrite H1. zs. try br_false.
      rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.                       (* lbu a1,16(s11) *)
      zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. try br_false.   (* and 4; beqz *)
      pose proof (iin_slice_bytes m X (ir_next r) (ex_copy s r) IN ltac:(lia) ltac:(lia) ltac:(rewrite <- Pin; lia)) as BY.
      assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) (ex_copy s r)))) = ex_copy s r).
      { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
      pose proof Rnh as Rnh'. rewrite Pin in Rnh'.
      do 4 zs.                         (* ld a0 check; mv a1,s9; mv a2,s10; jal crc32 *)
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply evt_cut;
        [ eapply crc32_callU; [lia| lia| rewrite LSL; lia| rewrite LSL; lia| exact BY| eassumption| rewrite E256; exact STK| rewrite E256; lia
                              | rewrite E256; lia| left; rewrite LSL; lia| rewrite LSL; reflexivity]
        | cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_adler32_iface.adler32_postS; rewrite ?E256; post_call usegs mm ] end.
      try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
      rewrite (map_unsigned_bytes (arr_slice (ix_input X) (ir_next r) (ex_copy s r))).
      2:{ apply Forall_forall. intros b Hb. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact Hb].
          intros i _. rewrite <- Pin. exact (Rin i). }
      rewrite <- Pin.
      do 4 zs.                         (* ld ra,80(sp); mv a1,a0; li a0,-2; sd a1,32(s11) *)
      itr_groups MUf WMf.
      assert (ECS1 : cm_s1 s c r (ex_copy s r) = iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) (ex_copy s r))))
        by (unfold cm_s1, hcrc_on; rewrite H1, W4; reflexivity).
      rewrite ECS1 in CKR |- *.
      eapply (ex_cnt X (iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) (ex_copy s r)))) c r).
      * eapply ILOOPh_intro; try reflexivity. unfold icrc32_upd. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * unfold HCT. hred. repeat split; ireg.
      * hred. ireg.
      * lia.
      * exact CRL.
      * exact XO0.
      * exact HREGS.
      * eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; ired; rewrite HM; unfold EXTRA, FLAGS, HCRC; lia
          | right; right; exact GZ| exact CKR| reflexivity..| exact HISR| bk_keep].
      * exact HM.
      * exact HLEN.
Qed.

(** the EXTRA arm from         at the canonical registers (hhome: the dispatch's, or EXLEN's fall-through), at PATGz *)
Lemma ex_core : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_EXTRA q ms -> hhome X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXTRA -> 0 <= is_length s < 2^32 ->
  evt usegs (fun ms' => IPOST X (arm_EXTRA (mkW s c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM HLEN.
  unfold hhome in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  pose proof XO as XO0.
  iarm_openh_keep HL HMEM. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_EXTRA. zs. zs. rewrite ?zx32_lit by lia. rewrite ?(Z.mod_small (is_flags s) (2^32)) by lia.   (* lwu a2; and a4 *)
  assert (L1024 : Z.land (is_flags s) 1024 = 0 \/ Z.land (is_flags s) 1024 = 1024)
    by (rewrite (land_pow2' (is_flags s) 10 1024) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 10); auto).
  destruct L1024 as [H0|H1].
  - (* FEXTRA off: a2 = next, length := 0, mode := NAME (       ), into NAME *)
    rewrite (arm_EXTRA_skip_run s c r H0). rewrite H0. zs. try br_false.   (* bnez a4 *)
    do 6 zs.                           (* mv a2,s9;          ; sw zero,92; add a4,ra,-23; sw mode; mv s9,a2 *)
    itr_groups MUf WMf.
    eapply (nm_core X (iset_mode (iset_length s 0) NAME) c r).
    + eapply ILOOPh_intro; try reflexivity. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + unfold hhome. hred. repeat split; ireg.
    + exact XO0.
    + exact HREGS.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
    + reflexivity.
  - (* FEXTRA on: copy = min (length, have) over the sign-extended length (       ..       ), then ex_tail *)
    assert (F1 : Z.land (is_flags s) 1024 <> 0) by (rewrite H1; discriminate).
    rewrite H1. zs. try br_true.       (* bnez a4 *)
    zs. zs.                            (* lw a4,92(s11); mv s10,a4 *)
    destruct (Z_lt_le_dec (is_length s) (2^31)) as [LS|LB].
    + rewrite ?(sx32_small (is_length s)) by lia.
      zs. br_cases KB; rewrite ?unsigned_lit in KB by lia.   (* bltu a4,s8 *)
      * (* length < have: copy = length *)
        eapply (ex_tail X s c r).
        -- eapply ILOOPh_intro; try reflexivity. exact HMEM.
        -- unfold EXC, hhome. hred. split; [f_equal; unfold ex_copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia|].
           split; [first [rewrite zx32_lit by lia; apply Z.mod_small; lia | rewrite unsigned_lit by lia; reflexivity]|].
           split; [rewrite unsigned_lit by lia; reflexivity|]. repeat split; ireg.
        -- exact XO0.
        -- exact HREGS.
        -- exact HP.
        -- exact HM.
        -- exact HLEN.
        -- exact F1.
      * (* have <= length: copy = have *)
        zs.                            (* mv s10,s8 *)
        eapply (ex_tail X s c r).
        -- eapply ILOOPh_intro; try reflexivity. exact HMEM.
        -- unfold EXC, hhome. hred. split; [f_equal; unfold ex_copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia|].
           split; [first [rewrite zx32_lit by lia; apply Z.mod_small; lia | rewrite unsigned_lit by lia; reflexivity]|].
           split; [rewrite unsigned_lit by lia; reflexivity|]. repeat split; ireg.
        -- exact XO0.
        -- exact HREGS.
        -- exact HP.
        -- exact HM.
        -- exact HLEN.
        -- exact F1.
    + (* length >= 2^31: the sign-extended length is above have, so copy = have *)
      rewrite ?(sx32_big (is_length s)) by lia.
      zs. br_cases KB; rewrite ?unsigned_lit in KB by lia.
      * exfalso. lia.
      * zs.
        eapply (ex_tail X s c r).
        -- eapply ILOOPh_intro; try reflexivity. exact HMEM.
        -- unfold EXC, hhome. hred. split; [f_equal; unfold ex_copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia|].
           split; [first [rewrite zx32_lit by lia; apply Z.mod_small; lia | rewrite unsigned_lit by lia; reflexivity]|].
           split; [rewrite unsigned_lit by lia; lia|]. repeat split; ireg.
        -- exact XO0.
        -- exact HREGS.
        -- exact HP.
        -- exact HM.
        -- exact HLEN.
        -- exact F1.
Qed.

(** the EXTRA arm from its dispatch entry, at PATGz *)
Lemma arm_EXTRA_okz : forall flush, arm_stmtz flush EXTRA PC_EXTRA arm_EXTRA.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  destruct (ILOOPh_of_ILOOP X (mkW s c r) PC_EXTRA _ x12 ms HL) as (q & HLh & _ & _ & HH).
  exact (ex_core X s c r q ms HLh HH XO HREGS HP HM HLEN).
Qed.
