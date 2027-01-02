(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (                  , the UBSan bridge, my gzip-header family): inflate's COMMENT arm on the 1.3.1 UBSan
   round-trip image (ZL2W/RtImageU), at PATGz (       's W5N/P/Zn_infl_a_comment.v md5          decomposition,
   restated on the U register shapes ILOOPh / iscrh). U code:
   -         lbu flags byte 1; and 16 (FCOMMENT); bnez to        . Off: head is NULL (ld; beqz), mv s3,s9;          ;
   -                    to the leave stub         (ld s10,64(sp); j PC_LEAVE); beqz next (UBSan) never; s10 = s4 = 0,
     a1 = have (zext), s5 = ~next, s3 = next;
   -        ..       : the zero scan (Z/InflateArms.scan_zero; head is NULL): bltu s5,s4 (UBSan) never; a3 head;
     s7 the byte; s4, s3, s10 one up; on while the byte is not 0 and s4 < have;
   -        ..       : with the header crc on (flags & 0x200, wrap & 4), check = crc32(check, next, copy) (the U
     crc32 contract, Zn_crc_kit.crc32_callU), ra back from the frame;
   -        : bltu (UBSan) never; a byte not zero: have -= copy, next += copy, the leave (        ->        );
     else have -= copy, mode := HCRC (ra - 21), next += copy, into HCRC (       , Zn_infl_a_hcrc.hc_core).
   The model: W5N/P/Zn_gzh_model.arm_COMMENT_* (image-free, live). *)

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
  cm_s1, cm_r1, arm_COMMENT_* *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_loop0.  (* PC_COMMENT,
  PC_HCRC *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_gz_kit.      (*
  zx8_lit *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_gzh_kit.     (* scan_*,
  byte1_eq, iin_slice_bytes, bv8_lit *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_crc_kit.     (*
  crc32_callU, map_unsigned_bytes, lxor_ones64 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_hcrc. (* HCT, hc_core
  *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.   (* crc32_upd_range,
  arr_slice_In; qualified *)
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

Definition PC_CM_L : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x18f4)%Z).    (* the zero scan's head: bltu s5,s4 (UBSan) *)
Definition PC_CM_X : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1950)%Z).    (* the scan's end: lbu a1,25(s11) (flags byte 1) *)

(** the scan's registers at copy k: s3 next + k, s4 k, s10 k, a1 have, s5 ~next; and HCT's canonical ones *)
Definition CML (X : ictx) (r : iregs) (k : Z) (q : iscrh) : Prop :=
  h19 q = wz (il_NI (ix_L X) + ir_next r + k) /\ h20 q = wz k /\ h26 q = wz k /\ h11 q = wz (ir_have r)
  /\ h21 q = wz (18446744073709551615 - (il_NI (ix_L X) + ir_next r)) /\ HCT X r q.

(** the zero scan from copy k to its end at         *)
Lemma cm_loop : forall n X s c r q k l ms,
  ILOOPh X (mkW s c r) PC_CM_L q ms -> CML X r k q ->
  0 <= k -> Z.of_nat n = ir_have r - k -> (0 < n)%nat ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> is_head s = 0 ->
  let res := loopZ (Z.of_nat n) (scan_step (ic_input c) (ir_next r) (ir_have r)) (k, l) in
  evt usegs (fun ms' => exists q', ILOOPh X (mkW s c r) PC_CM_X q' ms' /\ CML X r (fst res) q' /\ h23 q' = wz (snd res)) ms.
Proof.
  induction n as [|n IH]; intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] k l ms
    HL HQ Hk Hn Hpos XO HREGS Pin Pin1 Phd res; [lia|]. subst res.
  rewrite Nat2Z.inj_succ in *. rewrite loopZ_step by lia.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  rewrite (scan_step_k (ic_input c) (ir_next r) (ir_have r) k l) by lia.
  unfold CML, HCT in HQ. hred_in HQ.
  destruct HQ as (E19 & E20 & E26 & E11 & E21 & E9 & E10 & E18 & E22 & E24 & E25).
  subst x19 x20 x26 x11 x21 x9 x10 x18 x22 x24 x25.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred.
  pose proof HMEM as ((j0 & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  open_IST ST. open_isA GA. cbn [w_s] in GA.
  assert (NXT : 0 <= ir_next r + k < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  ix_open XO.
  unfold PC_CM_L.
  zs. br_false.                       (* bltu s5,s4 (UBSan): next + k does not wrap *)
  zs. rewrite ?Phd.                   (* ld a3,48(s11): head *)
  pose proof (u8ro_read usegs _ _ _ (ir_next r + k) _ (wa (il_NI (ix_L X) + ir_next r + k)) IN (av8_nth _ _ _ NXT) ltac:(lia)
                ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.                       (* lbu s7,0(s3) *)
  zs. br_true.                        (* beqz a3: head is NULL *)
  rewrite <- Pin. set (v := arr_get (ic_input c) (ir_next r + k)) in *.
  assert (RV : 0 <= v < 256) by (subst v; exact (Rin (ir_next r + k))).
  cbv beta. try unfold zxb. rewrite ?(bv8_lit v RV).
  do 3 zs.                            (* add s4; add s3; addw s10 *)
  zs. br_cases K.                     (* beqz s7 *)
  - (* the byte is 0: the scan ends at copy k + 1 *)
    assert (V0 : v = 0) by (rewrite ?unsigned_lit in K by lia; lia).
    replace (negb (v =? 0) && (k + 1 <? ir_have r)) with false by (rewrite V0; reflexivity). cbv iota. cbn [fst snd].
    apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; exact HMEM|].
    unfold CML, HCT. hred. repeat split; ireg.
  - assert (V1 : v <> 0) by (rewrite ?unsigned_lit in K by lia; lia).
    zs. br_cases K2.                  (* bltu s4,a1 *)
    + (* copy k + 1 below have: on *)
      assert (K2' : k + 1 < ir_have r) by (rewrite ?unsigned_lit in K2 by lia; lia).
      replace (negb (v =? 0) && (k + 1 <? ir_have r)) with true
        by (symmetry; apply andb_true_intro; split; [apply negb_true_iff, Z.eqb_neq; exact V1| apply Z.ltb_lt; lia]).
      cbv iota. replace (Z.succ (Z.of_nat n) - 1) with (Z.of_nat n) by lia.
      eapply (IH X s c r _ (k + 1) v);
        [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold CML, HCT; hred; repeat split; ireg
        | lia | lia | lia | exact XO | exact HREGS | exact Pin | exact Pin1 | exact Phd ].
    + (* copy k + 1 = have: the end *)
      assert (K2' : ir_have r <= k + 1) by (rewrite ?unsigned_lit in K2 by lia; lia).
      replace (negb (v =? 0) && (k + 1 <? ir_have r)) with false by (symmetry; apply andb_false_intro2, Z.ltb_ge; lia).
      cbv iota. cbn [fst snd].
      apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; exact HMEM|].
      unfold CML, HCT. hred. repeat split; ireg.
Qed.

(** the scan's model result in Zn_gzh_model's terms *)
Definition cm_res (s : inflate_state) (c : icall) (r : iregs) (copy len : Z) : ares unit :=
  if negb (len =? 0) then ALeave (mkW (cm_s1 s c r copy) c (cm_r1 r copy))
  else arm_HCRC (mkW (iset_mode (cm_s1 s c r copy) HCRC) c (cm_r1 r copy)).

Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

Local Ltac close_memL j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEML_intro; inorm;
  [ eexists _, j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** from the scan's end (       ): the header crc over the copy bytes, then the leave (       ) or HCRC (       ) *)
Lemma cm_tail : forall X s c r q copy len ms,
  ILOOPh X (mkW s c r) PC_CM_X q ms -> CML X r copy q -> h23 q = wz len ->
  1 <= copy <= ir_have r -> 0 <= len < 256 ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = COMMENT ->
  evt usegs (fun ms' => IPOST X (cm_res s c r copy len) ms' /\ LINV X (wof (cm_res s c r copy len))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] copy len ms
    HL HQ E23 HC HLN XO HREGS HP HM.
  unfold CML, HCT in HQ. hred_in HQ. hred_in E23. subst x23.
  destruct HQ as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (REGS1 : REGS c (cm_r1 r copy)).
  { unfold cm_r1, REGS. ired. rewrite wrap32_id by lia.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [split; assumption|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (CKR : 0 <= is_check (cm_s1 s c r copy) < 2^32).
  { unfold cm_s1. destruct (hcrc_on s); [|exact P6]. cbn [is_check iset_check].
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros b
      Hb.
    eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact
      Hb]. intros i _. exact (Rin i). }
  pose proof XO as XO0.
  clear RH PL PHD.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_CM_X. rd_sub GA 28%nat 1%nat 1%nat. zs. clear RD.          (* lbu a1,25(s11) *)
  zs. rewrite ?(land_ones64 (is_flags s)) by lia. rewrite ?(unsigned_lit (is_flags s)) by lia.
  rewrite (byte1_eq (is_flags s) 1 2 512) by (reflexivity || lia).     (* and a1,a1,2 *)
  unfold cm_res, cm_s1, hcrc_on.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb].
  - (* no header crc: on to         *)
    zs. try br_true.                  (* beqz a1 *)
    zs. br_false.                     (* bltu s5,s4 (UBSan) *)
    zs. br_cases KL; rewrite ?unsigned_lit in KL by lia.               (* bnez s7 *)
    + (* a byte not zero: have -= copy, next += copy, the leave (        ->        ) *)
      replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact KL). cbv iota.
      do 6 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. unfold cm_r1. eapply ILEAVE_intro; ired; [ireg .. |].
        close_memL j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * cbn [wof]. right; right. eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; rewrite HM; unfold COMMENT, FLAGS, HCRC; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
    + (* the zero byte: have -= copy, mode HCRC, next += copy, into HCRC (       ) *)
      replace (negb (len =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact KL). cbv iota.
      do 4 zs.
      itr_groups MUf WMf.
      eapply (hc_core X (iset_mode s HCRC) c (cm_r1 r copy)).
      * eapply ILOOPh_intro; try reflexivity. unfold cm_r1. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * unfold HCT, cm_r1. hred. ired. repeat split; ireg.
      * exact XO0.
      * exact REGS1.
      * eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold HCRC, FLAGS; cbn; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
      * reflexivity.
  - (* the header crc (wrap & 4 is on): crc32(check, next, copy) over the input (       ..       ) *)
    rewrite W4. cbn [Z.eqb negb andb].
    zs. try br_false.                 (* beqz a1 *)
    rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.                         (* lbu a1,16(s11) *)
    zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. try br_false.   (* and 4; beqz *)
    pose proof (iin_slice_bytes m X (ir_next r) copy IN ltac:(lia) ltac:(lia) ltac:(rewrite <- Pin; lia)) as BY.
    assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) copy))) = copy).
    { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
    assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
    pose proof Rnh as Rnh'. rewrite Pin in Rnh'.
    do 4 zs.                          (* ld a0 check; mv a1,s9; mv a2,s10; jal crc32 *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut;
      [ eapply crc32_callU; [lia| lia| rewrite LSL; lia| rewrite LSL; lia| exact BY| eassumption| rewrite E256; exact STK| rewrite E256; lia
                            | rewrite E256; lia| left; rewrite LSL; lia| rewrite LSL; reflexivity]
      | cbv beta; unfold
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_adler32_iface.adler32_postS;
        rewrite ?E256; post_call usegs mm ] end.
    try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
    rewrite (map_unsigned_bytes (arr_slice (ix_input X) (ir_next r) copy)).
    2:{ apply Forall_forall. intros b Hb. eapply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact Hb].
        intros i _. rewrite <- Pin. exact (Rin i). }
    rewrite <- Pin.
    do 4 zs.                          (* ld ra,80(sp); mv a1,a0; li a0,-2; sd a1,32(s11) *)
    zs. br_false.                     (* bltu s5,s4 (UBSan) *)
    zs. br_cases KL; rewrite ?unsigned_lit in KL by lia.               (* bnez s7 *)
    + replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact KL). cbv iota.
      do 6 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. unfold cm_r1, icrc32_upd. eapply ILEAVE_intro; ired; [ireg .. |].
        close_memL j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * cbn [wof]. right; right. eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; ired; rewrite HM; unfold COMMENT, FLAGS, HCRC; lia
          | right; right; exact GZ| | reflexivity..| exact HISR| bk_keep].
        unfold cm_s1, hcrc_on in CKR. rewrite W4 in CKR. replace (Z.land (is_flags s) 512 =? 0) with false in CKR by (symmetry; apply Z.eqb_neq; exact H1).
        exact CKR.
    + replace (negb (len =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact KL). cbv iota.
      do 4 zs.
      itr_groups MUf WMf.
      eapply (hc_core X _ c (cm_r1 r copy)).
      * eapply ILOOPh_intro; try reflexivity. unfold cm_r1, icrc32_upd. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * unfold HCT, cm_r1. hred. ired. repeat split; ireg.
      * exact XO0.
      * exact REGS1.
      * eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold HCRC, FLAGS; cbn; lia
          | right; right; exact GZ| | reflexivity..| exact HISR| bk_keep].
        unfold cm_s1, hcrc_on in CKR. rewrite W4 in CKR. replace (Z.land (is_flags s) 512 =? 0) with false in CKR by (symmetry; apply Z.eqb_neq; exact H1).
        exact CKR.
      * reflexivity.
Qed.

(** the COMMENT arm from         at the canonical registers (hhome: the dispatch's, or NAME's fall-through), at PATGz *)
Lemma cm_core : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_COMMENT q ms -> hhome X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = COMMENT ->
  evt usegs (fun ms' => IPOST X (arm_COMMENT (mkW s c r)) ms' /\ LINV X (wof (arm_COMMENT (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM.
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
  unfold PC_COMMENT. rd_sub GA 28%nat 1%nat 1%nat. zs. clear RD.       (* lbu a2,25(s11) *)
  zs. rewrite ?(land_ones64 (is_flags s)) by lia. rewrite ?(unsigned_lit (is_flags s)) by lia.
  rewrite (byte1_eq (is_flags s) 4 16 4096) by (reflexivity || lia).   (* and a2,a2,16 *)
  destruct (Z.eqb_spec (Z.land (is_flags s) 4096) 0) as [F0|F1]; cbv iota.
  - (* FCOMMENT off: head is NULL, mode := HCRC (       ), into HCRC *)
    rewrite (arm_COMMENT_skip_run s c r F0).
    zs. try br_false.                 (* bnez a2 *)
    zs. rewrite Phd. zs. try br_true. (* ld a1,48(s11) (head); beqz *)
    do 5 zs.                          (* mv s3,s9;          ; add a1,ra,-21; sw mode; mv s9,s3 *)
    itr_groups MUf WMf.
    eapply (hc_core X (iset_mode s HCRC) c r).
    + eapply ILOOPh_intro; try reflexivity. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + unfold HCT. hred. repeat split; ireg.
    + exact XO0.
    + exact HREGS.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold HCRC, FLAGS; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR| bk_keep].
    + reflexivity.
  - (* FCOMMENT on (       ) *)
    zs. try br_true.                  (* bnez a2 *)
    zs. br_cases KH; rewrite ?unsigned_lit in KH by lia.               (* beqz s8 (have) *)
    + (* no input: the leave stub         *)
      rewrite (arm_COMMENT_dry_run s c r F1 KH).
      do 2 zs.                        (* ld s10,64(sp); j PC_LEAVE *)
      apply evt_done. split; [| cbn [wof]; right; right; exact HP].
      eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
    + (*         (frz-w7, the weak xo_ni): have <> 0, so the input is not empty and next_in is not NULL *)
      assert (NIP : 0 < il_NI (ix_L X))
        by (pose proof Rnh as Rnh0; rewrite Pin in Rnh0; destruct (xo_ni _ XO0) as [[N|[N1 N2]] _]; lia).
      zs. br_false.                   (* beqz s9 (UBSan): next is not NULL *)
      do 6 zs.                        (* li s10,0; li s4,0; sll / srl a1 (have, zext); not s5,s9; mv s3,s9 *)
      destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:ESZ.
      rewrite (arm_COMMENT_scan_run s c r copy len F1 KH ESZ). fold (cm_res s c r copy len).
      rewrite scan_zero_eq in ESZ.
      pose proof (scan_range (Z.to_nat (ir_have r)) (ic_input c) (ir_next r) (ir_have r) 0 0 ltac:(lia) ltac:(lia) HAV ltac:(lia)) as SR.
      pose proof (scan_snd_range (Z.to_nat (ir_have r)) (ic_input c) (ir_next r) (ir_have r) 0 0 Rin ltac:(lia)) as SN.
      rewrite Z2Nat.id in SR, SN by lia. rewrite ESZ in SR, SN. cbn [fst snd] in SR, SN.
      eapply evt_cut.
      { eapply (cm_loop (Z.to_nat (ir_have r)) X s c r _ 0 0);
          [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold CML, HCT; hred; rewrite land_ones32, lxor_ones64 by lia; repeat split; ireg
          | lia | lia | lia | exact XO0 | exact HREGS | exact Pin | exact Pin1 | exact Phd ]. }
      cbv zeta. rewrite Z2Nat.id by lia. rewrite ESZ. cbn [fst snd].
      intros ms1 (q1 & HL1 & HQ1 & E23).
      exact (cm_tail X s c r q1 copy len ms1 HL1 HQ1 E23 SR SN XO0 HREGS HP HM).
Qed.

(** the COMMENT arm from its dispatch entry, at PATGz *)
Lemma arm_COMMENT_okz : forall flush, arm_stmtz flush COMMENT PC_COMMENT arm_COMMENT.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  destruct (ILOOPh_of_ILOOP X (mkW s c r) PC_COMMENT _ x12 ms HL) as (q & HLh & _ & _ & HH).
  exact (cm_core X s c r q ms HLh HH XO HREGS HP HM).
Qed.
