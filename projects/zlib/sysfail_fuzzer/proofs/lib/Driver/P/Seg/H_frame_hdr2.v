(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate H_frame_hdr2 to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
Definition hbyte (pl : Z) (payload : list byte) (pc : Z) : Z * Z :=
  if pc <? pl then (zbyte_at payload pc, pc + 1) else (0, pc).

 
Definition frame_hdr_fun (pl : Z) (payload : list byte) (pc0 : Z) : Z * Z * Z :=
  let '(raw, pc1) := hbyte pl payload pc0 in
  let '(lenb, pc2) := hbyte pl payload pc1 in
  let '(flen, pc4) :=
    (if lenb =? 255 then
       let '(lo, pc3) := hbyte pl payload pc2 in
       let '(hi, pc4) := hbyte pl payload pc3 in (lo + 256 * hi, pc4)
     else (lenb, pc2)) in
  let fe := (if flen <=? pl - pc4 then pc4 + flen else pl) in
  (raw, pc4, fe).

Definition hdr_raw pl payload pc0 : Z := let '(raw, _, _) := frame_hdr_fun pl payload pc0 in raw.
Definition hdr_pc  pl payload pc0 : Z := let '(_, pc', _) := frame_hdr_fun pl payload pc0 in pc'.
Definition hdr_fe  pl payload pc0 : Z := let '(_, _, fe) := frame_hdr_fun pl payload pc0 in fe.

Lemma hbyte_range : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte pl payload pc) < 256 /\ pc <= snd (hbyte pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold hbyte. destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

Lemma frame_hdr_fun_bounds : forall pl payload pc0, 0 <= pc0 <= pl ->
  0 <= hdr_raw pl payload pc0 < 256 /\ pc0 <= hdr_pc pl payload pc0 <= hdr_fe pl payload pc0 /\ hdr_fe pl payload pc0 <= pl.
Proof.
  intros pl payload pc0 H0. unfold hdr_raw, hdr_pc, hdr_fe, frame_hdr_fun.
  pose proof (hbyte_range pl payload pc0 H0) as [R1 P1].
  destruct (hbyte pl payload pc0) as [raw pc1]; cbn [fst snd] in R1, P1.
  pose proof (hbyte_range pl payload pc1 ltac:(lia)) as [R2 P2].
  destruct (hbyte pl payload pc1) as [lenb pc2]; cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3].
    destruct (hbyte pl payload pc2) as [lo pc3]; cbn [fst snd] in R3, P3.
    pose proof (hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4].
    destruct (hbyte pl payload pc3) as [hi pc4]; cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo + 256 * hi) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

 
Definition hdr_post_vmc (v : vmc) (payload : list byte) : vmc :=
  set_hdr v (mv_pc v) (hdr_pc (mv_prog_len v) payload (mv_pc v)) (hdr_fe (mv_prog_len v) payload (mv_pc v)).

Lemma hdr_post_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> vmc_wf (hdr_post_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (wf_pc v WF) as R1. pose proof (wf_prog_len v WF) as R2. unfold zu64 in R1, R2.
  pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (A & B & C).
  destruct WF; split; cbn; try assumption; unfold zu64; lia.
Qed.

 
Definition hdr_pre (vA : Z) (v : vmc) (payload : list byte) : Prop :=
  vmc_wf v /\ 0 <= vA /\ vA + VSIZE <= 2^64
  /\ Z.of_nat (length payload) = mv_prog_len v /\ mv_pc v <= mv_prog_len v
  /\ 0 <= mv_prog v /\ (mv_prog v + mv_prog_len v <= vA \/ vA + VSIZE <= mv_prog v).

 
Lemma u16_of_bytes64 : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.shiftl hi 8 mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256.
  rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.

Definition P_dsl_frame_hdr_post (x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR ra x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hdr_raw (mv_prog_len v) payload (mv_pc v))) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(vA + 16, vA + 40)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ VAT psegsS m' vA (hdr_post_vmc v payload) /\ u8ro psegsS m' (mv_prog v) payload.

Lemma P_dsl_frame_hdr_spec : forall (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> hdr_pre vA v payload ->
  evt psegsS (P_dsl_frame_hdr_post x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 vA v payload m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DSL_FRAME_HDR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI (WF & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_op_off v WF) as Rof. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rof, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 40)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  assert (FIN : forall (m' : word -> option byte) (y11 y12 y13 y14 y15 y16 y17 : word) (raw pcf fef : Z),
    frame_hdr_fun (mv_prog_len v) payload (mv_pc v) = (raw, pcf, fef) ->
    VAT psegsS m' vA (set_hdr v (mv_pc v) pcf fef) -> munch [(vA + 16, vA + 40)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> u8ro psegsS m' (mv_prog v) payload ->
    evt psegsS (P_dsl_frame_hdr_post x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 vA v payload m)
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 raw) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc x1) fc None m' (seg_rom psegsS))).
  { intros m' y11 y12 y13 y14 y15 y16 y17 raw pcf fef E V' MU' WM' MI' PB'. apply evt_done. unfold P_dsl_frame_hdr_post.
    exists y11, y12, y13, y14, y15, y16, y17, m'.
    unfold hdr_raw, hdr_post_vmc, hdr_pc, hdr_fe. rewrite E.
    split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact V'| exact PB']. }
  vat_open V.
  unfold S_DSL_FRAME_HDR.
   
  Ltac hfun := unfold frame_hdr_fun, hbyte;
    repeat match goal with
    | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
                                     | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
    | |- context [?a <=? ?b] => first [ replace (a <=? b) with true by (symmetry; apply Z.leb_le; lia)
                                      | replace (a <=? b) with false by (symmetry; apply Z.leb_gt; lia) ]
    | |- context [?a =? ?b] => first [ replace (a =? b) with true by (symmetry; apply Z.eqb_eq; lia)
                                     | replace (a =? b) with false by (symmetry; apply Z.eqb_neq; lia) ]
    end; rewrite ?Z.add_0_r;
     
    repeat match goal with |- context [?a + ?b + ?c] => is_Zlit b; is_Zlit c; let e := eval vm_compute in (b + c) in
                             replace (a + b + c) with (a + e) by lia end.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_prog_len v)) as [LT1|GE1].
  2: {  
    br_t K1. clear K1.
     
    zstep. zstep. br_t K2. clear K2. zstep. zstep. zstep. zstep. br_f K3. clear K3. zstep. zstep. zstep. zstep.
    eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
    - hfun. reflexivity.
    - vat_close. eassumption. }
  br_f K1. clear K1.
   
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  zstep.
   
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_prog_len v)) as [LT2|GE2].
  2: {  
    br_f K2. clear K2.
    zstep. zstep. zstep. zstep. br_f K3. clear K3. zstep. zstep. zstep. zstep.
    eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
    - hfun. rewrite ZB0. reflexivity.
    - vat_close. eassumption. }
  br_t K2. clear K2.
   
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  zstep. zstep. zstep.
  pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
  destruct (Z.eqb_spec (bv_unsigned b1) 255) as [E255|N255].
  2: {  
    br_t K3. clear K3.
     
    zstep. zstep. zstep.
    destruct (Z.leb_spec (bv_unsigned b1) (mv_prog_len v - (mv_pc v + 1 + 1))) as [LE|GT].
    - br_f K4. clear K4. zstep. zstep. zstep. zstep.
      eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
      + hfun. rewrite ?ZB0, ?ZB1, ?ZB2, ?ZB3. hfun. reflexivity.
      + vat_close. eassumption.
    - br_t K4. clear K4. zstep. zstep. zstep.
      eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
      + hfun. rewrite ?ZB0, ?ZB1, ?ZB2, ?ZB3. hfun. reflexivity.
      + vat_close. eassumption. }
  br_f K3. clear K3.
   
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1 + 1) (mv_prog_len v)) as [LT3|GE3].
  2: {  
    br_t K5. clear K5.
     
    zstep. zstep. br_t K6. clear K6. zstep. zstep. zstep. zstep. zstep. zstep.
    br_f K7. clear K7. zstep. zstep. zstep. zstep.
    eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
    + hfun. rewrite ?ZB0, ?ZB1, ?ZB2, ?ZB3. hfun. reflexivity.
    + vat_close. eassumption. }
  br_f K5. clear K5.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
  zstep. zstep. zstep.
  pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
  destruct (Z.ltb_spec (mv_pc v + 1 + 2) (mv_prog_len v)) as [LT4|GE4].
  2: {  
    br_f K8. clear K8.
     
    zstep. zstep. zstep. rewrite Z.lor_0_l. zstep. zstep. zstep.
    destruct (Z.leb_spec (bv_unsigned b2) (mv_prog_len v - (mv_pc v + 3))) as [LE|GT].
    - br_f K9. clear K9. zstep. zstep. zstep. zstep.
      eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
      + hfun. rewrite ?ZB0, ?ZB1, ?ZB2, ?ZB3. hfun. reflexivity.
      + vat_close. eassumption.
    - br_t K9. clear K9. zstep. zstep. zstep.
      eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
      + hfun. rewrite ?ZB0, ?ZB1, ?ZB2, ?ZB3. hfun. reflexivity.
      + vat_close. eassumption. }
  br_t K8. clear K8.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RD3.
  zstep. pose proof (bv_unsigned_in_range 8 b3) as RB3. unfold bv_modulus in RB3. cbn in RB3.
  zstep. zstep. rewrite (u16_of_bytes64 (bv_unsigned b2) (bv_unsigned b3)) by lia.
  zstep. zstep. zstep.
  destruct (Z.leb_spec (bv_unsigned b2 + 256 * bv_unsigned b3) (mv_prog_len v - (mv_pc v + 4))) as [LE|GT].
  - br_f K9. clear K9. zstep. zstep. zstep. zstep.
    eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
    + hfun. rewrite ?ZB0, ?ZB1, ?ZB2, ?ZB3. hfun. reflexivity.
    + vat_close. eassumption.
  - br_t K9. clear K9. zstep. zstep. zstep.
    eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
    + hfun. rewrite ?ZB0, ?ZB1, ?ZB2, ?ZB3. hfun. reflexivity.
    + vat_close. eassumption.
Qed.
