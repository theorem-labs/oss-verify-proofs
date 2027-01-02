(*                       arm 27 (mutate) on r2 UBSAN, walk part B: the found continuation target_run+0x568 through the four
   operand bytes (two u16 = four dsl_u8), the inline mode / offset arithmetic, the mask byte (dsl_u8), the truncate length,
   the 64 KiB cap (skip join target_run+0x2928), to the call of dsl_zalloc (ra target_run+0x2004).
   Route: 11-15 plain D17b/DP/Sp/P_tr_M.v tr_M2a / tr_M2b (w2 source) with the r2 UBSan code. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P27_RA_ZALLOC : Z := (addr! (AddrU.f_target_run + 0x2004)).   (** ra of the [jal dsl_zalloc] *)
Definition U_DSL_ZALLOC27 : Z := AddrU.f_dsl_zalloc.

(** one operand byte: the record after it *)
Definition rd1 (w : vmc) : vmc := set_pc w (u8_pc w).
(** the truncate length (11-15 P_tr_M.v:357, pure; RULING      same name, local) *)
Definition newn_of (mode off sn : Z) : Z := if mode =? 1 then (if off =? 0 then 1 else off) else sn.

Lemma u8_pre_rd1 : forall vA w payload, u8_pre vA w payload -> u8_pre vA (rd1 w) payload.
Proof. intros. apply u8_pre_next. assumption. Qed.

(** 11-15 P_tr_M.v:359 (pure; RULING      same name, local) *)
Lemma remu_lit : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 -> mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Lemma land255_byte : forall b, 0 <= b < 256 -> Z.land b 255 = b.
Proof. intros b H. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.

(** clang's unsigned "b % 3" through mulhu by 0x5555555555555556 *)
Lemma div3_mulhu : forall b, 0 <= b < 256 -> Z.shiftr (b * 6148914691236517206) 64 = b / 3.
Proof. intros b H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 64) with 18446744073709551616. lia. Qed.

Lemma seqz_add : forall off, 0 <= off -> off + Z.b2z (off <? 1) = (if off =? 0 then 1 else off).
Proof. intros off H. destruct (Z.eqb_spec off 0); destruct (Z.ltb_spec off 1); cbn [Z.b2z]; lia. Qed.

Ltac mod_smalls :=
  repeat match goal with
  | |- context [?x mod 18446744073709551616] =>
      rewrite (Z.mod_small x 18446744073709551616) by (rewrite ?Z.shiftl_mul_pow2 by lia; lia)
  end.

(** the shared tail target_run+0x1fec: the 64 KiB cap, then sd sn -> 88 and the call of dsl_zalloc (s0 = NN = newn) *)
Ltac tailB NN KS KZ Vc PBc MIc STc C264 C88 MU WM :=
  zstep; zstep;
  let CAP := fresh "CAP" in let K := fresh "K" in
  destruct (Z_lt_le_dec 65536 NN) as [CAP|CAP];
  [ br_t K; clear K;
    eapply KS; [exact CAP| vat_close; exact Vc| exact PBc| exact MIc| exact STc| exact C264| exact C88| exact MU| exact WM]
  | br_f K; clear K; zstep; zstep; zstep; zstep;
    eapply KZ; [exact CAP| vat_close; exact Vc| exact PBc| exact MIc| exact STc| exact C264| exact C88| exact MU| exact WM] ].

Section WB.
  Definition WB1 (SPF : Z) : list (Z * Z) := [(SPF + 504 + 16, SPF + 504 + 24); (SPF + 88, SPF + 96)].

  Lemma tr_B1 : forall (Q : machine_state -> Prop) (SPF lo : Z) (w : vmc) (payload : list byte) (b1 p n : Z) (w88 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 <= lo -> lo + 32 <= SPF -> SPF + 1312 <= 2^64 ->
    VAT psegs m (SPF + 504) w -> u8ro psegs m (mv_prog w) payload -> mem_inv psegs m -> u8_pre (SPF + 504) w payload ->
    stk psegs m lo SPF -> mv_prog w + mv_prog_len w <= lo ->
    rw_cells psegs m (SPF + 264) [C8 (Z_to_bv 64 n)] -> rw_cells psegs m (SPF + 88) [C8 w88] ->
    0 <= b1 < 256 -> 0 < n < 2^64 -> 0 < p < 2^64 ->
    let c0 := u8_val w payload in let w1 := rd1 w in
    let c1 := u8_val w1 payload in let w2 := rd1 w1 in
    let c2 := u8_val w2 payload in let w3 := rd1 w2 in
    let c3 := u8_val w3 payload in let w4 := rd1 w3 in
    let c4 := u8_val w4 payload in let w5 := rd1 w4 in
    let mode := b1 mod 3 in let off := (c0 + 256 * c1) mod n in let newn := newn_of mode off n in
    (* the cap: newn > 64 KiB -> skip *)
    (forall (m' : word -> option byte) (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y27 : word),
       65536 < newn ->
       VAT psegs m' (SPF + 504) w5 -> u8ro psegs m' (mv_prog w) payload -> mem_inv psegs m' -> stk psegs m' lo SPF ->
       rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 n)] -> rw_cells psegs m' (SPF + 88) [C8 w88] ->
       munch (WB1 SPF) m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR y1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
                            (Z_to_bv 64 (SPF + P_VH_END)) (Z_to_bv 64 2) y27 x28 x29 x30 x31)
                       F (Z_to_bv 64 P27_SKIP) fc None m' (seg_rom psegs))) ->
    (* the call dsl_zalloc(&V, newn) *)
    (forall (m' : word -> option byte) (y5 y6 y7 y12 y13 y14 y15 y16 y17 : word),
       newn <= 65536 ->
       VAT psegs m' (SPF + 504) w5 -> u8ro psegs m' (mv_prog w) payload -> mem_inv psegs m' -> stk psegs m' lo SPF ->
       rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 n)] -> rw_cells psegs m' (SPF + 88) [C8 (Z_to_bv 64 n)] ->
       munch (WB1 SPF) m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_ZALLOC) (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 newn) (Z_to_bv 64 off)
                            (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 newn) y12 y13 y14 y15 y16 y17
                            (Z_to_bv 64 p) (Z_to_bv 64 c2) x20 (Z_to_bv 64 c4) (Z_to_bv 64 c3) (Z_to_bv 64 mode) (Z_to_bv 64 n)
                            (Z_to_bv 64 (SPF + P_VH_END)) (Z_to_bv 64 2) x27 x28 x29 x30 x31)
                       F (Z_to_bv 64 U_DSL_ZALLOC27) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 b1) x9 x10 x11 x12 x13 x14 x15 x16 x17
                         (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 (Z_to_bv 64 (SPF + P_VH_END)) (Z_to_bv 64 2) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P27_C1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LO0 LOS SPB V PB MI PRE ST SEP C264 C88 B1R NR PR. cbv zeta. intros KS KZ.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEPV). unfold VSIZE in *.
    pose proof (munch_refl (WB1 SPF) m) as MU. unfold WB1 in MU, KS, KZ.
    pose proof (wmono_refl psegs m) as WM.
    unfold P_VH_END, P27_C1, P27_SKIP, P27_RA_ZALLOC, U_DSL_ZALLOC27 in *.
    (* addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep.
    call (dsl_u8_spec (SPF + 504) w payload); [exact V| exact PB| exact MI| exact PRE|].
    canon. change (set_pc w (u8_pc w)) with (rd1 w) in *.
    (* mv s1,a0 ; addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. zstep.
    pose proof (u8_pre_rd1 _ _ _ PRE) as PRE1.
    call (dsl_u8_spec (SPF + 504) (rd1 w) payload); [exact Vc| exact PBc| exact MIc| exact PRE1|].
    canon. try clear POST. change (set_pc (rd1 w) (u8_pc (rd1 w))) with (rd1 (rd1 w)) in *.
    (* ld s5,264(sp) ; bnez s5 (n <> 0) ; mv s7,a0 ; addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. br_t K. clear K. zstep. zstep. zstep.
    pose proof (u8_pre_rd1 _ _ _ PRE1) as PRE2.
    call (dsl_u8_spec (SPF + 504) (rd1 (rd1 w)) payload); [exact Vc| exact PBc| exact MIc| exact PRE2|].
    canon. try clear POST. change (set_pc (rd1 (rd1 w)) (u8_pc (rd1 (rd1 w)))) with (rd1 (rd1 (rd1 w))) in *.
    (* mv s3,a0 ; addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. zstep.
    pose proof (u8_pre_rd1 _ _ _ PRE2) as PRE3.
    call (dsl_u8_spec (SPF + 504) (rd1 (rd1 (rd1 w))) payload); [exact Vc| exact PBc| exact MIc| exact PRE3|].
    canon. try clear POST. change (set_pc (rd1 (rd1 (rd1 w))) (u8_pc (rd1 (rd1 (rd1 w))))) with (rd1 (rd1 (rd1 (rd1 w)))) in *.
    (* ld s8,264(sp) ; bnez s8 (n <> 0) ; mv s6,a0 ; auipc ; ld a0 (the /3 constant) ; zext.b ; sllw ; or ; mulhu ; slli ; sub ; sub ; remu *)
    zstep. zstep. br_t K. clear K.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof (u8_val_range w payload) as C0R. pose proof (u8_val_range (rd1 w) payload) as C1R.
    pose proof (u8_val_range (rd1 (rd1 w)) payload) as C2R. pose proof (u8_val_range (rd1 (rd1 (rd1 w))) payload) as C3R.
    rewrite (land255_byte b1 B1R), (div3_mulhu b1 B1R).
    mod_smalls.
    rewrite (swrap32_id (Z.shiftl (u8_val (rd1 w) payload) 8)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    mod_smalls.
    rewrite (Z.lor_comm (Z.shiftl (u8_val (rd1 w) payload) 8)), (lor_shiftl8_add (u8_val w payload) (u8_val (rd1 w) payload)) by lia.
    rewrite remu_lit by lia.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
    replace (b1 - b1 / 3 - b1 / 3 * 2) with (b1 mod 3) by lia.
    pose proof (Z.mod_pos_bound (u8_val w payload + 256 * u8_val (rd1 w) payload) n ltac:(lia)) as OFR.
    pose proof (Z.mod_pos_bound b1 3 ltac:(lia)) as MDR.
    remember ((u8_val w payload + 256 * u8_val (rd1 w) payload) mod n) as off eqn:EOFF.
    try rewrite <- EOFF in KS. try rewrite <- EOFF in KZ. try rewrite <- EOFF in OFR.
    (* addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep.
    pose proof (u8_pre_rd1 _ _ _ PRE3) as PRE4.
    call (dsl_u8_spec (SPF + 504) (rd1 (rd1 (rd1 (rd1 w)))) payload); [exact Vc| exact PBc| exact MIc| exact PRE4|].
    canon. try clear POST.
    change (set_pc (rd1 (rd1 (rd1 (rd1 w)))) (u8_pc (rd1 (rd1 (rd1 (rd1 w)))))) with (rd1 (rd1 (rd1 (rd1 (rd1 w))))) in *.
    vat_open Vc.
    (* ld a2,264(sp) ; li a1,1 ; mv s5,a0 ; bne s7,a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (b1 mod 3) 1) as [M1|M1].
    - (* truncate: j +0x1fe4 ; seqz s0,s1 ; add s0,s1,s0 *)
      br_f K. clear K. zstep. zstep. zstep.
      assert (ENN : off + Z.b2z (off <? 1) = newn_of (b1 mod 3) off n) by (unfold newn_of; rewrite M1; cbn; apply seqz_add; lia).
      assert (NNR : 1 <= newn_of (b1 mod 3) off n <= n) by (unfold newn_of; rewrite M1; cbn; destruct (Z.eqb_spec off 0); lia).
      rewrite ENN.
      remember (newn_of (b1 mod 3) off n) as nn eqn:ENN2.
      try rewrite <- ENN2 in KS. try rewrite <- ENN2 in KZ. try rewrite <- ENN2 in NNR.
      tailB nn KS KZ Vc PBc MIc STc C264 C88 MU WM.
    - (* flip / fill: mv s0,a2 ; j +0x1fec *)
      br_t K. clear K. zstep. zstep.
      assert (EN : newn_of (b1 mod 3) off n = n) by (unfold newn_of; destruct (Z.eqb_spec (b1 mod 3) 1); [lia| reflexivity]).
      rewrite EN in KS, KZ.
      tailB n KS KZ Vc PBc MIc STc C264 C88 MU WM.
  Qed.
End WB.
