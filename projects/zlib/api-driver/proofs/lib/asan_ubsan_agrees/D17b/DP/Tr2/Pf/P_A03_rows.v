(*                      (api r2          PLAIN, pin            , lps         ): the machine rows of ARM 3 (def_new) INLINED
   in target_run on r2,                 11-15                             (w2 readable source         ) with the r2
   offsets, the r2 frame (Tr2/PSpFrame: V at SPF+520, op spill word @264, band words ZCAP_80 @200 / statics @256 / pk_cfg
   @208, prime @272) and the r2 registers:
     11-15 -> r2:  wb s1 -> s2 ; memLevel s4 -> s1 ; strategy s5 -> s4 ; flag byte s2 -> s3 ; block s6 -> s5 ;
                   plain bit s3 -> s6 ; z_stream s2 -> s3 ; rc s6 -> s5 ; op word @288 -> @264.
   r2 code (my listing dis/target_run.dis,                  234 instructions from target_run+0xa0c to target_run+0x3b2c):
     +0x0a0c .. +0x184c  the five choice bytes (op3_reads)
     +0x184c .. +0x18a0  op save, the flag byte, its two stores, the cap compare, li a0,128 ; li s8,128 ;
                         jal tramp_alloc_raw_malloc (op3_flag_cap)
     +0x18a4 .. +0x18b8  back from the alloc: the NULL test, mv s5,a0 ; and s6,s3,1 ; jal memset (op3_d2a)
     +0x18bc .. +0x18e0  back from memset: the four link stores, the statics and hook byte loads (op3_d2b)
     +0x18e4 .. +0x1908  the two hooks into zalloc / zfree, s3 = the z_stream, bnez s6 (op3_hooks)
     +0x190c .. +0x1930  deflateInit2_'s arguments (op3_e2); +0x2788 .. +0x279c deflateInit_'s, and deflateInit_'s own
                         seven rows into deflateInit2_ (op3_e1)
     +0x1934 / +0x27a0   back from the init, the note's arguments at +0x27a8 .. +0x27cc (op3_f2 / op3_f1)
     +0x27d0             back from the note: rc = 0 -> dsl_hput at +0x2aa4; rc <> 0 -> +0x27d4 (loop registers) and
                         note_msg at +0x2a54 (op3_g)
     +0x2a60 .. +0x2a88  back from note_msg: the rc = 1 digest fold, to the accounting tail's rc-1 entry (op3_t1)
     +0x2ab8, +0x1ea0 .. +0x1eb0, +0x1f70 .. +0x1f98  back from dsl_hput: loop registers, the rc = 0 fold, to the rc-0
                         entry (op3_t0)
     +0x2470 .. +0x24a4  the SKIP way (cap refused or NULL): the rc = 2 fold, loop registers, to the rc-2 entry (op3_t2)
   The accounting tail itself (+0x3af8 / +0x3b08 / +0x3b18 .. +0x3b2c) is row P_H1_ACCT (RULING R3.5): not walked here.
   Symbol plus offset only.  No lemma of this text stands in a Section. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.
(*      the u8 / flag vocabulary from the built r2 port (      D17b/DP/Tr2/Sp/P_aflag.v aefd9439) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DN_ENTRY : Z := (addr! (AddrP.f_target_run + 0xa0c)).    (** = P_ARM_ENTRY 3 *)
Definition P_DN_B : Z := (addr! (AddrP.f_target_run + 0x184c)).       (** sd s3,264(sp): the five choices are read *)

Lemma P_DN_ENTRY_arm : P_DN_ENTRY = P_ARM_ENTRY 3.
Proof. vm_compute. reflexivity. Qed.

(** the program byte at the cursor + k (0 past the frame end) and the cursor after n reads (11-15 P_defnewO_head l.58-69) *)
Definition dn_byte (v : vmc) (P : list byte) (k : Z) : Z :=
  if mv_pc v + k <? mv_frame_end v then zbyte_at P (mv_pc v + k) else 0.
Definition dn_pc (v : vmc) (n : Z) : Z := Z.min (mv_pc v + n) (mv_frame_end v).
Definition dn_level (v : vmc) (P : list byte) : Z := dn_byte v P 0 mod 12 + -2.
Definition dn_ml (v : vmc) (P : list byte) : Z := dn_byte v P 1 mod 11.
Definition dn_st (v : vmc) (P : list byte) : Z := dn_byte v P 2 mod 6.
Definition dn_bs (v : vmc) (P : list byte) : Z := Z.land (dn_byte v P 3) 7.
Definition dn_wrap (v : vmc) (P : list byte) : Z := dn_byte v P 4 mod 3.
Definition dn_wb (v : vmc) (P : list byte) : Z :=
  if dn_wrap v P =? 0 then dn_bs v P + 8 else if dn_wrap v P =? 1 then -8 + - dn_bs v P else dn_bs v P + 24.

Lemma dn_byte_in : forall v P k, mv_pc v + k < mv_frame_end v -> dn_byte v P k = zbyte_at P (mv_pc v + k).
Proof.
  intros v P k H. unfold dn_byte.
  replace (mv_pc v + k <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact H). reflexivity.
Qed.
Lemma dn_byte_out : forall v P k, mv_frame_end v <= mv_pc v + k -> dn_byte v P k = 0.
Proof.
  intros v P k H. unfold dn_byte.
  replace (mv_pc v + k <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact H). reflexivity.
Qed.

(** a reciprocal division of a byte, checked on all 256 values (11-15 P_defnewO_head l.83-91) *)
Ltac byte_fun bb BR e n :=
  let Fb := (eval pattern bb in e) in
  lazymatch Fb with
  | (fun _ => ?c) _ => fail "the term does not depend on the byte"
  | ?f _ =>
      let E := fresh "EM" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod n)) ltac:(vm_compute; reflexivity) bb BR) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
  end.

Ltac dn_norm K :=
  rewrite ?Z.add_0_r in K; rewrite ?Zmod_0_l in K; rewrite ?Z.land_0_l in K;
  try change (0 + -2) with (-2) in K; try change (0 =? 0) with true in K; cbv iota in K;
  try change (0 + 8) with 8 in K.

(** +0xa0c: the five choice bytes, each 0 past the frame end; ends at +0x184c with s0 = level, s1 = memLevel, a0 = the
    frame end, a2 = the cursor, s2 = the window bits, s4 = strategy *)
Lemma op3_reads : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  VAT psegs m (SP + P_V_OFF) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + P_V_OFF) v P -> mv_prog v + mv_prog_len v <= SP ->
  (forall (m' : word -> option byte) (z11 z13 z14 : word),
     VAT psegs m' (SP + P_V_OFF) (set_pc v (dn_pc v 5)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + P_V_OFF + 16, SP + P_V_OFF + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (dn_level v P)) (Z_to_bv 64 (dn_ml v P))
                      (Z_to_bv 64 (mv_frame_end v)) z11 (Z_to_bv 64 (dn_pc v 5)) z13 z14 x15 x16 x17
                      (Z_to_bv 64 (dn_wb v P)) x19 (Z_to_bv 64 (dn_st v P)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DN_B) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE PLO K.
  unfold P_DN_ENTRY, P_DN_B, P_V_OFF, P_TR_FRAME in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold dn_level, dn_ml, dn_st, dn_wb, dn_bs, dn_wrap in K.
  vat_open V.
  (* ld a1 = pc ; ld a0 = fe ; bgeu pc, fe *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT0|GE0].
  2: { (* ===== no byte at all ===== *)
    br_t B0. clear B0.
    rewrite (dn_byte_out v P 0), (dn_byte_out v P 1), (dn_byte_out v P 2), (dn_byte_out v P 3), (dn_byte_out v P 4) in K by lia.
    assert (EPC : dn_pc v 5 = mv_pc v) by (unfold dn_pc; lia). rewrite EPC in K. dn_norm K.
    (* +0x1760: li s0,-2 ; bgeu (taken) ; +0xa54: li s1,0 ; bltu (no) ; li s4,0 ; bltu (no) ; li s2,0 ; bltu (no) ;
       mv a2,a1 ; j ; +0x1848: add s2,s2,8 *)
    zstep. zstep. br_t B1. clear B1.
    zstep. zstep. br_f B2. clear B2. zstep. zstep. br_f B3. clear B3. zstep. zstep. br_f B4. clear B4.
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== byte 1: the level ===== *)
  br_f B0. clear B0.
  rewrite (dn_byte_in v P 0) in K by lia. rewrite Z.add_0_r in K.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (zbyte_at_range P (mv_pc v)) as BR1.
  (* ld a2 = prog ; add ; add a1 = pc+1 ; sd pc ; lbu *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RD1.
  zstep.
  (* li 171 ; mul ; srl 11 ; sll 4 ; sll 2 ; subw ; add ; zext.b s0 ; add s0,-2 *)
  do 9 zstep.
  rewrite <- ?ZB1. set (bb1 := zbyte_at P (mv_pc v)) in *.
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255 + -2)] => byte_fun bb1 BR1 (Z.land e 255) 12 end.
  (* bltu pc+1, fe *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT1|GE1].
  2: { br_f B1. clear B1.
    rewrite (dn_byte_out v P 1), (dn_byte_out v P 2), (dn_byte_out v P 3), (dn_byte_out v P 4) in K by lia.
    assert (EPC : dn_pc v 5 = mv_pc v + 1) by (unfold dn_pc; lia). rewrite EPC in K. dn_norm K.
    (* +0xa54: li s1,0 ; bltu (no) ; li s4,0 ; bltu (no) ; li s2,0 ; bltu (no) ; mv a2,a1 ; j ; add s2,s2,8 *)
    zstep. zstep. br_f B2. clear B2. zstep. zstep. br_f B3. clear B3. zstep. zstep. br_f B4. clear B4.
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== byte 2: memLevel (+0x1768) ===== *)
  br_t B1. clear B1.
  rewrite (dn_byte_in v P 1) in K by lia.
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  pose proof (zbyte_at_range P (mv_pc v + 1)) as BR2.
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b2 (wa (mv_prog v + (mv_pc v + 1))) PB NB2 ltac:(lia) eq_refl) as RD2.
  zstep.
  (* li 117 ; mul ; srl 8 ; subw ; sll 56 ; srl 57 ; add ; srl 3 ; li 11 ; mul ; subw ; zext.b s1 *)
  do 12 zstep.
  rewrite <- ?ZB2. set (bb2 := zbyte_at P (mv_pc v + 1)) in *.
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] => byte_fun bb2 BR2 (Z.land e 255) 11 end.
  (* bgeu pc+2, fe *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 2) (mv_frame_end v)) as [LT2|GE2].
  2: { br_t B2. clear B2.
    rewrite (dn_byte_out v P 2), (dn_byte_out v P 3), (dn_byte_out v P 4) in K by lia.
    assert (EPC : dn_pc v 5 = mv_pc v + 2) by (unfold dn_pc; lia). rewrite EPC in K. dn_norm K.
    (* +0xa5c: li s4,0 ; bltu (no) ; li s2,0 ; bltu (no) ; mv a2,a1 ; j ; add s2,s2,8 *)
    zstep. zstep. br_f B3. clear B3. zstep. zstep. br_f B4. clear B4.
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== byte 3: the strategy (+0x17b0) ===== *)
  br_f B2. clear B2.
  rewrite (dn_byte_in v P 2) in K by lia.
  destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
  pose proof (zbyte_at_range P (mv_pc v + 2)) as BR3.
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 2) b3 (wa (mv_prog v + (mv_pc v + 2))) PB NB3 ltac:(lia) eq_refl) as RD3.
  zstep.
  (* li 171 ; mul ; srl 10 ; sll 3 ; sll 1 ; subw ; add ; zext.b s4 *)
  do 8 zstep.
  rewrite <- ?ZB3. set (bb3 := zbyte_at P (mv_pc v + 2)) in *.
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] => byte_fun bb3 BR3 (Z.land e 255) 6 end.
  (* bgeu pc+3, fe *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 3) (mv_frame_end v)) as [LT3|GE3].
  2: { br_t B3. clear B3.
    rewrite (dn_byte_out v P 3), (dn_byte_out v P 4) in K by lia.
    assert (EPC : dn_pc v 5 = mv_pc v + 3) by (unfold dn_pc; lia). rewrite EPC in K. dn_norm K.
    (* +0xa64: li s2,0 ; bltu (no) ; mv a2,a1 ; j ; add s2,s2,8 *)
    zstep. zstep. br_f B4. clear B4.
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== byte 4: the base's three bits (+0x17e8) ===== *)
  br_f B3. clear B3.
  rewrite (dn_byte_in v P 3) in K by lia.
  destruct (nth_error_in P (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b4 & NB4 & ZB4).
  pose proof (zbyte_at_range P (mv_pc v + 3)) as BR4.
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 3) b4 (wa (mv_prog v + (mv_pc v + 3))) PB NB4 ltac:(lia) eq_refl) as RD4.
  (* lbu a2 ; and s2,a2,7 *)
  zstep. zstep.
  rewrite <- ?ZB4. set (bb4 := zbyte_at P (mv_pc v + 3)) in *.
  (* bgeu pc+4, fe *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 4) (mv_frame_end v)) as [LT4|GE4].
  2: { br_t B4. clear B4.
    rewrite (dn_byte_out v P 4) in K by lia.
    assert (EPC : dn_pc v 5 = mv_pc v + 4) by (unfold dn_pc; lia). rewrite EPC in K. dn_norm K.
    (* +0xa6c: mv a2,a1 ; j ; add s2,s2,8 *)
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== byte 5: the wrap (+0x1804) ===== *)
  br_f B4. clear B4.
  rewrite (dn_byte_in v P 4) in K by lia.
  assert (EPC : dn_pc v 5 = mv_pc v + 5) by (unfold dn_pc; lia). rewrite EPC in K.
  destruct (nth_error_in P (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (b5 & NB5 & ZB5).
  pose proof (zbyte_at_range P (mv_pc v + 4)) as BR5.
  (* ld a3 = prog ; add a2 = pc+5 ; auipc a4 ; sd a2 ; ld a4 (the rodata word) ; add a1 ; lbu a1 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 4) b5 (wa (mv_prog v + (mv_pc v + 4))) PB NB5 ltac:(lia) eq_refl) as RD5.
  zstep.
  (* mulhu ; sll 1 ; sub ; sub ; beqz a1 *)
  do 4 zstep.
  rewrite <- ?ZB5. set (bb5 := zbyte_at P (mv_pc v + 4)) in *.
  zstep.
  match goal with |- context [bv_eqb (Z_to_bv 64 ?e) _] => byte_fun bb5 BR5 e 3 end.
  pose proof (Z.mod_pos_bound bb5 3 ltac:(lia)) as M3.
  destruct (Z.eq_dec (bb5 mod 3) 0) as [W0|WN0].
  - (* wrap 0: +0x1848: add s2,s2,8 *)
    br_t B5. clear B5.
    zstep.
    rewrite W0 in K. dn_norm K.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
  - br_f B5. clear B5.
    replace (bb5 mod 3 =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact WN0). cbv iota in K.
    (* li a3,1 ; bne a1,a3 *)
    zstep. zstep.
    destruct (Z.eq_dec (bb5 mod 3) 1) as [W1|WN1].
    + (* wrap 1: j +0x277c ; li a1,-8 ; sub s2,a1,s2 ; j +0x184c *)
      br_f B6. clear B6.
      zstep. zstep. zstep. zstep.
      rewrite W1 in K. change (1 =? 1) with true in K. cbv iota in K.
      eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
    + (* wrap 2: +0x1840: add s2,s2,24 ; j +0x184c *)
      br_t B6. clear B6.
      zstep. zstep.
      replace (bb5 mod 3 =? 1) with false in K by (symmetry; apply Z.eqb_neq; exact WN1). cbv iota in K.
      eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** the flag and the inlined alloc's cap compare                       *)
(* ===================================================================== *)
Definition P_DN_RET_MALLOC : Z := (addr! (AddrP.f_target_run + 0x18a4)).   (** ra of the jal tramp_alloc_raw_malloc *)
Definition P_DN_RET_MEMSET : Z := (addr! (AddrP.f_target_run + 0x18bc)).   (** ra of the jal memset *)
Definition P_DN_SKIP : Z := (addr! (AddrP.f_target_run + 0x2470)).         (** the SKIP way: the rc = 2 fold *)

(** one flag read from an EMPTY reservoir (11-15 P_defnewO_head l.271-276) *)
Lemma dn_flag_zero : forall v P, mv_nbits v = 0 ->
  flag_val v P = Z.land (u8_val v P) 1 /\ flag_vmc v P = set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7.
Proof.
  intros v P N0. rewrite (u8_val_obyte v P), (u8_pc_obyte v P).
  unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite N0. cbn [Z.eqb]. split; reflexivity.
Qed.

(** the cap compare as the stepper renders it: [bltu (live + ZCAP_80), ZCAP_CMP]: taken = refused (l.279-289) *)
Lemma dn_cap_ltu : forall live, 0 <= live <= 4194304 ->
  bv_ltu (Z_to_bv 64 (live + ZCAP_80)) (Z_to_bv 64 (-4194305)) = (4194304 <? live + 128).
Proof.
  intros live L. rewrite bv_ltu_Z, !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus, ZCAP_80.
  change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (-4194305 mod 18446744073709551616) with 18446744073705357311.
  destruct (Z.ltb_spec 4194304 (live + 128)) as [C|C].
  - replace (live + 18446744073705357439) with (live - 4194177 + 1 * 18446744073709551616) by lia.
    rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. apply Z.ltb_lt. lia.
  - rewrite Z.mod_small by lia. apply Z.ltb_ge. lia.
Qed.

(** +0x184c: the op save, the flag byte (0 past the frame end), the flag's two stores (bits, nbits), the cap compare of
    the inlined alloc (128 = 16 + sizeof(z_stream)); refused: the SKIP way +0x2470; passed: li a0,128 ; li s8,128 ;
    jal tramp_alloc_raw_malloc *)
Lemma op3_flag_cap : forall (Q : machine_state -> Prop) (SP op : Z) (v : vmc) (P : list byte) (k : pconst) (af rp : Z) (w0 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 ->
  VAT psegs m (SP + P_V_OFF) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + P_V_OFF) v P -> mv_prog v + mv_prog_len v <= SP ->
  mv_nbits v = 0 -> PCONSTS m SP k af rp -> 0 <= mv_live v <= 4194304 ->
  rw_cells psegs m (SP + P_HN_OFF) [C8 w0] ->
  (* the cap refuses: the SKIP way +0x2470 *)
  (forall (m' : word -> option byte) (z10 z11 z12 z13 z14 z19 : word),
     4194304 < mv_live v + 128 ->
     VAT psegs m' (SP + P_V_OFF) (flag_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] -> PCONSTS m' SP k af rp ->
     munch [(SP + P_V_OFF + 16, SP + P_V_OFF + 24); (SP + P_V_OFF + 576, SP + P_V_OFF + 584); (SP + P_HN_OFF, SP + P_HN_OFF + 8)] m m' ->
     wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 z13 z14 x15 x16 x17
                      x18 z19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DN_SKIP) fc None m' (seg_rom psegs))) ->
  (* the cap passes: at tramp_alloc_raw_malloc's entry, a0 = 128; s3 = the flag byte; s8 = 128 *)
  (forall (m' : word -> option byte) (z11 z12 z13 z14 : word),
     mv_live v + 128 <= 4194304 ->
     VAT psegs m' (SP + P_V_OFF) (flag_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] -> PCONSTS m' SP k af rp ->
     munch [(SP + P_V_OFF + 16, SP + P_V_OFF + 24); (SP + P_V_OFF + 576, SP + P_V_OFF + 584); (SP + P_HN_OFF, SP + P_HN_OFF + 8)] m m' ->
     wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DN_RET_MALLOC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 128) z11 z12 z13 z14 x15 x16 x17
                      x18 (Z_to_bv 64 (u8_val v P)) x20 x21 x22 x23 (Z_to_bv 64 128) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_frame_end v)) x11 (Z_to_bv 64 (mv_pc v)) x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_B) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR V PB MI PRE PLO N0 PC LIVE OPC KS KM.
  unfold P_DN_B, P_DN_RET_MALLOC, P_DN_SKIP, P_V_OFF, P_HN_OFF, P_TR_FRAME in *.
  pose proof (dn_flag_zero v P N0) as (_ & FC). rewrite FC in KS, KM. clear FC.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 264, SP + 264 + 8)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (dn_cap_ltu (mv_live v) LIVE) as CAP.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in PC. unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in KS, KM.
  destruct PC as [PCa PCb].
  vat_open V.
  (* sd s3,264(sp) ; bgeu a2,a0 *)
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - (* ===== the flag byte is there ===== *)
    br_f B0. clear B0.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    assert (EU : u8_val v P = bv_unsigned b)
      by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); exact ZB).
    assert (EPC : u8_pc v = mv_pc v + 1)
      by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
    rewrite EU, EPC in KS, KM.
    (* ld a0 = prog ; add a1 = pc+1 ; sd a1 ; add a0 ; lbu s3 ; j *)
    zstep. zstep. zstep. zstep.
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep. zstep.
    (* li a0,7 ; ld a1 = live ; srl a2,s3,1 ; lui ; addw ; ld a4,200(sp) ; add a1,a1,a4 ; sw bits ; sw nbits ; bltu *)
    do 7 zstep. zstep. zstep. zstep.
    rewrite CAP.
    destruct (Z.ltb_spec 4194304 (mv_live v + 128)) as [BIG|FIT].
    + eapply KS; [exact BIG| vat_close; eassumption| exact PB| eassumption| eassumption| split; eassumption| exact MU| exact WM].
    + (* li a0,128 ; li s8,128 ; jal tramp_alloc_raw_malloc *)
      zstep. zstep. zstep.
      eapply KM; [exact FIT| vat_close; eassumption| exact PB| eassumption| eassumption| split; eassumption| exact MU| exact WM].
  - (* ===== past the frame end: the flag byte is 0 ===== *)
    br_t B0. clear B0.
    assert (EU : u8_val v P = 0)
      by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    assert (EPC : u8_pc v = mv_pc v)
      by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EU, EPC in KS, KM. rewrite ?Z.shiftr_0_l in KS, KM.
    (* li s3,0 *)
    zstep.
    do 7 zstep. zstep. zstep. zstep.
    rewrite CAP.
    destruct (Z.ltb_spec 4194304 (mv_live v + 128)) as [BIG|FIT].
    + eapply KS; [exact BIG| vat_close; eassumption| exact PB| eassumption| eassumption| split; eassumption| exact MU| exact WM].
    + zstep. zstep. zstep.
      eapply KM; [exact FIT| vat_close; eassumption| exact PB| eassumption| eassumption| split; eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** back from the alloc; memset; the four link stores; the two hooks    *)
(* ===================================================================== *)
Definition P_DN_LINK : Z := (addr! (AddrP.f_target_run + 0x18bc)).        (** = P_DN_RET_MEMSET: the link rows *)
Definition P_DN_HOOKS : Z := (addr! (AddrP.f_target_run + 0x18e4)).       (** after the fourth link store: the hook rows *)
(** what the [auipc a1] of +0x18cc leaves in a1 (its own pc + 0x4000), by the image's name for target_run *)
Definition P_DN_AUIPC1 : Z := (addr! (AddrP.f_target_run + 0x58cc)).
Definition P_DN_INIT2 : Z := (addr! (AddrP.f_target_run + 0x190c)).       (** the flag is 0: deflateInit2_'s argument rows *)
Definition P_DN_INIT1 : Z := (addr! (AddrP.f_target_run + 0x2788)).       (** the flag is 1: deflateInit_'s argument rows *)

(** the hooks the code installs are the image's two hook functions (                fa_zalloc_hook+0, fa_zfree_hook+0) *)
Lemma dn_hooks_names : (addr! (AddrP.f_target_run + 0x518c)) = AddrP.f_fa_zalloc_hook /\ (addr! (AddrP.f_target_run + 0x51f8)) = AddrP.f_fa_zfree_hook.
Proof. split; vm_compute; reflexivity. Qed.

(** +0x18a4: back from tramp_alloc_raw_malloc with a non-NULL block A (the alloc site's post: no a0 = 0 outcome):
    beqz a0 (no) ; mv s5,a0 ; and s6,s3,1 ; li a2,128 ; li a1,0 ; jal memset *)
Lemma op3_d2a : forall (Q : machine_state -> Prop) (SP A fl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 < A < 2^64 -> 0 <= fl < 256 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DN_RET_MEMSET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 0) (Z_to_bv 64 128)
                   x13 x14 x15 x16 x17 x18 (Z_to_bv 64 fl) x20 (Z_to_bv 64 A) (Z_to_bv 64 (Z.land fl 1)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_memset) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 fl) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_RET_MALLOC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 FLR K.
  unfold P_DN_RET_MALLOC, P_DN_RET_MEMSET, P_TR_FRAME in *.
  zstep. br_f B1. clear B1. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

(** the zeroed block of 128 bytes as its two header words and the payload (11-15 P_defnewO_head l.383-396) *)
Lemma dn_block_split : forall m A,
  rw_cells psegs m A [CB 128 (repeat (Z_to_bv 8 0) 128)] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB 112 (repeat (Z_to_bv 8 0) 112)].
Proof.
  intros m A H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB 112 (repeat (Z_to_bv 8 0) 112)])).
  { eapply InitMem.rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; try reflexivity.
    - reflexivity.
    - reflexivity. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

(** +0x18bc: back from memset (the block zeroed): ld a0 = arena ; sd s8,8(s5) ; sd a0,0(s5) ; ld a0 = live ; auipc a1 ;
    ld s8,256(sp) (the statics) ; lbu a2,4(s8) (the hook byte) ; add a0,a0,128 ; sd s5,696(sp) ; sd a0,704(sp) *)
Lemma op3_d2b : forall (Q : machine_state -> Prop) (SP A : Z) (v : vmc) (k : pconst) (af rp : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 < A -> A + 128 <= SP -> (A + 128 <= AddrP.img_lo \/ AddrP.img_hi <= A) ->
  VAT psegs m (SP + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m -> mv_live v + 128 <= 4194304 ->
  PCONSTS m SP k af rp -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->
  rw_cells psegs m A [CB 128 (repeat (Z_to_bv 8 0) 128)] ->
  (forall (m' : word -> option byte) (y10 : word),
     VAT psegs m' (SP + P_V_OFF) (set_arena v A (mv_live v + 128)) ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 128)] ->
     rw_cells psegs m' (A + 16) [CB 112 (repeat (Z_to_bv 8 0) 112)] ->
     PCONSTS m' SP k af rp -> rw_cells psegs m' (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->
     munch [(A, A + 16); (SP + P_V_OFF + 176, SP + P_V_OFF + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 P_DN_AUIPC1) (Z_to_bv 64 1) x13 x14 x15 x16 x17
                      x18 x19 x20 (Z_to_bv 64 A) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DN_HOOKS) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 A) x22 x23 (Z_to_bv 64 128) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_LINK) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP AIMG V WF MI LIVE PC ST BLK K.
  unfold P_DN_LINK, P_DN_HOOKS, P_DN_AUIPC1, P_V_OFF, P_TR_FRAME in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  pose proof (munch_refl [(A, A + 16); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* the hook byte's cell at its address as ONE literal: a load finds a cell by its base *)
  let a' := eval cbv in (PDSL_STATICS + 4) in
    (change (PDSL_STATICS + 4) with a' in ST; change (PDSL_STATICS + 4) with a' in K).
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, PDSL_STATICS in PC. unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, PDSL_STATICS in K.
  destruct PC as [PCa PCb].
  pose proof (dn_block_split _ A BLK) as [BH BP]. clear BLK.
  vat_open V.
  (* ld a0 = arena ; sd s8,8(s5) ; sd a0,0(s5) ; ld a0 = live ; auipc a1 ; ld s8,256(sp) ; lbu a2,4(s8) ; add a0,a0,128 ;
     sd s5,696(sp) ; sd a0,704(sp) *)
  do 10 zstep.
  eapply K; [unfold set_arena; vat_close; exact V| exact BH| exact BP| split; eassumption| eassumption| exact MU| exact WM| exact MI].
Qed.

(** the block as ONE list at its base, the payload cut at the z_stream's zalloc / zfree / opaque words (offsets 80, 88,
    96 of the block) (11-15 P_defnewO_head l.451-465) *)
Lemma dn_strm_cells : forall m A (h0 h1 : word),
  rw_cells psegs m A [C8 h0; C8 h1] -> rw_cells psegs m (A + 16) [CB 112 (repeat (Z_to_bv 8 0) 112)] ->
  rw_cells psegs m A [C8 h0; C8 h1; CB 64 (repeat (Z_to_bv 8 0) 64); CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8);
                      C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].
Proof.
  intros m A h0 h1 H P.
  assert (P' : rw_cells psegs m (A + 16) [CB 64 (repeat (Z_to_bv 8 0) 64); CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8);
                                          C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)]).
  { eapply InitMem.rw_cells_recast; [exact P| | |].
    - cbn. repeat split; try reflexivity.
    - reflexivity.
    - reflexivity. }
  apply (proj2 (rw_cells_app psegs m A [C8 h0; C8 h1] _)). split; [exact H|].
  cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact P'.
Qed.

(** +0x18e4: the two hook addresses, each masked by minus the hook byte (1: both kept), into the z_stream's zalloc and
    zfree words; s3 = the z_stream (the block + 16); then by the flag bit in s6: 0 -> deflateInit2_'s rows (+0x190c),
    else bnez -> deflateInit_'s rows (+0x2788) *)
Lemma op3_hooks : forall (Q : machine_state -> Prop) (SP A pl : Z) (h0 h1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 < A -> A + 128 <= SP -> 0 <= pl <= 1 -> mem_inv psegs m ->
  rw_cells psegs m A [C8 h0; C8 h1] -> rw_cells psegs m (A + 16) [CB 112 (repeat (Z_to_bv 8 0) 112)] ->
  (forall (m' : word -> option byte) (z10 z11 z12 : word) (pcv : Z),
     (pl = 0 /\ pcv = P_DN_INIT2) \/ (pl <> 0 /\ pcv = P_DN_INIT1) ->
     rw_cells psegs m' A [C8 h0; C8 h1; CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook);
                          C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)] ->
     munch [(A + 80, A + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 (A + 16)) x20 (Z_to_bv 64 A) (Z_to_bv 64 pl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 pcv) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 P_DN_AUIPC1) (Z_to_bv 64 1) x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 A) (Z_to_bv 64 pl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_HOOKS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP PLR MI BH BP K.
  unfold P_DN_HOOKS, P_DN_AUIPC1, P_TR_FRAME in *.
  pose proof (dn_strm_cells _ _ _ _ BH BP) as BLK. clear BH BP.
  pose proof (munch_refl [(A + 80, A + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* auipc a0 ; add a1 (the zalloc hook) ; add a0 (the zfree hook) ; neg a2 ; and a1 ; and a0 ; add s3,s5,16 ;
     sd a1,80(s5) ; sd a0,88(s5) ; bnez s6 *)
  do 9 zstep. zstep.
  destruct (Z.eq_dec pl 0) as [P0|PN0].
  - br_f B. clear B.
    eapply (K _ _ _ _ P_DN_INIT2); [left; split; [exact P0| reflexivity]| exact BLK| exact MU| exact WM| eassumption].
  - br_t B. clear B.
    eapply (K _ _ _ _ P_DN_INIT1); [right; split; [exact PN0| reflexivity]| exact BLK| exact MU| exact WM| eassumption].
Qed.

(* ===================================================================== *)
(** ** the init's two calls and the note's rows                           *)
(* ===================================================================== *)
Definition P_DN_RET_INIT2 : Z := (addr! (AddrP.f_target_run + 0x1934)).   (** ra of the jal deflateInit2_ *)
Definition P_DN_RET_INIT1 : Z := (addr! (AddrP.f_target_run + 0x27a0)).   (** ra of the jal deflateInit_ *)
Definition P_DN_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x27d0)).    (** ra of the jal dsl_note *)
(** "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n" (the add a1,a0,394 after the auipc of +0x27a8;               ) *)
Definition P_FMT_DEF_NEW : Z := (addr! (AddrP.f_target_run + -0x66ce)).

(** the version string the two init calls pass is the image's "1.4" literal (                +0x1914 and +0x278c) *)
Lemma dn_version_name : (addr! (AddrP.f_target_run + -0x69fa)) = AddrP.d_lit_zlib_version.
Proof. vm_compute. reflexivity. Qed.

(** +0x190c: deflateInit2_(strm, level, 8, wb, ml, st, "1.4", 112) *)
Lemma op3_e2 : forall (Q : machine_state -> Prop) (SP pv lvl wb ml st0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DN_RET_INIT2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml)
                   (Z_to_bv 64 pv) (Z_to_bv 64 lvl) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                   (Z_to_bv 64 AddrP.d_lit_zlib_version) (Z_to_bv 64 112)
                   (Z_to_bv 64 wb) (Z_to_bv 64 pv) (Z_to_bv 64 st0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_deflateInit2_) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 wb) (Z_to_bv 64 pv) (Z_to_bv 64 st0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_INIT2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_DN_INIT2, P_DN_RET_INIT2, P_TR_FRAME in *.
  (* auipc a0 ; li a2,8 ; add a6 (the version) ; li a7,112 ; mv a0,s3 ; mv a1,s0 ; mv a3,s2 ; mv a4,s1 ; mv a5,s4 ; jal *)
  do 10 zstep. exact K.
Qed.

(** +0x2788: deflateInit_(strm, level, "1.4", 112), and deflateInit_'s own seven rows (mv a7,a3 ; mv a6,a2 ; li a2,8 ;
    li a3,15 ; li a4,8 ; li a5,0 ; j deflateInit2_; my listing dis/deflateInit_.dis): the arm stands at deflateInit2_'s
    entry with windowBits 15, memLevel 8, strategy 0 *)
Lemma op3_e1 : forall (Q : machine_state -> Prop) (SP pv lvl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DN_RET_INIT1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) x9
                   (Z_to_bv 64 pv) (Z_to_bv 64 lvl) (Z_to_bv 64 8) (Z_to_bv 64 15) (Z_to_bv 64 8) (Z_to_bv 64 0)
                   (Z_to_bv 64 AddrP.d_lit_zlib_version) (Z_to_bv 64 112)
                   x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_deflateInit2_) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_INIT1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_DN_INIT1, P_DN_RET_INIT1, P_TR_FRAME in *.
  (* auipc ; add a2 (the version) ; li a3,112 ; mv a0,s3 ; mv a1,s0 ; jal deflateInit_ *)
  do 6 zstep.
  (* deflateInit_ *)
  do 7 zstep. exact K.
Qed.

(** THE TWO INIT WAYS AS ONE (11-15 P_defnewO_head.op3_e): [pl] is the flag bit; from the pc the hook rows leave *)
Lemma op3_e : forall (Q : machine_state -> Prop) (SP pv lvl wb ml st0 pl pcv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  (pl = 0 /\ pcv = P_DN_INIT2) \/ (pl <> 0 /\ pcv = P_DN_INIT1) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 (if pl =? 0 then P_DN_RET_INIT2 else P_DN_RET_INIT1)) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml)
                   (Z_to_bv 64 pv) (Z_to_bv 64 lvl) (Z_to_bv 64 8) (Z_to_bv 64 (if pl =? 0 then wb else 15))
                   (Z_to_bv 64 (if pl =? 0 then ml else 8)) (Z_to_bv 64 (if pl =? 0 then st0 else 0))
                   (Z_to_bv 64 AddrP.d_lit_zlib_version) (Z_to_bv 64 112)
                   (Z_to_bv 64 wb) (Z_to_bv 64 pv) (Z_to_bv 64 st0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_deflateInit2_) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 wb) (Z_to_bv 64 pv) (Z_to_bv 64 st0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 pcv) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB [[P0 ->]|[PN0 ->]] K.
  - subst pl. cbn [Z.eqb] in K. eapply op3_e2; [exact SP0| exact SPB| exact K].
  - replace (pl =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact PN0).
    eapply op3_e1; [exact SP0| exact SPB| exact K].
Qed.

(** +0x1934: back from deflateInit2_ (a0 = rc): mv s5,a0 ; j +0x27a8 ; then the note's rows: dsl_note(V, fmt, level, wb,
    ml, st, plain, rc) *)
Lemma op3_f2 : forall (Q : machine_state -> Prop) (SP lvl wb ml st0 pl rcv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DN_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml)
                   (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 P_FMT_DEF_NEW) (Z_to_bv 64 lvl) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                   (Z_to_bv 64 pl) (Z_to_bv 64 rcv)
                   (Z_to_bv 64 wb) x19 (Z_to_bv 64 st0) (Z_to_bv 64 rcv) (Z_to_bv 64 pl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml) (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 wb) x19 (Z_to_bv 64 st0) x21 (Z_to_bv 64 pl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_RET_INIT2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_DN_RET_INIT2, P_DN_RET_NOTE, P_FMT_DEF_NEW, P_V_OFF, P_TR_FRAME in *.
  (* mv s5,a0 ; j ; auipc ; add a1 (the format) ; add a0,sp,520 ; mv a2..a7 ; jal dsl_note *)
  do 12 zstep. exact K.
Qed.

(** +0x27a0: back from deflateInit_ (a0 = rc): mv s5,a0 ; li s2,15 ; then the note's rows with wb = 15 *)
Lemma op3_f1 : forall (Q : machine_state -> Prop) (SP lvl ml st0 pl rcv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DN_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml)
                   (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 P_FMT_DEF_NEW) (Z_to_bv 64 lvl) (Z_to_bv 64 15) (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                   (Z_to_bv 64 pl) (Z_to_bv 64 rcv)
                   (Z_to_bv 64 15) x19 (Z_to_bv 64 st0) (Z_to_bv 64 rcv) (Z_to_bv 64 pl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml) (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 st0) x21 (Z_to_bv 64 pl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_RET_INIT1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_DN_RET_INIT1, P_DN_RET_NOTE, P_FMT_DEF_NEW, P_V_OFF, P_TR_FRAME in *.
  (* mv s5,a0 ; li s2,15 ; auipc ; add a1 (the format) ; add a0,sp,520 ; mv a2..a7 ; jal dsl_note *)
  do 12 zstep. exact K.
Qed.

(** back from the init (a0 = rc) at the flag's return address, to dsl_note's entry: the printed windowBits (a3, s2) is
    the flag's choice between the read value and 15 (11-15 P_defnewO_head.op3_f) *)
Lemma op3_f : forall (Q : machine_state -> Prop) (SP lvl wb ml st0 pl rcv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DN_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml)
                   (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 P_FMT_DEF_NEW) (Z_to_bv 64 lvl) (Z_to_bv 64 (if pl =? 0 then wb else 15))
                   (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 pl) (Z_to_bv 64 rcv)
                   (Z_to_bv 64 (if pl =? 0 then wb else 15)) x19 (Z_to_bv 64 st0) (Z_to_bv 64 rcv) (Z_to_bv 64 pl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 lvl) (Z_to_bv 64 ml) (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 wb) x19 (Z_to_bv 64 st0) x21 (Z_to_bv 64 pl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (if pl =? 0 then P_DN_RET_INIT2 else P_DN_RET_INIT1)) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB.
  destruct (Z.eqb_spec pl 0) as [P0|PN0]; intros K.
  - eapply op3_f2; [exact SP0| exact SPB| exact K].
  - eapply op3_f1; [exact SP0| exact SPB| exact K].
Qed.

(* ===================================================================== *)
(** ** after the note: dsl_hput (rc = 0) or note_msg (rc <> 0)            *)
(* ===================================================================== *)
Definition P_DN_RET_HPUT : Z := (addr! (AddrP.f_target_run + 0x2ab8)).    (** ra of the jal dsl_hput *)
Definition P_DN_RET_MSG : Z := (addr! (AddrP.f_target_run + 0x2a60)).     (** ra of the jal note_msg *)

Lemma dn_land64_nz : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** +0x27d0: back from the note: the init's rc in s5.  rc = 0: +0x2aa4: dsl_hput(V, 3, strm, wb + 64).  rc <> 0: +0x27d4:
    ld s6,208(sp) (pk_cfg) ; li s5,1 ; add s4,sp,712 ; j +0x2a54 ; note_msg(V, strm) *)
Lemma op3_g : forall (Q : machine_state -> Prop) (SP pv wb rcv : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> -2^31 <= rcv < 2^31 -> -2^31 <= wb < 2^31 -> PCONSTS m SP k af rp ->
  (rcv = 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 P_DN_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                    (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 (wb + 64)) x14 x15 x16 x17
                    (Z_to_bv 64 wb) (Z_to_bv 64 pv) x20 (Z_to_bv 64 rcv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrP.f_dsl_hput) fc None m (seg_rom psegs))) ->
  (rcv <> 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 P_DN_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                    (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 wb) (Z_to_bv 64 pv) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k))
                    x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrP.f_note_msg) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 wb) (Z_to_bv 64 pv) x20 (Z_to_bv 64 rcv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RCR WBR PC KOK KERR.
  unfold P_DN_RET_NOTE, P_DN_RET_HPUT, P_DN_RET_MSG, P_V_OFF, P_VH_OFF, P_TR_FRAME in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in PC. destruct PC as [PCa PCb].
  (* beqz s5 *)
  zstep.
  destruct (Z.eq_dec rcv 0) as [R0|RN0].
  - subst rcv. br_t B. clear B.
    (* +0x2aa4: add a3,s2,64 ; add a0,sp,520 ; li a1,3 ; mv a2,s3 ; jal dsl_hput *)
    do 5 zstep. apply KOK. reflexivity.
  - pose proof (dn_land64_nz rcv ltac:(lia) RN0) as NZ.
    br_f_by B ltac:(first [lia | Z.div_mod_to_equations; lia]). clear B.
    (* +0x27d4: ld s6,208(sp) ; li s5,1 ; add s4,sp,712 ; j +0x2a54 ; add a0,sp,520 ; mv a1,s3 ; jal note_msg *)
    do 7 zstep. apply KERR. exact RN0.
Qed.

(* ===================================================================== *)
(** ** the three digest folds, to the accounting tail's rc entries (row P_H1_ACCT) *)
(* ===================================================================== *)
Definition P_ACCT_RC0 : Z := (addr! (AddrP.f_target_run + 0x3af8)).   (** n_ok++ *)
Definition P_ACCT_RC2 : Z := (addr! (AddrP.f_target_run + 0x3b08)).   (** n_skip++ *)
Definition P_ACCT_RC1 : Z := (addr! (AddrP.f_target_run + 0x3b18)).   (** n_liberr++, saw_liberr := 1 *)
(** the V bytes a fold and the tail may write: n_ok .. last_rc (V+88 .. V+120) and digest (V+160 .. V+168) (the 11-15
    P_tails.tail_fp over the r2 V) *)
Definition dn_tail_fp (SP : Z) : list (Z * Z) := [(SP + P_V_OFF + 88, SP + P_V_OFF + 120); (SP + P_V_OFF + 160, SP + P_V_OFF + 168)].

(** the stepper's 64-bit wrap is a mask *)
Lemma dn_mod64_land : forall x, x mod 18446744073709551616 = Z.land x 18446744073709551615.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

(** the rc = 0 fold multiplies once by the prime's square (the code builds it: li 435 ; sll 28 ; add 23 ; sll 13 ; add 809) *)
Lemma dn_acct0 : forall d op, Z_to_bv 64 (acct_digest d op 0) = Z_to_bv 64 (Z.lxor d op * 956575116354345).
Proof.
  intros d op. unfold acct_digest. rewrite Z.lxor_0_r.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  rewrite Z.mod_mod by lia. rewrite Zmult_mod_idemp_l.
  change 956575116354345 with ((P_FNV_PRIME * P_FNV_PRIME) mod 18446744073709551616).
  rewrite Zmult_mod_idemp_r. rewrite Z.mul_assoc. reflexivity.
Qed.

(** +0x2a60: back from note_msg: ld a0 = digest ; ld a1 = op ; xor ; li a1,1 ; ld a2 = prime ; mul ; xor 1 ; mul ;
    sw a1,636(sp) (last_rc) ; sd a0,680(sp) (digest) ; j +0x3b18 *)
Lemma op3_t1 : forall (Q : machine_state -> Prop) (SP op : Z) (v : vmc) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 256 -> vmc_wf v ->
  VAT psegs m (SP + P_V_OFF) v -> rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] -> PCONSTS m SP k af rp -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (z10 z11 z12 : word),
     VAT psegs m' (SP + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 1) 1) ->
     munch (dn_tail_fp SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT_RC1) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OB WF V OPC PC MI K.
  unfold P_DN_RET_MSG, P_ACCT_RC1, dn_tail_fp, P_V_OFF, P_HN_OFF, P_TR_FRAME in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME in PC. destruct PC as [PCa PCb].
  pose proof (munch_refl [(SP + 520 + 88, SP + 520 + 120); (SP + 520 + 160, SP + 520 + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  vat_open V.
  do 11 zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'. rewrite ?dn_mod64_land. exact V.
Qed.

(** +0x2ab8: back from dsl_hput: j +0x1ea0 ; ld s6,208(sp) ; li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x1f70 ;
    ld a0 = digest ; xor a0,a0,s3 ; the prime's square into a1 ; mul ; sw zero,636(sp) ; sd a0,680(sp) ; j +0x3af8 *)
Lemma op3_t0 : forall (Q : machine_state -> Prop) (SP op : Z) (v : vmc) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 256 -> vmc_wf v ->
  VAT psegs m (SP + P_V_OFF) v -> rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] -> PCONSTS m SP k af rp -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (z10 z11 : word),
     VAT psegs m' (SP + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 0) 0) ->
     munch (dn_tail_fp SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k))
                      x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT_RC0) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OB WF V OPC PC MI K.
  unfold P_DN_RET_HPUT, P_ACCT_RC0, dn_tail_fp, P_V_OFF, P_VH_OFF, P_HN_OFF, P_TR_FRAME in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME in PC. destruct PC as [PCa PCb].
  pose proof (munch_refl [(SP + 520 + 88, SP + 520 + 120); (SP + 520 + 160, SP + 520 + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  vat_open V.
  do 17 zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold set_digest_rc. vat_close. rewrite dn_acct0. rewrite ?Z_to_bv_mod64'. rewrite ?dn_mod64_land. exact V.
Qed.

(** +0x2470: the SKIP way (the cap refused, or a NULL block): ld a0 = digest ; ld a1 = op ; xor ; li a1,2 ; ld a2 = prime ;
    mul ; xor 2 ; mul ; sw a1,636(sp) ; sd a0,680(sp) ; ld s8,256(sp) ; li s5,1 ; add s4,sp,712 ; j +0x3b08 *)
Lemma op3_t2 : forall (Q : machine_state -> Prop) (SP op : Z) (v : vmc) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 256 -> vmc_wf v ->
  VAT psegs m (SP + P_V_OFF) v -> rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] -> PCONSTS m SP k af rp -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (z10 z11 z12 : word),
     VAT psegs m' (SP + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 2) 2) ->
     munch (dn_tail_fp SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 1) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT_RC2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DN_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OB WF V OPC PC MI K.
  unfold P_DN_SKIP, P_ACCT_RC2, dn_tail_fp, P_V_OFF, P_VH_OFF, P_HN_OFF, P_TR_FRAME in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME in PC. destruct PC as [PCa PCb].
  pose proof (munch_refl [(SP + 520 + 88, SP + 520 + 120); (SP + 520 + 160, SP + 520 + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  vat_open V.
  do 14 zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'. rewrite ?dn_mod64_land. exact V.
Qed.
