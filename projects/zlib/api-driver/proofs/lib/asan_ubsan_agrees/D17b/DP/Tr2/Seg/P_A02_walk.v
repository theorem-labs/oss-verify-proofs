(*                       the MACHINE WALK of target_run segment P_A02 = ARM 2 (uncompress) on the r2 PLAIN pin (api r2
           ,            , lps         ),                 11-15 text w2                                 (       ,           ;
   the graded package's P_uncompressO_head.v): the same steps, the r2 offsets, the r2 frame (Tr2/PSpFrame: V = SPF+520) and the
   r2 register roles (the dsl.c statics pointer in s8 = x24; the 11-15 code had it in s6 = x22).
   The r2 code (symbol + offset, read off the r2 plain listing):
     +0x928 ld a1,8(s8) (sc_in) ; li s11,2 ; bnez ; [j +0x3acc] ; ld a0,16(s8) (sc_out) ; bnez ; [j +0x3acc] ;
             addi a0,sp,520 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes                                       (ou2r_s0)
     +0x954 dsl_bounded(Lz, SC_OUT)'s u16 inline (pc / fe at V+16 / V+32, prog at V+0) through +0x2094 .. +0x20b8   (ou2r_s1)
     +0x20bc the mod 16385 (mulhu form), sd dlen at sp+280, sd n at sp+1168 (slen), the flag `two` inline (+0x24e8 refill,
             +0x2c34 / +0x2c38 the tail), a1 = sp+280, a0 = sc_out, a2 = sc_in ; jal uncompress (+0x2c5c, a3 = n) or
             jal uncompress2 (+0x2c70, a3 = sp+1168)                                                          (ou2r_s1b)
     +0x2c60 back from uncompress: s1 = rc ; a4 = n ; the note's arguments ; jal dsl_note                        (ou2r_s2u)
     +0x2c74 back from uncompress2: a4 = slen' (sp+1168) ; s1 = rc ; the note's arguments ; jal dsl_note        (ou2r_s2u2)
     +0x2c98 back from the note: rc <> 0 or dlen' > 16384: +0x2cd4 ; else dsl_report(V, "  out", 0, sc_out, dlen')  (ou2r_s3)
     +0x2cc0 back from the report: keep(V, K_RAW, sc_out, dlen')                                                 (ou2r_s4)
     +0x2cd4 snez s11,s1 ; j +0x3acc (P_ACCT, the shared accounting tail)                                        (ou2r_s5)
   The operand / flag vocabulary comes from       's r2 twins D17b/DP/Tr2/Sp/P_aflag (u8_val .. flag_ok, srliw1_small) and
   Tr2/Sp/P_u16_u64 (obyte, u16_fun, u16_bounds), Tr2/Sp/PA_mut (u16_val, u16_pc, u16_wf, u16_pre_next;            's
   port for       ) and          's D17b/DP/Tr2/Seg/H_frame_hdr2 (u16_of_bytes64).
   r2b (RULING    ): the 11-15 enumeration of x mod 16385 over all 65536 values (mod16385U, 3.2 s + a 4.0 s Qed) is replaced
   by the arithmetic lemma mod16385_recip (the reciprocal step: q = (x * 65533) / 2^30 = x / 16385 for x < 65536). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import H_frame_hdr2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_mut.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the r2 reciprocal step of dsl_bounded(Lz, SC_OUT) at target_run+0x20bc .. +0x20dc, as zstep leaves it:
    q = ((x << 48) * 0xFFFD0000) >> 64 >> 30 = (x * 65533) >> 30, then x - (q << 14 | q) = x - 16385 q = x mod 16385 *)
Lemma mod16385_recip : forall X, 0 <= X < 65536 ->
  X + - Z.lor (Z.land (Z.shiftl (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl X 48) 18446744073709551615 * 4294770688) 64)
                                                 18446744073709551615) 30) 14) 18446744073709551615)
              (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl X 48) 18446744073709551615 * 4294770688) 64) 18446744073709551615) 30)
  = X mod 16385.
Proof.
  intros X HX.
  change 18446744073709551615 with (Z.ones 64).
  assert (E1 : Z.land (Z.shiftl X 48) (Z.ones 64) = X * 2^48).
  { rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. lia. }
  rewrite E1.
  assert (E2 : Z.shiftr (X * 2^48 * 4294770688) 64 = X * 65533).
  { rewrite Z.shiftr_div_pow2 by lia. replace (X * 2^48 * 4294770688) with (X * 65533 * 2^64) by lia.
    apply Z.div_mul. lia. }
  rewrite E2.
  assert (E3 : Z.land (X * 65533) (Z.ones 64) = X * 65533) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite E3.
  pose proof (Z.div_mod X 16385 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as MB.
  assert (KB : 0 <= X / 16385 <= 3) by lia.
  assert (Q : Z.shiftr (X * 65533) 30 = X / 16385).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^30) with 1073741824. symmetry.
    apply (Z.div_unique (X * 65533) 1073741824 (X / 16385) (16381 * (X / 16385) + 65533 * (X mod 16385))); [left; lia| lia]. }
  rewrite Q.
  assert (E4 : Z.land (Z.shiftl (X / 16385) 14) (Z.ones 64) = X / 16385 * 16384).
  { rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia. change (2^14) with 16384. apply Z.mod_small. lia. }
  rewrite E4.
  assert (E5 : forall k, 0 <= k <= 3 -> Z.lor (k * 16384) k = k * 16385).
  { intros k Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3) as [-> | [-> | [-> | ->]]] by lia; reflexivity. }
  rewrite (E5 _ KB). lia.
Qed.

(* ===================================================================== *)
(** ** The r2 cut points of arm 2                                         *)
(* ===================================================================== *)
Definition P_UC_ENTRY : Z := (addr! (AddrP.f_target_run + 0x928)).        (** = P_ARM_ENTRY 2 *)
Definition P_UC_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0x954)).    (** ra of the jal stage_bytes *)
Definition P_UC_MID : Z := (addr! (AddrP.f_target_run + 0x20bc)).         (** after `or a0,a3,a0`: the u16 in a0 *)
Definition P_UC_RET_UNC : Z := (addr! (AddrP.f_target_run + 0x2c60)).     (** ra of the jal uncompress *)
Definition P_UC_RET_UNC2 : Z := (addr! (AddrP.f_target_run + 0x2c74)).    (** ra of the jal uncompress2 *)
Definition P_UC_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x2c98)).    (** ra of the jal dsl_note *)
Definition P_UC_RET_REP : Z := (addr! (AddrP.f_target_run + 0x2cc0)).     (** ra of the jal dsl_report *)
Definition P_UC_RET_KEEP : Z := (addr! (AddrP.f_target_run + 0x2cd4)).    (** ra of the jal keep = the snez *)
Definition P_UC_FMT : Z := AddrP.a_target_run_65.                          (** "uncompress two=%d in=%lu used=%lu rc=%d\n" *)
Definition P_UC_OUT : Z := AddrP.a_target_run_54.                          (** "  out" *)

Lemma P_UC_ENTRY_arm : P_UC_ENTRY = P_ARM_ENTRY 2.
Proof. vm_compute. reflexivity. Qed.

(** +0x928: the two NULL tests (sc_in, sc_out: the statics' cells +8 / +16), stage_bytes(V, sc_in, 8192, K_ZBUF) *)
Lemma ou2r_s0 : forall (Q : machine_state -> Prop) (SP sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* sc_in = NULL: skip *)
  (sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_out = NULL: skip *)
  (sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UC_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UC_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SIR SOR MI SI SO K0 K1 KC.
  unfold P_UC_ENTRY, P_UC_RET_STAGE, P_ACCT, PDSL_STATICS, P_TR_FRAME, P_V_OFF in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SI by reflexivity.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a1,8(s8) ; li s11,2 ; bnez a1 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec sin 0) as [Z0|NZ0].
  - subst sin. br_f B0. try clear B0. (* j +0x3acc *) zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a0,16(s8) ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec sout 0) as [Z1|NZ1].
    + subst sout. br_f B1. try clear B1. (* j +0x3acc *) zstep. exact (K1 NZ0 eq_refl).
    + br_t B1. try clear B1.
      (* addi a0,sp,520 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC NZ0 NZ1).
Qed.

(** the cursor model's cases, by the frame end (11-15 P_uncompressO_head.ofunU, verbatim) *)
Ltac ofunU := unfold u16_val, u16_pc, u16_fun, obyte, u8_pc, u8_val;
  repeat match goal with
  | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
                                   | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
  end; cbn [fst snd mv_pc mv_frame_end set_pc]; rewrite ?Z.add_0_r, ?Z.mul_0_r, ?Z.add_0_r;
  repeat match goal with |- context [?a + ?b + ?c] => is_Zlit b; is_Zlit c; let e := eval vm_compute in (b + c) in
                           replace (a + b + c) with (a + e) by lia end.

(** `or a0,a3,a0` with a3 = hi << 8 (zstep's land form) and a0 = lo *)
Lemma u16_of_bytes64U : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply u16_of_bytes64; assumption.
Qed.

(** +0x954: back from stage_bytes (a0 = n): s0 = n ; dsl_bounded's u16 inline (lo at pc, hi at pc + 1; 0 past the frame
    end, the cursor stopping there), to +0x20bc with the u16 in a0 *)
Lemma ou2r_s1 : forall (Q : machine_state -> Prop) (SP n : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= n < 2^64 ->
  VAT psegs m (SP + P_V_OFF) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + P_V_OFF) v P -> mv_prog v + mv_prog_len v <= SP ->
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     z11 = Z_to_bv 64 (mv_frame_end v) -> z12 = Z_to_bv 64 (u16_pc v P) ->
     VAT psegs m' (SP + P_V_OFF) (set_pc v (u16_pc v P)) ->
     u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 (u16_val v P)) z11 z12 z13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_UC_MID) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UC_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB NR V PB MI PRE PLO K.
  unfold P_UC_RET_STAGE, P_UC_MID, P_TR_FRAME, P_V_OFF in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* ld a2 = pc ; ld a1 = fe ; mv s0,a0 ; bltu pc, fe *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== no byte at all: the u16 is 0, the cursor unchanged ===== *)
    br_f B1. clear B1.
    (* j +0x2094 ; li a0,0 ; bltu (not taken) ; j +0x984 ; li a3,0 ; j +0x20b8 ; or a0,a3,a0 *)
    zstep. zstep. zstep. br_f B2. clear B2. zstep. zstep. zstep. zstep.
    rewrite ?Z.lor_0_l.
    replace (Z_to_bv 64 0) with (Z_to_bv 64 (u16_val v P)) by (ofunU; reflexivity).
    eapply K; [first [reflexivity | f_equal; lia] | ofunU; first [reflexivity | f_equal; lia] | | exact PB| eassumption| exact MU| exact WM].
    ofunU. vat_close. eassumption. }
  (* ===== the low byte ===== *)
  br_t B1. clear B1.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  (* ld a0 = prog ; add ; addi a2 = pc+1 ; sd pc *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RD1.
  (* lbu a0 *)
  zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
  (* bgeu pc+1, fe *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: { (* ===== no high byte: the u16 = the low byte, the cursor pc+1 ===== *)
    br_t B2. clear B2.
    (* li a3,0 ; j +0x20b8 ; or a0,a3,a0 *)
    zstep. zstep. zstep.
    rewrite ?Z.lor_0_l.
    replace (bv_unsigned b1) with (u16_val v P) by (ofunU; rewrite ?ZB1; lia).
    eapply K; [first [reflexivity | f_equal; lia] | ofunU; first [reflexivity | f_equal; lia] | | exact PB| eassumption| exact MU| exact WM].
    ofunU. vat_close. eassumption. }
  (* ===== the high byte ===== *)
  br_f B2. clear B2.
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  (* j +0x20a0 ; ld a3 = prog ; add ; addi a2 = pc+2 ; sd pc *)
  zstep. zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b2 (wa (mv_prog v + (mv_pc v + 1))) PB NB2 ltac:(lia) eq_refl) as RD2.
  (* lbu a3 ; slli a3,a3,8 ; or a0,a3,a0 *)
  zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
  zstep. zstep.
  rewrite (u16_of_bytes64U (bv_unsigned b1) (bv_unsigned b2)) by lia.
  replace (bv_unsigned b1 + 256 * bv_unsigned b2) with (u16_val v P) by (ofunU; rewrite ?ZB1, ?ZB2; lia).
  eapply K; [first [reflexivity | f_equal; lia] | ofunU; first [reflexivity | f_equal; lia] | | exact PB| eassumption| exact MU| exact WM].
  ofunU. vat_close. eassumption.
Qed.

(** one flag read, as the model reads it, by the reservoir's state (11-15 flag1_zeroU / flag1_resU, verbatim) *)
Lemma flag1_zeroU : forall v P, mv_nbits v = 0 ->
  flag_val v P = Z.land (u8_val v P) 1 /\ flag_vmc v P = set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7.
Proof.
  intros v P N0. rewrite (u8_val_obyte v P), (u8_pc_obyte v P).
  unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite N0. cbn [Z.eqb]. split; reflexivity.
Qed.
Lemma flag1_resU : forall v P, mv_nbits v <> 0 ->
  flag_val v P = Z.land (mv_bits v) 1 /\ flag_vmc v P = set_bits (set_pc v (mv_pc v)) (Z.shiftr (mv_bits v) 1) (mv_nbits v - 1).
Proof.
  intros v P NZ. unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc.
  replace (mv_nbits v =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). split; reflexivity.
Qed.

(** the bit is 0 or 1 *)
Lemma land1_cases : forall x, Z.land x 1 = 0 \/ Z.land x 1 = 1.
Proof.
  intros x. rewrite Z.land_ones with (n := 1) by lia. change (2 ^ 1) with 2.
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.
Qed.

(** the u16 bounded by SC_OUT: x - 16385 * q (clang's reciprocal) = x mod 16385 on all 65536 values (11-15 text) *)
Ltac mod16385U X :=
  match goal with |- context [Z_to_bv 64 (X + - ?e)] =>
    let Fb := (eval pattern X in (X + - e)) in
    lazymatch Fb with ?f _ =>
      let E16 := fresh "E16" in
      pose proof (zforallb_spec 65536 0 (fun x => Z.eqb (f x) (x mod 16385)) ltac:(vm_compute; reflexivity) X
                    ltac:(change (0 + Z.of_nat 65536) with 65536; lia)) as E16;
      cbv beta in E16; apply Z.eqb_eq in E16; rewrite E16; clear E16
    end
  end.

(** the flag's last steps and the call (from +0x2c38: andi s2 ; ld a2 = sc_in ; ld a0 = sc_out ; srliw ; sw bits ; sw nbits ;
    addi a1,sp,280 ; bnez s2 ; then mv a3,s0 ; jal uncompress, or addi a3,sp,1168 ; jal uncompress2) *)
Ltac flag_tail1a byte := zstep; zstep; zstep; zstep; rewrite ?(srliw1_small byte) by lia.
Ltac flag_tail1b := zstep; zstep; zstep; zstep.
Ltac flag_tail2 byte K0 K1 MU WM PB :=
  let BT := fresh "BT" in
  destruct (land1_cases byte) as [F0|F1];
  [ br_f BT; try clear BT; zstep; zstep;
    eapply K0; [exact F0| | exact PB| eassumption| eassumption| eassumption| exact MU| exact WM];
    vat_close; eassumption
  | br_t_by BT ltac:(first [ lia | rewrite F1 in *; cbn in *; lia | rewrite F1 in *; discriminate ]); try clear BT; zstep; zstep;
    eapply K1; [exact F1| | exact PB| eassumption| eassumption| eassumption| exact MU| exact WM];
    vat_close; eassumption ].

(** +0x20bc: the mod 16385, dlen := it at sp+280, slen := n at sp+1168, the flag `two` inline (any reservoir), the
    call's arguments (a0 = sc_out, a1 = sp+280, a2 = sc_in), then uncompress (a3 = n) or uncompress2 (a3 = sp+1168) *)
Lemma ou2r_s1b : forall (Q : machine_state -> Prop) (SP X n sin sout : Z) (v : vmc) (P : list byte) (w1 w2 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= X < 65536 -> 0 <= n < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
  VAT psegs m (SP + P_V_OFF) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + P_V_OFF) v P -> mv_prog v + mv_prog_len v <= SP ->
  flag_ok v ->
  rw_cells psegs m (SP + P_S_OFF) [C8 w1] -> rw_cells psegs m (SP + P_LOCALS_OFF) [C8 w2] ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* two = 0: uncompress(sc_out, &dlen, sc_in, n) *)
  (forall (m' : word -> option byte) (z14 : word),
     flag_val v P = 0 ->
     VAT psegs m' (SP + P_V_OFF) (flag_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + P_S_OFF) [C8 (Z_to_bv 64 (X mod 16385))] -> rw_cells psegs m' (SP + P_LOCALS_OFF) [C8 (Z_to_bv 64 n)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288);
            (SP + 1168, SP + 1176)] m m' ->
     wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UC_RET_UNC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 sout)
                      (Z_to_bv 64 (SP + P_S_OFF)) (Z_to_bv 64 sin) (Z_to_bv 64 n) z14 x15 x16 x17
                      (Z_to_bv 64 (flag_val v P)) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_uncompress) fc None m' (seg_rom psegs))) ->
  (* two = 1: uncompress2(sc_out, &dlen, sc_in, &slen) *)
  (forall (m' : word -> option byte) (z14 : word),
     flag_val v P = 1 ->
     VAT psegs m' (SP + P_V_OFF) (flag_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + P_S_OFF) [C8 (Z_to_bv 64 (X mod 16385))] -> rw_cells psegs m' (SP + P_LOCALS_OFF) [C8 (Z_to_bv 64 n)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288);
            (SP + 1168, SP + 1176)] m m' ->
     wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UC_RET_UNC2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 sout)
                      (Z_to_bv 64 (SP + P_S_OFF)) (Z_to_bv 64 sin) (Z_to_bv 64 (SP + P_LOCALS_OFF)) z14 x15 x16 x17
                      (Z_to_bv 64 (flag_val v P)) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_uncompress2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 X) (Z_to_bv 64 (mv_frame_end v))
                   (Z_to_bv 64 (mv_pc v)) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UC_MID) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB XR NR SIR SOR V PB MI PRE PLO FOK W1 W2 SI SO K0 K1.
  unfold P_UC_MID, P_UC_RET_UNC, P_UC_RET_UNC2, PDSL_STATICS, P_TR_FRAME, P_V_OFF, P_S_OFF, P_LOCALS_OFF in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SI by reflexivity.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. destruct FOK as [Rb Rn].
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 280, SP + 288); (SP + 1168, SP + 1176)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (u8_val_range v P) as BR.
  vat_open V.
  (* lui ; slli ; slli ; mulhu ; srli ; slli ; or ; lui ; sub *)
  do 9 zstep.
  rewrite (mod16385_recip X XR).
  pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as XM.
  (* lw a3,1100(sp) ; addiw a4,a4,-1 ; and a0,a0,a4 *)
  do 3 zstep.
  rewrite (sx32_small (mv_nbits v)) by lia.
  replace (Z.land (X mod 16385) 65535) with (X mod 16385)
    by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; change (2^16) with 65536; symmetry; apply Z.mod_small; lia).
  (* sd a0,280(sp) ; sd s0,1168(sp) ; beqz a3 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec (mv_nbits v) 0) as [N0|NN0].
  - (* ===== the reservoir empty: refill (+0x24e8) ===== *)
    rewrite N0. br_t B0. try clear B0.
    pose proof (flag1_zeroU v P N0) as (FV & FM). rewrite FV, FM in K0, K1.
    (* li a3,7 ; bgeu pc, fe *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    + br_f B1. try clear B1.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      assert (EU : u8_val v P = bv_unsigned b) by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); exact ZB).
      assert (EPC : u8_pc v = mv_pc v + 1) by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC in K0, K1.
      (* ld a0 = prog ; addi a1 = pc+1 ; sd pc ; add ; lbu a1 ; j +0x2c38 *)
      zstep. zstep. zstep. zstep.
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
      zstep. pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB. cbn in RB. zstep.
      flag_tail1a (bv_unsigned b). flag_tail1b. flag_tail2 (bv_unsigned b) K0 K1 MU WM PB.
    + br_t B1. try clear B1.
      assert (EU0 : u8_val v P = 0) by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EP0 : u8_pc v = mv_pc v) by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      rewrite EU0, EP0 in K0, K1.
      (* +0x2c34: li a1,0 *)
      zstep.
      flag_tail1a 0. flag_tail1b. flag_tail2 0 K0 K1 MU WM PB.
  - (* ===== the reservoir holds bits (+0x20f8) ===== *)
    br_f B0. try clear B0.
    pose proof (flag1_resU v P NN0) as (FV & FM). rewrite FV, FM in K0, K1.
    (* lw a1,1096(sp) ; addi a3,a3,-1 ; j +0x2c38 *)
    zstep. rewrite (sx32_small (mv_bits v)) by lia. zstep. zstep.
    replace (mv_nbits v - 1) with (mv_nbits v + -1) in K0, K1 by lia.
    flag_tail1a (mv_bits v). flag_tail1b. flag_tail2 (mv_bits v) K0 K1 MU WM PB.
Qed.

(** +0x2cd4: snez s11,s1 ; j +0x3acc *)
Lemma land64_nz2 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

Lemma ou2r_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UC_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_UC_RET_KEEP, P_ACCT in *.
  (* snez s11,s1 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* j +0x3acc *) zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz2 rcz ltac:(lia) NE) as L.
    change 18446744073709551615 with (Z.ones 64) in *. rewrite Z.land_ones in * by lia.
    pose proof (Z.mod_pos_bound rcz (2^64) ltac:(lia)).
    replace (0 <? rcz mod 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

(** +0x2c60: back from uncompress (a0 = rc): s1 = rc ; a4 = n ; j +0x2c7c ; the fmt ; a0 = V ; a2 = two ; a3 = n ;
    a5 = rc ; jal dsl_note *)
Lemma ou2r_s2u : forall (Q : machine_state -> Prop) (SP : Z) (n two rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_UC_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 P_UC_FMT)
                   two n n rc x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UC_RET_UNC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_UC_RET_UNC, P_UC_RET_NOTE, P_UC_FMT, P_V_OFF in *.
  (* mv s1,a0 ; mv a4,s0 ; j ; auipc ; addi a1 ; addi a0,sp,520 ; mv a2,s2 ; mv a3,s0 ; mv a5,s1 ; jal dsl_note *)
  do 10 zstep. exact K.
Qed.

(** +0x2c74: back from uncompress2 (a0 = rc): a4 = slen' (sp+1168) ; s1 = rc ; the fmt ; a0 = V ; a2 = two ; a3 = n ;
    a5 = rc ; jal dsl_note *)
Lemma ou2r_s2u2 : forall (Q : machine_state -> Prop) (SP sl : Z) (n two rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= sl < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + P_LOCALS_OFF) [C8 (Z_to_bv 64 sl)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_UC_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 P_UC_FMT)
                   two n (Z_to_bv 64 sl) rc x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   two x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UC_RET_UNC2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SLR MI SLC K. unfold P_UC_RET_UNC2, P_UC_RET_NOTE, P_UC_FMT, P_TR_FRAME, P_V_OFF, P_LOCALS_OFF in *.
  (* ld a4,1168(sp) ; mv s1,a0 ; auipc ; addi a1 ; addi a0,sp,520 ; mv a2,s2 ; mv a3,s0 ; mv a5,s1 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** +0x2c98: back from the note: rc <> 0 or dlen' > 16384 -> +0x2cd4 (the snez) ; else dsl_report(V, "  out", 0, sc_out,
    dlen') *)
Lemma ou2r_s3 : forall (Q : machine_state -> Prop) (SP rcz dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dl < 2^31 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + P_S_OFF) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (~ (rcz = 0 /\ dl <= 16384) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (if rcz =? 0 then 16384 else bv_unsigned x10))
                      x11 x12 x13 (Z_to_bv 64 (if rcz =? 0 then dl else bv_unsigned x14)) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_UC_RET_KEEP) fc None m (seg_rom psegs))) ->
  (rcz = 0 -> dl <= 16384 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_UC_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (SP + P_V_OFF))
                      (Z_to_bv 64 P_UC_OUT) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 dl) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UC_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SOR MI DLC SO KF KR.
  unfold P_UC_RET_NOTE, P_UC_RET_REP, P_UC_RET_KEEP, P_UC_OUT, PDSL_STATICS, P_TR_FRAME, P_V_OFF, P_S_OFF in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* bnez s1 *)
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* ld a4,280(sp) ; lui a0,0x4 ; bltu a0,a4 *)
    zstep. zstep. zstep.
    destruct (Z.lt_ge_cases 16384 dl) as [GT|LE].
    + br_t B1. try clear B1. cbn [Z.eqb] in KF. apply KF. lia.
    + br_f B1. try clear B1.
      (* ld a3,16(s8) ; auipc a0 ; addi a1,"  out" ; addi a0,sp,520 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(apply (land64_nz2 rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
    rewrite !MState.Z_to_bv_bv_unsigned in KF.
    apply KF. lia.
Qed.

(** +0x2cc0: back from the report: keep(V, K_RAW, sc_out, dlen') (keep returns to +0x2cd4) *)
Lemma ou2r_s4 : forall (Q : machine_state -> Prop) (SP dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= dl < 2^31 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + P_S_OFF) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_UC_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 1)
                   (Z_to_bv 64 sout) (Z_to_bv 64 dl) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_keep) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_UC_RET_REP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SOR MI DLC SO K.
  unfold P_UC_RET_REP, P_UC_RET_KEEP, PDSL_STATICS, P_TR_FRAME, P_V_OFF, P_S_OFF in *.
  replace (AddrP.d_dsl_alloc_armed + 16) with AddrP.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; ld a3,280(sp) ; addi a0,sp,520 ; li a1,1 ; jal keep *)
  do 5 zstep. exact K.
Qed.
