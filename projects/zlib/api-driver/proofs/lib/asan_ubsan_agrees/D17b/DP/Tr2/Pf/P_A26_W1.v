(*                       ARM 26 (OP_CHECKSUM) of the r2 PLAIN pin (api         ,            ), machine pieces 1:
   the entry and the inline dsl_bounded.                 11-15                            (op26_s0 l.95-136, op26_s1
   l.141-223, the helpers l.63-90) with the r2 offsets and register roles (read off              output, symbol + offset):
     target_run+0x1170 sd s3,264(sp) (the op index to the op spill word) ; a1 := sc_in (ld a1,8(s8)) ; bnez ;
              stage_bytes(V = sp+520, sc_in, 0x2000, 1)                                              (op26_s0_r2)
     target_run+0x1190 s11 := n ; dsl_bounded INLINE: two byte reads (each with its "exhausted" branch), s2 := 256(sp)
              (the statics pointer from band A), cut := (lo or hi << 8) remuw (min(n, 65536) + 1) -> s1 (op26_s1_r2)
   The SKIP branch (sc_in = NULL, target_run+0x117c j target_run+0x2470) is not walked: the caller has sc_in <> 0
   (ArmStmtP.scratch_ok: sc_in is a heap block's payload address), so op26_s0_r2 takes 0 < D.
   From the built r2 twins (   ): obyte / u16_fun (       D17b/DP/Tr2/Sp/P_u16_u64), u8_pre (       Tr2/Sp/P_aflag),
   u16_of_bytes64 (       Tr2/Sp/P_frame_hdr), u16_val / u16_pc (            Tr2/Sp/PA_mut), v_remuw_small' (           
   Tr2/Sp/P_take): no local copies left (    switch,       ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr P_u16_u64 P_aflag PA_mut P_take.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** r2 code points of arm 26 (symbol + offset)                         *)
(* ===================================================================== *)
Definition P26_ENTRY : Z := (addr! (AddrP.f_target_run + 0x1170)).      (** = P_ARM_ENTRY 26 *)
Definition P26_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0x1190)).  (** ra of the jal stage_bytes *)
Definition P26_CALLS : Z := (addr! (AddrP.f_target_run + 0x1c9c)).      (** the first checksum call's `li a0,0` *)
Definition P26_STAGE : Z := AddrP.f_stage_bytes.

Lemma P26_ENTRY_arm : P26_ENTRY = P_ARM_ENTRY 26.
Proof. vm_compute. reflexivity. Qed.


(** a       for a first build: what the stepper left in the register file (the tag is a number) *)
Ltac c26_probe tag :=
  idtac "S7-PROBE26"; idtac tag;
  lazymatch goal with |- evt _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

(** the model's two-byte read, in a path's own terms (the comparisons decided by lia) *)
Ltac u16_dec :=
  unfold u16_val, u16_pc, u16_fun, obyte;
  repeat first
    [ match goal with
      | |- context [?a <? ?b] =>
          first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
                | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
      end
    | progress cbv iota
    | progress cbn [fst snd] ].

Lemma lor_shl8O : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 -> Z.lor (Z.shiftl hi 8) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite <- (u16_of_bytes64 lo hi) by lia.
  rewrite (Z.mod_small (Z.shiftl hi 8)); [reflexivity|].
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia.
Qed.
Lemma lor_shl8LO : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply u16_of_bytes64; assumption.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1170: the op index saved ; sc_in ; stage_bytes' arguments *)
(* ===================================================================== *)
Lemma op26_s0_r2 : forall (Q : machine_state -> Prop) (SP D op : Z) (w0 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < D < 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 w0] -> rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  (* at stage_bytes' entry, a0 = V, a1 = sc_in, a2 = 0x2000, a3 = 1 *)
  (forall (m' : word -> option byte),
     mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 op)] ->
     rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P26_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                      (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 D) (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                      x18 (Z_to_bv 64 op) x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P26_STAGE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DR OPR MI OPC SC KC.
  unfold P26_ENTRY, P26_RET_STAGE, P26_STAGE, PDSL_STATICS in *.
  let t := eval vm_compute in (AddrP.d_dsl_alloc_armed + 8) in change (AddrP.d_dsl_alloc_armed + 8) with t in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* sd s3,264(sp) ; ld a1,8(s8) ; bnez a1 *)
  zstep. zstep. zstep.
  br_t B. clear B.
  (* add a0,sp,520 ; lui a2,0x2 ; li a3,1 ; jal stage_bytes *)
  zstep. zstep. zstep. zstep.
  eapply KC; [eassumption| eassumption| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** target_run+0x1190: n ; dsl_bounded inline (two bytes) ; the cut     *)
(* ===================================================================== *)
Lemma op26_s1_r2 : forall (Q : machine_state -> Prop) (SP n : Z) (k : pconst) (af rp : Z) (v : vmc) (P : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= n <= 8192 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  PCONSTS m SP k af rp ->
  (forall (m' : word -> option byte) (z10 z11 z12 z13 : word),
     VAT psegs m' (SP + 520) (set_pc v (u16_pc v P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (u16_val v P mod (n + 1))) z10 z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 PDSL_STATICS) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 n) x28 x29 x30 x31)
           F (Z_to_bv 64 P26_CALLS) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB NR V PB MI PRE PLO PC K.
  unfold P26_RET_STAGE, P26_CALLS in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold PCONSTS in PC. destruct PC as [PCa PCb].
  unfold const_cells, P_BAND_OFF, P_PRIME_OFF, PDSL_STATICS in PCa, PCb. unfold PDSL_STATICS in K.
  vat_open V.
  (* ld a1,536(sp) ; ld a2,552(sp) ; mv s11,a0 ; bgeu a1,a2 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT0|GE0].
  2: { (* ===== no byte: the value 0 ===== *)
    br_t B0. clear B0.
    (* target_run+0x1c54: li a0,0 ; ld s2,256(sp) ; bgeu (taken) ; target_run+0x1c7c: li a1,0 ; lui a3,0x10 ; mv a2,s11 ;
       bltu s11,a3 (taken) ; target_run+0x1c90: or a0,a1,a0 ; add a2,a2,1 ; remuw s1,a0,a2 *)
    zstep. zstep. zstep. br_t B1. clear B1. zstep. zstep. zstep. zstep. br_t B2. clear B2. zstep. zstep. zstep.
    rewrite ?Z.lor_0_l, ?Z.lor_0_r.
    first [ rewrite (v_remuw_small' 0 (n + 1)) by lia | c26_probe 1 ].
    replace (0 mod (n + 1)) with (u16_val v P mod (n + 1)) by (f_equal; u16_dec; reflexivity).
    eapply K; [| exact PB| eassumption| exact MU| exact WM].
    replace (u16_pc v P) with (mv_pc v) by (u16_dec; reflexivity).
    vat_close. eassumption. }
  (* ===== the low byte ===== *)
  br_f B0. clear B0.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  (* ld a0,520(sp) ; add a0,a0,a1 ; add a1,a1,1 ; sd a1,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  (* lbu a0 ; j target_run+0x1c58 *)
  zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
  zstep.
  (* ld s2,256(sp) ; bgeu a1,a2 *)
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== the low byte alone ===== *)
    br_t B1. clear B1.
    (* li a1,0 ; lui a3,0x10 ; mv a2,s11 ; bltu (taken) ; or ; add ; remuw *)
    zstep. zstep. zstep. zstep. br_t B2. clear B2. zstep. zstep. zstep.
    rewrite ?Z.lor_0_l, ?Z.lor_0_r.
    first [ rewrite (v_remuw_small' (bv_unsigned b0) (n + 1)) by lia | c26_probe 2 ].
    replace (bv_unsigned b0 mod (n + 1)) with (u16_val v P mod (n + 1)) by (f_equal; u16_dec; rewrite ?ZB0; lia).
    eapply K; [| exact PB| eassumption| exact MU| exact WM].
    replace (u16_pc v P) with (mv_pc v + 1) by (u16_dec; reflexivity).
    vat_close. eassumption. }
  (* ===== the high byte ===== *)
  br_f B1. clear B1.
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  (* ld a2,520(sp) ; add a3,a1,1 ; sd a3,536(sp) ; add a1,a2,a1 *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  (* lbu a1 ; sll a1,a1,8 ; j target_run+0x1c80 *)
  zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
  zstep. zstep.
  (* lui a3,0x10 ; mv a2,s11 ; bltu (taken) ; or ; add ; remuw *)
  zstep. zstep. zstep. br_t B2. clear B2. zstep. zstep. zstep.
  first [ rewrite (lor_shl8LO (bv_unsigned b0) (bv_unsigned b1)) by lia
        | rewrite (u16_of_bytes64 (bv_unsigned b0) (bv_unsigned b1)) by lia
        | rewrite (lor_shl8O (bv_unsigned b0) (bv_unsigned b1)) by lia
        | c26_probe 3 ].
  first [ rewrite (v_remuw_small' (bv_unsigned b0 + 256 * bv_unsigned b1) (n + 1)) by lia | c26_probe 4 ].
  replace ((bv_unsigned b0 + 256 * bv_unsigned b1) mod (n + 1)) with (u16_val v P mod (n + 1))
    by (f_equal; u16_dec; rewrite ?ZB0, ?ZB1; lia).
  eapply K; [| exact PB| eassumption| exact MU| exact WM].
  replace (u16_pc v P) with (mv_pc v + 2) by (u16_dec; lia).
  vat_close. eassumption.
Qed.
