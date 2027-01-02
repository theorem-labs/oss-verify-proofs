(*           (            5.5),             THE MACHINE PIECES of ARM 9 (def_prime) INLINED in target_run on the r2 PLAIN
   pin (api r2         ,            , lps         ),                 11-15                             (      , the
   original plain image) by symbol plus offset. Same steps; r2 offsets, r2 frame (Tr2/PSpFrame: 1328 bytes, V = SPF + 520,
   hn = SPF + 280, the two deflatePending outputs at SPF + 1168 / SPF + 1220, the handle table at SPF + 712) and r2
   registers. The r2 code read off              +                (126 instructions, target_run+0x87c .. target_run+0x3b2c):
     + 0x87c  sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_def                               (p9_s0)
     + 0x88c  mv s0,a0 ; the bits byte INLINE (byte mod 18) into s1 (+ 0x88c .. + 0x8cc, + 0x14ec) ;
              + 0x14f0 mv s6,s10 (NEW in r2: cfg_len parked in s6) ; the value's low byte into s2 ;
              + 0x1514 mv s10,s3 (the op) ; the high byte << 8 into s3 ; up to the merge + 0x153c          (p9_s1)
     + 0x153c sw zero,1168(sp) ; sw zero,1220(sp) ; li s11,2 ; NULL: j + 0x2c24 | deflatePending(s,&pend,&bits) (p9_s2)
     + 0x1560 lbu 281(sp) & 1 (DEF_USED) or pend != 0: + 0x1c0c mv a0,s0 ; jal deflateReset | the join + 0x1574 (p9_s3)
     + 0x1c14 rc != 0: j + 0x2c24 | a0 := hn & -257 ; li a2,16 ; add a1,sp,728 ; the scan's loop head + 0x1c2c  (p9_s4)
     + 0x1c2c the K_DEF copy of the inlined dsl_hset (16 entries; hit: + 0x3268 sd a0,0(a1)) ; to + 0x1574 (p9_hset)
     + 0x1574 or s2,s3,s2 ; the two outputs zeroed ; deflatePrime(s, bits, value)                           (p9_s5)
     + 0x1590 mv s3,a0 ; deflatePending(s, &pend, &bits)                                                    (p9_s6)
     + 0x15a4 lw a5 ; lw a6 ; the format (AddrP.a_target_run_25) ; dsl_note(V, fmt, bits, value, rc, pend, pbits) (p9_s7)
     + 0x15c8 j + 0x2c20 ; snez s11,s3 ; the exit + 0x2c24                                                  (p9_s8)
     + 0x2c24 mv s3,s10 ; mv s10,s6 ; ld s6,208(sp) ; j + 0x3acc (the shared accounting tail, row P_H1_ACCT)  (p9_x)
   Small pure helpers proved locally UNDER THEIR 11-15 NAMES (           ,      their 11-15 modules are image-dependent and
   not built for r2, R8; switch to       's D17b/DP/Tr2/Sp twins when built):
   obyte (P_u16_u64 l.23), shl8_256 / obyte_out / obyte_in / rdbyte (P_tr_M l.258-272), hset_updP .. hslot_close_miss
   (H_hsetP l.30-140), lor_low9 .. land_m257P (P_dprimeO_head l.72-132). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 H_hsetP.   (*      obyte, hset_updP .. hslot_close_miss from their built r2 twins *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** The r2 cut points of arm 9 (symbol + offset) *)
Definition P9_ENTRY : Z := (addr! (AddrP.f_target_run + 0x87c)).        (** = P_ARM_ENTRY 9 *)
Definition P9_RET_WD : Z := (addr! (AddrP.f_target_run + 0x88c)).       (** ra of the jal want_def *)
Definition P9_MERGE : Z := (addr! (AddrP.f_target_run + 0x153c)).       (** after the three inline bytes *)
Definition P9_RET_PEND : Z := (addr! (AddrP.f_target_run + 0x1560)).    (** ra of the first jal deflatePending *)
Definition P9_RET_RESET : Z := (addr! (AddrP.f_target_run + 0x1c14)).   (** ra of the jal deflateReset *)
Definition P9_HS_LOOP : Z := (addr! (AddrP.f_target_run + 0x1c2c)).     (** the K_DEF scan's loop head *)
Definition P9_JOIN : Z := (addr! (AddrP.f_target_run + 0x1574)).        (** the join before deflatePrime *)
Definition P9_RET_PRIME : Z := (addr! (AddrP.f_target_run + 0x1590)).   (** ra of the jal deflatePrime *)
Definition P9_RET_PEND2 : Z := (addr! (AddrP.f_target_run + 0x15a4)).   (** ra of the second jal deflatePending *)
Definition P9_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x15c8)).    (** ra of the jal dsl_note *)
Definition P9_EXIT : Z := (addr! (AddrP.f_target_run + 0x2c24)).        (** mv s3,s10 ; mv s10,s6 ; ld s6,208(sp) ; j + 0x3acc *)
Definition P9_WANT_DEF : Z := AddrP.f_want_def.
Definition P9_PENDING : Z := AddrP.f_deflatePending.
Definition P9_RESET : Z := AddrP.f_deflateReset.
Definition P9_PRIME : Z := AddrP.f_deflatePrime.
Definition P9_NOTE : Z := AddrP.f_dsl_note.
Definition P9_FMT : Z := AddrP.a_target_run_25.   (** "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d\n" (                ) *)

Lemma P9_ENTRY_arm : P9_ENTRY = P_ARM_ENTRY 9.
Proof. vm_compute. reflexivity. Qed.
Lemma P9_ACCT_eq : P_ACCT = (addr! (AddrP.f_target_run + 0x3acc)).
Proof. reflexivity. Qed.

(** ** Image-free helpers (copied, see the header) *)
Lemma shl8_256 : forall b, Z.shiftl b 8 = 256 * b.
Proof. intros b. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia. Qed.
Lemma obyte_out : forall fe payload pc, fe <= pc -> obyte fe payload pc = (0, pc).
Proof. intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); [lia| reflexivity]. Qed.
Lemma obyte_in : forall fe payload pc, pc < fe -> obyte fe payload pc = (zbyte_at payload pc, pc + 1).
Proof. intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); [reflexivity| lia]. Qed.

(** a byte read at [pc] (four insns ld prog ; add|addi ; addi|add ; sd pc — in either order — then lbu): run the four
    steps first (P_tr_M.rdbyte) *)
Ltac rdbyte payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegs _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

(** the three inline bytes as the machine reads them: the bits byte, the value's low byte, its high byte *)
Definition q9 (fe : Z) (payload : list byte) (pc : Z) : Z * Z * Z * Z :=
  let '(b0, p1) := obyte fe payload pc in
  let '(b1, p2) := obyte fe payload p1 in
  let '(b2, p3) := obyte fe payload p2 in (b0, b1, b2, p3).

Lemma lor_low9 : forall a b n, 0 <= n -> 0 <= a < 2^n -> Z.lor (b * 2^n) a = b * 2^n + a.
Proof.
  intros a b n Hn Ha.
  assert (L : Z.land (b * 2^n) a = 0).
  { replace a with (Z.land (Z.ones n) a) at 1 by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. reflexivity.
Qed.

Lemma lor_u16_9 : forall b1 b2, 0 <= b1 < 256 -> 0 <= b2 < 256 -> Z.lor (256 * b2) b1 = b1 + 256 * b2.
Proof.
  intros b1 b2 H1 H2. replace (256 * b2) with (b2 * 2^8) by (cbn; lia). rewrite lor_low9 by (cbn; lia). cbn. lia.
Qed.

Lemma land64_nz9 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Lemma bit8_byte1P : forall h, 0 <= h ->
  Z.land (bv_unsigned (Z_to_bv 8 (Z.shiftr h 8))) 1 = (if Z.land h 256 =? 0 then 0 else 1).
Proof.
  intros h Hh. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. change (2^1) with 2.
  rewrite (Z.mod_mod_divide (Z.shiftr h 8) 256 2) by (exists 128; reflexivity).
  rewrite Z.shiftr_div_pow2 by lia. rewrite <- (Z.testbit_spec' h 8) by lia.
  destruct (Z.testbit h 8) eqn:T; cbn [Z.b2z].
  - replace (Z.land h 256 =? 0) with false; [reflexivity|]. symmetry. apply Z.eqb_neq. intros E.
    assert (X : Z.testbit (Z.land h 256) 8 = true) by (rewrite Z.land_spec, T; reflexivity). rewrite E in X. discriminate X.
  - replace (Z.land h 256 =? 0) with true; [reflexivity|]. symmetry. apply Z.eqb_eq. apply Z.bits_inj'. intros n Hn.
    rewrite Z.land_spec, Z.bits_0. change 256 with (2^8). rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 8 n) as [<-|NE]; [rewrite T; reflexivity| apply andb_false_r].
Qed.

Lemma sx32_eqb0P : forall p, 0 <= p < 2^32 -> bv_eqb (sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0) = bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0).
Proof.
  intros p Hp. destruct (Z.eq_dec p 0) as [->|NZ]; [rewrite (sx32_small 0) by lia; reflexivity|].
  assert (F1 : bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0) = false).
  { destruct (bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
    rewrite !unsigned_lit in E by lia. lia. }
  rewrite F1. clear F1. destruct (bv_eqb (sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
  unfold sx32 in E. rewrite (unsigned_lit 0) in E by lia. rewrite !Z_to_bv_unsigned in E.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in E. change (2 ^ Z.of_N 32) with 4294967296 in E.
  change (2 ^ Z.of_N 64) with 18446744073709551616 in E. change (Z.div 4294967296 2) with 2147483648 in E.
  Z.div_mod_to_equations. lia.
Qed.

Lemma land_m257P : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

(* ===================================================================== *)
(** ** The machine pieces                                                 *)
(* ===================================================================== *)

(** + 0x87c: hn := 0 (the word at SP + 280) ; want_def(V, &hn) *)
Lemma p9_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall m', munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P9_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 (SP + 280)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P9_WANT_DEF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold P9_ENTRY, P9_WANT_DEF, P9_RET_WD in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (SP + 280) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

(** + 0x88c: back from want_def (a0 = the stream word): s0 := it ; the three inline bytes up to the merge + 0x153c:
    s1 = the bits byte mod 18, s2 = the value's low byte, s3 = its high byte << 8; r2: s6 = the old s10 (cfg_len),
    s10 = the old s3 (the op) *)
Lemma p9_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SP ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v -> 0 <= pv < 2^64 ->
  (forall (m' : word -> option byte) (z10 z11 z12 z13 z14 : word),
     let '(b0, b1, b2, p3) := q9 (mv_frame_end v) payload (mv_pc v) in
     VAT psegs m' (SP + 520) (set_pc v p3) -> munch [(SP + 536, SP + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (b0 mod 18)) z10 z11 z12 z13 z14 x15 x16 x17
                          (Z_to_bv 64 b1) (Z_to_bv 64 (256 * b2)) x20 x21 x26 x23 x24 x25 x19 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P9_MERGE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL PVR K. unfold P9_RET_WD, P9_MERGE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 536, SP + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold q9 in K.
  vat_open V.
  (* mv s0,a0 ; ld a1,536(sp) ; ld a0,552(sp) ; bgeu a1,a0 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [L0|G0].
  2:{ (* nothing left: + 0x14ec li s1,0 ; mv s6,s10 ; bgeu (taken) ; + 0x1510 li s2,0 ; mv s10,s3 ; bgeu (taken) ;
         + 0x1538 li s3,0 *)
      br_t Br. clear Br. zstep. zstep. zstep. br_t Br. clear Br. zstep. zstep. zstep. br_t Br. clear Br. zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v)) in K by lia. rewrite Zmod_0_l, Z.mul_0_r in K.
      eapply K; [| exact MU| exact WM| exact MI]. replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V. }
  (* the bits byte: ld prog ; add ; addi pc+1 ; sd pc ; lbu *)
  br_f Br. clear Br. zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v) PB.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v)) in K by lia.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
  (* li a3,57 ; mul ; srl 10 ; li a4,18 ; mul ; subw ; zext.b s1 *)
  do 7 zstep.
  set (bb := zbyte_at payload (mv_pc v)) in *.
  (* the byte mod 18: clang's reciprocal division of a byte by 18, checked on all 256 values *)
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    lazymatch e with context [bb] => idtac end;
    let Fb := (eval pattern bb in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 18)) ltac:(vm_compute; reflexivity) bb BR0) as E18;
      cbv beta in E18; apply Z.eqb_eq in E18; rewrite E18
    end
  end.
  (* j + 0x14f0 ; mv s6,s10 ; bgeu pc+1,fe -> + 0x1510 *)
  zstep. zstep. zstep. destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [L1|G1].
  2:{ (* no value byte: + 0x1510 li s2,0 ; mv s10,s3 ; bgeu (taken) ; + 0x1538 li s3,0 *)
      br_t Br. clear Br. zstep. zstep. zstep. br_t Br. clear Br. zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 1)) in K by lia. rewrite Z.mul_0_r in K.
      eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_f Br. clear Br. (* + 0x14f8: ld ; add ; addi ; sd ; lbu s2 ; j + 0x1514 *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v + 1) PB. zstep.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 1)) in K by lia. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in * by lia.
  (* + 0x1514: mv s10,s3 ; bgeu pc+2,fe -> + 0x1538 *)
  zstep. zstep. destruct (Z.ltb_spec (mv_pc v + 2) (mv_frame_end v)) as [L2|G2].
  2:{ br_t Br. clear Br. (* + 0x1538: li s3,0 *) zstep.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 2)) in K by lia. rewrite Z.mul_0_r in K.
      eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_f Br. clear Br. (* + 0x151c: ld a0 ; add a2,a1,1 ; sd a2 ; add a0,a0,a1 ; lbu s3 ; sll 8 ; j + 0x153c *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v + 2) PB. zstep. rewrite shl8_256. zstep.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 2)) in K by lia. replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in * by lia.
  eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(** + 0x153c: pend := 0 ; bits := 0 (the locals at SP + 1168 / SP + 1220) ; s11 := 2 ; s == NULL -> the exit + 0x2c24
    | deflatePending(s, &pend, &bits) *)
Lemma p9_s2 : forall (Q : machine_state -> Prop) (SP pv : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 ->
  mem_inv psegs m -> rw_cells psegs m (SP + 1168) [C4 j1] -> rw_cells psegs m (SP + 1220) [C4 j2] ->
  (forall m', pv = 0 -> munch [(SP + 1168, SP + 1172); (SP + 1220, SP + 1224)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1168) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1220) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P9_EXIT) fc None m' (seg_rom psegs))) ->
  (forall m', pv <> 0 -> munch [(SP + 1168, SP + 1172); (SP + 1220, SP + 1224)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1168) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1220) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P9_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9
                      (Z_to_bv 64 pv) (Z_to_bv 64 (SP + 1168)) (Z_to_bv 64 (SP + 1220)) x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P9_PENDING) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_MERGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR MI F1 F2 KS KC. unfold P9_MERGE, P9_RET_PEND, P9_PENDING, P9_EXIT in *.
  pose proof (munch_refl [(SP + 1168, SP + 1172); (SP + 1220, SP + 1224)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sw zero,1168(sp) ; sw zero,1220(sp) ; li s11,2 ; bnez s0 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j + 0x2c24 *) zstep.
    eapply (KS _); [reflexivity| exact MU| exact WM| | |]; assumption.
  - br_t B0. try clear B0.
    (* add a1,sp,1168 ; add a2,sp,1220 ; mv a0,s0 ; jal deflatePending *)
    zstep. zstep. zstep. zstep.
    eapply (KC _); [exact PNZ| exact MU| exact WM| | |]; assumption.
Qed.

(** + 0x1560: back from deflatePending (a0 = rc, unused): (hn & DEF_USED) != 0 || pend != 0 -> deflateReset(s)
    (+ 0x1c0c) | the join + 0x1574 *)
Lemma p9_s3 : forall (Q : machine_state -> Prop) (SP pv hnv pend : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= hnv < 2^64 -> 0 <= pend < 2^32 ->
  rw_cells psegs m (SP + 280) [CB 8 (le8 (Z_to_bv 64 hnv))] -> rw_cells psegs m (SP + 1168) [C4 (Z_to_bv 64 pend)] ->
  let need := (negb (Z.land hnv 256 =? 0) || negb (pend =? 0))%bool in
  (need = true ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P9_RET_RESET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P9_RESET) fc None m (seg_rom psegs))) ->
  (need = false -> forall y10 : word,
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 y10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P9_JOIN) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_RET_PEND) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HNR PDR C280 C1168 need KR KJ. unfold P9_RET_PEND, P9_RET_RESET, P9_RESET, P9_JOIN in *.
  (* lbu a0,281(sp) ; and a0,a0,1 ; bnez *)
  zstep. zstep. zstep.
  rewrite (bit8_byte1P hnv) by lia.
  destruct (Z.eqb_spec (Z.land hnv 256) 0) as [U0|U1].
  - (* DEF_USED clear: lw a0,1168(sp) ; bnez *)
    br_f B0. try clear B0.
    zstep. zstep. rewrite ?(sx32_eqb0P pend) by lia.
    destruct (Z.eq_dec pend 0) as [P0|P1].
    + (* pend = 0: the join, no reset *)
      subst pend. br_f B1. try clear B1.
      eapply KJ. unfold need. rewrite ?U0. reflexivity.
    + (* pend != 0: + 0x1c0c mv a0,s0 ; jal deflateReset *)
      br_t B1. try clear B1. zstep. zstep.
      eapply KR. unfold need. rewrite (proj2 (Z.eqb_neq _ _) P1). rewrite orb_true_r. reflexivity.
  - (* DEF_USED set: + 0x1c0c mv a0,s0 ; jal deflateReset *)
    br_t B0. try clear B0.
    zstep. zstep.
    eapply KR. unfold need. rewrite ?(proj2 (Z.eqb_neq _ _) U1). reflexivity.
Qed.

(** + 0x1c14: back from deflateReset (a0 = rc, as a u64): rc != 0 -> the exit (s11 is still 2) | a0 := hn & ~DEF_USED ;
    li a2,16 ; add a1,sp,728 ; the K_DEF scan's loop head *)
Lemma p9_s4 : forall (Q : machine_state -> Prop) (SP pv rcv hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= rcv < 2^64 -> 0 <= hnv < 2^64 -> rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
  (1 <= rcv ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P9_EXIT) fc None m (seg_rom psegs))) ->
  (rcv = 0 ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (Z.land hnv (-257))) (Z_to_bv 64 (SP + 728)) (Z_to_bv 64 16)
                      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P9_HS_LOOP) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_RET_RESET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RR HR C280 K1 K0. unfold P9_RET_RESET, P9_EXIT, P9_HS_LOOP in *.
  (* beqz a0 *)
  zstep. destruct (Z.eq_dec rcv 0) as [R0|R1].
  - subst rcv. br_t Br. try clear Br.
    (* ld a0,280(sp) ; and a0,a0,-257 ; li a2,16 ; add a1,sp,728 *)
    zstep. zstep. zstep. zstep.
    rewrite (land_m257P hnv HR). apply K0. reflexivity.
  - br_f Br. try clear Br. (* j + 0x2c24 *) zstep. apply K1. lia.
Qed.

Section Site_1c2c.
  (** the K_DEF copy inlined in target_run (arm 9, after deflateReset returned 0), on the r2 plain pin:
        + 0x1c2c lw a3,-16(a1) ; li a4,3 ; bne a3,a4,+ 0x1c44 ; ld a3,-8(a1) ; bne a3,s0,+ 0x1c44 ; j + 0x3268
        + 0x1c44 add a2,a2,-1 ; add a1,a1,24 ; bnez a2,+ 0x1c2c ; j + 0x1574
        + 0x3268 sd a0,0(a1) ; j + 0x1574 = P9_JOIN.
      PTR = a1, NVAL = a0, CNT = a2, T = a3, KREG = a4 (li 3 every round), OLD = s0 (the 11-15 hsetP_1cd4, r2 offsets) *)
  Lemma p9_hset_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updP (firstn j (mv_h v)) 3 old old n = None ->
    rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
    mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y11 y12 y13 y14 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P9_JOIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 (16 - Z.of_nat j)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P9_HS_LOOP) fc None m (seg_rom psegs)).
  Proof using Type.
    induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
    unfold P9_HS_LOOP, P9_JOIN in *. unfold VSIZE in VB.
    pose proof (wmono_refl psegs m) as WM.
    destruct (hslot_open m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_at (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
    pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
    (* the shared continuation at + 0x1c44: slot j missed *)
    assert (NEXT : forall x13' x14' : word, ((kj =? 3) && (pj =? old))%bool = false ->
      evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 (16 - Z.of_nat j)) x13' x14' x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1c44))) fc None m (seg_rom psegs))).
    { intros x13' x14' MISS.
      pose proof (hset_updP_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
      (* add a2,-1 ; add a1,24 ; bnez a2 *)
      zstep. zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. try clear K9. (* j + 0x1574 *) zstep.
        apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_miss; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. try clear K9.
        replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
        eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
    (* lw a3,-16(a1) ; li a4,3 ; bne a3,a4 *)
    zstep. rewrite (sx32_small kj) by lia.
    zstep. zstep.
    destruct (Z.eq_dec kj 3) as [EK|NK].
    2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 3) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
    br_f K1. try clear K1.
    (* ld a3,-8(a1) ; bne a3,s0 *)
    zstep. zstep.
    destruct (Z.eq_dec pj old) as [EP|NP].
    2: { br_t K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
    br_f K2. try clear K2. subst kj pj.
    (* j + 0x3268 *)
    zstep.
    (* + 0x3268: sd a0,0(a1): the rest of V kept boxed so the store's step transports only slot j *)
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
    zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM' end | idtac "noWM"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI' end | idtac "noMI"]
    end.
    (* j + 0x1574 *)
    zstep.
    apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
    subst hA. eapply (hslot_close_hit m _ vA v j pre post 3 old n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.

  (** THE K_DEF COPY at + 0x1c2c, from its loop head with j = 0 *)
  Lemma p9_hset : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y11 y12 y13 y14 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P9_JOIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 old) x9 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 16) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P9_HS_LOOP) fc None m (seg_rom psegs)).
  Proof using Type.
    intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V WF MI HO HN VP VB K.
    destruct (proj1 (VAT_hsplit psegs m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
    replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
    apply (p9_hset_loop 16 0 Q vA v old n m F fc); [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
  Qed.
End Site_1c2c.

(** + 0x1574: the join (direct, or the scan's end): value := s3 | s2 ; pend := 0 ; bits := 0 ; deflatePrime(s, bits, value) *)
Lemma p9_s5 : forall (Q : machine_state -> Prop) (SP pv bits b1 b2 : Z) (w1 w2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> SP mod 8 = 0 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
  mem_inv psegs m -> rw_cells psegs m (SP + 1168) [C4 w1] -> rw_cells psegs m (SP + 1220) [C4 w2] ->
  (forall m', munch [(SP + 1168, SP + 1172); (SP + 1220, SP + 1224)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1168) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1220) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P9_RET_PRIME) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 bits)
                      (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 (b1 + 256 * b2)) x13 x14 x15 x16 x17
                      (Z_to_bv 64 (b1 + 256 * b2)) (Z_to_bv 64 (256 * b2)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P9_PRIME) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 bits) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) (Z_to_bv 64 (256 * b2)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_JOIN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 B1R B2R MI F1 F2 K. unfold P9_JOIN, P9_RET_PRIME, P9_PRIME in *.
  pose proof (munch_refl [(SP + 1168, SP + 1172); (SP + 1220, SP + 1224)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* or s2,s3,s2 *)
  zstep. rewrite ?(lor_u16_9 b1 b2) by lia.
  (* sw zero,1168(sp) ; sw zero,1220(sp) ; mv a0,s0 ; mv a1,s1 ; mv a2,s2 ; jal deflatePrime *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (K _); [exact MU| exact WM| | |]; assumption.
Qed.

(** + 0x1590: back from deflatePrime (a0 = rc): s3 := rc ; deflatePending(s, &pend, &bits) *)
Lemma p9_s6 : forall (Q : machine_state -> Prop) (SP pv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P9_RET_PEND2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 pv)
                   (Z_to_bv 64 (SP + 1168)) (Z_to_bv 64 (SP + 1220)) x13 x14 x15 x16 x17
                   x18 rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_PENDING) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_RET_PRIME) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P9_RET_PRIME, P9_RET_PEND2, P9_PENDING in *.
  (* mv s3,a0 ; add a1,sp,1168 ; add a2,sp,1220 ; mv a0,s0 ; jal deflatePending *)
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** + 0x15a4: back from deflatePending: a5 := pend ; a6 := pbits (sign-extended u32 loads from the locals) ; the
    note's arguments (a1 = fmt, a2 = bits, a3 = value, a4 = rc) ; jal dsl_note *)
Lemma p9_s7 : forall (Q : machine_state -> Prop) (SP pend pbits : Z) (bw vw rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
  rw_cells psegs m (SP + 1168) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m (SP + 1220) [C4 (Z_to_bv 64 pbits)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P9_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 bw
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P9_FMT) bw vw rcw (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 pbits)) x17
                   vw rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 bw x10 x11 x12 x13 x14 x15 x16 x17
                   vw rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_RET_PEND2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PR BR FP FB K. unfold P9_RET_PEND2, P9_RET_NOTE, P9_NOTE, P9_FMT in *.
  (* lw a5,1168(sp) ; lw a6,1220(sp) ; auipc a0 ; add a1,a0,fmt ; add a0,sp,520 ; mv a2,s1 ; mv a3,s2 ; mv a4,s3 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** + 0x15c8: back from dsl_note: j + 0x2c20 ; snez s11,s3 ; the exit + 0x2c24 with the arm's rc in s11 *)
Lemma p9_s8 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P9_EXIT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P9_EXIT, P9_RET_NOTE in *.
  (* j + 0x2c20 ; sltu x27,x0,x19 (falls into + 0x2c24) *)
  zstep. zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz9 rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(** + 0x2c24: the exit: mv s3,s10 (the op back) ; mv s10,s6 (cfg_len back) ; ld s6,208(sp) (the band's config pointer,
    PSpFrame.const_cells word 16) ; j + 0x3acc (P_ACCT, the shared accounting tail) *)
Lemma p9_x : forall (Q : machine_state -> Prop) (SP cfg : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> SP mod 8 = 0 -> rw_cells psegs m (SP + 208) [C8 (Z_to_bv 64 cfg)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x26 x20 x21 (Z_to_bv 64 cfg) x23 x24 x25 x22 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P9_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 C208 K. unfold P9_EXIT, P_ACCT in *.
  (* mv s3,s10 ; mv s10,s6 ; ld s6,208(sp) ; j + 0x3acc *)
  zstep. zstep. zstep. zstep. exact K.
Qed.
