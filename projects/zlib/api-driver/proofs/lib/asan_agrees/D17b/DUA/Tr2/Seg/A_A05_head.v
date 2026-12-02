(*                      r0 (            ;            /     ; api r2         , ASan pin          =
                              , lps         ): THE MACHINE WALK OF ARM 5 (dsl.c OP_DEF_TUNE, inlined in target_run) on
   the r2 ASan pin, in the footprint form, the segments the arm's proof (A_A05_proof.v, next) composes. Symbol plus
   offset only. Over       alone; the read tactics (rd_preS / rd_hitS / rd_slowS / rd_missS / rd_rwS / rd_shzS, brF_t0)
   and helpers (land255A, snez_int_nzA, lor_shl8S, chain_exprA) are          's r2 ASegKitA 3276356d (11-15 names and
   argument order).
   ROUTE:         D17b/DUA/Sp/A5_segA.v (replay-free),           's relabel e6 edition; every target_run offset of
   that text was UNMAPPED (target_run changed), so each segment is re-cut at the r2 instructions (my              asan
   target_run): the same reads, the same arithmetic, at r2's registers.
   WHAT DIFFERS FROM 11-15:
   - V is s10 (11-15: s11), the shadow base SHB is s6 (11-15: s8): ArmStmtA.arm_regsA;
   - no frame write of the op index (11-15 a5A_s7a parked s5 in [S1 + 496]): r2 holds the op index (s4) in s8 across
     deflateTune (+0x265c mv s8,s4) and gives it back before dsl_note (+0x2698 mv s4,s8); so read 7 is one segment;
   - deflateTune's rc goes to s6 (+0x267c), so the shadow base is reloaded from the slot 456 (+0x276c ld s6,456(s1));
     rc != 0 goes to s8 (+0x26a8 snez s8,s6), the r2 tail's rc register (A_tr_tailA.A_tr_tail at +0x566c);
   - s == NULL goes to the shared tail +0x2ba0 (rc 2: the digest, last_rc, n_skip, then +0x56a0 .. +0x56c8 of the
     accounting tail) and on to the join: a5A_null below (11-15: the rc 2 entry, other code);
   - dsl_note's format: the auipc at +0x2680 plus 1112 = AddrA.d___str__45 (by value:                              ;
     by content: the same string as 11-15's d___str__46, my               ).
   THE SEGMENTS (r2 offsets):
     a5A_s1   +0x1344: a0 = V ; a1 = NULL ; jal want_def                                   (ra +0x1350)
     a5A_r1   +0x1350: read 1: a2 = the byte ; a3 = frame_end                                -> +0x1388
     a5A_r2   +0x1388: read 2: a4 = the byte << 8                                            -> +0x248c
     a5A_r3   +0x248c: read 3: a5 = the byte                                                 -> +0x24c4
     a5A_r4   +0x24c4: read 4: a6 = the byte << 8                                            -> +0x2500
     a5A_r5   +0x2500: read 5: a7 = the byte                                                 -> +0x2538
     a5A_r6   +0x2538: read 6: t0 = the byte << 8                                            -> +0x2574
     a5A_r7   +0x2574: read 7: a1 = the byte ; s == NULL -> +0x2ba0 | else                    -> +0x25b8
     a5A_sJ   +0x25b8: good / lazy / nice = (hi << 8 | lo) % 259 ; chain = b % 128 + 1 ; s8 = s4 ;
                       deflateTune(s, good, lazy, nice, chain)                               (ra +0x267c)
     a5A_s6   +0x267c: s6 = rc ; s4 = s8 ; dsl_note(V, fmt, good, lazy, nice, chain, rc)      (ra +0x26a8)
     a5A_s7   +0x26a8: s8 = (rc != 0) ; j +0x276c ; s6 = [S1 + 456] ; j the tail +0x566c
     a5A_null +0x2ba0: the rc 2 accounting ; s6 = [S1 + 456] ; j +0x56a0 ; n_skip += 1 ; s8 = [S1 + 520] ; the join
   The seven shadow checks' slow paths: +0x58fc, +0x5908, +0x59c8, +0x59d4, +0x59e0, +0x59ec, +0x59f8 (each: and x,a1,7 ;
   bge -> its __asan_report stub, shown not taken by ShadowA.addr_ok ; j back). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* the model's byte read: u8_val / u8_pc / u8_pre (     ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA A_tr_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A5_ENTRY : Z := (addr! (AddrA.f_target_run + 0x1344)).     (** = op-table word 5 (AddrA.a_target_run_6) *)
Definition A5_RET_WD : Z := (addr! (AddrA.f_target_run + 0x1350)).    (** ra of [jal want_def] = read 1 *)
Definition A5_R2 : Z := (addr! (AddrA.f_target_run + 0x1388)).        (** read 2 *)
Definition A5_R3 : Z := (addr! (AddrA.f_target_run + 0x248c)).        (** read 3 *)
Definition A5_R4 : Z := (addr! (AddrA.f_target_run + 0x24c4)).        (** read 4 *)
Definition A5_R5 : Z := (addr! (AddrA.f_target_run + 0x2500)).        (** read 5 *)
Definition A5_R6 : Z := (addr! (AddrA.f_target_run + 0x2538)).        (** read 6 *)
Definition A5_R7 : Z := (addr! (AddrA.f_target_run + 0x2574)).        (** read 7 *)
Definition A5_J : Z := (addr! (AddrA.f_target_run + 0x25b8)).         (** the arithmetic block *)
Definition A5_RET_TUNE : Z := (addr! (AddrA.f_target_run + 0x267c)).  (** ra of [jal deflateTune] *)
Definition A5_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x26a8)).  (** ra of [jal dsl_note] *)
Definition A5_NULL : Z := (addr! (AddrA.f_target_run + 0x2ba0)).      (** the shared rc 2 tail (s == NULL) *)
Definition A_FMT_def_tuneA : Z := AddrA.d___str__45.                  (** "def_tune g=%d l=%d n=%d c=%d rc=%d\n" *)

(* 11-15 A5_segA's own helper (     a small pure lemma of the arm's own text, same name): clang's "x % 259" for a u16
   (sll 48 ; mulhu by the reciprocal 64777 * 2^16 ; srl 24 ; mul 259 ; sub ; and 0xffff) as the stepper renders it.
   64777 * 259 = 2^24 + 27, so the mulhu leaves x * 64777 exactly. The r2 ASan block has the same instructions. *)
Lemma mod259_o5 : forall x, 0 <= x < 65536 ->
  Z.land ((x - (Z.shiftr ((Z.shiftr ((Z.shiftl x 48) mod 18446744073709551616 * 4245225472) 64)
                            mod 18446744073709551616) 24 * 259) mod 18446744073709551616)
            mod 18446744073709551616) 65535 = x mod 259.
Proof.
  intros x Hx.
  assert (E1 : (Z.shiftl x 48) mod 18446744073709551616 = x * 281474976710656).
  { rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 48) with 281474976710656. apply Z.mod_small. lia. }
  rewrite E1.
  assert (E2 : Z.shiftr (x * 281474976710656 * 4245225472) 64 = x * 64777).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 64) with 18446744073709551616.
    replace (x * 281474976710656 * 4245225472) with (x * 64777 * 18446744073709551616) by lia.
    apply Z.div_mul. lia. }
  rewrite E2. rewrite (Z.mod_small (x * 64777)) by lia.
  assert (E3 : Z.shiftr (x * 64777) 24 = x / 259).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 24) with 16777216. Z.div_mod_to_equations. lia. }
  rewrite E3.
  assert (E4 : x - (x / 259 * 259) mod 18446744073709551616 = x mod 259).
  { rewrite (Z.mod_small (x / 259 * 259)) by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  rewrite E4.
  rewrite (Z.mod_small (x mod 259)) by (Z.div_mod_to_equations; lia).
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. Z.div_mod_to_equations. lia.
Qed.
(* a high byte: sll x,x,8 of the byte b, as the stepper renders it, put as b * 256 *)
Ltac shl8_5 b :=
  rewrite ?Z.shiftl_mul_pow2 by lia; change (2 ^ 8) with 256;
  rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1), V (s10) *)

  (* the register file between the arm's segments (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11
     t3 .. t6): sp = s1 = S1, s6 = SHB (the reads' shadow base), s10 = V *)

  (** [a5A_s1]: a0 = V ; a1 = NULL ; jal want_def *)
  Lemma a5A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A5_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_def) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A5_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A5_ENTRY, A5_RET_WD in *.
    (* mv a0,s10 ; li a1,0 ; jal want_def *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a5A_r1]: back from want_def (a0 = s, kept): read 1: a2 = the byte, or 0 ; a3 = frame_end ; +0x1388 *)
  Lemma a5A_r1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 y11 (wz (u8_val v P)) (wz (mv_frame_end v))
                                 y14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A5_R2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A5_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A5_RET_WD, A5_R2 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1350))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; ld a3,32(s10) frame_end ; li a2,0 ; bgeu a1,a3 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a2,0(a1) *)
        zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken: +0x1388 with a2 = 0 *)
      brF_t K2. try clear K2.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a5A_r2]: +0x1388 (a3 = frame_end): read 2: a4 = the byte << 8, or 0 ; a0, a2 kept ; +0x248c *)
  Lemma a5A_r2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 y11 x12 (wz (mv_frame_end v))
                                 (wz (u8_val v P * 256)) y15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A5_R3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A5_R2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A5_R2, A5_R3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; bltu a1,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a4,0(a1) ; sll a4,a4,8 ; j +0x248c *)
        zstep. zstep. zstep. shl8_5 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. shl8_5 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bltu not taken ; j +0x2488 ; li a4,0 *)
      brF_f K2. try clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a5A_r3]: +0x248c: read 3: a5 = the byte, or 0 ; +0x24c4 *)
  Lemma a5A_r3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y16 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 y11 x12 (wz (mv_frame_end v))
                                 x14 (wz (u8_val v P)) y16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A5_R4) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A5_R3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A5_R3, A5_R4 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; bgeu a1,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a5,0(a1) ; j +0x24c4 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a5,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a5A_r4]: +0x24c4: read 4: a6 = the byte << 8, or 0 ; +0x2500 *)
  Lemma a5A_r4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y17 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 y11 x12 (wz (mv_frame_end v))
                                 x14 x15 (wz (u8_val v P * 256)) y17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A5_R5) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A5_R4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A5_R4, A5_R5 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; bgeu a1,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a6,0(a1) ; sll a6,a6,8 ; j +0x2500 *)
        zstep. zstep. zstep. shl8_5 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. shl8_5 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a6,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a5A_r5]: +0x2500: read 5: a7 = the byte, or 0 ; +0x2538 *)
  Lemma a5A_r5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y5 y11 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 y5 x6 x7 x8 (wz S1) x10 y11 x12 (wz (mv_frame_end v))
                                 x14 x15 x16 (wz (u8_val v P)) x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A5_R6) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A5_R5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A5_R5, A5_R6 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; bgeu a1,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a7,0(a1) ; j +0x2538 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a7,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a5A_r6]: +0x2538: read 6: t0 = the byte << 8, or 0 ; +0x2574 *)
  Lemma a5A_r6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y6 y11 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 (wz (u8_val v P * 256)) y6 x7 x8 (wz S1) x10 y11 x12
                                 (wz (mv_frame_end v)) x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A5_R7) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A5_R6) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A5_R6, A5_R7 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; bgeu a1,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu t0,0(a1) ; sll t0,t0,8 ; j +0x2574 *)
        zstep. zstep. zstep. shl8_5 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. shl8_5 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li t0,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a5A_r7]: +0x2574 (a0 = s): read 7 (a1 = the byte, or 0) ; s == NULL -> the shared rc 2 tail +0x2ba0 ;
      else +0x25b8. The read reuses a3 (frame_end) for the program base. *)
  Lemma a5A_r7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= pv < 2^64 ->
    (forall (m' : mem) (y6 y11 y13 : word), pv = 0 ->
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 y6 x7 x8 (wz S1) (wz 0) y11 x12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A5_NULL) fc None m' (seg_rom psegs))) ->
    (forall (m' : mem) (y6 y13 : word), pv <> 0 ->
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 y6 x7 x8 (wz S1) (wz pv) (wz (u8_val v P)) x12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A5_J) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 (wz (mv_frame_end v))
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A5_R7) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS PVR KS KC.
    unfold A5_R7, A5_NULL, A5_J in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; bgeu a1,a3 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P KS. rd_rwS v P KC.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a1,0(a1) ; zext.b a1,a1 ; bnez a0 *)
        zstep. zstep. zstep.
        rewrite ?(land255A (bv_unsigned b)) by lia.
        destruct (Z.eq_dec pv 0) as [PZ|PN].
        * subst pv. brF_f B0. try clear B0.
          (* j +0x2ba0 *)
          zstep.
          eapply KS; [reflexivity| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * brF_t B0. try clear B0.
          eapply KC; [exact PN| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        rewrite ?(land255A (bv_unsigned b)) by lia.
        destruct (Z.eq_dec pv 0) as [PZ|PN].
        * subst pv. brF_f B0. try clear B0.
          zstep.
          eapply KS; [reflexivity| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * brF_t B0. try clear B0.
          eapply KC; [exact PN| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a1,0 ; beqz a0 *)
      brF_t K2. try clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P KS. rd_rwS v P KC.
      destruct (Z.eq_dec pv 0) as [PZ|PN].
      + subst pv. brF_t B0. try clear B0.
        eapply KS; [reflexivity| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + brF_f B0. try clear B0.
        eapply KC; [exact PN| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a5A_sJ] +0x25b8 (the seven bytes in a2, a4, a5, a6, a7, t0, a1; the high ones already << 8): good / lazy /
      nice = (hi << 8 | lo) mod 259 (sll 48 ; mulhu by lui 0xfd09 << 4 ; srl 24 ; mul 259 ; sub ; and 0xffff),
      chain = b mod 128 + 1 (sltiu 128 ; add -1 ; and -128 ; add ; sll 48 ; srl 48 ; add 1) ; s8 := s4 (the op
      index) ; deflateTune(s, good, lazy, nice, chain). 49 instructions, no memory access. *)
  Lemma a5A_sJ : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv g0 g1 l0 l1 n0 n1 bb : Z)
      (y1 x3 x4 x6 x7 x8 x13 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= g0 < 256 -> 0 <= g1 < 256 -> 0 <= l0 < 256 -> 0 <= l1 < 256 -> 0 <= n0 < 256 ->
    0 <= n1 < 256 -> 0 <= bb < 256 ->
    (forall y5 y15 y16 y17 : word,
       evtF psegs RNG Q (MS (mkR (wz A5_RET_TUNE) (wz S1) x3 x4 y5 x6 x7 x8 (wz S1) (wz pv)
                                 (wz ((g1 * 256 + g0) mod 259)) (wz ((l1 * 256 + l0) mod 259))
                                 (wz ((n1 * 256 + n0) mod 259)) (wz (bb mod 128 + 1)) y15 y16 y17
                                 (wz ((g1 * 256 + g0) mod 259)) (wz ((l1 * 256 + l0) mod 259))
                                 (wz ((n1 * 256 + n0) mod 259)) (wz (bb mod 128 + 1)) x22 x23 x20 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflateTune) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 (wz (n1 * 256)) x6 x7 x8 (wz S1) (wz pv) (wz bb) (wz g0) x13
                              (wz (g1 * 256)) (wz l0) (wz (l1 * 256)) (wz n0)
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A5_J) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros G0 G1 L0 L1 N0 N1 BR K. unfold A5_J, A5_RET_TUNE in *.
    (* or a2,a4,a2 ; lui a3 ; or a4,a6,a5 ; lui a5 ; or a6,t0,a7 ; lui a7 ; sll t0,a2,48 ; sll a3,a3,4 *)
    do 8 zstep.
    (* mulhu a3,t0,a3 *)
    zstep.
    (* sll ; sll ; mulhu ; sll ; sll ; mulhu *)
    do 6 zstep.
    (* sltiu ; add ; and ; add ; li ; srl ; mul ; li ; srl ; mul ; li ; srl ; mul *)
    do 13 zstep.
    (* lui ; sub ; lui ; sub ; lui ; addw ; addw ; addw ; sll ; sub ; srl ; and ; and ; mv s8,s4 ; and ; add *)
    do 16 zstep.
    (* mv a1,s2 ; mv a2,s3 ; mv a3,s4 ; mv a4,s5 ; jal deflateTune *)
    do 5 zstep.
    rewrite !(lor_shl8S g1 g0), !(lor_shl8S l1 l0), !(lor_shl8S n1 n0) by lia.
    rewrite (mod259_o5 (g1 * 256 + g0)), (mod259_o5 (l1 * 256 + l0)), (mod259_o5 (n1 * 256 + n0)) by lia.
    fold (chain_exprA bb). rewrite (chain_exprA_eq bb BR).
    apply K.
  Qed.

  (** [a5A_s6]: back from deflateTune (a0 = rc): s6 = rc ; s4 = s8 (the op index back) ;
      dsl_note(V, fmt, good, lazy, nice, chain, rc) *)
  Lemma a5A_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A5_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_def_tuneA)
                              x18 x19 x20 x21 rcw x17
                              x18 x19 x24 x21 rcw x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A5_RET_TUNE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A5_RET_TUNE, A5_RET_NOTE, A_FMT_def_tuneA in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x267c))) by (cbn; lia).
    (* mv s6,a0 ; auipc a0 ; add a1,a0,1112 ; mv a0,s10 ; mv a2,s2 ; mv a3,s3 ; mv a4,s4 ; mv s4,s8 ; mv a5,s5 ;
       mv a6,s6 ; jal dsl_note *)
    do 11 zstep. exact K.
  Qed.

  (** [a5A_s7]: back from the note: s8 = (rc != 0) ; j +0x276c ; s6 = [S1 + 456] (the shadow base back) ; j the
      tail +0x566c (A_tr_tailA.A_T_TAIL: s4 = op, s8 = rc) *)
  Lemma a5A_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 (wz (if r =? 0 then 0 else 1)) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz A_T_TAIL) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz r) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A5_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 S1H C456 R456 K. unfold A5_RET_NOTE, A_T_TAIL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x26a8))) by (cbn; lia).
    (* snez s8,s6 ; j +0x276c *)
    zstep. zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
      (* ld s6,456(s1) ; j +0x566c *)
      zstep. zstep. exact K.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep. zstep. exact K.
  Qed.

  (** [a5A_null]: +0x2ba0 (s == NULL): the rc 2 accounting, as A_tr_tailA.A_tr_tail's rc 2 branch: digest :=
      ((digest ^ op) * prime ^ 2) * prime ; last_rc := 2 ; s6 := [S1 + 456] ; j +0x56a0 ; n_skip += 1 (through the
      slot 416) ; s8 := [S1 + 520] ; the join *)
  Lemma a5A_null : forall (RNG : footprint) (Q : machine_state -> Prop) (op B160 : Z) (v : vmc) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AddrA.img_hi <= vA -> vA + VSIZE <= 2^64 -> VAT psegs m vA v -> vmc_wf v -> rng RNG vA VSIZE -> mem_inv psegs m ->
    0 <= S1 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
    rw_cells psegs m (S1 + 416) [C8 (Z_to_bv 64 (vA + 104))] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
    rw_cells psegs m (S1 + 528) [C8 (Z_to_bv 64 A_FNV_PRIME)] ->
    0 <= op < 256 -> mv_n_skip v + 1 < 2^64 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (acct_vmcA v op 2) -> munch [(vA + 88, vA + 120); (vA + 160, vA + 168)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q
         (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 (wz op) x21 (wz SHB)
                  x23 (wz B160) x25 (wz vA) x27 x28 x29 x30 x31)
             F (wz A_T_JOIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz op) x21
                              x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A5_NULL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL416 SL456 SL520 SL528 OB B3 K.
    unfold VSIZE in *.
    pose proof (munch_refl [(vA + 88, vA + 120); (vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_digest v WF) as R1. pose proof (wf_n_skip v WF) as R4. unfold zu64 in R1, R4.
    unfold A5_NULL, A_T_JOIN. vat_open V0. unfold A_FNV_PRIME in *.
    (* ld digest ; xor op ; li a1,2 ; ld prime ; mul ; xor 2 ; mul ; sw last_rc ; sd digest *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* ld s6,456(s1) ; j +0x56a0 *)
    zstep. zstep.
    (* +0x56a0: ld a1,416(s1) ; ld a0,0(a1) ; add ; sd ; j +0x56c8 ; ld s8,520(s1) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
      rewrite Z_to_bv_mod64'. exact V0.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.
End Seg.
