(*                      (          , row A_A26,             ; api r2         , ASan pin          =                            ,
   lps         ): the r2 TWIN of the 11-15 ASan text                        (       ; relabel e5, replay count 0), same
   name: the machine segments of arm 26 (dsl.c OP_CHECKSUM), INLINED in the r2 ASan target_run. Symbol plus offset only.
   The r2 code (                       asan target_run; asan/dis/target_run.dis):
     a26A_s1   + 0x195c: a0 = [S1 + 488] (= AddrA.p_target_run__514, frame word 61) ; a1 = [a0 + 4] = [AddrA.d_sc_in]
                         (nonzero: a zero goes to + 0x2ba0, dead by scratch_okA) ; stage_bytes(V, sc_in, 8192, 1)
                                                                                                     (ra + 0x197c)
   Registers (contract ArmStmtA.arm_regsA): sp = s1 = S1, s10 = V; s4 = the op index at the entry.
   r2 vs 11-15: V is in s10 (11-15: s11); sc_in is read through the frame word 488 (11-15: 464, at - 2020); the op
   index is parked at 424(s1) at + 0x27cc (11-15: 496(s1) at the entry). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* image-free: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_tailA.   (*         's r2 tail: acct_vmcA, A_T_JOIN *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.   (*          's r2 kits: the reader tactics *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: StepF's footprint zstep, brF_t / brF_f *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.

Definition A26_ENTRY     : Z := (addr! (AddrA.f_target_run + 0x195c)).   (** = ArmStmtA.A_ARM_ENTRY 26 *)
Definition A26_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0x197c)).   (** ra of [jal stage_bytes] *)
Definition A26_SKIP      : Z := (addr! (AddrA.f_target_run + 0x2ba0)).   (** the NULL path's tail entry (dead) *)
Definition A26_P514      : Z := AddrA.p_target_run__514.                 (** the frame's word 488: sc_in = [it + 4] *)
Definition A26_K1        : Z := (addr! (AddrA.f_target_run + 0x2790)).   (** after the first inlined byte read *)
Definition A26_RET_C1    : Z := (addr! (AddrA.f_target_run + 0x27fc)).   (** ra of the first [jal adler32] *)
Definition A26_RET_N1    : Z := (addr! (AddrA.f_target_run + 0x29b0)).   (** ra of the first [jal dsl_note] *)
Definition A26_RET_N2    : Z := (addr! (AddrA.f_target_run + 0x29d0)).   (** ra of the second *)
Definition A26_RET_N3    : Z := (addr! (AddrA.f_target_run + 0x29f8)).   (** ra of the third *)
Definition A_FMT73       : Z := AddrA.d___str__73.                       (** the first note's format (auipc at + 0x2998, - 1728) *)
Definition A_FMT74       : Z := AddrA.d___str__74.                       (** the second's (+ 0x29b0, - 1656) *)
Definition A_FMT75       : Z := AddrA.d___str__75.                       (** the third's (+ 0x29d0, - 1592) *)

(** the rc-0 accounting tail at + 0x2adc multiplies by the square of the FNV prime, built in a1 by li / sll / add
    (the compiler folded the rc-0 xor of 11-15's two multiplies): the 11-15 /          digest at rc 0 *)
Definition A26_FNV2 : Z := (435 * 2^28 + 23) * 2^13 + 809.
Lemma a26_fnv2_sq : (A_FNV_PRIME * A_FNV_PRIME) mod 2^64 = A26_FNV2.
Proof. reflexivity. Qed.
Lemma a26_digest0 : forall d op, acct_digestA d op 0 = (Z.lxor d op * A26_FNV2) mod 2^64.
Proof.
  intros d op. unfold acct_digestA. rewrite Z.lxor_0_r.
  change 18446744073709551616 with (2^64).
  rewrite Z.mul_mod_idemp_l by lia. rewrite <- Z.mul_assoc.
  rewrite <- (Z.mul_mod_idemp_r (Z.lxor d op) (A_FNV_PRIME * A_FNV_PRIME)) by lia.
  rewrite a26_fnv2_sq. reflexivity.
Qed.

(** [remuw] on small non-negative operands is the plain remainder (the 11-15 text's two pure lemmas, l.65-79, same
    names, proved again) *)
Lemma a26_swrap32_id : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma a26_remuw_small : forall x y, 0 <= x < 2^31 -> 0 < y < 2^31 ->
  v_remuw (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold v_remuw. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ Z.of_N 64) with (2^64).
  rewrite !(Z.mod_small y) by lia. rewrite !(Z.mod_small x) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)). rewrite a26_swrap32_id by lia. reflexivity.
Qed.

Section Seg26.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)

  (** [a26A_s1]: sc_in = [[S1 + 488] + 4] (nonzero) ; stage_bytes(V, sc_in, 8192, K_RAW = 1) *)
  Lemma a26A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (DI : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < DI < 2^64 ->
    rw_cells psegs m (S1 + 488) [C8 (wz A26_P514)] -> rng RNG (S1 + 488) 8 ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> rng RNG AddrA.d_sc_in 8 ->   (* d_sc_in = A26_P514 + 4, by value *)
    evtF psegs RNG Q (MS (mkR (wz A26_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz DI) (wz 8192) (wz 1)
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_stage_bytes) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A26_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DIR CS RS CI RI K.
    unfold A26_ENTRY, A26_RET_STAGE, A26_P514 in *.
    (* ld a0,488(s1) ; ld a1,4(a0) ; bnez a1 *)
    zstep. zstep. zstep. brF_t B1. try clear B1.
    (* lui a2,0x2 ; li a3,1 ; mv a0,s10 ; jal stage_bytes *)
    zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  (** [a26A_s2a]: back from stage_bytes (a0 = nw): s5 = nw ; the FIRST inlined byte read: a1 = the byte, or 0 ;
      a2 = the program's end ; a4 = the shadow base (from 456(s1)) ; + 0x2790 *)
  Lemma a26A_s2a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (nw : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rng RNG (S1 + 456) 8 ->
    (forall (m' : mem) (y10 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (u8_val v P)) (wz (mv_frame_end v)) y13
                                 (wz SHB) x15 x16 x17 x18 x19 x20 nw x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A26_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A26_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR C456 R456 K.
    unfold A26_RET_STAGE, A26_K1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x197c))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; ld a2,32(s10) the end ; mv s5,a0 ; bgeu a1,a2 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      (* this site loads the shadow base from 456(s1) between the srl and the add (11-15: from 512(s1), the same
         place): the kit's sixth step is that load, its seventh the add, and the lb of the shadow byte one more step *)
      rd_hitS v P. rd_rwS v P K.
      zstep.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a1,0(a0) ; j + 0x2790 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; li a1,0 ; ld a4,456(s1) *)
      brF_t K2. clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a26A_s2b]: + 0x2790 (a1 = the first byte b0, a2 = the program's end, a4 = the shadow base, s5 = n): the SECOND
      inlined byte read (a0 = the byte << 8, or 0) ; + 0x27cc: 424(s1) := s4 (the op index, parked) ; the cut
      s3 = ((that byte * 256) + b0) mod (min(n, 65536) + 1) (n < 65536 here: the stage's cap is 8192, the clamp
      `lui a2,0x10` is not taken) ; adler32(0, NULL, 0) *)
  Lemma a26A_s2b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (n b0 : Z) (w424 : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x13 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 424) [C8 w424] -> rng RNG (S1 + 424) 8 ->
    (* r2: the op index is parked in the frame here (11-15: at the entry), so the store must be apart from the
       program's bytes and from their shadow: the program is cli's input buffer, the frame is client memory *)
    amem_rng S1 704 -> (mv_prog v + mv_prog_len v <= S1 \/ S1 + 704 <= mv_prog v) ->
    0 <= n < 65536 -> 0 <= b0 < 256 ->
    (forall (m' : mem),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) -> rw_cells psegs m' (S1 + 424) [C8 x20] ->
       munch [(vA + 16, vA + 24); (S1 + 424, S1 + 432)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A26_RET_C1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) (wz 0) (wz 0) (wz 65536)
                                 (wz SHB) x15 x16 x17 x18 (wz ((u8_val v P * 256 + b0) mod (n + 1))) x20 (wz n)
                                 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_adler32) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz b0) (wz (mv_frame_end v)) x13 (wz SHB)
                              x15 x16 x17 x18 x19 x20 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A26_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR C424 R424 AS1 PFR NR B0R K.
    unfold A26_K1, A26_RET_C1 in *.
    rd_preS vA v.
    (* the program's shadow run is apart from the frame (a client range's shadow lies below HIGHMEM_LO and above SHB) *)
    assert (SFR : SPB + NB <= S1 \/ S1 + 704 <= SPB).
    { clear - EPB NBR RP AS1 Rpl Rpg PLP. unfold id in EPB, NBR. rewrite EPB, NBR.
      unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    pose proof (munch_refl [(vA + 16, vA + 24); (S1 + 424, S1 + 432)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; sll a0,a0,8 ; j + 0x27cc ; sd s4,424(s1) ; lui a3,0x10 ; mv a2,s5 ; bltu s5,a3 *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [brF_t Br; try clear Br| if_true].
        (* or a0,a0,a1 ; add a2,a2,1 ; remuw s3,a0,a2 ; li a0,0 ; li a1,0 ; li a2,0 ; jal adler32 *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
        rewrite (lor_shl8S (bv_unsigned b) b0) by lia.
        rewrite a26_remuw_small by lia.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| eassumption| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [brF_t Br; try clear Br| if_true].
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
        rewrite (lor_shl8S (bv_unsigned b) b0) by lia.
        rewrite a26_remuw_small by lia.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| eassumption| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; li a0,0 ; sd s4,424(s1) ; lui a3,0x10 ; mv a2,s5 ; bltu s5,a3 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256 + b0) with b0 in K.
      zstep. zstep. zstep. zstep. first [brF_t Br; try clear Br| if_true].
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      try (change (Z.lor 0 b0) with b0).
      rewrite a26_remuw_small by lia.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| eassumption| exact MU| exact WM].
  Qed.

  (** [a26A_n2]: back from the first note: a1 = .str.74 ; a0 = V ; a2 = s2 (adler_z) ; a3 = [S1 + 248] (a1) ;
      a4 = [S1 + 136] (a2) ; a5 = s6 (the combined adler) ; jal dsl_note *)
  Lemma a26A_n2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (a1w a2w : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 248) [C8 a1w] -> rng RNG (S1 + 248) 8 ->
    rw_cells psegs m (S1 + 136) [C8 a2w] -> rng RNG (S1 + 136) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A26_RET_N2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT74) x18 a1w a2w x22
                              x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A26_RET_N1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros C248 R248 C136 R136 K. unfold A26_RET_N1, A26_RET_N2, A_FMT74 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x29b0))) by (cbn; lia).
    (* auipc ; add a1 .str.74 ; mv a0,s10 ; mv a2,s2 ; ld a3,248(s1) ; ld a4,136(s1) ; mv a5,s6 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a26A_n3]: back from the second note: a1 = .str.75 ; a0 = V ; a2 = s4 (crc_z) ; a3 = [S1 + 112] (c1) ; a4 = s8 (c2) ;
      a5 = s3 (the combined crc) ; a6 = [S1 + 120] (gen) ; a7 = s5 (the op's crc) ; jal dsl_note *)
  Lemma a26A_n3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (c1w genw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 112) [C8 c1w] -> rng RNG (S1 + 112) 8 ->
    rw_cells psegs m (S1 + 120) [C8 genw] -> rng RNG (S1 + 120) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A26_RET_N3) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT75) x20 c1w x24 x19
                              genw x21 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A26_RET_N2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros C112 R112 C120 R120 K. unfold A26_RET_N2, A26_RET_N3, A_FMT75 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x29d0))) by (cbn; lia).
    (* auipc ; add a1 .str.75 ; mv a0,s10 ; mv a2,s4 ; ld a3,112(s1) ; mv a4,s8 ; mv a5,s3 ; ld a6,120(s1) ; mv a7,s5 ;
       jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a26A_end]: back from the third note: s6 := [S1 + 456] (the shadow base back) ; s4 := [S1 + 424] (the op index
      back) ; + 0x2adc: the rc-0 accounting (digest := (digest ^ op) * FNV^2, rc := 0) ; + 0x5698: n_ok += 1 through
      a1 = [S1 + 384] = V + 88 ; + 0x56c8: s8 := [S1 + 520] ; the join *)
  Lemma a26A_end : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (op B160 : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AddrA.img_hi <= vA -> vA + VSIZE <= 2^64 -> VAT psegs m vA v -> vmc_wf v -> rng RNG vA VSIZE -> mem_inv psegs m ->
    0 <= S1 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> S1 + 704 <= 2^64 -> rng RNG S1 704 ->
    rw_cells psegs m (S1 + 384) [C8 (wz (vA + 88))] ->
    rw_cells psegs m (S1 + 424) [C8 (wz op)] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 520) [C8 (wz B160)] ->
    0 <= op < 256 -> mv_n_ok v + 1 < 2^64 ->
    (forall (m' : mem) (y10 y11 : word),
       VAT psegs m' vA (acct_vmcA v op 0) -> munch [(vA + 88, vA + 120); (vA + 160, vA + 168)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz op) x21 (wz SHB) x23 (wz B160) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_T_JOIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A26_RET_N3)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL384 SL424 SL456 SL520 OB B1 K.
    unfold A26_RET_N3, A_T_JOIN in *. unfold VSIZE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x29f8))) by (cbn; lia).
    pose proof (munch_refl [(vA + 88, vA + 120); (vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_digest v WF) as R1. pose proof (wf_n_ok v WF) as R2. unfold zu64 in R1, R2.
    vat_open V0.
    (* ld s6,456(s1) ; ld s4,424(s1) ; j + 0x2adc *)
    zstep. zstep. zstep.
    (* ld a0,160(s10) ; xor a0,a0,s4 ; li a1,435 ; sll a1,a1,28 ; add a1,a1,23 ; sll a1,a1,13 ; add a1,a1,809 ; mul ;
       sw zero,116(s10) ; sd a0,160(s10) ; j + 0x5698 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* ld a1,384(s1) ; j + 0x56a4 ; ld a0,0(a1) ; add a0,a0,1 ; sd a0,0(a1) ; j + 0x56c8 ; ld s8,520(s1) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA. rewrite a26_digest0. unfold A26_FNV2. cbn [Z.eqb orb]. vat_close.
      rewrite ?Z_to_bv_mod64'. exact V0.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.
End Seg26.
