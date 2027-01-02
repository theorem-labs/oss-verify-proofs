(* D17b/DUA/Tr2/Sp/A9_segA.v (the 11-15 module name,    (c), so the row's top parts name it as in 11-15).
                        (row A_A09,     /     ): THE MACHINE SEGMENTS OF ARM 9 (dsl.c OP_DEF_PRIME) on the r2 ASan
   pin (api r2         , ASan          =                            , lps         ), INLINED in target_run, in the
   footprint form (evtF over RNG). Ported by symbol plus offset from 11-15         D17b/DUA/Sp/A9_segA.v (the original
   ASan image's arm 9, md5 in                 's log), over the r2 vocabulary (          , D17b/DUA/Tr2) and the r2
   kits (         's Tr2/Sp/ShadowKitA, ASegKitA; names kept). The lemma names are the 11-15 ones.
   Listing of record: my asan/tr_asan.rel.dis (             asan target_run), the arm's 165 instructions from
   + 0xdd8 to the join + 0x56cc (              ;       's count), 3 report paths (+ 0x6568, + 0x656c, + 0x65a8).

   WHAT r2 CHANGED against the 11-15 arm (read from the two listings):
   - V is s10 (11-15: s11); the shadow base is s6 (11-15: s8); the fake frame's shadow is s7 (same);
   - the op index is s4 at the entry (11-15: s5), PARKED in the frame word 424 (11-15: 496) right after the first read;
   - the address of the second local l2 (FB + 192) is loaded into a4 from the frame word 200 inside the first read's
     segment (11-15: into a2 from the frame word 184 at the locals); the first local l1 (FB + 176) is reached through the
     frame word 240 (11-15: 232); the rc preset 2 is s8 (11-15: s6);
   - the scan pointer &h[0].n = V + 208 comes from the frame word 192 (11-15: 176);
   - the value b2 * 256 | b1 is kept in the frame word 248 across deflatePrime / deflatePending and reloaded for the note
     (11-15: in s4); after deflatePrime s8 = &l1, s3 = &l2, s4 = bits (11-15: s6, s9, s3);
   - the arm ends at + 0x565c: the op index reloaded from 424 (s4), then it FALLS INTO the shared accounting tail at
     + 0x5660 (11-15: `j` to the clamp + 0x58e8).

   THE SEGMENTS (target_run +):
     q9_s0      + 0xdd8: hn := 0 ; a1 = &hn ; a0 = V ; jal want_def                          (ra + 0xde8)
     q9_r1      + 0xde8: s2 = s ; a1 = the program's end ; a4 = &l2 ; THE FIRST read: s3 = b0 % 18 (or 0) -> + 0xe44
     q9_park    + 0xe44: a0 = the program's position ; 424(s1) := s4 (the op index)          -> + 0xe4c
     q9_r2      + 0xe4c: THE SECOND read: s4 = b1 (or 0)                                     -> + 0x1dfc
     q9_r3      + 0x1dfc: THE THIRD read: s5 = b2 * 256 (or 0)                               -> + 0x1e38
     q9_loc     + 0x1e38: the locals in scope and zeroed ; s8 = 2 ; s == NULL -> + 0x4818 |
                          jal deflatePending(s, &l1, &l2)                                    (ra + 0x1e68)
     q9_pend    + 0x1e68: DEF_USED set or l1 != 0 -> jal deflateReset(s) (ra + 0x1e8c) | -> + 0x47b4
     q9_reset   + 0x1e8c: rc != 0 -> + 0x4818 | a0 = hn & ~DEF_USED ; a2 = 16 ; a1 = [S1 + 192] -> + 0x1ea4
     hset_loop9o + 0x1ea4: the scan: found -> + 0x47b0 | exhausted -> + 0x47b4
     q9_found   + 0x47b0: the slot's n := a0                                                 -> + 0x47b4
     q9_prime   + 0x47b4: [S1 + 248] := the value ; the locals zeroed (s8 = &l1, s3 = &l2) ; s4 = bits ;
                          jal deflatePrime(s, bits, value)                                   (ra + 0x47dc)
     q9_primed  + 0x47dc: s5 = rc ; jal deflatePending(s, &l1, &l2)                          (ra + 0x47f0)
     q9_pend2   + 0x47f0: a5 = l1 ; a6 = l2 ; a3 = [S1 + 248] ; jal dsl_note                  (ra + 0x4814)
     q9_noted   + 0x4814: s8 = (rc != 0)                                                     -> + 0x4818
     q9_tail    + 0x4818: the locals out of scope (shadow := f8)                             -> + 0x565c
     q9_out     + 0x565c: s4 = the op index again (424(s1))                                  -> + 0x5660 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* image-free: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A9_ENTRY : Z := (addr! (AddrA.f_target_run + 0xdd8)).        (** = A_ARM_ENTRY 9 *)
Definition A9_RET_WD : Z := (addr! (AddrA.f_target_run + 0xde8)).       (** ra of [jal want_def] *)
Definition A9_K1 : Z := (addr! (AddrA.f_target_run + 0xe44)).           (** after the first read *)
Definition A9_K1P : Z := (addr! (AddrA.f_target_run + 0xe4c)).          (** after the op index is parked *)
Definition A9_K2 : Z := (addr! (AddrA.f_target_run + 0x1dfc)).          (** after the second read *)
Definition A9_LOC : Z := (addr! (AddrA.f_target_run + 0x1e38)).         (** the locals come into scope *)
Definition A9_RET_PEND : Z := (addr! (AddrA.f_target_run + 0x1e68)).    (** ra of the first [jal deflatePending] *)
Definition A9_RET_RESET : Z := (addr! (AddrA.f_target_run + 0x1e8c)).   (** ra of [jal deflateReset] *)
Definition A9_SCAN : Z := (addr! (AddrA.f_target_run + 0x1ea4)).        (** the inlined dsl_hset's scan *)
Definition A9_FOUND : Z := (addr! (AddrA.f_target_run + 0x47b0)).       (** the slot found: store its n *)
Definition A9_PRIME : Z := (addr! (AddrA.f_target_run + 0x47b4)).       (** the join before deflatePrime *)
Definition A9_RET_PRIME : Z := (addr! (AddrA.f_target_run + 0x47dc)).   (** ra of [jal deflatePrime] *)
Definition A9_RET_PEND2 : Z := (addr! (AddrA.f_target_run + 0x47f0)).   (** ra of the second [jal deflatePending] *)
Definition A9_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x4814)).    (** ra of [jal dsl_note] *)
Definition A9_TAIL : Z := (addr! (AddrA.f_target_run + 0x4818)).        (** the locals go out of scope *)
Definition A9_OUT : Z := (addr! (AddrA.f_target_run + 0x565c)).         (** the op index reloaded *)
Definition A9_ACCT : Z := (addr! (AddrA.f_target_run + 0x5660)).        (** the shared accounting tail (to the join) *)
Definition A_FMT_def_prime9 : Z := AddrA.d___str__50.   (** "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d\n" (                 at + 0x47fc) *)

(* ---- THREE LEMMAS OF THE 11-15 TEXT, word for word (image-free arithmetic of the stepper's forms; 11-15        
   D17b/DUA/Sp/A9_segA.v l.80-115) ---- *)
(* lbu of the second byte of an le8 cell, as the footprint stepper leaves it *)
Lemma lbu_le8_1A : forall hn,
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 1 (le8 (wz hn))))))) =
  bv_unsigned (Z_to_bv 8 (Z.shiftr hn 8)).
Proof.
  intros hn. rewrite le8_Z_to_bv. cbn [Z_to_le_bytes skipn firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 64) with 64.
  apply Z.mod_small. pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 (Z.shiftr hn 8))) as R. unfold bv_modulus in R.
  change (2 ^ Z.of_N 8) with 256 in R. lia.
Qed.

(** [lbu byte 1 ; andi 1] of the u64 hn: bit 8 (DEF_USED) *)
Lemma bit8_byte1A : forall h, 0 <= h ->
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

(** [lw] of a C4 cell holding a u32 of 2^31 or more: the sign-extended word, as a non-negative literal *)
Lemma sx32_hiA : forall e, 2^31 <= e < 2^32 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 (e + (2^64 - 2^32)).
Proof.
  intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64)%Z with 18446744073709551616%Z. change (2^32)%Z with 4294967296%Z in *. change (2^31)%Z with 2147483648%Z in *.
  Z.div_mod_to_equations. nia.
Qed.

Section Seg9.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                 (* target_run's frame base, V, the fake frame's base *)
  Let SB : Z := Z.shiftr FB 3 + SHB.        (* = shadow_of FB: s7 *)
  Let L1 : Z := FB + 176.                   (* the first int local (pending): the frame word 240 holds its address *)
  Let L2 : Z := FB + 192.                   (* the second int local (bits): the frame word 200 holds its address *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6; r2: s6 (x22) = SHB, s10 (x26) = V *)

  (** [q9_s0]: hn := 0 ; a1 = &hn ; a0 = V ; jal want_def *)
  Lemma q9_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hv : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 568) [C8 hv] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 568) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] -> mem_inv psegs m' -> munch [(S1 + 568, S1 + 576)] m m' ->
       wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A9_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_def) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC MI S0 S1H RS K. unfold A9_ENTRY, A9_RET_WD in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    eapply K; try eassumption.
  Qed.

  (** [q9_r1]: back from want_def (a0 = pw): s2 = pw ; a1 = the program's end ; a4 = &l2 (the frame word 200) ;
      THE FIRST inlined byte read: s3 = the byte % 18 (or 0) ; + 0xe44 *)
  Lemma q9_r1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pw : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rw_cells psegs m (S1 + 200) [C8 (wz L2)] -> rng RNG (S1 + 200) 8 ->
    (forall (m' : mem) (y10 y12 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) y12 y13 (wz L2) x15 x16
                                 x17 pw (wz (u8_val v P mod 18)) x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A9_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A9_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS C200 R200 K. unfold A9_RET_WD, A9_K1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xde8))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* mv s2,a0 ; ld a0,16(s10) pc ; ld a1,32(s10) the end ; li s3,0 ; ld a4,200(s1) &l2 ; bgeu a0,a1 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0 ; li a2,57 ; mul ; srl 10 ; li a3,18 ; mul ; subw ; zext.b s3 *)
        do 8 zstep.
        modk_fixS b BR 18.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        do 8 zstep.
        modk_fixS b BR 18.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken (s3 = 0 already) *)
      brF_t K2. clear K2.
      rd_missS v P. rd_rwS v P K. change (0 mod 18) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [q9_park]: + 0xe44: a0 = the program's position ; 424(s1) := s4 (the op index, parked for the tail) ;
      + 0xe4c. A FRAME WRITE OF ITS OWN, cut off the read that follows (as the 11-15 q9_park) *)
  Lemma q9_park : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (j8 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 424) [CB 8 j8] -> rng RNG (S1 + 424) 8 ->
    (forall (m' : mem),
       VAT psegs m' vA v -> mem_inv psegs m' -> munch [(S1 + 424, S1 + 432)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 424) [C8 x20] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_pc v)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_K1P) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV S0 SH VFR CS RS K. unfold A9_K1, A9_K1P, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    pose proof (munch_refl [(S1 + 424, S1 + 432)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; sd s4,424(s1) *)
    zstep. zstep.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM| ]; eassumption.
  Qed.

  (** [q9_r2]: + 0xe4c (a0 = the program's position, a1 = its end): THE SECOND read: s4 = the byte (or 0) ;
      a1, s2, s3, a4 kept ; + 0x1dfc *)
  Lemma q9_r2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y12 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz (u8_val v P)) x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_K2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_pc v)) (wz (mv_frame_end v)) x12 x13 x14
                              x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_K1P) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A9_K1P, A9_K2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* bltu a0,a1 *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu s4,0(a0) ; j + 0x1dfc *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bltu not taken ; j + 0x1df8 ; li s4,0 *)
      brF_f K2. clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [q9_r3]: + 0x1dfc (a1 = the program's end): a0 = the program's position ; THE THIRD read: s5 = the byte * 256
      (or 0) ; s2, s3, s4, a4 kept ; + 0x1e38 *)
  Lemma q9_r3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (u8_val v P * 256)) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_LOC) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14
                              x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_K2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A9_K2, A9_LOC in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu s5,0(a0) ; sll s5,s5,0x8 ; j + 0x1e38 *)
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; li s5,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.
  (** [q9_loc]: + 0x1e38 (s2 = s, a4 = &l2): a1 = &l1 (the frame word 240) ; the two locals come into scope (shadow
      bytes 22 and 24 := 4) and are zeroed ; s8 = 2 ; s == NULL -> + 0x4818 | a2 = &l2 ; deflatePending(s, &l1, &l2).
      FB + 512 <= S1: the fake frame lies in the fake region, below ATOP (ALayout), the stack floor above it *)
  Lemma q9_loc : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (b22 b24 : byte) (j1 j2 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x15 x16 x17 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2 ^ 64 ->
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> FB + 512 <= S1 ->
    (SB + 64 <= S1 \/ S1 + 704 <= SB) ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 240) [C8 (wz L1)] ->
    rw_cells psegs m (SB + 22) [C1 b22] -> rw_cells psegs m (SB + 24) [C1 b24] ->
    rw_cells psegs m L1 [CB 4 j1] -> rw_cells psegs m L2 [CB 4 j2] ->
    rng RNG (S1 + 240) 8 ->
    rng RNG (SB + 22) 1 -> rng RNG (SB + 24) 1 -> rng RNG L1 4 -> rng RNG L2 4 ->
    (forall m', pv = 0 ->
       munch [(SB + 22, SB + 23); (FB + 176, FB + 180); (SB + 24, SB + 25); (FB + 192, FB + 196)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 22) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (SB + 24) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' L1 [C4 (wz 0)] -> rw_cells psegs m' L2 [C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 4) (wz L1) x12 x13 (wz L2) x15 x16
                                 x17 (wz pv) x19 x20 x21 (wz SHB) (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_TAIL) fc None m' (seg_rom psegs))) ->
    (forall m', pv <> 0 ->
       munch [(SB + 22, SB + 23); (FB + 176, FB + 180); (SB + 24, SB + 25); (FB + 192, FB + 196)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 22) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (SB + 24) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' L1 [C4 (wz 0)] -> rw_cells psegs m' L2 [C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR (wz A9_RET_PEND) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz L1) (wz L2) x13
                                 (wz L2) x15 x16 x17 (wz pv) x19 x20 x21 (wz SHB) (wz SB) (wz 2) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflatePending) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 (wz L2) x15 x16
                              x17 (wz pv) x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_LOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR AMB S0 S1H FBS SBS MI C240 C22 C24 CP CB' R240 R22 R24 RP RB KN KC.
    unfold A9_LOC, A9_RET_PEND, A9_TAIL in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB L1 L2.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 22, Z.shiftr FB 3 + SHB + 23); (FB + 176, FB + 180);
                            (Z.shiftr FB 3 + SHB + 24, Z.shiftr FB 3 + SHB + 25); (FB + 192, FB + 196)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* ld a1,240(s1) ; li a0,4 ; sb a0,22(s7) ; sw zero,0(a1) ; sb a0,24(s7) ; sw zero,0(a4) ; li s8,2 ; bnez s2 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0'. try clear B0'.
      (* j + 0x4818 *)
      zstep.
      eapply KN; [reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
    - brF_t B0'. try clear B0'.
      (* mv a2,a4 ; mv a0,s2 ; jal deflatePending *)
      zstep. zstep. zstep.
      eapply KC; [exact P1| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** [q9_pend]: back from the first deflatePending: lbu 569(s1) & 1 (the handle's DEF_USED bit) ; the pending
      count l1 (through the frame word 240) ; either nonzero -> deflateReset(s) | + 0x47b4. [pend] is any u32
      (deflatePending's post): `lw` sign-extends, a word of 2^31 or more is still nonzero *)
  Lemma q9_pend : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv hn pend : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= hn < 2 ^ 64 -> 0 <= pend < 2 ^ 32 -> amem_rng FB 512 ->
    rw_cells psegs m (S1 + 568) [CB 8 (le8 (wz hn))] -> rw_cells psegs m (S1 + 240) [C8 (wz L1)] ->
    rw_cells psegs m L1 [C4 (wz pend)] ->
    rng RNG (S1 + 568) 8 -> rng RNG (S1 + 240) 8 -> rng RNG L1 4 ->
    (Z.land hn 256 = 0 -> pend = 0 -> forall y10 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_PRIME) fc None m (seg_rom psegs))) ->
    (Z.land hn 256 <> 0 \/ pend <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A9_RET_RESET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflateReset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A9_RET_PEND)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH HR PR AMB C568 C240 CL1 R568 R240 RL1 KJ KR.
    unfold A9_RET_PEND, A9_PRIME, A9_RET_RESET in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst L1.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1e68))) by (cbn; lia).
    (* lbu a0,569(s1) ; and a0,a0,1 ; bnez a0 *)
    zstep. zstep. rewrite lbu_le8_1A, (bit8_byte1A hn) by lia. zstep.
    destruct (Z.eqb_spec (Z.land hn 256) 0) as [U0|U1].
    - brF_f G0. try clear G0.
      (* ld a0,240(s1) ; lw a0,0(a0) ; bnez a0 *)
      zstep. zstep. destruct (Z_lt_le_dec pend (2^31)) as [PL|PH].
      + rewrite (sx32_small pend) by lia. zstep.
        destruct (Z.eq_dec pend 0) as [P0|P1].
        * subst pend. brF_f G1. try clear G1.
          (* j + 0x47b4 *)
          zstep. eapply KJ; [exact U0| reflexivity].
        * brF_t G1. try clear G1.
          (* mv a0,s2 ; jal deflateReset *)
          zstep. zstep. apply KR. right. exact P1.
      + rewrite (sx32_hiA pend) by lia. zstep.
        brF_t G1. try clear G1. zstep. zstep. apply KR. right. lia.
    - brF_t G0. try clear G0. zstep. zstep. apply KR. left. exact U1.
  Qed.

  (** [q9_reset]: back from deflateReset (a0 = rc, as a u64): rc != 0 -> + 0x4818 | a0 = hn & ~DEF_USED ; a2 = 16 ;
      a1 = [S1 + 192] = V + 208 (&h[0].n) ; the scan *)
  Lemma q9_reset : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv hn : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= rcv < 2 ^ 64 -> 0 <= hn < 2 ^ 64 ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> rw_cells psegs m (S1 + 192) [C8 (wz (vA + 208))] ->
    rng RNG (S1 + 568) 8 -> rng RNG (S1 + 192) 8 ->
    (1 <= rcv ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_TAIL) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.land hn (-257))) (wz (vA + 208)) (wz 16)
                                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_SCAN) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A9_RET_RESET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH RR HR CH C192 RH R192 K1 K0. unfold A9_RET_RESET, A9_SCAN, A9_TAIL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1e8c))) by (cbn; lia).
    (* beqz a0 *)
    zstep. destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_t G0. try clear G0.
      (* ld a0,568(s1) ; and a0,a0,-257 ; li a2,16 ; ld a1,192(s1) *)
      zstep. zstep. zstep. zstep.
      rewrite ?(land_m257A hn HR). apply K0. reflexivity.
    - brF_f G0. try clear G0.
      (* j + 0x4818 *)
      zstep. apply K1. lia.
  Qed.

  (** [hset_loop9o] + 0x1ea4: lw a3,-16(a1) (kind) ; li a4,3 ; bne a3,a4 (next) ; ld a3,-8(a1) (p) ;
      bne a3,s2 (next) ; j the found store. next (+ 0x1ebc): add a2,a2,-1 ; add a1,a1,24 ; bnez a2 (again) ;
      j + 0x47b4. a1 = &h[t].n = V + 24 t + 208, a2 = 16 - t, a0 = the new n, s2 = s. The scan function is
      ASegKitA.hset_findA *)
  Lemma hset_loop9o : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (t pv nv : Z) (v : vmc) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> rng RNG vA VSIZE ->
    0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat -> 0 <= pv < 2 ^ 64 ->
    (hset_findA (mv_h v) t c pv = None -> forall (y11 y13 y14 : word),
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) y11 (wz 0) y13 y14 x15 x16 x17
                                 (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_PRIME) fc None m (seg_rom psegs))) ->
    (forall (slot : Z) (y13 y14 : word), hset_findA (mv_h v) t c pv = Some slot ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * slot + 208))
                                 (wz (16 - slot)) y13 y14 x15 x16 x17
                                 (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_FOUND) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * t + 208)) (wz (16 - t))
                              x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_SCAN) fc None m (seg_rom psegs)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF V0 VH FV T0 TC C1 PVR KN KH; [lia|].
    unfold A9_SCAN, A9_PRIME, A9_FOUND in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    destruct (nth_error (mv_h v) (Z.to_nat t)) as [[[k p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    pose proof V as V1.
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V1. destruct V1 as (_ & VHS & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VHS.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (k, p, n) post)) in VHS. destruct VHS as (_ & VE & _).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) in VE by lia.
    (* lw a3,-16(a1) ; li a4,3 ; bne a3,a4 *)
    zstep. rewrite ?(sx32_small k) by lia. zstep. zstep.
    cbn [hset_findA] in KN, KH. rewrite NTH in KN, KH.
    assert (NEXT : forall z13 z14 : word, (k =? 3) && (p =? pv) = false ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * t + 208)) (wz (16 - t))
                                z13 z14 x15 x16 x17
                                (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrA.f_target_run + 0x1ebc))) fc None m (seg_rom psegs))).
    { intros z13 z14 HF. rewrite HF in KN, KH.
      (* add a2,a2,-1 ; add a1,a1,24 ; bnez a2 *)
      zstep. zstep. zstep.
      destruct c as [|c'].
      - (* exhausted: j + 0x47b4 *)
        replace (16 - t + -1) with 0 by lia. shk. zstep. apply KN. reflexivity.
      - brF_t G2. try clear G2.
        replace (vA + 24 * t + 232) with (vA + 24 * (t + 1) + 208) by lia.
        replace (16 - t + -1) with (16 - (t + 1)) by lia.
        eapply (IH Q RNG (t + 1) pv nv v m); [exact V| exact WF| exact V0| exact VH| exact FV| lia| lia| lia| lia| |].
        + intros HN y11 y13 y14. apply KN. exact HN.
        + intros slot' y13 y14 HS. apply KH. exact HS. }
    destruct (Z.eqb_spec k 3) as [EK|NK].
    - subst k. brF_f G0. try clear G0.
      (* ld a3,-8(a1) ; bne a3,s2 *)
      zstep. zstep.
      destruct (Z.eqb_spec p pv) as [EP|NP].
      + subst p. brF_f G1. try clear G1.
        (* j the found store *)
        zstep. apply (KH t). rewrite ?Z.eqb_refl. reflexivity.
      + brF_t G1. try clear G1. apply NEXT. rewrite ?(proj2 (Z.eqb_neq p pv) NP). first [reflexivity | apply andb_false_r].
    - brF_t G0. try clear G0. apply NEXT. rewrite ?(proj2 (Z.eqb_neq k 3) NK). reflexivity.
  Qed.

  (** [q9_found] + 0x47b0: sd a0,0(a1) (the slot's n := nv ; no shadow check) ; falls into + 0x47b4 *)
  Lemma q9_found : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (slot pv n0 nv : Z) (v : vmc)
      (x1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> mem_inv psegs m -> rng RNG vA VSIZE ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (3, pv, n0) -> 0 <= nv < 2 ^ 64 ->
    (forall m', munch [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       VAT psegs m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv))) ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * slot + 208)) x12 x13 x14
                                 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_PRIME) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * slot + 208)) x12 x13 x14
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_FOUND) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF V0 VH MI FV SR NTH NVR K. unfold A9_FOUND, A9_PRIME in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V. destruct V as (VLO' & VHS & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VHS.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (3, pv, n0) post)) in VHS. destruct VHS as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
    replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) in VE by lia.
    assert (HL1 : Z.of_nat (cells_size (hcells pre)) = 24 * slot)
      by (rewrite hcells_size, Nat2Z.inj_mul, LPRE, Z2Nat.id by lia; reflexivity).
    assert (HL2 : Z.of_nat (cells_size (hcells post)) = 24 * (15 - slot)).
    { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
      rewrite EHS, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. rewrite LPRE in HL. lia. }
    pose proof (conj VLO' (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO' VH1 VH2 VHI.
    pose proof (munch_refl [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd a0,0(a1) *)
    zstep.
    lazymatch goal with M : munch _ m ?mf |- _ =>
      eapply (K mf); [exact M| exact WM| exact MI|] end.
    destruct KEEP as (VLO' & VH1 & VH2 & VHI).
    assert (HL' : length (mv_h (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv)))) = NHANDLES)
      by (cbn [mv_h set_h]; rewrite length_set_nth; exact HL).
    apply (proj2 (VAT_hsplit psegs _ vA _ HL')). cbn [mv_h set_h]. rewrite EHS, <- LPRE, set_nth_mid.
    split; [| split].
    - change (vcells_lo (set_h v (set_nth (length pre) (pre ++ (3, pv, n0) :: post) (3, pv, nv)))) with (vcells_lo v).
      eapply rw_cells_munch; [exact VLO'| eassumption|]. intros x Hx. rewrite vcells_lo_size in Hx. cbn [outside]. lia.
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (3, pv, nv) post)). rewrite LPRE, Z2Nat.id by lia.
      split; [| split].
      + eapply rw_cells_munch; [exact VH1| eassumption|]. intros x Hx. rewrite HL1 in Hx. cbn [outside]. lia.
      + unfold hcell. replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) by lia. eassumption.
      + eapply rw_cells_munch; [exact VH2| eassumption|]. intros x Hx. rewrite HL2 in Hx. cbn [outside]. lia.
    - change (vcells_hi (set_h v (set_nth (length pre) (pre ++ (3, pv, n0) :: post) (3, pv, nv)))) with (vcells_hi v).
      eapply rw_cells_munch; [exact VHI| eassumption|]. intros x Hx. cbn in Hx. cbn [outside]. lia.
  Qed.

  (** [q9_prime] + 0x47b4 (s3 = bits, s4 = b1, s5 = b2 * 256): a2 = the 16-bit value, kept in the frame word 248 ;
      s8 = &l1 (240), l1 := 0 ; s4 = bits ; s3 = &l2 (200), l2 := 0 ; deflatePrime(s, bits, value) *)
  Lemma q9_prime : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv b1 b2 : Z) (bw w1 w2 : word)
      (j8 : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2 ^ 64 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> FB + 512 <= S1 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 240) [C8 (wz L1)] -> rw_cells psegs m (S1 + 200) [C8 (wz L2)] ->
    rw_cells psegs m (S1 + 248) [CB 8 j8] ->
    rw_cells psegs m L1 [C4 w1] -> rw_cells psegs m L2 [C4 w2] ->
    rng RNG (S1 + 240) 8 -> rng RNG (S1 + 200) 8 -> rng RNG (S1 + 248) 8 -> rng RNG L1 4 -> rng RNG L2 4 ->
    (forall m', munch [(S1 + 248, S1 + 256); (FB + 176, FB + 180); (FB + 192, FB + 196)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 248) [C8 (wz (b2 * 256 + b1))] ->
       rw_cells psegs m' L1 [C4 (wz 0)] -> rw_cells psegs m' L2 [C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR (wz A9_RET_PRIME) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) bw (wz (b2 * 256 + b1))
                                 x13 x14 x15 x16 x17 (wz pv) (wz L2) bw (wz (b2 * 256)) x22 x23 (wz L1) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflatePrime) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) bw (wz b1) (wz (b2 * 256)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_PRIME) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR B1R B2R AMB S0 S1H FBS MI C240 C200 C248 CL1 CL2 R240 R200 R248 RL1 RL2 K.
    unfold A9_PRIME, A9_RET_PRIME in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst L1 L2.
    pose proof (munch_refl [(S1 + 248, S1 + 256); (FB + 176, FB + 180); (FB + 192, FB + 196)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* or a2,s5,s4 ; sd a2,248(s1) ; ld s8,240(s1) ; sw zero,0(s8) ; mv s4,s3 ; ld s3,200(s1) ; sw zero,0(s3) ;
       mv a0,s2 ; mv a1,s4 ; jal deflatePrime *)
    zstep. rewrite ?(lor_shl8S b2 b1) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [q9_primed]: back from deflatePrime (a0 = rc): s5 = rc ; deflatePending(s, &l1, &l2) *)
  Lemma q9_primed : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z) (rcw l1w l2w : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A9_RET_PEND2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) l1w l2w
                              x13 x14 x15 x16 x17 (wz pv) l2w x20 rcw x22 x23 l1w x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrA.f_deflatePending) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              (wz pv) l2w x20 x21 x22 x23 l1w x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A9_RET_PRIME)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A9_RET_PRIME, A9_RET_PEND2 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x47dc))) by (cbn; lia).
    (* mv s5,a0 ; mv a0,s2 ; mv a1,s8 ; mv a2,s3 ; jal deflatePending *)
    zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [q9_pend2]: back from the second deflatePending: a5 = l1 (a u32: the sign-extended load) ; a6 = l2 ; a3 = the
      value (the frame word 248) ; dsl_note(V, the format, bits, value, rc, l1, l2) *)
  Lemma q9_pend2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pend pbits vl : Z) (bw rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    0 <= pend < 2 ^ 32 -> -2 ^ 31 <= pbits < 2 ^ 31 -> 0 <= vl < 2 ^ 64 ->
    rw_cells psegs m L1 [C4 (wz pend)] -> rw_cells psegs m L2 [C4 (wz pbits)] -> rw_cells psegs m (S1 + 248) [C8 (wz vl)] ->
    rng RNG L1 4 -> rng RNG L2 4 -> rng RNG (S1 + 248) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A9_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_def_prime9) bw (wz vl)
                              rcw (sx32 (wz pend)) (wz pbits) x17 x18 (wz L2) bw rcw x22 x23 (wz L1) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz L2) bw rcw x22 x23 (wz L1) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A9_RET_PEND2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB S0 SH PR BR VR CL1 CL2 C248 RL1 RL2 R248 K.
    unfold A9_RET_PEND2, A9_RET_NOTE, A_FMT_def_prime9 in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst L1 L2.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x47f0))) by (cbn; lia).
    (* lw a5,0(s8) ; lw a6,0(s3) ; auipc a0 ; add a1,a0,1120 ; mv a0,s10 ; mv a2,s4 ; ld a3,248(s1) ; mv a4,s5 ;
       jal dsl_note *)
    zstep. zstep. rewrite (sx32_small pbits) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [q9_noted]: back from the note (s5 = rc): s8 = (rc != 0) ; falls into + 0x4818 *)
  Lemma q9_noted : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2 ^ 31 <= r < 2 ^ 31 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz r) x22 x23 (wz (if r =? 0 then 0 else 1)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_TAIL) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz r) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A9_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR K. unfold A9_RET_NOTE, A9_TAIL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4814))) by (cbn; lia).
    (* snez s8,s5 *)
    zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K. exact K.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K. exact K.
  Qed.

  (** [q9_tail]: + 0x4818: the two locals go out of scope (shadow bytes 22 and 24 := f8) ; j + 0x565c *)
  Lemma q9_tail : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b22 b24 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 22) [C1 b22] -> rw_cells psegs m (SB + 24) [C1 b24] ->
    rng RNG (SB + 22) 1 -> rng RNG (SB + 24) 1 ->
    (forall m', munch [(SB + 22, SB + 23); (SB + 24, SB + 25)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 22) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (SB + 24) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A9_OUT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB MI C22 C24 R22 R24 K. unfold A9_TAIL, A9_OUT in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 22, Z.shiftr FB 3 + SHB + 23);
                            (Z.shiftr FB 3 + SHB + 24, Z.shiftr FB 3 + SHB + 25)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,22(s7) ; sb a0,24(s7) ; j + 0x565c *)
    zstep. zstep. try (rewrite le1_Z; mem_after_store). zstep. try (rewrite le1_Z; mem_after_store). zstep.
    eapply K; eassumption.
  Qed.

  (** [q9_out]: + 0x565c: s4 = the op index again (the frame word 424) ; falls into the shared accounting tail
      + 0x5660 *)
  Lemma q9_out : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (k4 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> rw_cells psegs m (S1 + 424) [C8 k4] -> rng RNG (S1 + 424) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 k4 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_ACCT) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A9_OUT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C424 R424 K. unfold A9_OUT, A9_ACCT in *.
    (* ld s4,424(s1) *)
    zstep. exact K.
  Qed.
End Seg9.
