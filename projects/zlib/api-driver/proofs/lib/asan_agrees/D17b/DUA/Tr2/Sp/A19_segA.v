(*                      (   ,     ; claim A_A19): the r2 ASan machine segments of arm 19 (dsl.c OP_INF_PRIME), INLINED in
   target_run of the r2 ASan pin          (api r2         ), D17b/DUA/Tr2/Sp/A19_segA.v. Port of the 11-15        
   D17b/DUA/Sp/A19_segA.v (relabel base                      , replay-free): the SAME lemma names, steps and kit tactics
   (         's ASegKitA: the reads work by step counts and find their hypotheses by type), the r2 facts read from the pin
   (                                 ; plan                   ):
   - registers (ASpInv.lregsA): V in s10 (x26; 11-15 s11), the shadow base in s6 (x22; 11-15 s8), sp = s1 = S1;
   - offsets: entry +0x1814; want_inf ra +0x1820; the three reads +0x1820 / +0x26b4 / +0x26ec (slow paths +0x5914 /
     +0x5a04 / +0x5a10, reports +0x6590 / +0x65f8 / +0x6600); inflatePrime ra +0x2740; dsl_note ra +0x2764; the NULL-stream
     tail entry +0x2ba0; the calls' tail entry +0x566c;
   - 11-15's a19A_s2c0 (the op index parked at 496(s1)) has no r2 counterpart: r2 keeps the op index in s5 across the note
     (mv s5,s4 at +0x2740, mv s4,s5 at +0x2768), and the third read's pc load is the first step of a19A_s2c;
   - the exit a19A_s4: snez s8,s4 ; mv s4,s5 ; ld s6,456(s1) (the shadow base back) ; j +0x566c;
   - the note format: auipc at +0x2748 (AddrA.p_target_run__2748) - 1968 = AddrA.d___str__60, bytes checked against the
     pin ("inf_prime bits=%d val=%d rc=%d\n";                  ).
   NOT IN THIS TEXT: the two shared tails (+0x2ba0 .., +0x566c .. the join +0x56cc). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A19_ENTRY     : Z := (addr! (AddrA.f_target_run + 0x1814)).   (** op-table word 19 (AddrA.a_target_run_6) *)
Definition A19_RET_WI    : Z := (addr! (AddrA.f_target_run + 0x1820)).   (** ra of [jal want_inf] *)
Definition A19_K1        : Z := (addr! (AddrA.f_target_run + 0x26b4)).   (** after the first inlined byte read *)
Definition A19_K2        : Z := (addr! (AddrA.f_target_run + 0x26ec)).   (** after the second *)
Definition A19_RET_PRIME : Z := (addr! (AddrA.f_target_run + 0x2740)).   (** ra of [jal inflatePrime] *)
Definition A19_RET_NOTE  : Z := (addr! (AddrA.f_target_run + 0x2764)).   (** ra of [jal dsl_note] *)
Definition A19_SKIP      : Z := (addr! (AddrA.f_target_run + 0x2ba0)).   (** the tail entry of the NULL-stream path *)
Definition A19_OUT       : Z := (addr! (AddrA.f_target_run + 0x566c)).   (** the tail entry of the path through the calls *)
Definition A19_FMT       : Z := AddrA.d___str__60.                       (** arm 19's note format *)

Section Seg19.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 ; s6 = x22 (shadow base), s10 = x26 (V) *)

  (** [a19A_s1]: a0 = V ; a1 = NULL ; jal want_inf *)
  Lemma a19A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A19_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15
                              x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_inf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A19_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A19_ENTRY, A19_RET_WI in *.
    (* mv a0,s10 ; li a1,0 ; jal want_inf *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a19A_s2a]: back from want_inf (a0 = pw, kept): the FIRST inlined byte read: s2 = (the byte % 19) - 1
      (clang's mul 27 ; srl 9 ; mul 19 ; subw ; zext.b ; add - 1), or - 1 when the program is exhausted (+0x26b0);
      a2 = the program's end ; + 0x26b4 *)
  Lemma a19A_s2a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pw : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y13 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw y11 (wz (mv_frame_end v)) y13 y14 x15 x16 x17
                                 (wz (u8_val v P mod 19 - 1)) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A19_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A19_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A19_RET_WI, A19_K1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1820))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; ld a2,32(s10) the end ; bgeu a1,a2 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a1 ; li a3,27 ; mul ; srl 9 ; li a4,19 ; mul ; subw ; zext.b s2 ; add s2,s2,-1 ; j + 0x26b4 *)
        do 10 zstep.
        modk_fixS b BR 19.
        try (replace (bv_unsigned b mod 19 + -1) with (bv_unsigned b mod 19 - 1) by lia).
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        do 10 zstep.
        modk_fixS b BR 19.
        try (replace (bv_unsigned b mod 19 + -1) with (bv_unsigned b mod 19 - 1) by lia).
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken to + 0x26b0 ; li s2,-1 ; falls into + 0x26b4 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 19 - 1) with (-1) in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a19A_s2b]: + 0x26b4: the SECOND read: a3 = the byte, or 0 (+0x26e8) ; a0, a2, s2 kept ; + 0x26ec *)
  Lemma a19A_s2b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pw : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw y11 (wz (mv_frame_end v)) (wz (u8_val v P)) y14
                                 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A19_K2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw x11 (wz (mv_frame_end v)) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A19_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A19_K1, A19_K2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; bgeu a1,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a3,0(a1) ; j + 0x26ec *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken to + 0x26e8 ; li a3,0 ; falls into + 0x26ec *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a19A_s2c]: + 0x26ec: the THIRD read (a1 = the byte << 8, or 0 at + 0x2728) ; pv = 0 -> the tail entry + 0x2ba0 ;
      else (+ 0x2730) s3 = the 16-bit value (this byte high, b0 low) ; inflatePrime(s, s2, s3). r2: the pc load
      `ld a1,16(s10)` is this segment's first step (11-15 had it in a19A_s2c0, which r2 does not have) *)
  Lemma a19A_s2c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv b0 : Z)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= pv < 2^64 -> 0 <= b0 < 256 ->
    (forall (m' : mem) (y11 y12 y14 : word), pv = 0 ->
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) y11 y12 (wz b0) y14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A19_SKIP) fc None m' (seg_rom psegs))) ->
    (forall (m' : mem) (y14 : word), pv <> 0 ->
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A19_RET_PRIME) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x18
                                 (wz (u8_val v P * 256 + b0)) (wz b0) y14 x15 x16 x17
                                 x18 (wz (u8_val v P * 256 + b0)) x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflatePrime) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 (wz (mv_frame_end v))
                              (wz b0) x14
                              x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A19_K2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS PVR B0R KS KC.
    unfold A19_K2, A19_SKIP, A19_RET_PRIME in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) pc ; bgeu a1,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P KS. rd_rwS v P KC.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a1 ; sll a1,a1,8 ; bnez a0 *)
        zstep. zstep. zstep.
        destruct (Z.eq_dec pv 0) as [PZ|PN].
        * subst pv. brF_f B0. try clear B0.
          (* j + 0x2ba0 *)
          zstep.
          eapply KS; [reflexivity| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * brF_t B0. try clear B0.
          (* or s3,a1,a3 ; mv a1,s2 ; mv a2,s3 ; jal inflatePrime *)
          zstep. zstep. zstep. zstep.
          rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
          rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
          rewrite (lor_shl8S (bv_unsigned b) b0) by lia.
          eapply KC; [exact PN| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        destruct (Z.eq_dec pv 0) as [PZ|PN].
        * subst pv. brF_f B0. try clear B0.
          zstep.
          eapply KS; [reflexivity| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * brF_t B0. try clear B0.
          zstep. zstep. zstep. zstep.
          rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
          rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
          rewrite (lor_shl8S (bv_unsigned b) b0) by lia.
          eapply KC; [exact PN| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken to + 0x2728 ; li a1,0 ; beqz a0 *)
      brF_t K2. clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P KS. rd_rwS v P KC. change (0 * 256 + b0) with b0 in KC.
      destruct (Z.eq_dec pv 0) as [PZ|PN].
      + subst pv. brF_t0 B0.
        eapply KS; [reflexivity| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + brF_f B0. try clear B0.
        (* or s3,a1,a3 ; mv a1,s2 ; mv a2,s3 ; jal inflatePrime *)
        zstep. zstep. zstep. zstep.
        try (change (Z.lor 0 b0) with b0).
        eapply KC; [exact PN| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a19A_s3]: back from inflatePrime (a0 = rc): s5 = s4 (the op index kept) ; s4 = rc ;
      dsl_note(V, .str.60, s2, s3, rc) *)
  Lemma a19A_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw bw vw k4 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A19_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A19_FMT) bw vw rcw
                              x15 x16 x17 bw vw rcw k4 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              bw vw k4 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A19_RET_PRIME)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A19_RET_PRIME, A19_RET_NOTE, A19_FMT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x2740))) by (cbn; lia).
    (* mv s5,s4 ; mv s4,a0 ; auipc a0 ; add a1,a0,-1968 (.str.60) ; mv a0,s10 ; mv a2,s2 ; mv a3,s3 ; mv a4,s4 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a19A_s4]: back from the note (rc in s4, the op index in s5): s8 = (rc != 0) ; s4 = s5 ; s6 = [S1 + 456] (the
      shadow base back) ; j the tail entry + 0x566c *)
  Lemma a19A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (shw k5 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 456) [C8 shw] -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 k5 k5 shw x23 (wz (if r =? 0 then 0 else 1)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A19_OUT) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz r) k5 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A19_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 SH C456 R456 K. unfold A19_RET_NOTE, A19_OUT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x2764))) by (cbn; lia).
    (* snez s8,s4 *)
    zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
      (* mv s4,s5 ; ld s6,456(s1) ; j + 0x566c *)
      zstep. zstep. zstep. exact K.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep. zstep. zstep. exact K.
  Qed.
End Seg19.
