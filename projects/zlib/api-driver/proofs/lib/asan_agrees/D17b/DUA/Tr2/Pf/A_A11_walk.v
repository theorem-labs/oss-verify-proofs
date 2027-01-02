(*                      (          , row A_A11,             ; api r2         , ASan pin          =                            ,
   lps         ): D17b/DUA/Tr2/Pf/A_A11_walk.v = THE MACHINE SEGMENTS OF ARM 11 (dsl.c OP_DEF_QUERY), inlined in target_run on
   the r2 ASan pin, in the footprint form (evtF over RNG), over      's ASegKitA / ShadowKitA / FpKitA. Symbol plus offset
   only. WALK FIRST (   ): these lemmas name no contract and no callee statement; the arm top (A_A11_proof.v) waits for the
   ASan proof library. ROUTE: the 11-15 D17b/DUA/Sp/A11_segA.v (       , replay-free by grep -c; relabelled base
              relabel/e9): its twelve lemmas q11_s0 .. q11_tail, one for one under their 11-15 names, at the r2
   instructions (arm 11 reach over          's target_run_asan_r2.dis: 128 instructions + 0xbe0 .. + 0x2784, then the
   shared tail D17b/DUA/Tr2/Sp/A_tr_tailA (A_tr_clamp at + 0x5660, to the join + 0x56cc); 3 report stubs).

   r2 vs 11-15: V in s10 (was s11); the shadow base in s6; the locals' pointers come from the frame words 96 / 88 into
   s8 / s5 (were 88 / 80 into a1 / a2); the op index s4 is parked in the frame word 424 AFTER deflatePending (was 496,
   before it); the handle's low byte - 64 goes to the frame word 248 (was 240); the status goes to s8 (was s6); the arm
   leaves through the shared accounting tail target_run+0x5660 (was the clamp). The report stubs are out of line as in
   11-15 (beqz ; j stub ; and x,a,7 ; bge -> __asan_report ; j back), so ASegKitA's rd_slowS walks them.

   THE SEGMENTS (target_run +):
     q11_s0     + 0xbe0: hn := 0 ; a1 = &hn ; a0 = V ; jal want_def                          (ra + 0xbf0)
     q11_r1     + 0xbf0: s2 = s ; a6 = the program's end ; s8 = [S1 + 96] (&pend), s5 = [S1 + 88] (&bits) ;
                         THE FIRST read: a2 = b0 (or 0)                                     -> + 0xc34
     q11_r2     + 0xc34: THE SECOND read: a3 = b1 * 256 (or 0)                              -> + 0x1c44
     q11_r3     + 0x1c44: THE THIRD read: a0 = (b2 mod 16) * 65536 (or 0)                   -> + 0x1c84
     q11_skip   + 0x1c84: the cursor moves one byte when one is left                        -> + 0x1c94
     q11_loc    + 0x1c94: the locals in scope (shadow 26 / 28 := 4) and zeroed ; s == NULL -> s8 = 2, + 0x2778
                         | else + 0x1cac
     q11_loc2   + 0x1cac: s3 = len ; deflatePending(s, &pend, &bits)                         (ra + 0x1cc4)
     q11_pend   + 0x1cc4: 424(s1) := s4 ; s4 = rc ; 248(s1) := the handle's low byte - 64 ; deflateBound(s, len)
                                                                                            (ra + 0x1ce4)
     q11_bound  + 0x1ce4: s2 = the bound ; compressBound(len)                               (ra + 0x1cf0)
     q11_cb     + 0x1cf0: a6 = pend ; a7 = bits ; sp := S1 - 16 ; 0(sp) := rc ; dsl_note    (ra + 0x1d20)
     q11_noted  + 0x1d20: sp := S1 ; s8 = (rc != 0) ; s4 = [S1 + 424]                       -> + 0x2778
     q11_tail   + 0x2778: the locals out of scope (shadow := f8) ; j the accounting tail + 0x5660 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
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

Definition A11_ENTRY : Z := (addr! (AddrA.f_target_run + 0xbe0)).       (** = A_ARM_ENTRY 11 (op-table word 11) *)
Definition A11_RET_WD : Z := (addr! (AddrA.f_target_run + 0xbf0)).      (** ra of [jal want_def] *)
Definition A11_K1 : Z := (addr! (AddrA.f_target_run + 0xc34)).          (** after the first read *)
Definition A11_K2 : Z := (addr! (AddrA.f_target_run + 0x1c44)).         (** after the second read *)
Definition A11_K3 : Z := (addr! (AddrA.f_target_run + 0x1c84)).         (** after the third read *)
Definition A11_LOC : Z := (addr! (AddrA.f_target_run + 0x1c94)).        (** the locals come into scope *)
Definition A11_LOC2 : Z := (addr! (AddrA.f_target_run + 0x1cac)).       (** after the locals' start and the NULL test *)
Definition A11_RET_PEND : Z := (addr! (AddrA.f_target_run + 0x1cc4)).   (** ra of [jal deflatePending] *)
Definition A11_RET_BOUND : Z := (addr! (AddrA.f_target_run + 0x1ce4)).  (** ra of [jal deflateBound] *)
Definition A11_RET_CB : Z := (addr! (AddrA.f_target_run + 0x1cf0)).     (** ra of [jal compressBound] *)
Definition A11_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x1d20)).   (** ra of [jal dsl_note] *)
Definition A11_TAIL : Z := (addr! (AddrA.f_target_run + 0x2778)).       (** the locals go out of scope *)
Definition A11_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).       (** the shared accounting tail *)
Definition A_FMT_def_query11 : Z := AddrA.p_target_run__1d00 + 88.       (** arm 11's note format (auipc at + 0x1d00, + 88) *)

(* the third read's value as the stepper leaves it, `(b << 60 mod 2^64) >> 44` (clang's `sll 60 ; srl 44` for
   `(b & 15) << 16`), put as (b mod 16) * 65536: all 256 bytes decided (the 11-15 text's tactic, unchanged) *)
Ltac nib16_fix b BR :=
  lazymatch goal with
  | |- context [Z.shiftr ?e 44] =>
      let EQ := fresh "EQB" in let bb := fresh "bb" in let Hb := fresh "Hb" in
      assert (EQ : Z.shiftr e 44 = bv_unsigned b mod 16 * 65536)
        by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb);
      rewrite EQ; clear EQ
  end.

Section Seg11.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                 (* target_run's frame base (s1 = sp), V (s10), the fake frame's base *)
  Let SB : Z := Z.shiftr FB 3 + SHB.        (* = shadow_of FB: s7 *)
  Let LP : Z := FB + 208.                   (* &pend: the frame word 96 holds it *)
  Let LBT : Z := FB + 224.                  (* &bits: the frame word 88 holds it *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6; here x<k> is the register at position k *)

  (** [q11_s0]: hn := 0 ; a1 = &hn ; a0 = V ; jal want_def *)
  Lemma q11_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hv : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 568) [C8 hv] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 568) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] -> mem_inv psegs m' -> munch [(S1 + 568, S1 + 576)] m m' ->
       wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A11_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_def) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A11_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC MI S0 S1H RS K. unfold A11_ENTRY, A11_RET_WD in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    eapply K; try eassumption.
  Qed.

  (** [q11_r1]: back from want_def (a0 = pw): s2 = pw ; a0 = pc ; a6 = the program's end ; a2 = 0 ;
      s8 = [S1 + 96] (&pend), s5 = [S1 + 88] (&bits) ; THE FIRST inlined byte read: a2 = the byte (or 0) ; + 0xc34 *)
  Lemma q11_r1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pw l88 l96 : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> vA + 648 <= S1 ->
    rw_cells psegs m (S1 + 88) [C8 l88; C8 l96] -> rng RNG (S1 + 88) 16 ->
    (forall (m' : mem) (y10 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 (wz (u8_val v P)) y13 x14 x15
                                 (wz (mv_frame_end v)) x17
                                 pw x19 x20 l88 (wz SHB) x23 l96 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A11_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A11_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VS C88 R88 K. unfold A11_RET_WD, A11_K1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xbf0))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* mv s2,a0 ; ld a0,16(s10) pc ; ld a6,32(s10) the end ; li a2,0 ; ld s8,96(s1) ; ld s5,88(s1) ; bgeu a0,a6 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a2,0(a0) *)
        zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken *)
      brF_t K2. clear K2.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [q11_r2]: + 0xc34: THE SECOND read: a3 = the byte * 256 (or 0) ; a2, a6, s2, s5, s8 kept ; + 0x1c44 *)
  Lemma q11_r2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 (wz (u8_val v P * 256)) y14 x15
                                 (wz (mv_frame_end v)) x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A11_K2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 (wz (mv_frame_end v)) x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A11_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A11_K1, A11_K2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bltu a0,a6 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a3,0(a0) ; sll a3,a3,0x8 ; j + 0x1c44 *)
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bltu not taken ; j + 0x1c40 ; li a3,0 *)
      brF_f K2. clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [q11_r3]: + 0x1c44: THE THIRD read: a0 = (the byte mod 16) * 65536 (or 0) ; a2, a3, a6, s2, s5, s8 kept ;
      + 0x1c84 *)
  Lemma q11_r3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y14 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_val v P mod 16 * 65536)) x11 x12 x13
                                 y14 y15 (wz (mv_frame_end v)) x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A11_K3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 (wz (mv_frame_end v)) x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A11_K2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A11_K2, A11_K3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a6 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; sll a0,a0,0x3c ; srl a0,a0,0x2c ; j + 0x1c84 *)
        zstep. zstep. zstep. zstep.
        nib16_fix b BR.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep.
        nib16_fix b BR.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; li a0,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 16 * 65536) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [q11_skip]: + 0x1c84: one more byte is skipped when one is left (the cursor moves, nothing is read) ; + 0x1c94 *)
  Lemma q11_skip : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> mem_inv psegs m -> vmc_wf v -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    (forall (m' : mem) (y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> mem_inv psegs m' ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 y14 x15 (wz (mv_frame_end v)) x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A11_LOC) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 (wz (mv_frame_end v)) x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A11_K3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI WF RV FV K. unfold A11_K3, A11_LOC, VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rfe.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a4,16(s10) pc ; bgeu a4,a6 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      (* add a4,a4,1 ; sd a4,16(s10) *)
      zstep. zstep.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EPC1 in K.
      eapply K; [vat_close; exact V| exact MI| exact MU| exact WM].
    - brF_t K2. clear K2.
      assert (EPC : set_pc v (u8_pc v) = v)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia);
            destruct v; reflexivity).
      rewrite EPC in K.
      eapply K; [vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.

  (** [q11_loc]: + 0x1c94 (s8 = &pend, s5 = &bits, s2 = s): the two locals come into scope (shadow bytes 26 and 28
      := 4) and are zeroed ; s == NULL -> s8 = 2, + 0x2778 | else + 0x1cac (A11_LOC2) *)
  Lemma q11_loc : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (b26 b28 : byte) (j1 j2 : list byte) (a0w a2w a3w : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x14 x15 x16 x17 x19 x20 x22 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2 ^ 64 ->
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> FB + 512 <= S1 ->
    (SB + 64 <= S1 \/ S1 + 704 <= SB) ->
    mem_inv psegs m ->
    rw_cells psegs m (SB + 26) [C1 b26] -> rw_cells psegs m (SB + 28) [C1 b28] ->
    rw_cells psegs m LP [CB 4 j1] -> rw_cells psegs m LBT [CB 4 j2] ->
    rng RNG (SB + 26) 1 -> rng RNG (SB + 28) 1 -> rng RNG LP 4 -> rng RNG LBT 4 ->
    (forall m', pv = 0 ->
       munch [(SB + 26, SB + 27); (FB + 208, FB + 212); (SB + 28, SB + 29); (FB + 224, FB + 228)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 26) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (SB + 28) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' LP [C4 (wz 0)] -> rw_cells psegs m' LBT [C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) a0w x11 a2w a3w (wz 4) x15 x16
                                 x17 (wz pv) x19 x20 (wz LBT) x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A11_TAIL) fc None m' (seg_rom psegs))) ->
    (forall m', pv <> 0 ->
       munch [(SB + 26, SB + 27); (FB + 208, FB + 212); (SB + 28, SB + 29); (FB + 224, FB + 228)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 26) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (SB + 28) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' LP [C4 (wz 0)] -> rw_cells psegs m' LBT [C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) a0w x11 a2w a3w (wz 4) x15 x16
                                 x17 (wz pv) x19 x20 (wz LBT) x22 (wz SB) (wz LP) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A11_LOC2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) a0w x11 a2w a3w x14 x15 x16
                              x17 (wz pv) x19 x20 (wz LBT) x22 (wz SB) (wz LP) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A11_LOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR AMB S0 S1H FBS SBS MI C26 C28 CP CB' R26 R28 RP RB KN KC.
    unfold A11_LOC, A11_LOC2, A11_TAIL in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB LP LBT.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 26, Z.shiftr FB 3 + SHB + 27); (FB + 208, FB + 212);
                            (Z.shiftr FB 3 + SHB + 28, Z.shiftr FB 3 + SHB + 29); (FB + 224, FB + 228)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a4,4 ; sb a4,26(s7) ; sw zero,0(s8) ; sb a4,28(s7) ; sw zero,0(s5) ; beqz s2 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_t0 B0'.
      (* li s8,2 (+ 0x2774), then + 0x2778 *)
      zstep.
      eapply KN; [reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
    - brF_f B0'. try clear B0'.
      eapply KC; [exact P1| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** [q11_loc2]: + 0x1cac (a stream): a2 = b0 | b1 * 256, s3 = len ; deflatePending(s, &pend, &bits) *)
  Lemma q11_loc2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv v3 v7 v0 : Z)
      (lpw lbw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= v3 < 2 ^ 16 -> 0 <= v7 < 256 -> 0 <= v0 < 2 ^ 20 ->
    evtF psegs RNG Q (MS (mkR (wz A11_RET_PEND) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) lpw lbw
                              (wz v3) x14 x15 x16 x17
                              (wz pv) (wz (Z.lor (Z.lor v3 v7) v0)) x20 lbw x22 x23 lpw x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrA.f_deflatePending) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz v0) x11 (wz v7) (wz v3) x14 x15 x16 x17
                              (wz pv) x19 x20 lbw x22 x23 lpw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A11_LOC2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V3R V7R V0R K. unfold A11_LOC2, A11_RET_PEND in *.
    (* or a2,a3,a2 ; or s3,a2,a0 ; mv a0,s2 ; mv a1,s8 ; mv a2,s5 ; jal deflatePending *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(Z.mod_small v3) by lia. rewrite ?(Z.mod_small v7) by lia. rewrite ?(Z.mod_small v0) by lia.
    exact K.
  Qed.

  (** [q11_pend]: back from deflatePending (a0 = rc): 424(s1) := s4 (the op index) ; s4 = rc ; 248(s1) := the
      handle's low byte - 64 ; deflateBound(s, len) *)
  Lemma q11_pend : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv hn : Z) (rcw lenw k4 w248 w424 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= hn < 2 ^ 64 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    rw_cells psegs m (S1 + 424) [C8 w424] ->
    rng RNG (S1 + 568) 8 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 + 424) 8 ->
    (forall m', munch [(S1 + 424, S1 + 432); (S1 + 248, S1 + 256)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 424) [C8 k4] -> rw_cells psegs m' (S1 + 248) [C8 (wz (DslZlib.WB_OF hn))] ->
       evtF psegs RNG Q (MS (mkR (wz A11_RET_BOUND) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) lenw x12 x13 x14 x15 x16
                                 x17 (wz pv) lenw rcw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflateBound) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              (wz pv) lenw k4 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A11_RET_PEND)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH HR MI C568 C248 C424 R568 R248 R424 K. unfold A11_RET_PEND, A11_RET_BOUND in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1cc4))) by (cbn; lia).
    pose proof (c8_split1A psegs m (S1 + 568) _ C568) as NB. rewrite Z_to_bv_unsigned in NB. clear C568.
    pose proof (munch_refl [(S1 + 424, S1 + 432); (S1 + 248, S1 + 256)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd s4,424(s1) ; mv s4,a0 ; lbu a0,568(s1) ; add a0,a0,-64 ; sd a0,248(s1) ; mv a0,s2 ; mv a1,s3 ; jal deflateBound *)
    zstep. zstep. zstep. zstep. rewrite ?(wb_of_byteA hn HR). zstep. zstep. zstep. zstep.
    rewrite ?(wb_of_byteA hn HR) in *.
    eapply K; eassumption.
  Qed.

  (** [q11_bound]: back from deflateBound (a0 = the bound): s2 = it ; compressBound(len) *)
  Lemma q11_bound : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (bw lenw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A11_RET_CB) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) lenw x11 x12 x13 x14 x15 x16 x17
                              bw lenw x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_compressBound) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) bw x11 x12 x13 x14 x15 x16 x17
                              x18 lenw x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A11_RET_BOUND)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A11_RET_BOUND, A11_RET_CB in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1ce4))) by (cbn; lia).
    (* mv s2,a0 ; mv a0,s3 ; jal compressBound *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [q11_cb]: back from compressBound (a0 = cb): a6 = pend ; a7 = bits ; a5 = cb ; sp := S1 - 16 ; 0(sp) := rc ;
      dsl_note(V, fmt, wb, len, bound, cb, pend, bits, rc) *)
  Lemma q11_cb : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pend bits : Z)
      (cbw bw lenw rcw wbw : word) (k0 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> 0 <= S1 - 16 -> S1 + 704 <= 2 ^ 47 -> FB + 512 <= S1 - 16 ->
    0 <= pend < 2 ^ 32 -> -2 ^ 31 <= bits < 2 ^ 31 -> mem_inv psegs m ->
    rw_cells psegs m LP [C4 (wz pend)] -> rw_cells psegs m LBT [C4 (wz bits)] ->
    rw_cells psegs m (S1 + 248) [C8 wbw] ->
    rw_cells psegs m (S1 - 16) [CB 8 k0] ->
    rng RNG LP 4 -> rng RNG LBT 4 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 - 16) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall m', munch [(S1 - 16, S1 - 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 - 16) [C8 rcw] ->
       evtF psegs RNG Q (MS (mkR (wz A11_RET_NOTE) (wz (S1 - 16)) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA)
                                 (wz A_FMT_def_query11) wbw lenw bw cbw (sx32 (wz pend)) (wz bits)
                                 bw lenw rcw (wz LBT) x22 x23 (wz LP) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) cbw x11 x12 x13 x14 x15 x16 x17
                              bw lenw rcw (wz LBT) x22 x23 (wz LP) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A11_RET_CB)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB S0 SH FBS PR BR MI CP CB' C248 CS RP RB R248 RS RIMG K.
    unfold A11_RET_CB, A11_RET_NOTE, A_FMT_def_query11 in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst LP LBT.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1cf0))) by (cbn; lia).
    pose proof (munch_refl [(S1 - 16, S1 - 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* lw a6,0(s8) ; lw a7,0(s5) ; mv a5,a0 ; add sp,sp,-16 *)
    zstep. zstep. rewrite (sx32_small bits) by lia. zstep. zstep.
    replace (S1 + -16) with (S1 - 16) by lia.
    (* auipc a0 ; add a1,a0,88 ; sd s4,0(sp) ; mv a0,s10 ; ld a2,248(s1) ; mv a3,s3 ; mv a4,s2 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [q11_noted]: back from the note (sp = S1 - 16 ; s4 = rc): sp := S1 ; s8 = (rc != 0) ; s4 = [S1 + 424] (the op
      index) ; + 0x2778 *)
  Lemma q11_noted : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (k4 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2 ^ 31 <= r < 2 ^ 31 -> 0 <= S1 - 16 -> S1 + 704 <= 2 ^ 47 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 424) [C8 k4] -> rng RNG (S1 + 424) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 k4 x21 x22 x23 (wz (if r =? 0 then 0 else 1)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A11_TAIL) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz (S1 - 16)) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz r) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A11_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 SH MI C424 R424 K. unfold A11_RET_NOTE, A11_TAIL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1d20))) by (cbn; lia).
    (* add sp,sp,16 ; snez s8,s4 ; ld s4,424(s1) ; j + 0x2778 *)
    zstep. try (replace (S1 - 16 + 16) with S1 by lia). zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K. zstep. zstep. exact K.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K. zstep. zstep. exact K.
  Qed.

  (** [q11_tail]: + 0x2778: the two locals go out of scope (shadow bytes 26 and 28 := f8) ; j the accounting tail *)
  Lemma q11_tail : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b26 b28 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 26) [C1 b26] -> rw_cells psegs m (SB + 28) [C1 b28] ->
    rng RNG (SB + 26) 1 -> rng RNG (SB + 28) 1 ->
    (forall m', munch [(SB + 26, SB + 27); (SB + 28, SB + 29)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 26) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (SB + 28) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A11_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A11_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB MI C26 C28 R26 R28 K. unfold A11_TAIL, A11_EXIT in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 26, Z.shiftr FB 3 + SHB + 27);
                            (Z.shiftr FB 3 + SHB + 28, Z.shiftr FB 3 + SHB + 29)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,26(s7) ; sb a0,28(s7) ; j + 0x5660 *)
    zstep. zstep. try (rewrite le1_Z; mem_after_store). zstep. try (rewrite le1_Z; mem_after_store). zstep.
    eapply K; eassumption.
  Qed.
End Seg11.
