(*                      (          , row A_A02,             ; api r2         , ASan pin          =                            ,
   lps         ): D17b/DUA/Tr2/Pf/A_A02_walk.v = THE MACHINE SEGMENTS OF ARM 2 (dsl.c OP_UNCOMPRESS), inlined in target_run
   on the r2 ASan pin, in the footprint form (evtF over RNG). Symbol plus offset only. WALK FIRST (   ): these lemmas name no
   contract and no callee statement; the arm top (A_A02_proof.v) waits for the ASan proof library.
   ROUTE: the 11-15 D17b/DUA/Sp/A2_segA.v and A2_seg2A.v (       ;            relabel/e9 bases, replay-free by grep -c):
   their lemmas one for one under their 11-15 names, in A2_seg2A's cut (a2A_d0 / a2A_d1 in place of A2_segA's a2A_d, which
   A2_seg2A says no caller can use), at the r2 instructions (                          +                     over the pin's
   target_run: 140 instructions from + 0xf50 to the shared tail + 0x5660, three shadow-check slow paths + 0x5bc0, + 0x5c08,
   + 0x5e04, each one bge to an __asan_report stub, shown not taken by ASegKitA's rd_slowS):
     a2A_s0    + 0xf50   the two shadow bytes := 0 ; sc_in, sc_out non-NULL (else + 0x4058, s8 = 2) ;
                         stage_bytes(V, sc_in, 8192, K_ZBUF)                                          (ra + 0xf8c)
     a2A_b     + 0xf8c   back from stage_bytes: s2 = n ; the inlined dsl_u16's first byte (a2 = the byte, or 0) ;
                         a5 = [S1 + 72] = &sourceLen                                                   -> + 0x2cd8
     a2A_c     + 0x2cd8  the inlined dsl_u16's second byte: a0 = the byte << 8, or 0                   -> + 0x2d14
     a2A_j     + 0x2d14  u = hi << 8 | lo ; dlen = u mod 16385 ; destLen := dlen ; sourceLen := n      -> + 0x2d50
     a2A_f     + 0x2d50  THE FILL of the inlined dsl_flag (count 0: one byte read, or 0, becomes 8 bits) -> + 0x3f8c
     a2A_d0    + 0x3f8c  sd s4,424(s1): the op index parked in the frame's scratch word 424                -> + 0x3f90
     a2A_d1    + 0x3f90  THE TAKE of the flag ; the arguments ; flag clear: jal uncompress (ra + 0x3fd0) ;
                         flag set: jal uncompress2 (ra + 0x3fe4)
     a2A_r0    + 0x3fd0  back from uncompress: j + 0x3fe4
     a2A_join  + 0x3fe4  s3 = rc ; dsl_note(V, AddrA.d___str__41, flag, n, the sourceLen cell, rc)          (ra + 0x4008)
     a2A_n     + 0x4008  rc = 0 and dlen <= 16384 -> dsl_report(V, AddrA.d___str__39, 0, sc_out, dlen)  (ra + 0x4038)
                         | else + 0x4050
     a2A_r     + 0x4038  back from the report: keep(V, K_RAW, sc_out, dlen)                             (ra + 0x4050)
     a2A_x     + 0x4050  s8 = (rc != 0) ; s4 = [S1 + 424] (the op index back) ; then a2A_skip
     a2A_skip  + 0x4058  the two shadow bytes := 0xf8 ; j the shared tail + 0x5660 (A_tr_tailA's clamp entry)
   WHAT DIFFERS FROM THE 11-15 ARM (the code is the same instruction for instruction, ArmStmtA.aflo_cells / ASpInv.lregsA):
   V in s10 (11-15: s11); the shadow base SHB in s6 (11-15: s8); the arm's rc in s8 (11-15: s6); the op index is s4, parked
   in the frame's slot 424 (11-15: s5 in slot 496); &sourceLen = FB + 96 in slot 72 (11-15: 64); &destLen = FB + 64 in slot
   104 (the same); sc_in = [[S1 + 488] + 4] (slot 488 holds AddrA.p_target_run__514 = ASpFrame.A_SCI_BASE; 11-15:
   [[S1 + 464] - 2020]) and sc_out = [[S1 + 472] + 28] (slot 472 holds AddrA.p_target_run__51c = A_SCO_BASE; 11-15:
   [[S1 + 448] - 1996]); the note's format and the report's label are AddrA.d___str__41 and d___str__39 (the auipc pairs at
   + 0x3fec / + 0x3ff0 and + 0x4024 / + 0x4028, named by value with                              ); the exit is the shared
   tail + 0x5660 (11-15: + 0x58e8). Kits as in 11-15, from        ASegKitA (frameA_facts, snez_int_nzA, lor_shl8S, brF_t0,
   rd_preS .. rd_rwS), ShadowKitA (le1_Z), A_inlrdV (flag_fill_vmc, flag_take_vmc), H_flagP (u8_*, flag_ok, srliw1_small;
   the 11-15 D17b/DU/Sp U_u8 H_flag), FpKitA. NOTHING NEW: no helper lemma, no definition but the pc and address names. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* image-free: u8_* / flag_ok / srliw1_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_inlrdV.   (* the flag's two VM records *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A2_ENTRY : Z := (addr! (AddrA.f_target_run + 0xf50)).       (** = ArmStmtA.A_ARM_ENTRY 2 *)
Definition A2_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0xf8c)).   (** ra of [jal stage_bytes] *)
Definition A2_U1 : Z := (addr! (AddrA.f_target_run + 0x2cd8)).         (** the inlined dsl_u16's second byte *)
Definition A2_J : Z := (addr! (AddrA.f_target_run + 0x2d14)).          (** the two bytes joined *)
Definition A2_FL : Z := (addr! (AddrA.f_target_run + 0x2d50)).         (** the inlined dsl_flag's count test *)
Definition A2_D : Z := (addr! (AddrA.f_target_run + 0x3f8c)).          (** the op index parked *)
Definition A2_D1 : Z := (addr! (AddrA.f_target_run + 0x3f90)).         (** the flag's take and the calls *)
Definition A2_RET_U : Z := (addr! (AddrA.f_target_run + 0x3fd0)).      (** ra of [jal uncompress] *)
Definition A2_JOIN : Z := (addr! (AddrA.f_target_run + 0x3fe4)).       (** ra of [jal uncompress2]; the join *)
Definition A2_RET_N : Z := (addr! (AddrA.f_target_run + 0x4008)).      (** ra of [jal dsl_note] *)
Definition A2_RET_REP : Z := (addr! (AddrA.f_target_run + 0x4038)).    (** ra of [jal dsl_report] *)
Definition A2_X : Z := (addr! (AddrA.f_target_run + 0x4050)).          (** ra of [jal keep]; the failure branches' join *)
Definition A2_SKIP : Z := (addr! (AddrA.f_target_run + 0x4058)).       (** the poison and the exit *)
Definition A2_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).       (** the shared tail's clamp entry (A_tr_tailA) *)
Definition A2_P514 : Z := AddrA.p_target_run__514.                     (** the frame's slot 488: sc_in = [it + 4] *)
Definition A2_P51C : Z := AddrA.p_target_run__51c.                     (** the frame's slot 472: sc_out = [it + 28] *)
Definition A2_FMT_nA : Z := AddrA.d___str__41.                         (** the note's format *)
Definition A2_STR_oA : Z := AddrA.d___str__39.                         (** the report's label *)

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                 (* target_run's frame base, V, the fake frame's base *)
  Let SB : Z := Z.shiftr FB 3 + SHB.        (* s7: the fake frame's shadow *)

  (* the register file (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6): sp = s1 = S1, s6 = SHB,
     s7 = SB, s10 = V where a segment needs them *)

  (** [a2A_s0] + 0xf50: sb zero,8(s7) ; sb zero,12(s7) ; ld a0,488(s1) ; ld a1,4(a0) (sc_in) ; li s8,2 ; bnez a1 (else
      j + 0x4058) ; ld a0,472(s1) ; ld a0,28(a0) (sc_out) ; bnez a0 (else j + 0x4058) ; lui a2,2 ; li a3,2 ; mv a0,s10 ;
      jal stage_bytes. A NULL scratch jumps to + 0x4058 with s8 = 2 *)
  Lemma a2A_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (sin sout : Z) (b8 b12 : byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (SB + 13 <= S1 \/ S1 + 704 <= SB + 8) ->
    mem_inv psegs m -> 0 <= sin < 2 ^ 64 -> 0 <= sout < 2 ^ 64 ->
    rw_cells psegs m (S1 + 488) [C8 (wz A2_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A2_P51C)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz sin)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rw_cells psegs m (SB + 8) [C1 b8] -> rw_cells psegs m (SB + 12) [C1 b12] ->
    rng RNG (S1 + 488) 8 -> rng RNG (S1 + 472) 8 ->
    rng RNG AddrA.d_sc_in 8 -> rng RNG AddrA.d_sc_out 8 -> rng RNG (SB + 8) 1 -> rng RNG (SB + 12) 1 ->
    (forall m', munch [(SB + 8, SB + 9); (SB + 12, SB + 13)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 8) [C1 (Z_to_bv 8 0)] -> rw_cells psegs m' (SB + 12) [C1 (Z_to_bv 8 0)] ->
       (sin <> 0 -> sout <> 0 ->
          evtF psegs RNG Q (MS (mkR (wz A2_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz sin) (wz 8192)
                                    (wz 2) x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) (wz SB) (wz 2) x25 (wz vA)
                                    x27 x28 x29 x30 x31)
                               F (wz AddrA.f_stage_bytes) fc None m' (seg_rom psegs)))
       /\ ((sin = 0 \/ sout = 0) -> forall y10 y11 : word,
          evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                    x18 x19 x20 x21 (wz SHB) (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                               F (wz A2_SKIP) fc None m' (seg_rom psegs)))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB S0 S1H SEPS MI SR OR C488 C472 CI CO C8 C12 R488 R472 RI RO R8 R12 K.
    unfold A2_ENTRY, A2_RET_STAGE, A2_SKIP, A2_P514, A2_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 8, Z.shiftr FB 3 + SHB + 9);
                            (Z.shiftr FB 3 + SHB + 12, Z.shiftr FB 3 + SHB + 13)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sb zero,8(s7) ; sb zero,12(s7) *)
    zstep. zstep.
    (* ld a0,488(s1) ; ld a1,4(a0) ; li s8,2 ; bnez a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec sin 0) as [SI0|SI1].
    - subst sin. first [brF_f Br; try clear Br| if_false].
      (* j + 0x4058 *)
      zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        lazymatch goal with Hm : munch _ m mc |- _ =>
          lazymatch goal with Hw : wmono _ m mc |- _ =>
            lazymatch goal with Hi : mem_inv _ mc |- _ =>
              refine (proj2 (K mc Hm Hw Hi _ _) (or_introl eq_refl) _ _); assumption
            end end end end.
    - first [brF_t Br; try clear Br| if_true].
      (* ld a0,472(s1) ; ld a0,28(a0) ; bnez a0 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec sout 0) as [SO0|SO1].
      + subst sout. first [brF_f Br; try clear Br| if_false].
        (* j + 0x4058 *)
        zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
          lazymatch goal with Hm : munch _ m mc |- _ =>
            lazymatch goal with Hw : wmono _ m mc |- _ =>
              lazymatch goal with Hi : mem_inv _ mc |- _ =>
                refine (proj2 (K mc Hm Hw Hi _ _) (or_intror eq_refl) _ _); assumption
              end end end end.
      + first [brF_t Br; try clear Br| if_true].
        (* lui a2,2 ; li a3,2 ; mv a0,s10 ; jal stage_bytes *)
        zstep. zstep. zstep. zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
          lazymatch goal with Hm : munch _ m mc |- _ =>
            lazymatch goal with Hw : wmono _ m mc |- _ =>
              lazymatch goal with Hi : mem_inv _ mc |- _ =>
                refine (proj1 (K mc Hm Hw Hi _ _) SI1 SO1); assumption
              end end end end.
  Qed.

  (** [a2A_b] + 0xf8c, back from stage_bytes (a0 = n): ld a2,16(s10) pc ; ld a1,32(s10) frame_end ; mv s2,a0 ;
      bltu a2,a1 ; the read (its lb, then ld a5,72(s1), then the beqz; the slow path + 0x5bc0) ; lbu a2,0(a0) ;
      j + 0x2cd8. Exhausted: j + 0x2cd0 ; li a2,0 ; ld a5,72(s1) *)
  Lemma a2A_b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte) (nw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 72) [C8 (wz (FB + 96))] -> rng RNG (S1 + 72) 8 ->
    (forall (m' : mem) (y10 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       rw_cells psegs m' (S1 + 72) [C8 (wz (FB + 96))] ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) (wz (u8_val v P)) y13
                                 x14 (wz (FB + 96)) x16 x17
                                 nw x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A2_U1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A2_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 S1H VFR C72 R72 K.
    unfold A2_RET_STAGE, A2_U1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xf8c))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a2,16(s10) pc ; ld a1,32(s10) frame_end ; mv s2,a0 ; bltu a2,a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t BB. try clear BB.
      rd_hitS v P. rd_rwS v P K.
      (* ld a5,72(s1) *)
      zstep.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a2,0(a0) ; j + 0x2cd8 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| eassumption| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| eassumption| exact MU| exact WM].
    - (* the frame is exhausted: bltu not taken ; j + 0x2cd0 ; li a2,0 ; ld a5,72(s1) *)
      brF_f BB. try clear BB. zstep. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| eassumption| exact MU| exact WM].
  Qed.

  (** [a2A_c] + 0x2cd8 (a1 = frame_end, a2 = the low byte, kept): ld a0,16(s10) pc ; bgeu a0,a1 ; the read (slow path
      + 0x5c08) ; lbu a0,0(a0) ; slli a0,a0,8 ; j + 0x2d14. Exhausted: + 0x2d10 li a0,0 *)
  Lemma a2A_c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y13 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_val v P * 256)) (wz (mv_frame_end v)) x12 y13
                                 y14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A2_J) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_U1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A2_U1, A2_J in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f BB. try clear BB.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; slli a0,a0,8 ; j + 0x2d14 *)
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a0,0 *)
      brF_t BB. try clear BB. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a2A_j] + 0x2d14 (a0 = hi << 8, a2 = lo, a5 = &sourceLen, s2 = n): or a0,a0,a2 ; clang's u mod 0x4001 (lui ;
      slli 48 ; slli 4 ; mulhu ; srli 30 ; slli 14 ; or ; lui ; addiw ; sub ; and) ; ld a2,104(s1) (&destLen) ;
      sd a0,0(a2) ; sd s2,0(a5) *)
  Lemma a2A_j : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hi lo : Z) (nw : word)
      (j64 j96 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= hi < 256 -> 0 <= lo < 256 -> mem_inv psegs m -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 104) [C8 (wz (FB + 64))] ->
    rw_cells psegs m (FB + 64) [CB 8 j64] -> rw_cells psegs m (FB + 96) [CB 8 j96] ->
    rng RNG (S1 + 104) 8 -> rng RNG (FB + 64) 8 -> rng RNG (FB + 96) 8 ->
    (forall (m' : mem) (y10 y12 y13 : word),
       munch [(FB + 64, FB + 72); (FB + 96, FB + 104)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (FB + 64) [C8 (wz ((hi * 256 + lo) mod 16385))] -> rw_cells psegs m' (FB + 96) [C8 nw] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 y12 y13
                                 x14 (wz (FB + 96)) x16 x17
                                 nw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A2_FL) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (hi * 256)) x11 (wz lo) x13
                              x14 (wz (FB + 96)) x16 x17
                              nw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_J) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros HR LR MI AMB S0 S1H C104 C64 C96 R104 R64 R96 K. unfold A2_J, A2_FL in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _).
    pose proof (munch_refl [(FB + 64, FB + 72); (FB + 96, FB + 104)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* or a0,a0,a2 *)
    zstep. rewrite (lor_shl8S hi lo) by lia.
    remember (hi * 256 + lo) as u eqn:EU.
    assert (UR : 0 <= u < 2 ^ 16) by lia.
    (* lui ; slli 48 ; slli 4 ; mulhu ; srli 30 ; slli 14 ; or ; lui ; addiw ; sub ; and: a0 = u mod 0x4001 *)
    do 11 zstep.
    (* the lui gives 65533 * 2^16, so the mulhu leaves u * 65533 exactly, and 65533 * 16385 = 2^30 + 16381 *)
    lazymatch goal with |- context [Z_to_bv 64 (Z.land ?e 65535)] =>
      let g := eval pattern u in (Z.land e 65535) in
      lazymatch g with ?h u =>
        assert (HM : h u = u mod 16385);
        [ cbv beta; clear - UR;
          rewrite (Z.shiftl_mul_pow2 u 48) by lia;
          rewrite (Z.mod_small (u * 2 ^ 48)) by lia;
          replace (u * 2 ^ 48 * 4294770688) with (u * 65533 * 2 ^ 64) by lia;
          rewrite (Z.shiftr_div_pow2 _ 64) by lia; rewrite Z.div_mul by lia;
          rewrite (Z.mod_small (u * 65533)) by lia;
          rewrite (Z.shiftr_div_pow2 _ 30) by lia;
          replace (u * 65533 / 2 ^ 30) with (u / 16385)
            by (apply Z.div_unique with (r := u * 65533 - 2 ^ 30 * (u / 16385)); [left; Z.div_mod_to_equations; lia | lia]);
          pose proof (Z_div_mod_eq_full u 16385) as DM;
          pose proof (Z.mod_pos_bound u 16385 ltac:(lia)) as MB;
          revert DM MB; generalize (u / 16385) (u mod 16385); intros k r DM MB;
          assert (KC : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia;
          destruct KC as [-> | [-> | [-> | ->]]];
          [ replace (Z.lor (Z.shiftl 0 14 mod 18446744073709551616) 0) with 0 by reflexivity
          | replace (Z.lor (Z.shiftl 1 14 mod 18446744073709551616) 1) with 16385 by reflexivity
          | replace (Z.lor (Z.shiftl 2 14 mod 18446744073709551616) 2) with 32770 by reflexivity
          | replace (Z.lor (Z.shiftl 3 14 mod 18446744073709551616) 3) with 49155 by reflexivity ];
          (rewrite Z.mod_small by lia; change 65535 with (Z.ones 16); rewrite Z.land_ones by lia;
           rewrite Z.mod_small by lia; lia)
        | cbv beta in HM; rewrite HM; clear HM ]
      end
    end.
    (* ld a2,104(s1) ; sd a0,0(a2) ; sd s2,0(a5) *)
    zstep. zstep. zstep.
    subst u. eapply K; eassumption.
  Qed.

  (** [a2A_f] + 0x2d50 (a1 = frame_end): lw a0,580(s10) the count ; beqz a0 -> the refill: ld a0,16(s10) pc ;
      bltu a0,a1 ; the read (slow path + 0x5e04) ; lbu a0,0(a0) ; j + 0x3f80 ; li a1,8 ; sw a0,576(s10) ;
      sw a1,580(s10). Exhausted: j + 0x3f7c ; li a0,0 ; the same three. Bits pending: j + 0x3f8c *)
  Lemma a2A_f : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    flag_ok v ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (flag_fill_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A2_D) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_FL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS FOK K. unfold A2_FL, A2_D in *.
    rd_preS vA v. destruct FOK as [Rb Rn].
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* lw a0,580(s10) the count ; beqz a0 *)
    zstep. rewrite (sx32_small (mv_nbits v)) by lia. zstep.
    unfold flag_fill_vmc in K.
    destruct (Z.eqb_spec (mv_nbits v) 0) as [NZ0|NNZ].
    - brF_t K1. clear K1.
      (* ld a0,16(s10) pc ; bltu a0,a1 *)
      zstep. zstep.
      destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
      + brF_t K2. clear K2.
        rd_hitS v P. rd_rwS v P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * subst ks. zstep. brF_t0 G4.
          (* lbu a0,0(a0) ; j + 0x3f80 ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
          zstep. zstep. zstep. zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowS v ks.
          zstep. zstep. zstep. zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + (* the program is exhausted: bltu not taken ; j + 0x3f7c ; li a0,0 ; li a1,8 ; sw ; sw *)
        brF_f K2. clear K2. zstep. zstep. zstep. zstep. zstep.
        rd_missS v P. rd_rwS v P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* bits are pending: beqz not taken ; j + 0x3f8c *)
      brF_f K1. clear K1. zstep.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a2A_d0] + 0x3f8c: sd s4,424(s1) (the op index, parked for the exit). A FRAME WRITE OF ITS OWN, cut off the take
      that follows (the 11-15 A2_seg2A cut) *)
  Lemma a2A_d0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (j8 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (S1 + 424) [CB 8 j8] -> rng RNG (S1 + 424) 8 ->
    (forall m', munch [(S1 + 424, S1 + 432)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 424) [C8 x20] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A2_D1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_D) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MI CS RS K. unfold A2_D, A2_D1 in *.
    pose proof (munch_refl [(S1 + 424, S1 + 432)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd s4,424(s1) *)
    zstep.
    eapply K; eassumption.
  Qed.

  (** [a2A_d1] + 0x3f90 (a5 = &sourceLen, s2 = n): lw a1,580(s10) the count ; lw a3,576(s10) the bits ;
      ld a0,472(s1) ; ld a0,28(a0) (sc_out) ; ld a2,488(s1) ; ld a2,4(a2) (sc_in) ; addi a1,a1,-1 ; andi s4,a3,1 ;
      srliw a3,a3,1 ; sw a3,576(s10) ; sw a1,580(s10) ; bnez s4. The flag clear: ld a1,104(s1) ; mv a3,s2 ; mv s5,a5 ;
      jal uncompress. The flag set: ld a1,104(s1) ; mv a3,a5 ; mv s5,a5 ; jal uncompress2 *)
  Lemma a2A_d1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc) (sin sout : Z) (nw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> 0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 472) [C8 (wz A2_P51C)] -> rw_cells psegs m (S1 + 488) [C8 (wz A2_P514)] ->
    rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] -> rw_cells psegs m AddrA.d_sc_in [C8 (wz sin)] ->
    rw_cells psegs m (S1 + 104) [C8 (wz (FB + 64))] ->
    rng RNG (S1 + 472) 8 -> rng RNG (S1 + 488) 8 ->
    rng RNG AddrA.d_sc_out 8 -> rng RNG AddrA.d_sc_in 8 -> rng RNG (S1 + 104) 8 ->
    (Z.land (mv_bits w) 1 = 0 -> forall (m' : mem),
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A2_RET_U) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz sout) (wz (FB + 64)) (wz sin) nw
                                 x14 (wz (FB + 96)) x16 x17
                                 nw x19 (wz 0) (wz (FB + 96)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_uncompress) fc None m' (seg_rom psegs))) ->
    (Z.land (mv_bits w) 1 = 1 -> forall (m' : mem),
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A2_JOIN) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz sout) (wz (FB + 64)) (wz sin)
                                 (wz (FB + 96))
                                 x14 (wz (FB + 96)) x16 x17
                                 nw x19 (wz 1) (wz (FB + 96)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_uncompress2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13
                              x14 (wz (FB + 96)) x16 x17
                              nw x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_D1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros V MI BR NR RV FV S0 S1H VFR C472 C488 CO CI C104 R472 R488 RO RI R104 K0 K2.
    unfold A2_D1, A2_RET_U, A2_JOIN, A2_P514, A2_P51C, flag_take_vmc, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (TR : 0 <= Z.land (mv_bits w) 1 < 2)
      by (pose proof (Z.land_ones (mv_bits w) 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E;
          change (2 ^ 1) with 2 in E; rewrite E; apply Z.mod_pos_bound; lia).
    pose proof (munch_refl [(vA + 576, vA + 584)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* lw a1,580(s10) the count ; lw a3,576(s10) the bits *)
    zstep. rewrite (sx32_small (mv_nbits w)) by lia.
    zstep. rewrite (sx32_small (mv_bits w)) by lia.
    (* ld a0,472(s1) ; ld a0,28(a0) ; ld a2,488(s1) ; ld a2,4(a2) ; addi a1,a1,-1 ; andi s4,a3,1 ; srliw a3,a3,1 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(srliw1_small (mv_bits w)) by lia.
    (* sw a3,576(s10) ; sw a1,580(s10) ; bnez s4 *)
    zstep. zstep. zstep.
    replace (mv_nbits w - 1) with (mv_nbits w + -1) in K0, K2 by lia.
    destruct (Z.eq_dec (Z.land (mv_bits w) 1) 0) as [T0|T1].
    - try rewrite T0 in *. first [brF_f Br; try clear Br| if_false].
      (* ld a1,104(s1) ; mv a3,s2 ; mv s5,a5 ; jal uncompress *)
      zstep. zstep. zstep. zstep.
      eapply K0; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM].
    - assert (T1' : Z.land (mv_bits w) 1 = 1) by lia.
      try rewrite T1' in *. first [brF_t Br; try clear Br| if_true].
      (* ld a1,104(s1) ; mv a3,a5 ; mv s5,a5 ; jal uncompress2 *)
      zstep. zstep. zstep. zstep.
      eapply K2; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.

  (** [a2A_r0] + 0x3fd0: back from uncompress: j + 0x3fe4 (the join) *)
  Lemma a2A_r0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_JOIN) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A2_RET_U)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A2_RET_U, A2_JOIN in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3fd0))) by (cbn; lia).
    zstep. exact K.
  Qed.

  (** [a2A_join] + 0x3fe4 (a0 = rc, s5 = &sourceLen): mv s3,a0 ; ld a4,0(s5) ; a1 = AddrA.d___str__41 (auipc + addi) ;
      mv a0,s10 ; mv a2,s4 ; mv a3,s2 ; mv a5,s3 ; jal dsl_note *)
  Lemma a2A_join : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw uw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 ->
    rw_cells psegs m (FB + 96) [C8 uw] -> rng RNG (FB + 96) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A2_RET_N) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A2_FMT_nA) x20 x18
                              uw rcw x16 x17
                              x18 rcw x20 (wz (FB + 96)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13
                              x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 96)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_JOIN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB C96 R96 K. unfold A2_JOIN, A2_RET_N, A2_FMT_nA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a2A_n] + 0x4008, back from the note (s3 = rc): bnez s3 ; ld a0,104(s1) ; ld a4,0(a0) (dlen) ; lui a0,4 ;
      bltu a0,a4 ; (rc = 0, dlen <= 16384) ld s2,472(s1) ; ld a3,28(s2) (sc_out) ; a1 = AddrA.d___str__39 ; mv a0,s10 ;
      li a2,0 ; jal dsl_report ; else + 0x4050 *)
  Lemma a2A_n : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv dl sout : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcv < 2^31 -> 0 <= dl < 2 ^ 64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 104) [C8 (wz (FB + 64))] -> rw_cells psegs m (FB + 64) [C8 (wz dl)] ->
    rw_cells psegs m (S1 + 472) [C8 (wz A2_P51C)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 104) 8 -> rng RNG (FB + 64) 8 -> rng RNG (S1 + 472) 8 -> rng RNG AddrA.d_sc_out 8 ->
    ((rcv <> 0 \/ 16384 < dl) -> forall y10 y14 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13
                                 y14 x15 x16 x17
                                 x18 (wz rcv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A2_X) fc None m (seg_rom psegs))) ->
    (rcv = 0 -> dl <= 16384 ->
       evtF psegs RNG Q (MS (mkR (wz A2_RET_REP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A2_STR_oA) (wz 0)
                                 (wz sout)
                                 (wz dl) x15 x16 x17
                                 (wz A2_P51C) (wz 0) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13
                              x14 x15 x16 x17
                              x18 (wz rcv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A2_RET_N)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR DR AMB S0 S1H C104 C64 C472 CO R104 R64 R472 RO KF KR.
    unfold A2_RET_N, A2_X, A2_RET_REP, A2_STR_oA, A2_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _).
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4008))) by (cbn; lia).
    (* bnez s3 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. first [brF_f G0; try clear G0| if_false].
      (* ld a0,104(s1) ; ld a4,0(a0) ; lui a0,4 ; bltu a0,a4 *)
      zstep. zstep. zstep. zstep.
      destruct (Z.ltb_spec 16384 dl) as [GT|LE].
      + first [brF_t G1; try clear G1| if_true]. exact (KF (or_intror GT) _ _).
      + first [brF_f G1; try clear G1| if_false].
        (* ld s2,472(s1) ; ld a3,28(s2) ; auipc ; addi a1 ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact (KR eq_refl LE).
    - first [brF_t G0; try clear G0| if_true]. exact (KF (or_introl R1) _ _).
  Qed.

  (** [a2A_r] + 0x4038, back from the report (s2 = the frame's slot 472 value): ld a2,28(s2) (sc_out) ; ld a0,104(s1) ;
      ld a3,0(a0) (dlen) ; li a1,1 ; mv a0,s10 ; jal keep *)
  Lemma a2A_r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (dl sout : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 104) [C8 (wz (FB + 64))] -> rw_cells psegs m (FB + 64) [C8 (wz dl)] ->
    rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 104) 8 -> rng RNG (FB + 64) 8 -> rng RNG AddrA.d_sc_out 8 ->
    evtF psegs RNG Q (MS (mkR (wz A2_X) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 1) (wz sout) (wz dl)
                              x14 x15 x16 x17
                              (wz A2_P51C) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_keep) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13
                              x14 x15 x16 x17
                              (wz A2_P51C) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A2_RET_REP)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB S0 S1H C104 C64 CO R104 R64 RO K.
    unfold A2_RET_REP, A2_X, A2_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _).
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4038))) by (cbn; lia).
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a2A_skip] + 0x4058 (a NULL scratch with s8 = 2, and the end of [a2A_x]): li a0,-8 ; sb a0,8(s7) ; sb a0,12(s7)
      (the two locals poisoned again, 0xf8) ; j the shared tail + 0x5660 *)
  Lemma a2A_skip : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b8 b12 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 8) [C1 b8] -> rw_cells psegs m (SB + 12) [C1 b12] ->
    rng RNG (SB + 8) 1 -> rng RNG (SB + 12) 1 ->
    (forall m', munch [(SB + 8, SB + 9); (SB + 12, SB + 13)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 8) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (SB + 12) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A2_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_SKIP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB MI CS8 CS12 R8 R12 K. unfold A2_SKIP, A2_EXIT in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 8, Z.shiftr FB 3 + SHB + 9);
                            (Z.shiftr FB 3 + SHB + 12, Z.shiftr FB 3 + SHB + 13)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,8(s7) ; sb a0,12(s7) ; j *)
    zstep. zstep. first [rewrite le1_Z; mem_after_store| idtac]. zstep. first [rewrite le1_Z; mem_after_store| idtac].
    zstep. eapply K; eassumption.
  Qed.

  (** [a2A_x] + 0x4050 (keep's return and the failure branches' target; s3 = rc): snez s8,s3 ; ld s4,424(s1) (the
      parked op index) ; then [a2A_skip] *)
  Lemma a2A_x : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (w424 : word) (b8 b12 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 424) [C8 w424] -> rng RNG (S1 + 424) 8 ->
    rw_cells psegs m (SB + 8) [C1 b8] -> rw_cells psegs m (SB + 12) [C1 b12] ->
    rng RNG (SB + 8) 1 -> rng RNG (SB + 12) 1 ->
    (forall m', munch [(SB + 8, SB + 9); (SB + 12, SB + 13)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 8) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (SB + 12) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz r) w424 x21 x22 (wz SB) (wz (if r =? 0 then 0 else 1)) x25 x26 x27
                                 x28 x29 x30 x31)
                            F (wz A2_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz r) x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_X) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR AMB S0 S1H MI C424 R424 CS8 CS12 R8 R12 K. unfold A2_X in *.
    (* snez s8,s3 *)
    zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
      (* ld s4,424(s1) *)
      zstep.
      eapply (a2A_skip Q RNG m b8 b12); [exact AMB| exact MI| exact CS8| exact CS12| exact R8| exact R12|].
      intros m' MU WM MI' C8' C12'. exact (K m' MU WM MI' C8' C12').
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep.
      eapply (a2A_skip Q RNG m b8 b12); [exact AMB| exact MI| exact CS8| exact CS12| exact R8| exact R12|].
      intros m' MU WM MI' C8' C12'. exact (K m' MU WM MI' C8' C12').
  Qed.
End Seg.
