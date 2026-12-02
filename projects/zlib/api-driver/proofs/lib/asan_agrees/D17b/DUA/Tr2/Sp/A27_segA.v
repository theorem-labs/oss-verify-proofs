(*                      (api r2         , ASan pin         , lps         ): ARM 27 [op_mutate] of the r2 ASan target_run:
   THE MACHINE SEGMENTS OF THE ARM's HEAD, contract-free (no Require of ArmStmtA), over       's ASegKitA (     ).
   Port of the 11-15         D17b/DUA/Sp/A27_segA (      ) to the r2 ASan code (my dis/asan_target_run.dis):
     a27o_f    + 0xaec .. + 0x19d8: THE INLINED dsl_flag of an empty reservoir: the byte read (or 0), then
               V.bits := the byte >> 1 and V.nbits := 7, with choice(3)'s two loads (pc, frame end) done
     a27o_c3   + 0x19d8 .. + 0x1a2c: THE INLINED choice(3): the frame word 248 := the byte % 3 (or 0)
               (11-15 kept it in s9; r2 stores it)
     a27o_st   + 0x1a2c .. + 0x1a30: sd s4,424(s1): the op index into the frame word 424 (11-15: s5 into 496)
     a27o_s2   + 0x1a30: s3 = the flag = the byte & 1, s4 = kind = the flag + 1, the out slot [568] := 0 ;
               dsl_hget(V, kind, &out)
     a27o_s3   back from dsl_hget (a0 = src): s8 = 2 (rc) ; src == NULL or the length == 0 -> the way out + 0x5658 |
               s5 = the length, s2 = src ; + 0x1a68
   The r2 register file is ArmStmtA.arm_regsA's: sp = s1 = S1, s6 = SHB (11-15 s8), s10 = V (11-15 s11), rc in s8.
   The code points are A27_pcA's. Every proof here ends in Qed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* image-free: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA A27_pcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte). Local Notation wz z := (Z_to_bv 64 z).

(* ASegKitA.modk_fix20 rewrites the stepper's rendering of clang's "b % k" in the GOAL only; on r2 the choice's result
   is also STORED (the frame word 248), so the same equation is rewritten in every hypothesis too *)
Local Ltac modk_fix_all b BR k :=
  lazymatch goal with |- context [wz (Z.land ?e 255)] =>
    let E := fresh "EMK" in
    assert (E : Z.land e 255 = bv_unsigned b mod k)
      by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb);
    rewrite E in *; clear E end.

Section Seg27.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 ; r2 ASan: s6 (22) = SHB, s10 (26) = V *)

  (** [a27o_f]: the inlined dsl_flag of an EMPTY reservoir: the byte read (a1 = the byte, or 0 when the frame is
      spent) ; then a0 = V.pc and a2 = V.frame_end (choice(3)'s loads) ; V.bits := a1 >> 1 ; V.nbits := 7 ;
      + 0x19d8. The record is ASegKitA.flag_vmc_nb0S's right side *)
  Lemma a27o_f : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y13 y14 : word),
       VAT psegs m' vA (set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7) -> u8ro psegs m' (mv_prog v) P ->
       mem_inv psegs m' -> shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_pc v)) (wz (u8_val v P))
                                 (wz (mv_frame_end v)) y13 y14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_F1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A27_ENTRY, A27_F1 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; ld a1,32(s10) frame_end ; bgeu a0,a1 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a1,0(a0) ; j + 0x19c0 ; ld a0,16(s10) ; ld a2,32(s10) ; li a3,7 ; srl a4,a1,1 ; sw a4,576(s10) ;
           sw a3,580(s10) *)
        do 8 zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        do 8 zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a1,0 ; ld a0 ; ld a2 ; li a3,7 ; srl a4,a1,1 ; sw ; sw *)
      brF_t K2. try clear K2. do 7 zstep.
      rd_missS v P. rd_rwS v P K.
      assert (EPC2 : u8_pc v = mv_pc v)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia);
            reflexivity).
      rewrite EPC2 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a27o_c3]: + 0x19d8 (a0 = V.pc, a2 = V.frame_end, loaded by a27o_f): THE INLINED choice(3): the frame word
      [S1 + 248] := the byte % 3 (clang's mul 171 ; srl 9 ; sll 1 ; subw ; subw ; zext.b ; sd), or 0 (sd zero) ;
      a1 (the flag's byte) is kept ; + 0x1a2c *)
  Lemma a27o_c3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte) (w248 : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (S1 + 704 <= vA \/ vA + 648 <= S1) ->   (* V is in ASan's fake frame, apart from s1's *)
    (mv_prog v + mv_prog_len v <= S1 \/ S1 + 704 <= mv_prog v) ->           (* the program, and its shadow, apart from s1's *)
    (Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) <= S1 \/ S1 + 704 <= Z.shiftr (mv_prog v) 3 + SHB) ->
    rw_cells psegs m (S1 + 248) [C8 w248] -> rng RNG (S1 + 248) 8 ->
    (forall (m' : mem) (y10 y12 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (S1 + 248, S1 + 256)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 248) [C8 (wz (u8_val v P mod 3))] ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_pc v)) x11 (wz (mv_frame_end v)) x13 x14
                              x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_F1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 S1H SVD SPF SSF C248 R248 K. unfold A27_F1, A27_K1 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24); (S1 + 248, S1 + 256)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* bgeu a0,a2 *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; li a2,171 ; mul ; srl 9 ; sll a3,a2,1 ; subw ; subw ; zext.b a0 ; sd a0,248(s1) ; j + 0x1a2c
           (one sentence per step:     , the run's cost grows with its length) *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        modk_fix_all b BR 3.   (* before the store: the stored word is then already the byte % 3 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM| eassumption].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        modk_fix_all b BR 3.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM| eassumption].
    - (* the frame is exhausted: bgeu taken ; sd zero,248(s1) *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 3) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM| eassumption].
  Qed.

  (** [a27o_st]: + 0x1a2c: sd s4,424(s1): the op index into the frame word 424 (where the way out + 0x5658 reloads it) *)
  Lemma a27o_st : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w424 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (S1 + 424) [C8 w424] -> rng RNG (S1 + 424) 8 ->
    (forall m', munch [(S1 + 424, S1 + 432)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 424) [C8 x20] ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A27_S2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A27_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MI C424 R424 K. unfold A27_K1, A27_S2 in *.
    pose proof (munch_refl [(S1 + 424, S1 + 432)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd s4,424(s1) *)
    zstep.
    eapply K; eassumption.
  Qed.

  (** [a27o_s2]: + 0x1a30 (a1 = the flag's byte): s3 = the flag = the byte & 1 ; s4 = kind = the flag + 1 ; the out
      slot [S1 + 568] := 0 ; a2 = its address ; a0 = V ; a1 = kind ; jal dsl_hget *)
  Lemma a27o_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (fb : Z) (w568 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= fb < 256 ->
    mem_inv psegs m -> rw_cells psegs m (S1 + 568) [C8 w568] -> rng RNG (S1 + 568) 8 ->
    (forall m', munch [(S1 + 568, S1 + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR (wz A27_RET_HGET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (Z.land fb 1 + 1))
                                 (wz (S1 + 568)) x13 x14 x15 x16 x17 x18 (wz (Z.land fb 1)) (wz (Z.land fb 1 + 1))
                                 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_hget) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz fb) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_S2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H FBR MI C568 R568 K. unfold A27_S2, A27_RET_HGET in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    assert (FR : 0 <= Z.land fb 1 <= 1)
      by (replace (Z.land fb 1) with (fb mod 2)
            by (change (Z.land fb 1) with (Z.land fb (Z.ones 1)); rewrite Z.land_ones by lia; reflexivity);
          Z.div_mod_to_equations; lia).
    (* and s3,a1,1 ; add s4,s3,1 ; sd zero,568(s1) ; add a2,s1,568 ; mv a0,s10 ; mv a1,s4 ; jal dsl_hget *)
    do 7 zstep.
    eapply K; eassumption.
  Qed.

  (** [a27o_s3]: back from dsl_hget (a0 = src, the out slot = the length): s8 = 2 (rc) ; src == NULL -> the way out ;
      s5 = the length ; the length == 0 -> the way out | s2 = src ; + 0x1a68 *)
  Lemma a27o_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p n : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= p < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    rw_cells psegs m (S1 + 568) [C8 (wz n)] -> rng RNG (S1 + 568) 8 ->
    (p = 0 \/ n = 0 -> forall y21 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 y21 x22 x23 (wz 2) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A27_X) fc None m (seg_rom psegs))) ->
    (p <> 0 -> n <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                 (wz p) x19 x20 (wz n) x22 x23 (wz 2) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A27_R1) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A27_RET_HGET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H PR NR C568 R568 KX KC. unfold A27_RET_HGET, A27_X, A27_R1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1a4c))) by (cbn; lia).
    (* li s8,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_f G0. try clear G0.
      (* j + 0x5658 *)
      zstep. apply KX. left. reflexivity.
    - brF_t G0. try clear G0.
      (* ld s5,568(s1) ; bnez s5 *)
      zstep. zstep.
      destruct (Z.eq_dec n 0) as [N0|N1].
      + subst n. brF_f G1. try clear G1.
        (* j + 0x5658 *)
        zstep. apply KX. right. reflexivity.
      + brF_t G1. try clear G1.
        (* mv s2,a0 *)
        zstep. exact (KC P1 N1).
  Qed.
End Seg27.
