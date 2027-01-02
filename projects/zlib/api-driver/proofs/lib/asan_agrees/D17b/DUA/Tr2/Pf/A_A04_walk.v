(*           (               )            (          , row A_A04,             ; api r2         , ASan pin          =
                              , lps         ): D17b/DUA/Tr2/Pf/A_A04_walk.v = THE MACHINE SEGMENTS OF ARM 4 (dsl.c
   OP_DEF_PARAMS), inlined in target_run on the r2 ASan pin, in the footprint form (evtF over RNG). Symbol plus offset only.
   WALK FIRST (   ): these lemmas name no contract and no callee statement; the arm top waits for the ASan proof library.
   ROUTE: the 11-15 D17b/DUA/Sp/A4_segA.v (       , replay-free by grep -c;           's relabel/e5 base), lemma for lemma
   under the 11-15 names, at the r2 instructions (                                 ,              asan target_run):
     a4A_s1   + 0xc70: [S1 + 568] := 0 ; a1 = S1 + 568 ; a0 = V ; jal want_def                     (ra + 0xc80)
     a4A_r1   + 0xc80: s2 = s ; the inlined byte read: a7 = b mod 11 - 1, or - 1 (exhausted: + 0x1d30)  -> + 0x1d34
     a4A_r2   + 0x1d34: the inlined byte read: t0 = b mod 5, or 0 (+ 0x1d84)                         -> + 0x1d88
     a4A_l    + 0x1d88: pend / bits unpoisoned (sb 4 at SB + 16 / + 18) and zeroed (through slots 232 / 224) ;
                        s8 = 2 ; s == NULL or sc_out == NULL -> + 0x31fc ; a0 = hn | DEF_USED ; a4 = 16 ;
                        a3 = V + 208 (slot 192)                                                     -> + 0x1dd0
     hset_loop4S + 0x1dd0: the inlined dsl_hset's scan (a3 = &V.h[t].n, a4 = 16 - t; next slot + 0x1de8): the first
                        slot of kind K_DEF holding s -> + 0x2fec | none -> + 0x2ff0
     a4A_found + 0x2fec: the slot's n := hn | DEF_USED                                              -> + 0x2ff0
     a4A_nf   + 0x2ff0: next_in = NULL, avail_in = 0, next_out = sc_out, each behind its shadow check (reports
                        + 0x643c, + 0x5a4c (4-byte slow path), + 0x6444) ; a4 = s + 24, a5 = its shadow address -> + 0x3044
     a4A_r3   + 0x3044: the inlined byte read (the shadow base reloaded from slot 456): a2 = the byte, or 0 -> + 0x3080
     a4A_r4a  + 0x3080: a0 = the position ; a4 / a5 parked at S1 + 168 / + 160                     -> + 0x308c
     a4A_r4   + 0x308c: the inlined byte read (slot 456 again): a0 = the byte << 8, or 0              -> + 0x30c8
     a4A_b    + 0x30c8: s4 parked at S1 + 424 ; s + 32 at S1 + 176 ; s5 = its shadow address ; its check (+ 0x5a5c) ;
                        s3 = (hi << 8 | lo) mod 16385 ; avail_out = s3 ; level / strategy parked at S1 + 152 / + 248 ;
                        deflateParams(s, level, strategy)                                           (ra + 0x3138)
     a4A_r    + 0x3138: s4 = rc ; s8 = &pend, s6 = &bits (slots 232 / 224) ; deflatePending(s, &pend, &bits) (ra + 0x3154)
     a4A_pend + 0x3154: a5 = pend ; a6 = bits ; [S1 + 248] := rc ; dsl_note(V, fmt, level, strategy, rc, pend, bits)
                                                                                                    (ra + 0x317c)
     a4A_n    + 0x317c: the shadow check of s + 32 (+ 0x5a70) ; avail_out >= cap -> + 0x31c0 |
                        dsl_report(V, "  out", rc, sc_out, cap - avail_out)                        (ra + 0x31c0)
     a4A_m / a4A_mr + 0x31c0: note_msg(V, s)                                                        (ra + 0x31cc)
     a4A_x    + 0x31cc: next_out = NULL, avail_out = 0 (shadow checks + 0x644c, + 0x5a84) ; s8 = (rc != 0) ;
                        s6 = [S1 + 456] (the shadow base) ; s4 = [S1 + 424] (the op index)          -> + 0x31fc
     a4A_p0   + 0x31fc: pend and bits poisoned again (sb -8 at SB + 16 / + 18) ; j the shared tail + 0x5660
   The 11 __asan_report sites of       's row: the stubs above (+ 0x58a8, + 0x5944, + 0x643c, + 0x5a4c, + 0x6444,
   + 0x5c14, + 0x5c20, + 0x5a5c, + 0x5a70, + 0x644c, + 0x5a84); each is shown not taken from the shadow facts.
   Strings: the note's format = AddrA.d___str__44 (11-15 .str.45), "  out" = AddrA.d___str__39 (11-15 .str.40), by the
   auipc pairs at + 0x315c and + 0x31ac (                   ) and                       (RENAME rows, same content).
   WHAT DIFFERS FROM THE 11-15 ARM: V in s10 (11-15 s11), the shadow base in s6 (11-15 s8), the result in s8 (11-15 s6);
   pend / bits through the frame slots 232 / 224 (11-15: 216 / 208); &V.h[0].n + 16 through slot 192 (11-15: 176);
   sc_out = [[S1 + 472] + 28] (slot 472 holds AddrA.p_target_run__51c = ASpFrame.A_SCO_BASE, ASpFrame.sc_bases: + 28 =
   AddrA.d_sc_out; 11-15: [[S1 + 448] - 1996]), taken as rw_cells as MemInvAc's scratch_okA has it (11-15 ro_cells);
   the report stubs of the two reads: + 0x58a8 (level), + 0x5944 (strategy). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* the model's byte read: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A4_ENTRY : Z := (addr! (AddrA.f_target_run + 0xc70)).       (** = ArmStmtA.A_ARM_ENTRY 4 *)
Definition A4_RET_WD : Z := (addr! (AddrA.f_target_run + 0xc80)).      (** ra of [jal want_def] = the level's read *)
Definition A4_R2 : Z := (addr! (AddrA.f_target_run + 0x1d34)).         (** the strategy's read *)
Definition A4_L : Z := (addr! (AddrA.f_target_run + 0x1d88)).          (** the locals *)
Definition A4_LOOP : Z := (addr! (AddrA.f_target_run + 0x1dd0)).       (** the inlined dsl_hset's scan *)
Definition A4_P : Z := (addr! (AddrA.f_target_run + 0x31fc)).          (** poison pend / bits, then the exit *)
Definition A4_P51C : Z := AddrA.p_target_run__51c.                     (** the frame's slot 472: sc_out = [it + 28] *)
Definition A4_NEXT : Z := (addr! (AddrA.f_target_run + 0x1de8)).       (** the scan's next slot *)
Definition A4_FOUND : Z := (addr! (AddrA.f_target_run + 0x2fec)).      (** the slot found: store its n *)
Definition A4_NF : Z := (addr! (AddrA.f_target_run + 0x2ff0)).         (** the stream's cursors *)
Definition A4_R3 : Z := (addr! (AddrA.f_target_run + 0x3044)).         (** the low byte of the 16-bit read *)
Definition A4_R4 : Z := (addr! (AddrA.f_target_run + 0x3080)).         (** the high byte: the position load and two frame writes *)
Definition A4_R4B : Z := (addr! (AddrA.f_target_run + 0x308c)).        (** the high byte's bounds test *)
Definition A4_B : Z := (addr! (AddrA.f_target_run + 0x30c8)).          (** the clamp and the deflateParams call *)
Definition A4_RET_PARAMS : Z := (addr! (AddrA.f_target_run + 0x3138)). (** ra of [jal deflateParams] *)
Definition A4_RET_PEND : Z := (addr! (AddrA.f_target_run + 0x3154)).   (** ra of [jal deflatePending] *)
Definition A4_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x317c)).   (** ra of [jal dsl_note] *)
Definition A4_MSG : Z := (addr! (AddrA.f_target_run + 0x31c0)).        (** the note_msg call = ra of [jal dsl_report] *)
Definition A4_RET_MSG : Z := (addr! (AddrA.f_target_run + 0x31cc)).    (** ra of [jal note_msg] *)
Definition A4_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).       (** the shared tail's clamp, A_tr_tailA.A_T_CLAMP *)
Definition A_FMT_def_paramsA : Z := AddrA.d___str__44.                 (** "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n" (11-15 .str.45) *)
Definition A_W_outA : Z := AddrA.d___str__39.                          (** "  out" (11-15 .str.40) *)

(* a high byte: sll x,x,8 of the byte b, as the stepper renders it, put as b * 256 (11-15 A4_segA's shl8_4) *)
Ltac shl8_4 b :=
  rewrite ?Z.shiftl_mul_pow2 by lia; change (2 ^ 8) with 256;
  rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                 (* target_run's frame base, V, the fake frame's base *)
  Let SB : Z := Z.shiftr FB 3 + SHB.        (* = shadow_of FB: s7 *)

  (* the register file between the arm's segments (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11
     t3 .. t6): sp = s1 = S1, s6 = SHB (x22), s7 = SB (x23), s10 = V (x26) *)

  (** [a4A_s1] + 0xc70: the out slot [S1 + 568] := 0 ; a1 = its address ; a0 = V ; jal want_def *)
  Lemma a4A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w568 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (S1 + 568) [C8 w568] -> rng RNG (S1 + 568) 8 ->
    (forall m', munch [(S1 + 568, S1 + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR (wz A4_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13 x14
                                 x15 x16 x17 x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_def) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MI C568 R568 K. unfold A4_ENTRY, A4_RET_WD in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [a4A_r1] + 0xc80, back from want_def (a0 = s): s2 = s ; the inlined byte read (position in a2, end in a1): a7 =
      the byte mod 11 - 1 (clang's li 117 ; mul ; srl 8 ; subw ; sll 56 ; srl 57 ; add ; srl 3 ; li 11 ; mul ; subw ;
      zext.b ; add -1), or - 1 when the frame is exhausted (j + 0x1d30 ; li a7,-1) ; then + 0x1d34. Slow path of the
      shadow check: the stub + 0x58a8 *)
  Lemma a4A_r1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pw : word) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y12 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) y12 y13 x14 x15 x16
                                 (wz (u8_val v P mod 11 - 1)) pw x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A4_R2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A4_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A4_RET_WD, A4_R2 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xc80))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a2,16(s10) pc ; ld a1,32(s10) frame_end ; mv s2,a0 ; bltu a2,a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; the mod 11 (12 instructions) ; add a7,a0,-1 ; j + 0x1d34 *)
        do 8 zstep. do 7 zstep. modk_fixS b BR 11.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        do 8 zstep. do 7 zstep. modk_fixS b BR 11.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bltu not taken ; j + 0x1d30 ; li a7,-1 *)
      brF_f K2. try clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 11 - 1) with (-1) in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a4A_r2] + 0x1d34 (a1 = frame_end): the inlined byte read (position in a0): t0 = the byte mod 5 (clang's
      li 205 ; mul ; srl 10 ; sll 2 ; subw ; subw ; zext.b), or 0 (+ 0x1d84) ; then + 0x1d88. Slow path: + 0x5944 *)
  Lemma a4A_r2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y12 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 (wz (u8_val v P mod 5)) x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v))
                                 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A4_L) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_R2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A4_R2, A4_L in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; the mod 5 (7 instructions, the last zext.b t0,a0) ; j + 0x1d88 *)
        do 5 zstep. do 4 zstep. modk_fixS b BR 5.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        do 5 zstep. do 4 zstep. modk_fixS b BR 5.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li t0,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 5) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a4A_l] + 0x1d88: the shadow bytes of pend and bits := 4 ; pend = 0 ; bits = 0 (their addresses from the frame's
      slots 232 / 224) ; s8 = 2 ; s == NULL -> + 0x31fc ; a2 = sc_out (through the frame's slot 472) ; sc_out == NULL
      -> + 0x31fc ; a0 = hn | DEF_USED (hn from the out slot) ; a4 = 16 ; a3 = &V.h[0].n + 16 (the frame's slot 192) ;
      the scan + 0x1dd0 *)
  Lemma a4A_l : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv DO hn : Z) (b16 b18 : byte)
      (j128 j144 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> AddrA.img_hi <= FB -> AddrA.img_hi <= SB ->
    (FB + 512 <= S1 \/ S1 + 704 <= FB) -> (SB + 64 <= S1 \/ S1 + 704 <= SB) -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    0 <= pv < 2 ^ 64 -> 0 <= DO < 2 ^ 64 -> 0 <= hn < 2 ^ 64 ->
    mem_inv psegs m ->
    rw_cells psegs m (SB + 16) [C1 b16] -> rw_cells psegs m (SB + 18) [C1 b18] ->
    rw_cells psegs m (FB + 128) [CB 4 j128] -> rw_cells psegs m (FB + 144) [CB 4 j144] ->
    rw_cells psegs m (S1 + 192) [C8 (wz (vA + 208))] ->
    rw_cells psegs m (S1 + 224) [C8 (wz (FB + 144))] -> rw_cells psegs m (S1 + 232) [C8 (wz (FB + 128))] ->
    rw_cells psegs m (S1 + 472) [C8 (wz A4_P51C)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] ->
    rng RNG (SB + 16) 3 -> rng RNG (FB + 128) 20 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG (S1 + 192) 8 -> rng RNG (S1 + 224) 16 -> rng RNG (S1 + 472) 8 -> rng RNG (S1 + 568) 8 ->
    (forall m', munch [(SB + 16, SB + 17); (FB + 128, FB + 132); (SB + 18, SB + 19); (FB + 144, FB + 148)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 16) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (SB + 18) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' (FB + 128) [C4 (wz 0)] -> rw_cells psegs m' (FB + 144) [C4 (wz 0)] ->
       pv = 0 \/ DO = 0 -> forall y10 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 y12 x13 x14 x15 x16 x17
                                 (wz pv) x19 x20 x21 (wz SHB) (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_P) fc None m' (seg_rom psegs))) ->
    (forall m', munch [(SB + 16, SB + 17); (FB + 128, FB + 132); (SB + 18, SB + 19); (FB + 144, FB + 148)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 16) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (SB + 18) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' (FB + 128) [C4 (wz 0)] -> rw_cells psegs m' (FB + 144) [C4 (wz 0)] ->
       pv <> 0 -> DO <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.lor hn 256)) x11 (wz DO)
                                 (wz (vA + 24 * 0 + 208)) (wz (16 - 0)) x15 x16 x17
                                 (wz pv) x19 x20 x21 (wz SHB) (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_LOOP) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_L) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros AMB IB ISB FS SBS S0 S1H PVR DOR HR MI C16 C18 C128 C144 C192 C224 C232 C472 CO C568
           R16 R128 RIMG R192 R224 R472 R568 KP KL.
    unfold A4_L, A4_P, A4_LOOP, A4_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    change (24 * 0) with 0 in KL. rewrite Z.add_0_r in KL. change (16 - 0) with 16 in KL.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 16, Z.shiftr FB 3 + SHB + 17); (FB + 128, FB + 132);
                            (Z.shiftr FB 3 + SHB + 18, Z.shiftr FB 3 + SHB + 19); (FB + 144, FB + 148)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,4 ; sb a0,16(s7) ; ld a2,232(s1) ; sw zero,0(a2) ; sb a0,18(s7) ; ld a0,224(s1) ; sw zero,0(a0) ;
       li s8,2 ; bnez s2 *)
    do 9 zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - (* j + 0x31fc *)
      subst pv. brF_f G0. try clear G0. zstep.
      eapply KP; [eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| left; reflexivity].
    - brF_t G0. try clear G0.
      (* ld a0,472(s1) ; ld a2,28(a0) ; bnez a2 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec DO 0) as [D0|D1].
      + subst DO. brF_f G1. try clear G1. zstep.
        eapply KP; [eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| right; reflexivity].
      + brF_t G1. try clear G1.
        (* ld a0,568(s1) ; or a0,a0,256 ; li a4,16 ; ld a3,192(s1) *)
        zstep. zstep. zstep. zstep.
        eapply KL; eassumption.
  Qed.

  (** [hset_loop4S] + 0x1dd0: the scan, by induction on the slots left. a3 = &V.h[t].n (the kind 16 below, the
      pointer 8 below), a4 = 16 - t ; kind == K_DEF and pointer == s -> + 0x2fec ; else the next slot (+ 0x1de8) ;
      none -> + 0x2ff0. NO shadow check (V is target_run's own local) and no store *)
  Lemma hset_loop4S : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (t pv nv : Z) (v : vmc) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x15 x16 x17 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat -> 0 <= pv < 2^64 ->
    (hset_findA (mv_h v) t c pv = None -> forall (y13 y14 y15 y16 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) x11 x12 y13 y14 y15 y16 x17
                                 (wz pv) x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_NF) fc None m (seg_rom psegs))) ->
    (forall (slot : Z) (y14 y15 y16 : word), hset_findA (mv_h v) t c pv = Some slot ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) x11 x12 (wz (vA + 24 * slot + 208))
                                 y14 y15 y16 x17
                                 (wz pv) x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_FOUND) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) x11 x12 (wz (vA + 24 * t + 208))
                              (wz (16 - t)) x15 x16 x17
                              (wz pv) x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF VR FV T0 TC C1 PVR KN KH; [lia|].
    unfold A4_LOOP, A4_NF, A4_FOUND in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    destruct (nth_error (mv_h v) (Z.to_nat t)) as [[[k p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in VR; lia).
    pose proof V as V0.
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V0. destruct V0 as (_ & VH & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (k, p, n) post)) in VH. destruct VH as (_ & VE & _).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    (* the stepper finds a cell by its base's TEXT: the slot's base as a3 - 16 *)
    replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) in VE by lia.
    (* lw a5,-16(a3) (the kind) ; li a6,3 ; bne a5,a6 *)
    zstep. rewrite (sx32_small k) by lia. zstep. zstep.
    cbn [hset_findA] in KN, KH. rewrite NTH in KN, KH.
    assert (NEXT : forall z15 z16 : word, (k =? 3) && (p =? pv) = false ->
      evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) x11 x12 (wz (vA + 24 * t + 208))
                                (wz (16 - t)) z15 z16 x17
                                (wz pv) x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA)
                                x27 x28 x29 x30 x31)
                           F (wz A4_NEXT) fc None m (seg_rom psegs))).
    { intros z15 z16 HF. rewrite HF in KN, KH. unfold A4_NEXT.
      (* add a4,a4,-1 ; add a3,a3,24 ; bnez a4 *)
      zstep. zstep. zstep.
      destruct c as [|c'].
      - (* the last slot: bnez not taken ; j + 0x2ff0 *)
        brF_f G2. try clear G2. zstep. apply KN. reflexivity.
      - brF_t G2. try clear G2.
        replace (vA + 24 * t + 232) with (vA + 24 * (t + 1) + 208) by lia.
        replace (16 - t + -1) with (16 - (t + 1)) by lia.
        eapply (IH Q RNG (t + 1) pv nv v m); [exact V| exact WF| exact VR| exact FV| lia| lia| lia| lia| |].
        + intros HN y13 y14 y15 y16. apply KN. exact HN.
        + intros slot' y14 y15 y16 HS. apply KH. exact HS. }
    destruct (Z.eqb_spec k 3) as [EK|NK].
    - subst k. brF_f G0. try clear G0.
      (* ld a5,-8(a3) (the pointer) ; bne a5,s2 *)
      zstep. zstep.
      destruct (Z.eqb_spec p pv) as [EP|NP].
      + (* j + 0x2fec *)
        subst p. brF_f G1. try clear G1. zstep. apply (KH t). rewrite ?Z.eqb_refl. reflexivity.
      + brF_t G1. try clear G1. apply NEXT. rewrite ?(proj2 (Z.eqb_neq p pv) NP). first [reflexivity | apply andb_false_r].
    - brF_t G0. try clear G0. apply NEXT. rewrite ?(proj2 (Z.eqb_neq k 3) NK). reflexivity.
    Unshelve. all: exact (wz 0).
  Qed.

  (** [a4A_found] + 0x2fec: sd a0,0(a3): the slot's n := nv (no shadow check) ; + 0x2ff0 *)
  Lemma a4A_found : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (slot pv n0 nv : Z) (v : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> amem_rng vA VSIZE -> mem_inv psegs m -> rng RNG vA VSIZE ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (3, pv, n0) -> 0 <= nv < 2^64 ->
    (forall m', munch [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       VAT psegs m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv))) ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) x11 x12 (wz (vA + 24 * slot + 208))
                                 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_NF) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) x11 x12 (wz (vA + 24 * slot + 208))
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_FOUND) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF VR MI FV SR NTH NVR K. unfold A4_FOUND, A4_NF in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in VR; lia).
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V. destruct V as (VLO' & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (3, pv, n0) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
    replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) in VE by lia.
    assert (HL1 : Z.of_nat (cells_size (hcells pre)) = 24 * slot)
      by (rewrite hcells_size, Nat2Z.inj_mul, LPRE, Z2Nat.id by lia; reflexivity).
    assert (HL2 : Z.of_nat (cells_size (hcells post)) = 24 * (15 - slot)).
    { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
      rewrite EHS, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. rewrite LPRE in HL. lia. }
    pose proof (conj VLO' (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO' VH1 VH2 VHI.
    pose proof (munch_refl [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd a0,0(a3) *)
    zstep.
    lazymatch goal with M : munch _ m ?mf |- _ =>
      eapply (K mf); [exact M| exact WM| exact MI| ] end.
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

  (** [a4A_nf] + 0x2ff0: next_in = NULL, avail_in = 0, next_out = sc_out (a2), each behind its shadow check (reports
      + 0x643c, the 4-byte slow path + 0x5a4c, + 0x6444) ; a4 = s + 24 and a5 = its shadow address stay for the
      arm's end (11-15: s9) ; + 0x3044 *)
  Lemma a4A_nf : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv DO : Z) (w0 w8 w24 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= DO < 2 ^ 64 ->
    mem_inv psegs m ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] ->
    u8ro psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 32)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 (wz DO)] ->
       forall (y10 y13 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 (wz DO) y13 (wz (pv + 24))
                                 (wz (Z.shiftr (pv + 24) 3 + SHB)) x16 x17
                                 (wz pv) x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_R3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz DO) x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_NF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH DOR MI C0 C24 SH0 SH8 SH24 R0 RS0 K.
    unfold A4_NF, A4_R3 in *.
    destruct ZB as (PR & PS & PF & PFS).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    assert (P0 : 0 <= pv /\ pv + 112 <= 2 ^ 47) by lia.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as G24.
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 32)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
    (* srl a0,s2,3 ; add a0,a0,s6 ; lbu shadow(s) ; beqz *)
    zstep. zstep. zstep. zstep. brF_t0 G0.
    (* sd zero,0(s2) ; add a0,s2,8 ; srl a3,a0,3 ; add a3,a3,s6 *)
    zstep. zstep. zstep. zstep.
    sh1 SH8.
    (* lb shadow(s+8) ; mv a5,s6 ; beqz ; sw zero,8(s2) *)
    zstep. zstep. zstep. brF_t0 G1. zstep.
    (* add a4,s2,24 ; srl a0,a4,3 ; add a5,a0,a5 ; lbu shadow(s+24) ; beqz *)
    sh1 SH24.
    zstep. zstep. zstep. zstep. zstep. brF_t0 G2.
    (* sd a2,0(a4) *)
    zstep.
    eapply K; eassumption.
  Qed.

  (** [a4A_r3] + 0x3044 (a1 = frame_end): the inlined byte read, the shadow base from the frame's slot 456 (r2: s6 is
      the base too, but the compiler reloads it here): a2 = the byte, or 0 (+ 0x307c) ; + 0x3080. Slow path:
      + 0x5c14 *)
  Lemma a4A_r3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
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
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) (wz (u8_val v P)) y13
                                 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A4_R4) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_R3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR C456 R456 K. unfold A4_R3, A4_R4 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      (* ld a2,0(s10) ; add a3,a0,1 ; sd a3,16(s10) ; add a0,a2,a0 ; srl a2,a0,3 ; ld a3,456(s1) ; add a2,a2,a3 ; lb *)
      rd_hit0S v P. do 7 zstep. rd_hit1S v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a2,0(a0) ; j + 0x3080 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a2,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a4A_r4a] + 0x3080: a0 = the program's position ; [S1 + 168] := a4 (s + 24) ; [S1 + 160] := a5 (its shadow
      address), parked for the arm's end ; + 0x308c. The frame writes cut off the read that follows (as 11-15) *)
  Lemma a4A_r4a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (w160 w168 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] -> rng RNG (S1 + 160) 16 ->
    (forall (m' : mem),
       VAT psegs m' vA v -> mem_inv psegs m' -> munch [(S1 + 168, S1 + 176); (S1 + 160, S1 + 168)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 160) [C8 x15] -> rw_cells psegs m' (S1 + 168) [C8 x14] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_pc v)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_R4B) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_R4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV S0 SH VFR C160 C168 RS K. unfold A4_R4, A4_R4B, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    pose proof (munch_refl [(S1 + 168, S1 + 176); (S1 + 160, S1 + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; sd a4,168(s1) ; sd a5,160(s1) *)
    zstep. zstep. zstep.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM| |]; eassumption.
  Qed.

  (** [a4A_r4] + 0x308c (a0 = the program's position, a1 = frame_end): the inlined byte read (the shadow base from the
      frame's slot 456): a0 = the byte << 8, or 0 (+ 0x30c4) ; + 0x30c8. Slow path: + 0x5c20 *)
  Lemma a4A_r4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rng RNG (S1 + 456) 8 ->
    (forall (m' : mem) (y11 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_val v P * 256)) y11 x12 y13
                                 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A4_B) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_pc v)) (wz (mv_frame_end v)) x12 x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_R4B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR C456 R456 K. unfold A4_R4B, A4_B in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* bgeu a0,a1 *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      (* ld a1,0(s10) ; add a3,a0,1 ; sd a3,16(s10) ; add a0,a1,a0 ; srl a1,a0,3 ; ld a3,456(s1) ; add a1,a1,a3 ; lb *)
      rd_hit0S v P. do 7 zstep. rd_hit1S v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; sll a0,a0,8 ; j + 0x30c8 *)
        zstep. zstep. zstep. shl8_4 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. shl8_4 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a0,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a4A_b] + 0x30c8 (a0 = hi << 8, a2 = lo, a7 = the level, t0 = the strategy): s4 (the op index) parked at
      S1 + 424 ; s + 32 parked at S1 + 176 ; s5 = its shadow address (the shadow base from S1 + 456) ; its shadow check
      (the 4-byte slow path + 0x5a5c) ; s3 = (hi << 8 | lo) mod 16385 (clang's sll 48 ; mulhu ; srl 30 ; sll 14 ;
      or ; sub ; and 0xffff) ; avail_out = s3 ; the level parked at S1 + 152, the strategy at S1 + 248 ;
      deflateParams(s, level, strategy) *)
  Lemma a4A_b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv hi lo : Z)
      (w32 lvw stw w152 w176 w248 w424 : word)
      (y1 x3 x4 x6 x7 x8 x11 x13 x14 x15 x16 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= hi < 256 -> 0 <= lo < 256 ->
    mem_inv psegs m ->
    rw_cells psegs m (pv + 32) [C4 w32] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 152) [C8 w152] -> rw_cells psegs m (S1 + 176) [C8 w176] ->
    rw_cells psegs m (S1 + 248) [C8 w248] -> rw_cells psegs m (S1 + 424) [C8 w424] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    rng RNG (S1 + 152) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 + 424) 40 ->
    (forall m', munch [(S1 + 424, S1 + 432); (S1 + 176, S1 + 184); (pv + 32, pv + 36); (S1 + 152, S1 + 160);
                       (S1 + 248, S1 + 256)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (pv + 32) [C4 (wz ((hi * 256 + lo) mod 16385))] ->
       rw_cells psegs m' (S1 + 152) [C8 lvw] -> rw_cells psegs m' (S1 + 176) [C8 (wz (pv + 32))] ->
       rw_cells psegs m' (S1 + 248) [C8 stw] -> rw_cells psegs m' (S1 + 424) [C8 x20] ->
       evtF psegs RNG Q (MS (mkR (wz A4_RET_PARAMS) (wz S1) x3 x4 stw x6 x7 x8 (wz S1) (wz pv) lvw stw x13 x14 x15 x16
                                 lvw (wz pv) (wz ((hi * 256 + lo) mod 16385)) x20 (wz (Z.shiftr (pv + 32) 3 + SHB))
                                 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflateParams) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 stw x6 x7 x8 (wz S1) (wz (hi * 256)) x11 (wz lo) x13 x14 x15 x16
                              lvw (wz pv) x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH HR LR MI C32 SH32 C152 C176 C248 C424 C456 R0 RS0 R152 R176 R248 R424 K.
    unfold A4_B, A4_RET_PARAMS in *.
    destruct ZB as (PR & PS & PF & PFS).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    assert (P0 : 0 <= pv /\ pv + 112 <= 2 ^ 47) by lia.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (munch_refl [(S1 + 424, S1 + 432); (S1 + 176, S1 + 184); (pv + 32, pv + 36); (S1 + 152, S1 + 160);
                            (S1 + 248, S1 + 256)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd s4,424(s1) ; add a1,s2,32 ; sd a1,176(s1) ; srl s5,a1,3 ; ld a1,456(s1) ; add s5,s5,a1 *)
    do 6 zstep.
    sh1 SH32.
    (* lb shadow(s+32) ; beqz *)
    zstep. zstep. brF_t0 G0.
    (* or a0,a0,a2 ; the clamp: lui ; sll ; sll ; mulhu ; srl ; sll ; or ; lui ; sub ; addw ; and s3 ; sw s3,32(s2)
       (     short sentences) *)
    do 4 zstep. do 3 zstep. do 3 zstep. do 3 zstep.
    (* mv a0,s2 ; mv a1,a7 ; mv a2,t0 ; sd a7,152(s1) ; sd t0,248(s1) ; jal deflateParams *)
    do 2 zstep. do 2 zstep. do 2 zstep.
    rewrite ?(lor_shl8S hi lo) in * by lia.
    set (vv := hi * 256 + lo) in *. assert (VR : 0 <= vv < 65536) by (subst vv; lia). clearbody vv.
    lazymatch goal with |- context [wz (Z.land (?e) 65535)] =>
      replace (Z.land e 65535) with (vv mod 16385) in *
        by (clear - VR; symmetry;
            rewrite !Z.shiftl_mul_pow2 by lia; rewrite !Z.shiftr_div_pow2 by lia;
            assert (Q : (vv * 2 ^ 48) mod 18446744073709551616 * 4294770688 / 2 ^ 64 mod 18446744073709551616 / 2 ^ 30
                        = vv / 16385) by (Z.div_mod_to_equations; lia);
            rewrite !Q;
            assert (C : vv / 16385 = 0 \/ vv / 16385 = 1 \/ vv / 16385 = 2 \/ vv / 16385 = 3)
              by (Z.div_mod_to_equations; lia);
            change 65535 with (Z.ones 16); rewrite Z.land_ones by lia;
            destruct C as [C|[C|[C|C]]]; rewrite C;
            (lazymatch goal with |- context [Z.lor ?a ?b] =>
               let r := eval cbv in (Z.lor a b) in change (Z.lor a b) with r end);
            Z.div_mod_to_equations; lia) end.
    eapply K; eassumption.
  Qed.

  (** [a4A_r] + 0x3138, back from deflateParams (a0 = rc): s4 = rc ; a0 = s ; s8 = a1 = &pend ; s6 = a2 = &bits (the
      frame's slots 232 / 224) ; deflatePending(s, &pend, &bits) *)
  Lemma a4A_r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 224) [C8 (wz (FB + 144))] -> rw_cells psegs m (S1 + 232) [C8 (wz (FB + 128))] ->
    rng RNG (S1 + 224) 16 ->
    evtF psegs RNG Q (MS (mkR (wz A4_RET_PEND) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz (FB + 128)) (wz (FB + 144))
                              x13 x14 x15 x16 x17 (wz pv) x19 rcw x21 (wz (FB + 144)) (wz SB) (wz (FB + 128)) x25
                              (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_deflatePending) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A4_RET_PARAMS)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C224 C232 R224 K. unfold A4_RET_PARAMS, A4_RET_PEND in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3138))) by (cbn; lia).
    (* mv s4,a0 ; mv a0,s2 ; ld s8,232(s1) ; mv a1,s8 ; ld s6,224(s1) ; mv a2,s6 ; jal deflatePending *)
    do 7 zstep. exact K.
  Qed.

  (** [a4A_pend] + 0x3154, back from deflatePending (s8 = &pend, s6 = &bits, s4 = rc): a5 = pend (a u32: lw
      sign-extends it: ASegKitA's lw32A pd) ; a6 = bits ; a1 = the format ; a0 = V ; a2 = the level (S1 + 152) ;
      a3 = the strategy (S1 + 248) ; [S1 + 248] := rc ; a4 = rc ; dsl_note(V, fmt, level, strategy, rc, pend, bits) *)
  Lemma a4A_pend : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv pd bt : Z) (rcw lvw stw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x25 x27 x28 x29 x30 x31 : word),
    0 <= pd < 2^32 -> -2^31 <= bt < 2^31 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    (FB + 512 <= S1 \/ S1 + 704 <= FB) -> mem_inv psegs m ->
    rw_cells psegs m (FB + 128) [C4 (wz pd)] -> rw_cells psegs m (FB + 144) [C4 (wz bt)] ->
    rw_cells psegs m (S1 + 152) [C8 lvw] -> rw_cells psegs m (S1 + 248) [C8 stw] ->
    rng RNG (FB + 128) 20 -> rng RNG (S1 + 152) 8 -> rng RNG (S1 + 248) 8 ->
    (forall m', munch [(S1 + 248, S1 + 256)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 248) [C8 rcw] ->
       evtF psegs RNG Q (MS (mkR (wz A4_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_def_paramsA) lvw stw
                                 rcw (wz (lw32A pd)) (wz bt) x17 (wz pv) x19 rcw x21 (wz (FB + 144)) (wz SB) (wz (FB + 128))
                                 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 rcw x21 (wz (FB + 144)) (wz SB) (wz (FB + 128)) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (ret_pc (wz A4_RET_PEND)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PDR BTR AMB S0 SH FS MI C128 C144 C152 C248 R128 R152 R248 K.
    unfold A4_RET_PEND, A4_RET_NOTE, A_FMT_def_paramsA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _).
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3154))) by (cbn; lia).
    pose proof (munch_refl [(S1 + 248, S1 + 256)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* lw a5,0(s8) ; lw a6,0(s6) *)
    zstep. rewrite (sx32_lwA pd) by lia. zstep. rewrite (sx32_small bt) by lia.
    (* auipc ; add a1 ; mv a0,s10 ; ld a2,152(s1) ; ld a3,248(s1) ; sd s4,248(s1) ; mv a4,s4 ; jal dsl_note *)
    do 8 zstep. eapply K; eassumption.
  Qed.

  (** [a4A_n] + 0x317c, back from the note (s5 = s + 32's shadow address, s3 = the cap, slot 248 = rc): the shadow
      check of s + 32 (the 4-byte slow path + 0x5a70) ; s8 = that shadow address ; s6 = s + 32 (S1 + 176) ; a0 =
      avail_out ; s4 = s + 24 (S1 + 168) ; s5 = its shadow address (S1 + 160) ; avail_out >= cap -> + 0x31c0 |
      dsl_report(V, "  out", rc, sc_out, cap - avail_out) *)
  Lemma a4A_n : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv DO oc ao : Z) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= oc <= 16384 -> 0 <= ao <= oc -> 0 <= DO < 2 ^ 64 ->
    rw_cells psegs m (S1 + 160) [C8 (wz (Z.shiftr (pv + 24) 3 + SHB))] -> rw_cells psegs m (S1 + 168) [C8 (wz (pv + 24))] ->
    rw_cells psegs m (S1 + 176) [C8 (wz (pv + 32))] -> rw_cells psegs m (S1 + 248) [C8 rcw] ->
    rw_cells psegs m (S1 + 472) [C8 (wz A4_P51C)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    rw_cells psegs m (pv + 32) [C4 (wz ao)] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    rng RNG (S1 + 160) 24 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 + 472) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (oc <= ao ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz ao) x11 x12 x13 x14 x15 x16 x17
                                 (wz pv) (wz oc) (wz (pv + 24)) (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (pv + 32))
                                 (wz SB) (wz (Z.shiftr (pv + 32) 3 + SHB)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_MSG) fc None m (seg_rom psegs))) ->
    (ao < oc ->
       evtF psegs RNG Q (MS (mkR (wz A4_MSG) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_W_outA) rcw (wz DO)
                                 (wz (oc - ao)) x15 x16 x17
                                 (wz pv) (wz oc) (wz (pv + 24)) (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (pv + 32))
                                 (wz SB) (wz (Z.shiftr (pv + 32) 3 + SHB)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz oc) x20 (wz (Z.shiftr (pv + 32) 3 + SHB)) x22 (wz SB) x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (ret_pc (wz A4_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH OCR AOR DOR C160 C168 C176 C248 C472 CO C32 SH32 R0 RS0 R160 R248 R472 RIMG KM KR.
    unfold A4_RET_NOTE, A4_MSG, A_W_outA, A4_P51C in *.
    destruct ZB as (PR & PS & PF & PFS).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    assert (P0 : 0 <= pv /\ pv + 112 <= 2 ^ 47) by lia.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x317c))) by (cbn; lia).
    sh1 SH32.
    (* lb a0,0(s5) ; mv s8,s5 ; beqz a0 *)
    zstep. zstep. zstep. brF_t0 G0.
    (* ld s6,176(s1) ; lw a0,0(s6) ; ld s4,168(s1) ; ld s5,160(s1) ; bgeu a0,s3 *)
    zstep. zstep. rewrite (sx32_small ao) by lia. zstep. zstep. zstep.
    destruct (Z_le_gt_dec oc ao) as [GE|LT].
    - brF_t G1. try clear G1. exact (KM GE).
    - brF_f G1. try clear G1.
      (* ld a1,472(s1) ; ld a3,28(a1) ; subw a4,s3,a0 ; auipc ; add a1 ; mv a0,s10 ; ld a2,248(s1) ; jal dsl_report *)
      do 8 zstep.
      rewrite (bv_swrap_small 32 (oc - ao)) by (change (bv_half_modulus 32) with (2^31)%Z; lia).
      rewrite ?(Z.mod_small (oc - ao) 18446744073709551616) by lia. rewrite ?(Z.mod_small (oc - ao) 4294967296) by lia.
      exact (KR ltac:(lia)).
  Qed.

  (** [a4A_m] + 0x31c0: a0 = V ; a1 = s ; jal note_msg *)
  Lemma a4A_m : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A4_RET_MSG) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_MSG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A4_MSG, A4_RET_MSG in *.
    (* mv a0,s10 ; mv a1,s2 ; jal note_msg *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a4A_mr]: the same at the report's return *)
  Lemma a4A_mr : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A4_RET_MSG) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A4_MSG)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. rewrite (ret_pc_even A4_MSG) by (unfold A4_MSG; cbn; lia).
    exact (a4A_m Q RNG m pv y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28
             x29 x30 x31 K).
  Qed.

  (** [a4A_x] + 0x31cc, back from note_msg (s4 = s + 24, s5 = its shadow address, s6 = s + 32, s8 = its shadow
      address): the shadow check of s + 24 (report + 0x644c) ; next_out = NULL ; the shadow check of s + 32 (the
      4-byte slow path + 0x5a84) ; avail_out = 0 ; a0 = rc (S1 + 248) ; s8 = (rc != 0) ; s6 = [S1 + 456] (the
      shadow base) ; s4 = [S1 + 424] (the op index) ; + 0x31fc *)
  Lemma a4A_x : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv r : Z) (w24 w32 kw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> -2^31 <= r < 2^31 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 248) [C8 (wz r)] -> rw_cells psegs m (S1 + 424) [C8 kw] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 + 424) 40 ->
    (forall m', munch [(pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (pv + 24) [C8 (wz 0); C4 (wz 0)] ->
       forall y10 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 kw (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz SHB) (wz SB)
                                 (wz (if r =? 0 then 0 else 1)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_P) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 (wz (pv + 24)) (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (pv + 32)) (wz SB)
                              (wz (Z.shiftr (pv + 32) 3 + SHB)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A4_RET_MSG)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH RR MI C248 C424 C456 C24 SH24 SH32 R0 RS0 R248 R424 K.
    unfold A4_RET_MSG, A4_P in *.
    destruct ZB as (PR & PS & PF & PFS).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    assert (P0 : 0 <= pv /\ pv + 112 <= 2 ^ 47) by lia.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as G24.
    pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x31cc))) by (cbn; lia).
    pose proof (munch_refl [(pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1 SH24.
    (* lbu a0,0(s5) ; beqz *)
    zstep. zstep. brF_t0 G0.
    (* sd zero,0(s4) *)
    zstep.
    sh1 SH32.
    (* lb a0,0(s8) ; beqz ; sw zero,0(s6) ; ld a0,248(s1) ; snez s8,a0 *)
    zstep. zstep. brF_t0 G1. zstep. zstep. zstep.
    destruct (Z.eq_dec r 0) as [R0'|R1].
    - subst r. cbn [Z.eqb] in K.
      (* ld s6,456(s1) ; ld s4,424(s1) *)
      zstep. zstep. eapply K; eassumption.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep. zstep. eapply K; eassumption.
  Qed.

  (** [a4A_p0] + 0x31fc: li a0,-8 ; sb a0,16(s7) ; sb a0,18(s7) (pend and bits poisoned again) ; j the shared tail's
      clamp + 0x5660 *)
  Lemma a4A_p0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b16 b18 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 16) [C1 b16] -> rw_cells psegs m (SB + 18) [C1 b18] ->
    rng RNG (SB + 16) 3 ->
    (forall m', munch [(SB + 16, SB + 17); (SB + 18, SB + 19)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 16) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (SB + 18) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A4_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A4_P) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB MI C16 C18 R16 K. unfold A4_P, A4_EXIT in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 16, Z.shiftr FB 3 + SHB + 17);
                            (Z.shiftr FB 3 + SHB + 18, Z.shiftr FB 3 + SHB + 19)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,16(s7) ; sb a0,18(s7) ; j *)
    zstep. zstep. rewrite le1_Z. mem_after_store. zstep. rewrite le1_Z. mem_after_store. zstep.
    eapply K; eassumption.
  Qed.
End Seg.
