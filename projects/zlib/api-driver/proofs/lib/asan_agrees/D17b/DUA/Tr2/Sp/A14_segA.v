(*                      (            ;    ,     ;                    the top is the row's critical path): THE MACHINE
   SEGMENTS OF ASan ARM 14 (dsl.c OP_INF_NEW) OF THE r2 ASan IMAGE (pin         ), inlined in target_run. Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A14_segA (the 11-15 route file's path and lemma names).
   11-15 route:         D17b/DUA/Sp/A14_segA.v (replay-free;           's e12 base), its segment lemmas carried to r2 BY
   HAND, statement and step script each, over the r2 listing (my dis/target_run.asan.dis, function-relative; arm 14 =
   238 instructions, entry target_run+0xba4, exit +0x56cc, 7 report stubs). r2 changes:
   - registers (ArmStmtA.arm_regsA): the shadow base SHB in s6 (11-15 s8), V in s10 (11-15 s11); the op index is in s4
     at the entry and moves to s5 at + 0x1bfc (11-15: s5, parked in the frame word 496); rc in s4 after the init call;
     the node / stream pointer in s8 (11-15 the same, so 11-15's SHB reloads into s8 are gone: r2 reloads s6 from 456(s1)).
   - NO a14A_s2: r2 parks nothing after the first read (11-15's 496(s1) := s5); the second read starts at + 0x1aac with
     its own position load, so a14A_s3 / a14A_s3m begin at K1 and take the position register free.
   - code points: K1 + 0x1aac (the second read), K3 + 0x1adc (the fused third read), ZH + 0x1b20 (the inlined
     dsl_zalloc's head), malloc's ra + 0x1b44, memset's ra + 0x1b5c, KH + 0x1bc8 (the hooks), inflateInit_'s ra + 0x1c34,
     inflateInit2_'s ra + 0x3898, dsl_note's ra + 0x38b8, note_msg's ra + 0x38cc (= A14_accA.A_ACC1_14, the rc 1 piece),
     dsl_hput's ra + 0x3908, the rc 0 piece + 0x2adc (= A14_accA.A_ACC0), the SKIP tail + 0x2ba0 (A_A16_walk.sdA_skip).
   - branch polarity: the first read's bound is `bgeu` (taken = exhausted); the five-way branch's cases 2 .. 4 run a
     `beq` chain (11-15 `bne` + `j`).
   - a14A_link ends with the node's p + 80 shadow check (11-15: the head of a14A_hooks) and reloads s6 := [S1 + 456]
     (frame slot 456 = SHB); &V.arena is frame slot 496 (11-15 472); it drops 11-15's p + 128 <= S1 (r2 reads no frame
     word after the node's stores).
   - a14A_hooks: fa_ready is [ [S1 + 184] + 260 ] (frame slot 184 = AddrA.p_target_run__394, d_fa_ready - 260; 11-15
     [ [S1 + 168] - 1756 ]); s5 := s4 (the op index); the hooks fa_zalloc_hook / fa_zfree_hook, the version .str.42
     ("1.4") and the note format .str.55 by their auipc pairs (         's             ).
   - a14A_noted's note_msg path sets s3 := s5 (the op) before the call; a14A_put is `mv s4,s5 ; j + 0x2adc`.
   The kit items blk_factsS, sh1, brF_t0, rd_* are ASegKitA's (         's r2 twin, the 11-15 names and statements).
   Closed proofs, kernel primitives only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.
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

Definition A14_ENTRY    : Z := (addr! (AddrA.f_target_run + 0xba4)).    (** = A_ARM_ENTRY 14 *)
Definition A14_K1       : Z := (addr! (AddrA.f_target_run + 0x1aac)).   (** the second inlined byte read *)
Definition A14_K3       : Z := (addr! (AddrA.f_target_run + 0x1adc)).   (** after the second read (a hit): the fused third *)
Definition A14_ZH       : Z := (addr! (AddrA.f_target_run + 0x1b20)).   (** the inlined dsl_zalloc's head *)
Definition A14_RET_MAL  : Z := (addr! (AddrA.f_target_run + 0x1b44)).   (** ra of [jal tramp_alloc_raw_malloc] *)
Definition A14_RET_MSET : Z := (addr! (AddrA.f_target_run + 0x1b5c)).   (** ra of [jal __asan_memset] *)
Definition A14_KH       : Z := (addr! (AddrA.f_target_run + 0x1bc8)).   (** after the link: the hooks *)
Definition A14_RET_I1   : Z := (addr! (AddrA.f_target_run + 0x1c34)).   (** ra of [jal inflateInit_] *)
Definition A14_RET_I2   : Z := (addr! (AddrA.f_target_run + 0x3898)).   (** ra of [jal inflateInit2_] *)
Definition A14_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x38b8)).   (** ra of [jal dsl_note] *)
Definition A14_RET_MSG  : Z := (addr! (AddrA.f_target_run + 0x38cc)).   (** ra of [jal note_msg] (the rc 1 piece) *)
Definition A14_RET_HPUT : Z := (addr! (AddrA.f_target_run + 0x3908)).   (** ra of [jal dsl_hput] *)
Definition A14_ACC0     : Z := (addr! (AddrA.f_target_run + 0x2adc)).   (** the rc 0 accounting piece (A14_accA.A_ACC0) *)
Definition A14_SKIP     : Z := (addr! (AddrA.f_target_run + 0x2ba0)).   (** the SKIP tail (A_A16_walk.sdA_skip) *)
Definition A14_CAPC     : Z := ASpFrame.A_ZCAP_80.                       (** frame slot 264 (ArmStmtA.aflo_cells) *)
Definition A14_NODE     : Z := 128.                                      (** 112 + the 16-byte node header *)
Definition A14_LIVE     : Z := 2 ^ 22.                                   (** dsl.c's live cap, 4 MiB *)
Definition A14_P394     : Z := AddrA.p_target_run__394.                  (** frame slot 184: fa_ready = [it + 260] *)
Definition A14_VERSION  : Z := AddrA.d___str__42.                        (** ZLIB_VERSION "1.4" (r2 .str.42) *)
Definition A_FMT56      : Z := AddrA.d___str__55.                        (** arm 14's note format (r2 .str.55) *)

(* a branch on literal operands, taken / not taken: the stepper may already have resolved it *)
Ltac brT14 := let B := fresh "B" in brF_t0 B.
Ltac brN14 := let B := fresh "B" in first [ brF_f B; try clear B | shk ].

Section Seg14.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 (positions 1 .. 31): s6 = 22 = SHB,
     s8 = 24, s10 = 26 = V *)

  (** [a14A_s1]: + 0xba4: the FIRST inlined byte read: a1 = the byte & 7, or 0 ; a2 = the program's end ; + 0x1aac *)
  Lemma a14A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (Z.land (u8_val v P) 7))
                                 (wz (mv_frame_end v)) y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A14_K1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A14_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A14_ENTRY, A14_K1 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; ld a2,32(s10) the end ; bgeu a0,a2 (taken = exhausted) *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a1,0(a0) ; and a1,a1,7 ; j + 0x1aac *)
        zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; li a1,0 (+ 0x1aa8) ; falls into + 0x1aac *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a14A_s3]: + 0x1aac (a2 = the end, a1 = bs): the SECOND inlined byte read, FOR position < end: a4 = the
      position ; a3 = the byte ; a5 = the program's base, a6 = the position after (kept for the fused third read) ;
      + 0x1adc *)
  Lemma a14A_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (bs : Z)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= bs < 8 -> mv_pc v < mv_frame_end v ->
    (forall (m' : mem) (y10 y17 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz bs) (wz (mv_frame_end v))
                                 (wz (u8_val v P)) (wz (mv_pc v)) (wz (mv_prog v)) (wz (mv_pc v + 1)) y17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A14_K3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz bs) (wz (mv_frame_end v)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A14_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS BSR LT KH. unfold A14_K1, A14_K3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a4,16(s10) the position ; bgeu a4,a2 (not taken) *)
    zstep. zstep. brF_f K2. try clear K2.
    rd_hitS v P. rd_rwS v P KH.
    destruct (Z.eqb_spec ks 0) as [K0|KN].
    - subst ks. zstep. brF_t0 G4.
      (* lbu a3,0(a0) *)
      zstep.
      eapply KH; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - rd_slowS v ks.
      zstep.
      eapply KH; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a14A_s3m]: + 0x1aac (a2 = the end, a1 = bs), THE OTHER PATH OF a14A_s3: the program is exhausted (position >=
      end), so both later readers read 0: a4 = the position ; s3 = 0 (the flag) ; the reservoir's two words stored as
      ONE 8-byte word, `sd a0,576(s10)` with a0 = 7 << 32 (bits 0, count 7: V's record is set_bits v 0 7, the
      position does not move) ; s2 = bs + 8 (= iwb5S bs 0) ; + 0x1b20. The two 4-byte cells of V's record are one
      8-byte cell under the store: ASegKitA's vat_bits_joinS / vat_bits_splitS. *)
  Lemma a14A_s3m : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (bs : Z)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> mem_inv psegs m -> u8_pre vA v P ->
    amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= bs < 8 -> mv_frame_end v <= mv_pc v ->
    (forall (m' : mem) (y10 : word),
       VAT psegs m' vA (set_bits v 0 7) -> mem_inv psegs m' ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz bs) (wz (mv_frame_end v)) x13
                                 (wz (mv_pc v)) x15 x16 x17
                                 (wz (bs + 8)) (wz 0) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A14_ZH) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz bs) (wz (mv_frame_end v)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A14_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI PRE RV FV BSR GE K. unfold A14_K1, A14_ZH, VSIZE in *.
    pose proof PRE as (WF & _).
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rfe.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (vat_bits_joinS psegs m vA v WF V) as V8. clear V. unfold vcells_lo in V8. cbn [app] in V8.
    (* ld a4,16(s10) ; bgeu a4,a2 (taken) *)
    zstep. zstep. brF_t K2. try clear K2.
    (* li s3,0 ; li a0,7 ; sll a0,a0,32 ; sd a0,576(s10) ; add s2,a1,8 *)
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [refine (vat_bits_splitS psegs _ vA v _ 0 7 WF _ V8); le_bytes_eqS| exact MI| exact MU| exact WM].
  Qed.

  (* the tail of a14A_s4, from + 0x2b0c (a0 = the third byte or 0 ; a3 = b2 ; a1 = bs): the flag's reservoir store,
     b2 % 5, s3 = the flag, the five-way branch to + 0x1b20 *)
  Local Ltac sw14r bs b2 B2R K V PB MI MU WM :=
    (* li s2,0 ; li a2,7 ; srl a4,a0,1 ; sw a4,576(s10) ; sw a2,580(s10) ; li a2,205 ; mul a2,a3,a2 ; srl a2,a2,10 ;
       sub a3,a3,a2 ; sll a2,a2,2 ; sub a3,a3,a2 ; zext.b a2,a3 ; li a3,1 ; and s3,a0,1 *)
    lazymatch goal with |- context [Z.land ?e 255] =>
      let EQ := fresh "EQ5" in let bb := fresh "bb" in let Hb := fresh "Hb" in
      assert (EQ : Z.land e 255 = b2 mod 5)
        by (clear - B2R; revert b2 B2R; intros bb Hb; symmetry; byte_eq20 bb Hb);
      rewrite EQ; clear EQ end;
    let MR := fresh "MR" in let mm := fresh "mm" in let C5 := fresh "C5" in let E := fresh "E" in
    pose proof (Z.mod_pos_bound b2 5 ltac:(lia)) as MR;
    set (mm := b2 mod 5) in *; clearbody mm;
    assert (C5 : mm = 0 \/ mm = 1 \/ mm = 2 \/ mm = 3 \/ mm = 4) by lia;
    destruct C5 as [E|[E|[E|[E|E]]]]; subst mm; cbn [iwb5S] in K;
    (* blt a3,a2 *)
    zstep;
    [ (* 0: blt not taken ; bnez a2 not taken ; j + 0x1b1c ; add s2,a1,8 *)
      brN14; zstep; brN14; zstep; zstep
    | (* 1: blt not taken ; bnez taken ; li a0,1 ; beq a2,a0 taken ; li a0,-8 ; sub s2,a0,a1 ; j + 0x1b20 *)
      brN14; zstep; brT14; zstep; zstep; brT14; zstep; zstep; zstep
    | (* 2: blt taken ; li a0,2 ; beq a2,a0 taken (+ 0x3928) ; add s2,a1,24 ; j + 0x1b20 *)
      brT14; zstep; zstep; brT14; zstep; zstep
    | (* 3: blt taken ; li a0,2 ; beq not taken ; li a0,3 ; beq taken (+ 0x2b7c) ; add s2,a1,40 ; j + 0x1b20 *)
      brT14; zstep; zstep; brN14; zstep; zstep; brT14; zstep; zstep
    | (* 4: blt taken ; li a0,2 ; beq not taken ; li a0,3 ; beq not taken ; j + 0x1b20 *)
      brT14; zstep; zstep; brN14; zstep; zstep; brN14; zstep ];
    (* case 1: the stepper leaves - 8 - bs as the word of 2^64 - 8 - bs: the same word *)
    try (replace (wz (18446744073709551608 - bs)) with (wz (-8 - bs))
           by (apply Z_to_bv_eqm; replace (18446744073709551608 - bs) with (-8 - bs + 1 * 2 ^ 64) by lia;
               rewrite Z.mod_add by lia; reflexivity));
    (eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM]).

  (** [a14A_s4]: + 0x1adc (V's record is the second read's ; a6 = the position, a4 = it less 1, a5 = the program's
      base, a2 = its end, a3 = b2 = the second byte, a1 = bs): THE FLAG from an empty reservoir: the THIRD inlined
      byte read, FUSED (no reload ; the position + 1 is stored as a4 + 2), or 0 ; bits := the byte >> 1 ;
      count := 7 ; s3 = the byte & 1 ; s2 = iwb5S bs (b2 mod 5) ; + 0x1b20 *)
  Lemma a14A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (bs b2 : Z)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= bs < 8 -> 0 <= b2 < 256 ->
    (forall (m' : mem) (y10 y12 y13 y14 : word),
       VAT psegs m' vA (set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7) ->
       u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz bs) y12 y13 y14
                                 (wz (mv_prog v)) (wz (mv_pc v)) x17
                                 (wz (iwb5S bs (b2 mod 5))) (wz (Z.land (u8_val v P) 1)) x20 x21 (wz SHB)
                                 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A14_ZH) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz bs) (wz (mv_frame_end v)) (wz b2)
                              (wz (mv_pc v - 1)) (wz (mv_prog v)) (wz (mv_pc v)) x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A14_K3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS BSR B2R K. unfold A14_K3, A14_ZH in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* bltu a6,a2 *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. try clear K2.
      rd_hit0S v P.
      (* add a4,a4,2 ; add a0,a5,a6 ; sd a4,16(s10) ; srl a2,a0,3 ; add a2,a2,s6 *)
      zstep. zstep. zstep. zstep. zstep.
      replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in * by lia.
      rd_hit1S v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; j + 0x2b0c *)
        zstep. zstep.
        do 7 zstep.
        do 7 zstep.
        sw14r bs b2 B2R K V PB MI MU WM.
      + rd_slowS v ks.
        zstep. zstep.
        do 7 zstep.
        do 7 zstep.
        sw14r bs b2 B2R K V PB MI MU WM.
    - (* the program is exhausted: bltu not taken ; j + 0x2b08 ; li a0,0 *)
      brF_f K2. try clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      do 7 zstep.
      do 7 zstep.
      sw14r bs b2 B2R K V PB MI MU WM.
  Qed.

  (** [a14A_cap]: + 0x1b20: the inlined dsl_zalloc's head: a0 = used + [S1 + 264] ; the live cap (used + 128 over
      4 MiB -> the SKIP tail + 0x2ba0) | a0 = 128 ; jal tramp_alloc_raw_malloc *)
  Lemma a14A_cap : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (used : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= used < 2 ^ 62 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
    rw_cells psegs m (vA + 184) [C8 (wz used)] -> rw_cells psegs m (S1 + 264) [C8 (wz A14_CAPC)] ->
    rng RNG (vA + 184) 8 -> rng RNG (S1 + 264) 8 ->
    (A14_LIVE < used + A14_NODE -> forall y10 y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A14_SKIP) fc None m (seg_rom psegs))) ->
    (used + A14_NODE <= A14_LIVE -> forall y11 y12 : word,
       evtF psegs RNG Q (MS (mkR (wz A14_RET_MAL) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A14_NODE) y11 y12 x13 x14
                                 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A14_ZH) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros UR S0 S1H V0 VH CU CC RU RC KX KM.
    unfold A14_ZH, A14_SKIP, A14_RET_MAL, A14_CAPC, ASpFrame.A_ZCAP_80, A14_NODE, A14_LIVE in *.
    (* ld a0,184(s10) ; lui a1 ; ld a2,264(s1) ; add a0,a0,a2 ; addw a1,a1,-1 ; bgeu a0,a1 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z_le_dec (used + 128) 4194304) as [LE|GT].
    - brF_t B0. try clear B0.
      (* li a0,128 ; jal tramp_alloc_raw_malloc *)
      zstep. zstep. eapply KM. lia.
    - brF_f B0. try clear B0.
      (* j + 0x2ba0 *)
      zstep. eapply KX. lia.
  Qed.

  (** [a14A_mal]: back from the malloc (a0 = p): p == NULL -> + 0x2ba0 | s8 = p ; __asan_memset(p, 0, 128) *)
  Lemma a14A_mal : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A14_SKIP) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A14_RET_MSET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) (wz A14_NODE)
                                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz p) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A14_RET_MAL)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR K0 K1. unfold A14_RET_MAL, A14_RET_MSET, A14_SKIP, A14_NODE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1b44))) by (cbn; lia).
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_f B0. try clear B0.
      (* j + 0x2ba0 *)
      zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      (* mv s8,a0 ; li a2,128 ; li a1,0 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [a14A_link]: back from the memset (s8 = p): s6 := [S1 + 456] (the shadow base) ; the node's two header words
      behind their shadow checks (V's list head through &V.arena = [S1 + 496]) ; V's list head and used bytes ;
      a0 = p + 80 behind its shadow check ; + 0x1bc8 *)
  Lemma a14A_link : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p used : Z) (hd n0 n1 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 128 -> 0 <= used < 2 ^ 62 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
    mem_inv psegs m ->
    u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 80) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (vA + 176) [C8 hd] -> rw_cells psegs m (vA + 184) [C8 (wz used)] ->
    rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
    (p + 16 <= vA + 176 \/ vA + 192 <= p) ->
    (* r2: the p + 80 shadow check comes after V's two stores, so its shadow byte must be apart from them *)
    (Z.shiftr (p + 80) 3 + SHB + 1 <= vA + 176 \/ vA + 192 <= Z.shiftr (p + 80) 3 + SHB) ->
    rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 80) 3 + SHB) 1 ->
    rng RNG (S1 + 456) 8 -> rng RNG (S1 + 496) 8 ->
    rng RNG (vA + 176) 8 -> rng RNG (vA + 184) 8 -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
    (forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' p [C8 hd] -> rw_cells psegs m' (p + 8) [C8 (wz A14_NODE)] ->
       rw_cells psegs m' (vA + 176) [C8 (wz p)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + A14_NODE))] ->
       forall (y11 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 80)) y11 x12 x13 x14
                                 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 (wz p) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A14_KH) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz p) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A14_RET_MSET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP UR S0 S1H V0 VH MI SH0 SH8 SH80 C456 C496 CV0 CV8 CP0 CP8 SEPV SEPS R0 R8 R80 R456 R496
      RV0 RV8 RP0 RP8 K.
    unfold A14_RET_MSET, A14_KH, A14_NODE in *.
    pose proof (blk_factsS p 128 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (PSH (p + 80) ltac:(lia)) as (SA80 & SEP80).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1b5c))) by (cbn; lia).
    pose proof (munch_refl [(p, p + 16); (vA + 176, vA + 192)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* srl a0,s8,3 ; ld s6,456(s1) the shadow base ; add a0,a0,s6 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. zstep. sh1 SH0. zstep. zstep. brF_t0 B0.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s8,8 ; sd a1,0(s8) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,s6 ; lbu a1,0(a1) ; beqz a1 *)
    zstep. zstep. sh1 SH8. zstep. zstep. brF_t0 B1.
    (* li a0,128 ; sd a0,8(s8) ; ld a1,184(s10) ; add a0,s8,80 ; add a1,a1,128 ; sd s8,176(s10) ; sd a1,184(s10) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,s6 ; lbu a1,0(a1) ; beqz a1 *)
    zstep. zstep. sh1 SH80. zstep. zstep. brF_t0 B2.
    eapply K; eassumption.
  Qed.

  (** [a14A_hooks]: + 0x1bc8 (s6 = SHB, s8 = p, s3 = the flag fl, s2 = the window bits, s4 = the op index k): the two
      allocator hooks into the block's z_stream (p + 80 and p + 88, the second behind its shadow check ; the hook
      addresses masked by fa_ready = 1, so the hooks themselves) ; s5 := s4 ; s8 = d = p + 16 ;
      fl = 1 -> inflateInit_(d, version, 112) | fl = 0 -> inflateInit2_(d, s2, version, 112) *)
  Lemma a14A_hooks : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p fl : Z) (wbw k4 z80 z88 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 128 -> 0 <= fl <= 1 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> AddrA.img_hi <= p ->
    mem_inv psegs m ->
    u8ro psegs m (Z.shiftr (p + 88) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 184) [C8 (wz A14_P394)] ->
    rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)] ->
    rw_cells psegs m (p + 80) [C8 z80; C8 z88] ->
    rng RNG (Z.shiftr (p + 88) 3 + SHB) 1 ->
    rng RNG (S1 + 184) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG (p + 80) 16 ->
    (forall m' : mem, fl = 1 -> munch [(p + 80, p + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (p + 80) [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)] ->
       forall (y13 : word),
       evtF psegs RNG Q (MS (mkR (wz A14_RET_I1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 16)) (wz A14_VERSION)
                                 (wz 112) y13 x14 x15 x16 x17 wbw (wz fl) k4 k4 (wz SHB) x23 (wz (p + 16)) x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateInit_) fc None m' (seg_rom psegs))) ->
    (forall m' : mem, fl = 0 -> munch [(p + 80, p + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (p + 80) [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)] ->
       evtF psegs RNG Q (MS (mkR (wz A14_RET_I2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 16)) wbw (wz A14_VERSION)
                                 (wz 112) x14 x15 x16 x17 wbw (wz fl) k4 k4 (wz SHB) x23 (wz (p + 16)) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateInit2_) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14
                              x15 x16 x17 wbw (wz fl) k4 x21 (wz SHB) x23 (wz p) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A14_KH) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP FLR S0 SH PIM MI SH88 C184 FAR CB RS88 R184 RIMG RB K1 K0.
    unfold A14_KH, A14_RET_I1, A14_RET_I2, A14_VERSION, A14_P394 in *.
    pose proof (blk_factsS p 128 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 88) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (munch_refl [(p + 80, p + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a0,184(s1) ; lbu a1,260(a0) fa_ready ; auipc a0 ; add a0 (the zalloc hook) ; neg a2,a1 ; and a2,a2,a0 ;
       add a0,s8,88 ; sd a2,80(s8) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* srl a2,a0,3 ; add a2,a2,s6 ; lbu a2 shadow(p + 88) ; beqz a2 *)
    zstep. zstep. sh1 SH88. zstep. zstep. brF_t0 B1.
    (* mv s5,s4 ; add s8,s8,16 ; neg a1,a1 ; auipc a2 ; add a2 (the zfree hook) ; and a1,a1,a2 ; sd a1,0(a0) ;
       bnez s3 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec fl 0) as [FZ|FN].
    - subst fl. brN14.
      (* j + 0x3880 ; auipc a0 ; add a2 (the version) ; li a3,112 ; mv a0,s8 ; mv a1,s2 ; jal inflateInit2_ *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K0; [reflexivity| exact MU| exact WM| assumption| eassumption].
    - assert (F1 : fl = 1) by lia. subst fl. brT14.
      (* auipc a0 ; add a1 (the version) ; li a2,112 ; mv a0,s8 ; jal inflateInit_ *)
      zstep. zstep. zstep. zstep. zstep.
      eapply K1; [reflexivity| exact MU| exact WM| assumption| eassumption].
  Qed.

  (** [a14A_i1]: back from inflateInit_ (a0 = rcw): s4 = rc ; s2 = 15 ; dsl_note(V, .str.55, 15, the flag, rc) *)
  Lemma a14A_i1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw flw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A14_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT56) (wz 15) flw rcw
                              x15 x16 x17 (wz 15) flw rcw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 flw x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A14_RET_I1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A14_RET_I1, A14_RET_NOTE, A_FMT56 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1c34))) by (cbn; lia).
    (* mv s4,a0 ; li s2,15 ; j + 0x389c ; auipc a0 ; add a1 (.str.55) ; mv a0,s10 ; mv a2,s2 ; mv a3,s3 ; mv a4,s4 ;
       jal dsl_note *)
    do 10 zstep. exact K.
  Qed.

  (** [a14A_i2]: back from inflateInit2_ (a0 = rcw): s4 = rc ; dsl_note(V, .str.55, the window bits, the flag, rc) *)
  Lemma a14A_i2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw flw wbw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A14_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT56) wbw flw rcw
                              x15 x16 x17 wbw flw rcw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              wbw flw x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A14_RET_I2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A14_RET_I2, A14_RET_NOTE, A_FMT56 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3898))) by (cbn; lia).
    (* mv s4,a0 ; auipc a0 ; add a1 (.str.55) ; mv a0,s10 ; mv a2,s2 ; mv a3,s3 ; mv a4,s4 ; jal dsl_note *)
    do 8 zstep. exact K.
  Qed.

  (** [a14A_noted]: back from the note (s4 = rc, s8 = d, s2 = the window bits wb, s5 = the op index k): rc = 0 ->
      dsl_hput(V, 4, d, wb + 64) | else s3 := s5 ; note_msg(V, d) *)
  Lemma a14A_noted : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv wb : Z) (dw k5 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    -2 ^ 31 <= rcv < 2 ^ 31 ->
    (rcv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A14_RET_MSG) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) dw x12 x13 x14 x15 x16 x17
                                 (wz wb) k5 (wz rcv) k5 x22 x23 dw x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_note_msg) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       evtF psegs RNG Q (MS (mkR (wz A14_RET_HPUT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 4) dw (wz (wb + 64)) x14
                                 x15 x16 x17 (wz wb) x19 (wz rcv) k5 x22 x23 dw x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_hput) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz wb) x19 (wz rcv) k5 x22 x23 dw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A14_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR K1 K0. unfold A14_RET_NOTE, A14_RET_MSG, A14_RET_HPUT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x38b8))) by (cbn; lia).
    (* beqz s4 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_t0 B0.
      (* add a3,s2,64 ; li a1,4 ; mv a0,s10 ; mv a2,s8 ; jal dsl_hput *)
      zstep. zstep. zstep. zstep. zstep. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* mv s3,s5 ; mv a0,s10 ; mv a1,s8 ; jal note_msg *)
      zstep. zstep. zstep. zstep. exact (K1 R1).
  Qed.

  (** [a14A_put]: back from dsl_hput: s4 := s5 (the op index, as A14_accA.accA_rc0 reads it) ; j + 0x2adc (the rc 0
      accounting) *)
  Lemma a14A_put : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (k5 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 k5 k5 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A14_ACC0) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 k5 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A14_RET_HPUT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A14_RET_HPUT, A14_ACC0 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3908))) by (cbn; lia).
    (* mv s4,s5 ; j + 0x2adc *)
    zstep. zstep. exact K.
  Qed.
End Seg14.
