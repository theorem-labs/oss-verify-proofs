(*                      (api r2         , ASan pin                            , lps         ): the MACHINE WALK of the
   ASan arm 15 (dsl.c OP_INF_RESET, row A_A15, statement                ), INLINED in target_run. Symbol + offset only.
   Route: the 11-15         D17b/DUA/Sp/A15_segA.v (its lemma forms, evtF over the footprint RNG), carried to the r2 code
   (listing:                                             ) and the r2 register file (ArmStmtA.arm_regsA: sp = s1 = S1,
   s6 = SHB, s10 = V, op index in s4; the arm parks it in s8 on the Reset2 path and puts it back at +0x570c).
   Pieces (target_run + offset):
     a15A_s0   +0xfd0:  hn := 0 (the out slot 568(s1)) ; a1 = &hn ; a0 = V ; jal want_inf          (ra +0xfe0)
     a15A_s1   +0xfe0:  s2 = s ; the FIRST inlined byte read (pc < fe: the shadow check, stub +0x58e4) -> +0x1018,
                        or no byte -> +0x208c
     a15A_s2   +0x1018: s == NULL -> s8 = 2, the accounting tail +0x5660 | which = the byte & 1 (s3), s5 = WB_OF hn ;
                        which 0 -> inflateReset(s) (ra +0x20a0) | which 1 -> +0x1038
     a15A_s2n  +0x208c: (no byte) s == NULL -> the tail | s5 = WB_OF hn ; inflateReset(s)
     a15A_r0   +0x20a0: back from inflateReset: s6 = rc, s3 = 0 ; dsl_note(V, .str.56, s3, s5, s6)     (ra +0x572c)
     a15A_rd2  +0x1038: the base byte (the second inlined read) -> +0x3e04
     a15A_rd3  +0x3e04: the mode byte (the third read), nwb (ASegKitA.iwb5S) ; jal inflateReset2       (ra +0x3e80)
     a15A_r2   +0x3e80: back from inflateReset2: rc != 0 -> the note | rc = 0 -> the inlined dsl_hset's scan
     a15A_scan +0x48c4: the scan (ASegKitA.r2_scanA) -> a15A_hit +0x5700 | a15A_nf +0x5708 ; then the note
     a15A_end  +0x572c: back from dsl_note: s8 = (rc != 0), s4 = the op index ; -> the accounting tail +0x5660
   (                   the row's walk piece, as          's A_A23_head; was kitsA/Priv15/A_A15_walk.v, k15, unchanged
   below this header.) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* image-free: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASegKitA.   (*          's kit (rd_*, iwb5S, r2_scanA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A15_ENTRY    : Z := (addr! (AddrA.f_target_run + 0xfd0)).    (** = ArmStmtA.A_ARM_ENTRY 15 *)
Definition A15_RET_WI   : Z := (addr! (AddrA.f_target_run + 0xfe0)).    (** ra of [jal want_inf] *)
Definition A15_RD1      : Z := (addr! (AddrA.f_target_run + 0x1018)).   (** the first read done: bnez s2 *)
Definition A15_NOB      : Z := (addr! (AddrA.f_target_run + 0x208c)).   (** no byte: beqz s2 *)
Definition A15_W1       : Z := (addr! (AddrA.f_target_run + 0x1038)).   (** which 1: the base byte *)
Definition A15_RET_R0   : Z := (addr! (AddrA.f_target_run + 0x20a0)).   (** ra of [jal inflateReset] *)
Definition A15_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x572c)).   (** ra of [jal dsl_note] *)
Definition A15_ACCT     : Z := (addr! (AddrA.f_target_run + 0x5660)).   (** the accounting tail (rc in s8, op in s4) *)
Definition A15_FMT      : Z := AddrA.d___str__56.                       (** the note's format (auipc +0x5710 ; add 1896) *)
Definition A15_K3       : Z := (addr! (AddrA.f_target_run + 0x3e04)).   (** the mode byte *)
Definition A15_RET_R2   : Z := (addr! (AddrA.f_target_run + 0x3e80)).   (** ra of [jal inflateReset2] *)
Definition A15_SCAN     : Z := (addr! (AddrA.f_target_run + 0x48c4)).   (** the inlined dsl_hset's scan head *)
Definition A15_HIT      : Z := (addr! (AddrA.f_target_run + 0x5700)).   (** the scan hit *)
Definition A15_NF       : Z := (addr! (AddrA.f_target_run + 0x5708)).   (** after the scan (s6 = 0): mv s5,s4 *)

(** [and s3,a0,1] of a byte *)
Lemma land1A15 : forall b, 0 <= b -> Z.land b 1 = b mod 2.
Proof. intros b Hb. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

(* a branch on literal operands, taken / not taken: the stepper may already have resolved it (11-15 A15_segA) *)
Ltac brT15 := let B := fresh "B" in brF_t0 B.
Ltac brN15 := let B := fresh "B" in first [ brF_f B; try clear B | shk ].

Section Seg15A.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)

  (** [a15A_s0] +0xfd0: sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_inf *)
  Lemma a15A_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hv : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 568) [C8 hv] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 568) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] -> mem_inv psegs m' -> munch [(S1 + 568, S1 + 576)] m m' ->
       wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A15_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_inf) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A15_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC MI S0 SH RS K. unfold A15_ENTRY, A15_RET_WI in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_inf *)
    zstep. zstep. zstep. zstep.
    eapply K; try eassumption.
  Qed.

  (** [a15A_s1] +0xfe0 (a0 = the stream word pw): ld a1,16(s10) (pc) ; ld a2,32(s10) (fe) ; mv s2,a0 ;
      bltu a1,a2 -> +0xff4: the read (ld a3,0(s10) ; add a4,a1,1 ; sd a4,16(s10) ; add a0,a3,a1 ; srl a5,a0,3 ;
      add a5,a5,s6 ; lb a5 ; beqz a5 -> +0x1018, else the partial granule at +0x58e4) | j +0x208c *)
  Lemma a15A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pw : word) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y15 y16 : word),
       mv_pc v < mv_frame_end v ->
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_prog v + mv_pc v)) (wz (mv_pc v))
                                 (wz (mv_frame_end v)) (wz (mv_prog v)) (wz (mv_pc v + 1)) y15 y16 x17
                                 pw x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A15_RD1) fc None m' (seg_rom psegs))) ->
    (mv_frame_end v <= mv_pc v ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw (wz (mv_pc v)) (wz (mv_frame_end v)) x13 x14
                                 x15 x16 x17 pw x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A15_NOB) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A15_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS KR KN. unfold A15_RET_WI, A15_RD1, A15_NOB in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xfe0))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a1,16(s10) ; ld a2,32(s10) ; mv s2,a0 ; bltu a1,a2 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. try clear K2.
      rd_hitS v P. rd_rwS v P KR.
      destruct (Z.eqb_spec ks 0) as [K0|KN0].
      + subst ks. zstep. brF_t0 G4.
        eapply KR; [exact LT| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        eapply KR; [exact LT| vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - brF_f K2. try clear K2.
      (* j +0x208c *)
      zstep. exact (KN GE).
  Qed.

  (** [a15A_s2] +0x1018 (the read done: a0 = prog + pc): bnez s2 -> +0x1020 | j +0x20ac ; li s8,2 ; j +0x5660.
      +0x1020: lbu a0,0(a0) (which) ; lbu a5,568(s1) ; and s3,a0,1 ; add s5,a5,-64 ; bnez s3 -> +0x1038 |
      j +0x2098 ; mv a0,s2 ; jal inflateReset. Reads only: the memory does not move. *)
  Lemma a15A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pw hn : Z) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x15 x16 x17 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pw < 2 ^ 64 -> 0 <= hn < 2 ^ 64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    u8_pre vA v P -> mv_pc v < mv_frame_end v -> u8ro psegs m (mv_prog v) P -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG (mv_prog v) (mv_prog_len v) ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> rng RNG (S1 + 568) 8 ->
    (pw = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_prog v + mv_pc v)) (wz (mv_pc v))
                                 (wz (mv_frame_end v)) (wz (mv_prog v)) (wz (mv_pc v + 1)) x15 x16 x17
                                 (wz pw) x19 x20 x21 (wz SHB) x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A15_ACCT) fc None m (seg_rom psegs))) ->
    (forall (y15 : word), pw <> 0 -> u8_val v P mod 2 = 0 ->
       evtF psegs RNG Q (MS (mkR (wz A15_RET_R0) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pw) (wz (mv_pc v))
                                 (wz (mv_frame_end v)) (wz (mv_prog v)) (wz (mv_pc v + 1)) y15 x16 x17
                                 (wz pw) (wz 0) x20 (wz (DslZlib.WB_OF hn)) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateReset) fc None m (seg_rom psegs))) ->
    (forall (y10 y15 : word), pw <> 0 -> u8_val v P mod 2 = 1 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_pc v))
                                 (wz (mv_frame_end v)) (wz (mv_prog v)) (wz (mv_pc v + 1)) y15 x16 x17
                                 (wz pw) (wz 1) x20 (wz (DslZlib.WB_OF hn)) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A15_W1) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_prog v + mv_pc v)) (wz (mv_pc v))
                              (wz (mv_frame_end v)) (wz (mv_prog v)) (wz (mv_pc v + 1)) x15 x16 x17
                              (wz pw) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A15_RD1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR HR S0 SH PRE LT PB RP FP C568 R568 KS K0 K1.
    unfold A15_RD1, A15_ACCT, A15_RET_R0, A15_W1 in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe.
    unfold zu64 in Rpc, Rpg, Rfe.
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    (* bnez s2 *)
    zstep.
    destruct (Z.eq_dec pw 0) as [P0|P1].
    - subst pw. brF_f B0. try clear B0.
      (* j +0x20ac ; li s8,2 ; j +0x5660 *)
      zstep. zstep. zstep. exact (KS eq_refl).
    - brF_t B0. try clear B0.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite EU, ZB in K0, K1.
      pose proof (c8_split1A psegs m (S1 + 568) _ C568) as NB. rewrite Z_to_bv_unsigned in NB. clear C568.
      (* lbu a0,0(a0) ; lbu a5,568(s1) ; and s3,a0,1 ; add s5,a5,-64 *)
      zstep. zstep. zstep. zstep.
      rewrite (wb_of_byteA hn HR).
      rewrite ?(land1A15 (bv_unsigned b)) by lia.
      pose proof (Z.mod_pos_bound (bv_unsigned b) 2 ltac:(lia)) as WR.
      (* bnez s3 *)
      zstep.
      destruct (Z.eq_dec (bv_unsigned b mod 2) 0) as [W0|W1].
      + rewrite W0 in *. brF_f B1. try clear B1.
        (* j +0x2098 ; mv a0,s2 ; jal inflateReset *)
        zstep. zstep. zstep.
        eapply K0; [exact P1| lia].
      + assert (W1' : bv_unsigned b mod 2 = 1) by lia. rewrite W1' in *. brF_t B1. try clear B1.
        eapply K1; [exact P1| lia].
  Qed.

  (** [a15A_s2n] +0x208c (no byte): beqz s2 -> +0x20ac ; li s8,2 ; j +0x5660 | lbu a0,568(s1) ; add s5,a0,-64 ;
      mv a0,s2 ; jal inflateReset *)
  Lemma a15A_s2n : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pw hn : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pw < 2 ^ 64 -> 0 <= hn < 2 ^ 64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> rng RNG (S1 + 568) 8 ->
    (pw = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pw) x11 x12 x13 x14 x15 x16 x17
                                 (wz pw) x19 x20 x21 (wz SHB) x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A15_ACCT) fc None m (seg_rom psegs))) ->
    (pw <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A15_RET_R0) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pw) x11 x12 x13 x14 x15 x16 x17
                                 (wz pw) x19 x20 (wz (DslZlib.WB_OF hn)) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateReset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pw) x11 x12 x13 x14 x15 x16 x17
                              (wz pw) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A15_NOB) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR HR S0 SH C568 R568 KS K0.
    unfold A15_NOB, A15_ACCT, A15_RET_R0 in *.
    (* beqz s2 *)
    zstep.
    destruct (Z.eq_dec pw 0) as [P0|P1].
    - subst pw. brF_t B0. try clear B0.
      (* li s8,2 ; j +0x5660 *)
      zstep. zstep. exact (KS eq_refl).
    - brF_f B0. try clear B0.
      pose proof (c8_split1A psegs m (S1 + 568) _ C568) as NB. rewrite Z_to_bv_unsigned in NB. clear C568.
      (* lbu a0,568(s1) ; add s5,a0,-64 ; mv a0,s2 ; jal inflateReset *)
      zstep. zstep. rewrite (wb_of_byteA hn HR). zstep. zstep.
      exact (K0 P1).
  Qed.

  (** [a15A_r0] +0x20a0 (back from inflateReset: a0 = rcw): mv s6,a0 ; li s3,0 ; j +0x5710 ; auipc a0 ;
      add a1,a0,1896 (.str.56) ; mv a0,s10 ; mv a2,s3 ; mv a3,s5 ; mv a4,s6 ; jal dsl_note *)
  Lemma a15A_r0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw wbw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A15_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A15_FMT) (wz 0) wbw rcw
                              x15 x16 x17 x18 (wz 0) x20 wbw rcw x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 wbw x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A15_RET_R0)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A15_RET_R0, A15_RET_NOTE, A15_FMT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x20a0))) by (cbn; lia).
    do 10 zstep. exact K.
  Qed.

  (** [a15A_rd2] +0x1038 (which 1; v = the record after the first read: a1 = pc - 1, a4 = pc, a2 = fe, a3 = prog):
      bltu a4,a2 -> +0x1040: the SECOND read (add a1,a1,2 ; add a0,a3,a4 ; sd a1,16(s10) ; srl a1,a0,3 ;
      add a1,a1,s6 ; lb a1 ; beqz a1 -> +0x1060, else the partial granule at +0x5de0) ; +0x1060: mv s8,s4 ;
      lbu a1,0(a0) ; and a1,a1,7 ; j +0x3e04 | j +0x3dfc ; mv s8,s4 ; li a1,0 *)
  Lemma a15A_rd2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    1 <= mv_pc v ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (Z.land (u8_val v P) 7))
                                 (wz (mv_frame_end v)) (wz (mv_prog v)) y14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x20 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A15_K3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_pc v - 1)) (wz (mv_frame_end v))
                              (wz (mv_prog v)) (wz (mv_pc v)) x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A15_W1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS PC1 K. unfold A15_W1, A15_K3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* bltu a4,a2 *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. try clear K2.
      rd_hit0S v P.
      (* add a1,a1,2 ; add a0,a3,a4 ; sd a1,16(s10) ; srl a1,a0,3 ; add a1,a1,s6 *)
      zstep. try replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in * by lia.
      zstep. zstep. zstep. zstep.
      rd_hit1S v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN0].
      + subst ks. zstep. brF_t0 G4.
        (* mv s8,s4 ; lbu a1,0(a0) ; and a1,a1,7 ; j +0x3e04 *)
        zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - brF_f K2. try clear K2.
      (* j +0x3dfc ; mv s8,s4 ; li a1,0 *)
      zstep. zstep. zstep.
      rd_missS v P. rd_rwS v P K. change (Z.land 0 7) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (* +0x3e2c, the byte at a0: m5 = the byte % 5 (lbu ; li a2,205 ; mul ; srl 10 ; sll a3,a2,2 ; subw ; subw ;
     zext.b), the five-way branch (a1 = bs) to +0x3e74, then mv a0,s2 ; mv a1,s4 ; jal inflateReset2 *)
  (* the head, one sentence: the 8 steps of m5, the five cases, li a2,1 ; li s4,0 ; blt a2,a0 (leaves 5 goals, m5 = 0 .. 4) *)
  Local Ltac sw15a b BR K :=
    do 8 zstep;
    modk_fixS b BR 5;
    let MR := fresh "MR" in let mm := fresh "mm" in let C5 := fresh "C5" in let E := fresh "E" in
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as MR;
    set (mm := bv_unsigned b mod 5) in *; clearbody mm;
    assert (C5 : mm = 0 \/ mm = 1 \/ mm = 2 \/ mm = 3 \/ mm = 4) by lia;
    destruct C5 as [E|[E|[E|[E|E]]]]; subst mm; cbn [iwb5S] in K;
    zstep; zstep; zstep.
  (* the end of every case, at +0x3e74: mv a0,s2 ; mv a1,s4 ; jal inflateReset2 ; case 1 leaves - 8 - bs as the word of
     2^64 - 8 - bs (the same word) *)
  Local Ltac sw15fin K V PB MI MU WM :=
    zstep; zstep; zstep;
    try (lazymatch goal with |- context [wz (18446744073709551608 - ?bs)] =>
           replace (wz (18446744073709551608 - bs)) with (wz (-8 - bs))
             by (apply Z_to_bv_eqm; replace (18446744073709551608 - bs) with (-8 - bs + 1 * 2 ^ 64) by lia;
                 rewrite Z.mod_add by lia; reflexivity) end);
    (eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM]).
  (* the five cases, one sentence each (      Qed and every sentence in the gate) *)
  (* 0: blt not taken ; beqz a0 taken ; +0x3e70 add s4,a1,8 *)
  Local Ltac sw15c0 K V PB MI MU WM := brN15; zstep; brT15; zstep; sw15fin K V PB MI MU WM.
  (* 1: blt not taken ; beqz not taken ; li a2,1 ; bne a0,a2 not taken ; li a0,-8 ; sub s4,a0,a1 ; j *)
  Local Ltac sw15c1 K V PB MI MU WM :=
    brN15; zstep; brN15; zstep; zstep; brN15; zstep; zstep; zstep; sw15fin K V PB MI MU WM.
  (* 2: blt taken ; +0x49e8 li a2,2 ; beq a0,a2 taken ; +0x5738 add s4,a1,24 ; j *)
  Local Ltac sw15c2 K V PB MI MU WM := brT15; zstep; zstep; brT15; zstep; zstep; sw15fin K V PB MI MU WM.
  (* 3: blt taken ; li a2,2 ; beq not taken ; li a2,3 ; bne a0,a2 not taken ; add s4,a1,40 ; j *)
  Local Ltac sw15c3 K V PB MI MU WM :=
    brT15; zstep; zstep; brN15; zstep; zstep; brN15; zstep; zstep; sw15fin K V PB MI MU WM.
  (* 4: blt taken ; li a2,2 ; beq not taken ; li a2,3 ; bne taken *)
  Local Ltac sw15c4 K V PB MI MU WM := brT15; zstep; zstep; brN15; zstep; zstep; brT15; sw15fin K V PB MI MU WM.

  (** [a15A_rd3] +0x3e04 (a1 = bs, a2 = fe, a3 = prog, s2 = s, s3 = 1, s5 = the old wb, s8 = the op index):
      ld a0,16(s10) ; bgeu a0,a2 -> +0x3e70 (add s4,a1,8) | the THIRD read (add a2,a0,1 ; add a0,a3,a0 ;
      sd a2,16(s10) ; srl a2,a0,3 ; add a2,a2,s6 ; lb a2 ; beqz a2 -> +0x3e2c, else the partial granule at
      +0x5dec) ; m5 = the byte % 5 ; s4 = iwb5S bs m5 ; inflateReset2(s, s4) *)
  Lemma a15A_rd3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (bs : Z) (pw kw wbw : word)
      (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x14 x15 x16 x17 x20 x23 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= bs < 8 ->
    (forall (m' : mem) (y12 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A15_RET_R2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pw
                                 (wz (iwb5S bs (u8_val v P mod 5))) y12 y13 x14 x15 x16 x17
                                 pw (wz 1) (wz (iwb5S bs (u8_val v P mod 5))) wbw (wz SHB) x23 kw x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateReset2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz bs) (wz (mv_frame_end v)) (wz (mv_prog v))
                              x14 x15 x16 x17 pw (wz 1) x20 wbw (wz SHB) x23 kw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A15_K3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS BSR K. unfold A15_K3, A15_RET_R2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) ; bgeu a0,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hit0S v P.
      (* add a2,a0,1 ; add a0,a3,a0 ; sd a2,16(s10) ; srl a2,a0,3 ; add a2,a2,s6 *)
      zstep. zstep. zstep. zstep. zstep.
      rd_hit1S v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN0].
      + subst ks. zstep. brF_t0 G4. sw15a b BR K.
        * sw15c0 K V PB MI MU WM.
        * sw15c1 K V PB MI MU WM.
        * sw15c2 K V PB MI MU WM.
        * sw15c3 K V PB MI MU WM.
        * sw15c4 K V PB MI MU WM.
      + rd_slowS v ks. sw15a b BR K.
        * sw15c0 K V PB MI MU WM.
        * sw15c1 K V PB MI MU WM.
        * sw15c2 K V PB MI MU WM.
        * sw15c3 K V PB MI MU WM.
        * sw15c4 K V PB MI MU WM.
    - brF_t K2. try clear K2.
      (* +0x3e70: add s4,a1,8 ; mv a0,s2 ; mv a1,s4 ; jal inflateReset2 *)
      zstep. zstep. zstep. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 5) with 0 in K. cbn [iwb5S] in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a15A_r2] +0x3e80 (back from inflateReset2: a0 = rc ; s3 = 1, s4 = the new window bits wbn, s5 = the old wb,
      s8 = the op index): beqz a0 -> +0x48b8 (add a0,s4,64 ; li a2,16 ; ld a1,192(s1) = V + 208 ; the scan) |
      mv s6,a0 ; li s3,1 ; j +0x570c ; mv s4,s8 ; the note (s3, the old wb, rc) *)
  Lemma a15A_r2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv wbn : Z) (pw kw wbw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcv < 2^31 -> -2^31 <= wbn < 2^31 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 192) [C8 (wz (vA + 208))] -> rng RNG (S1 + 192) 8 ->
    (rcv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A15_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A15_FMT) (wz 1) wbw
                                 (wz rcv) x15 x16 x17 pw (wz 1) kw wbw (wz rcv) x23 kw x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (wbn + 64)) (wz (vA + 208)) (wz 16) x13 x14
                                 x15 x16 x17 pw x19 (wz wbn) wbw x22 x23 kw x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A15_SCAN) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                              pw x19 (wz wbn) wbw x22 x23 kw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A15_RET_R2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR WR S0 SH C192 R192 KF KZ.
    unfold A15_RET_R2, A15_RET_NOTE, A15_SCAN, A15_FMT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3e80))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_t0 B0.
      (* +0x48b8: add a0,s4,64 ; li a2,16 ; ld a1,192(s1) *)
      zstep. zstep. zstep. exact (KZ eq_refl).
    - brF_f B0. try clear B0.
      (* mv s6,a0 ; li s3,1 ; j +0x570c ; mv s4,s8 ; auipc a0 ; add a1 (.str.56) ; mv a0,s10 ; mv a2,s3 ; mv a3,s5 ;
         mv a4,s6 ; jal dsl_note *)
      do 11 zstep. exact (KF R1).
  Qed.

  (** [a15A_scan] +0x48c4: THE SCAN, c turns left, at row i (a1 = the row's n cell V + 208 + 24 i, a2 = c,
      s2 = d): lw a3,-16(a1) the kind ; li a4,4 ; bne a3,a4 -> next ; ld a3,-8(a1) the pointer ; beq a3,s2 -> the
      hit +0x5700 ; next (+0x48d8): add a2,a2,-1 ; add a1,a1,24 ; bnez a2 -> again ; li s6,0 ; j +0x5708 *)
  Lemma a15A_scan : forall (c i : nat) (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (d : Z)
      (hs : list (Z * Z * Z))
      (y1 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    length hs = 16%nat -> Forall h_wf hs -> 0 <= d < 2^64 -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
    rw_cells psegs m (vA + 192) (hcells hs) -> rng RNG vA 648 ->
    (i + c = 16)%nat -> (0 < c)%nat ->
    (r2_scanA hs d i c = None ->
       forall (z11 z12 z13 z14 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 z11 z12 z13 z14 x15 x16 x17
                                 (wz d) x19 x20 x21 (wz 0) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A15_NF) fc None m (seg_rom psegs))) ->
    (forall (j : nat) (n : Z) (z12 z13 z14 : word),
       r2_scanA hs d i c = Some j -> nth_error hs j = Some (4, d, n) ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (vA + 208 + 24 * Z.of_nat j)) z12 z13 z14
                                 x15 x16 x17 (wz d) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A15_HIT) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (vA + 208 + 24 * Z.of_nat i))
                              (wz (Z.of_nat c)) x13 x14 x15 x16 x17
                              (wz d) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A15_SCAN) fc None m (seg_rom psegs)).
  Proof.
    induction c as [|c IH]; intros until x31; intros HL WH DR V0 V1 VH FV HIC HC KN KF; [lia|].
    unfold A15_SCAN, A15_HIT, A15_NF in *.
    assert (HI : (i < 16)%nat) by lia.
    destruct (nth_error hs i) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split hs i _ NE) as (pre & post & SPLIT & LPRE).
    pose proof WH as WH'. rewrite SPLIT in WH'. apply Forall_app in WH'. destruct WH' as [_ WH'].
    inversion WH' as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegs) in VH0. destruct VH0 as (_ & VE & _).
    rewrite LPRE in VE. unfold hcell in VE.
    replace (vA + 192 + 24 * Z.of_nat i) with (vA + 208 + 24 * Z.of_nat i + -16) in VE by lia.
    (* lw a3,-16(a1) the row's kind ; li a4,4 ; bne a3,a4 *)
    zstep. rewrite (sx32_small kj) by lia. zstep. zstep.
    destruct (Z.eq_dec kj 4) as [EK|NK].
    - subst kj. first [brF_f Bx; try clear Bx| if_false].
      (* ld a3,-8(a1) the row's pointer ; beq a3,s2 *)
      zstep. zstep.
      destruct (Z.eq_dec pj d) as [EP|NP].
      + subst pj. first [brF_t Bx; try clear Bx| if_true].
        eapply (KF i nj).
        * cbn [r2_scanA]. rewrite NE. rewrite !Z.eqb_refl. reflexivity.
        * exact NE.
      + first [brF_f Bx; try clear Bx| if_false].
        (* add a2,a2,-1 ; add a1,a1,24 ; bnez a2 *)
        zstep. zstep.
        replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia.
        replace (vA + 208 + 24 * Z.of_nat i + 24) with (vA + 208 + 24 * Z.of_nat (S i)) by lia.
        zstep.
        destruct c as [|c'].
        * cbn [Z.of_nat]. first [brF_f Bx; try clear Bx| if_false].
          (* li s6,0 ; j +0x5708 *)
          zstep. zstep. apply KN.
          cbn [r2_scanA]. rewrite NE. replace (pj =? d) with false by (symmetry; apply Z.eqb_neq; exact NP).
          rewrite andb_false_r. reflexivity.
        * first [brF_t Bx; try clear Bx| if_true].
          eapply (IH (S i) Q RNG m d hs); [exact HL| exact WH| exact DR| exact V0| exact V1| exact VH| exact FV| lia| lia| |].
          -- intros HN. apply KN. cbn [r2_scanA]. rewrite NE.
             replace (pj =? d) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite andb_false_r. exact HN.
          -- intros j n z12 z13 z14 HS HJ. apply (KF j n z12 z13 z14); [| exact HJ].
             cbn [r2_scanA]. rewrite NE. replace (pj =? d) with false by (symmetry; apply Z.eqb_neq; exact NP).
             rewrite andb_false_r. exact HS.
    - first [brF_t Bx; try clear Bx| if_true].
      (* add a2,a2,-1 ; add a1,a1,24 ; bnez a2 *)
      zstep. zstep.
      replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia.
      replace (vA + 208 + 24 * Z.of_nat i + 24) with (vA + 208 + 24 * Z.of_nat (S i)) by lia.
      zstep.
      destruct c as [|c'].
      + cbn [Z.of_nat]. first [brF_f Bx; try clear Bx| if_false].
        zstep. zstep. apply KN.
        cbn [r2_scanA]. rewrite NE. replace (kj =? 4) with false by (symmetry; apply Z.eqb_neq; exact NK).
        reflexivity.
      + first [brF_t Bx; try clear Bx| if_true].
        eapply (IH (S i) Q RNG m d hs); [exact HL| exact WH| exact DR| exact V0| exact V1| exact VH| exact FV| lia| lia| |].
        * intros HN. apply KN. cbn [r2_scanA]. rewrite NE.
          replace (kj =? 4) with false by (symmetry; apply Z.eqb_neq; exact NK). exact HN.
        * intros j n z12 z13 z14 HS HJ. apply (KF j n z12 z13 z14); [| exact HJ].
          cbn [r2_scanA]. rewrite NE. replace (kj =? 4) with false by (symmetry; apply Z.eqb_neq; exact NK). exact HS.
  Qed.

  (** [a15A_hit] +0x5700 (a1 = A, the hit row's n cell ; a0 = the new n): li s6,0 ; sd a0,0(a1) ; mv s5,s4 ;
      mv s4,s8 ; the note (s3, the NEW wb, 0) *)
  Lemma a15A_hit : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (A : Z) (n0 nw mdw wbnw kw : word)
      (y1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= A -> A + 8 <= 2 ^ 47 -> mem_inv psegs m -> rw_cells psegs m A [C8 n0] -> rng RNG A 8 ->
    (forall m', munch [(A, A + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' A [C8 nw] ->
       evtF psegs RNG Q (MS (mkR (wz A15_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A15_FMT) mdw wbnw (wz 0)
                                 x15 x16 x17 x18 mdw kw wbnw (wz 0) x23 kw x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw (wz A) x12 x13 x14 x15 x16 x17
                              x18 mdw wbnw x21 x22 x23 kw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A15_HIT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros A0 A1 MI CA RA K. unfold A15_HIT, A15_RET_NOTE, A15_FMT in *.
    pose proof (munch_refl [(A, A + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* li s6,0 ; sd a0,0(a1) ; mv s5,s4 ; mv s4,s8 ; auipc a0 ; add a1 (.str.56) ; mv a0,s10 ; mv a2,s3 ; mv a3,s5 ;
       mv a4,s6 ; jal dsl_note *)
    do 11 zstep.
    eapply K; eassumption.
  Qed.

  (** [a15A_nf] +0x5708 (s6 = 0 after the scan): mv s5,s4 ; mv s4,s8 ; the note (s3, the NEW wb, s6) *)
  Lemma a15A_nf : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (mdw wbnw s6w kw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x23 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A15_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A15_FMT) mdw wbnw s6w
                              x15 x16 x17 x18 mdw kw wbnw s6w x23 kw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 mdw wbnw x21 s6w x23 kw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A15_NF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A15_NF, A15_RET_NOTE, A15_FMT in *.
    (* mv s5,s4 ; mv s4,s8 ; auipc a0 ; add a1 (.str.56) ; mv a0,s10 ; mv a2,s3 ; mv a3,s5 ; mv a4,s6 ; jal *)
    do 9 zstep. exact K.
  Qed.

  (** [a15A_end] +0x572c (back from the note; s6 = r): snez s8,s6 ; ld s6,456(s1) (SHB back) ; j +0x5660 *)
  Lemma a15A_end : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 (wz (if r =? 0 then 0 else 1)) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz A15_ACCT) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz r) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A15_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 SH C456 R456 K. unfold A15_RET_NOTE, A15_ACCT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x572c))) by (cbn; lia).
    (* snez s8,s6 *)
    zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
      (* ld s6,456(s1) ; j +0x5660 *)
      zstep. zstep. exact K.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep. zstep. exact K.
  Qed.
End Seg15A.
