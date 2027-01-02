(*                      (          , row A_A03,             ; api r2         , ASan pin          =                            ,
   lps         ): THE MACHINE WALK OF ARM 3 (dsl.c OP_DEF_NEW, inlined in target_run) on the r2 ASan pin, in the footprint
   form (evtF), from the arm's entry target_run+0x1070 to the join target_run+0x56cc (ArmStmtA.A_ARM_EXIT). Symbol plus
   offset only. ROUTE: the 11-15 D17b/DUA/Sp/A3_segA.v (       , replay-free;            relabel/e6 base text), row for row
   at the r2 instructions (my                     ; listing                         , 327 instructions, report exits
   __asan_report_load1 x6 / _store8 x4, every one shown not taken).
   WHAT DIFFERS FROM 11-15: V in s10 (11-15: s11); the shadow base in s6 until the window-bits read overwrites s6, then
   from the frame slot 456 (11-15: s8 = SHB and slot 512); the level is parked in the slot 176 and the strategy in 248
   (11-15: s2 / s4); the op index is parked in 424 (11-15: 496) and comes back in s4 (rc 0, rc 2) or s3 (rc 1); the
   node's third shadow check (node + 80) is in a3A_k; the hooks byte is [slot 184] + 260 = AddrA.d_fa_ready (11-15:
   [slot 168] - 1756); the three accounting rows walk on through the counters to the join (the r2 A_tr_tailA has no
   counter entries) and end in A_tr_tailA's record acct_vmcA.
   THIS FILE: the rows that read no program byte; the six byte reads (a3A_r1 .. a3A_r6) are A_A03_reads.v. The kit
   helpers (brF_t0, sh1, blk_factsS, wz_modS) are D17b/DUA/Tr2/Sp/ASegKitA's (         ,               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.   (* brF_t0, sh1, blk_factsS, wz_modS *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (exports LibA/StepF) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* ---- my own (new) helpers ---- *)
(** the shadow byte of a client address x lies apart from any client range [a, a + n) (LayoutA.shadow_apart_or with x's
    own range a one-byte block) *)
Lemma a3_shapart : forall x a n, amem_rng x 1 -> amem_rng a n ->
  Z.shiftr x 3 + SHB + 1 <= a \/ a + n <= Z.shiftr x 3 + SHB.
Proof.
  intros x a n Hx Ha. pose proof (shadow_apart_or x 1 a n x Hx Ha ltac:(lia)) as H. unfold shadow_of in H. exact H.
Qed.

(** arm 3's rc-0 digest: the compiler folds the two FNV multiplies into one by the prime's square mod 2^64
    (li 435 ; sll 28 ; add 23 ; sll 13 ; add 809 at target_run+0x2ae4 .. +0x2af4) *)
Definition A3_PRIME2 : Z := 956575116354345.
Lemma A3_PRIME2_eq : A3_PRIME2 = (A_FNV_PRIME * A_FNV_PRIME) mod 18446744073709551616.
Proof. reflexivity. Qed.
Lemma a3_dig0 : forall d k, (Z.lxor d k * A3_PRIME2) mod 18446744073709551616 = acct_digestA d k 0.
Proof.
  intros d k. rewrite A3_PRIME2_eq. unfold acct_digestA. rewrite Z.lxor_0_r.
  rewrite Z.mul_mod_idemp_r by lia. rewrite Z.mul_mod_idemp_l by lia. rewrite Z.mul_assoc. reflexivity.
Qed.

(** the arena cap of the inlined dsl_zalloc, 4 MiB *)
Definition A3_ARENA_CAP : Z := 2 ^ 22.

(* ---- the arm's pcs (symbol + offset) ---- *)
Definition A3_ENTRY : Z := (addr! (AddrA.f_target_run + 0x1070)).     (** A_ARM_ENTRY 3: the level's read *)
Definition A3_S176 : Z := (addr! (AddrA.f_target_run + 0x20b8)).      (** the level parked in the slot 176 *)
Definition A3_R2 : Z := (addr! (AddrA.f_target_run + 0x20bc)).        (** the memory level's read *)
Definition A3_R3 : Z := (addr! (AddrA.f_target_run + 0x2124)).        (** the strategy's read *)
Definition A3_R4 : Z := (addr! (AddrA.f_target_run + 0x217c)).        (** the window bits' read *)
Definition A3_R5 : Z := (addr! (AddrA.f_target_run + 0x21b8)).        (** the wrap's read *)
Definition A3_R6 : Z := (addr! (AddrA.f_target_run + 0x2218)).        (** the position load and the strategy parked *)
Definition A3_R6B : Z := (addr! (AddrA.f_target_run + 0x2220)).       (** the flag byte's bounds test *)
Definition A3_C : Z := (addr! (AddrA.f_target_run + 0x2258)).         (** the flag's stores and the live cap *)
Definition A3_RET_MAL : Z := (addr! (AddrA.f_target_run + 0x2288)).   (** ra of [jal tramp_alloc_raw_malloc] *)
Definition A3_RET_MSET : Z := (addr! (AddrA.f_target_run + 0x22a0)).  (** ra of [jal __asan_memset] *)
Definition A3_Z : Z := (addr! (AddrA.f_target_run + 0x2314)).         (** the stream's two hooks *)
Definition A3_RC2 : Z := (addr! (AddrA.f_target_run + 0x2ba0)).       (** the rc 2 accounting *)
Definition A3_RET_I2 : Z := (addr! (AddrA.f_target_run + 0x23a0)).    (** ra of [jal deflateInit2_] *)
Definition A3_RET_I1 : Z := (addr! (AddrA.f_target_run + 0x2dc0)).    (** ra of [jal deflateInit_] *)
Definition A3_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x2df4)).  (** ra of [jal dsl_note] *)
Definition A3_RET_HPUT : Z := (addr! (AddrA.f_target_run + 0x3924)).  (** ra of [jal dsl_hput] *)
Definition A3_RET_MSG : Z := (addr! (AddrA.f_target_run + 0x38cc)).   (** ra of [jal note_msg] = the rc 1 accounting *)
Definition A3_ACC0 : Z := (addr! (AddrA.f_target_run + 0x2adc)).      (** the rc 0 accounting *)
Definition A3_CAPC : Z := A_ZCAP_80.                                   (** the frame's slot 264 *)
Definition A3_FA : Z := AddrA.p_target_run__394.                       (** the frame's slot 184; + 260 = d_fa_ready *)
Definition A3_VERSION : Z := AddrA.d___str__42.                        (** ZLIB_VERSION's string (11-15 .str.43) *)
Definition A_FMT_def_newA : Z := AddrA.d___str__43.                    (** the def_new format (11-15 .str.44) *)

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (* the register file (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6): sp = s1 = S1, s10 = V *)

  (** [a3A_s176] + 0x20b8 (a0 = the level): [S1 + 176] := a0 ; + 0x20bc. A frame write of its own (as 11-15 a3A_s6a) *)
  Lemma a3A_s176 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (w176 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rng RNG (S1 + 176) 8 ->
    (forall (m' : mem),
       VAT psegs m' vA v -> mem_inv psegs m' -> munch [(S1 + 176, S1 + 184)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 176) [C8 x10] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A3_R2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A3_S176) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV S0 SH VFR CS RS K. unfold A3_S176, A3_R2, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    pose proof (munch_refl [(S1 + 176, S1 + 184)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* sd a0,176(s1) *)
    zstep.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM| ]; eassumption.
  Qed.

  (** [a3A_s248] + 0x2218: a0 = the program's position ; [S1 + 248] := s3 (the strategy, parked) ; + 0x2220 *)
  Lemma a3A_s248 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (w248 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 248) [C8 w248] -> rng RNG (S1 + 248) 8 ->
    (forall (m' : mem),
       VAT psegs m' vA v -> mem_inv psegs m' -> munch [(S1 + 248, S1 + 256)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 248) [C8 x19] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_pc v)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A3_R6B) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A3_R6) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV S0 SH VFR CS RS K. unfold A3_R6, A3_R6B, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    pose proof (munch_refl [(S1 + 248, S1 + 256)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; sd s3,248(s1) *)
    zstep. zstep.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM| ]; eassumption.
  Qed.

  (** [a3A_c] + 0x2258 (s2 = x, the flag's refill byte): V.bits = x >> 1 and V.nbits = 7 (the inlined dsl_flag on the
      empty reservoir of an arm's first flag) ; a1 = V.live + [S1 + 264] ; the live cap (V.live + 128 over 4 MiB -> the
      rc 2 accounting + 0x2ba0) | a0 = 128 ; jal tramp_alloc_raw_malloc *)
  Lemma a3A_c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (x : Z) (v : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= x < 256 -> 0 <= mv_live v < 2 ^ 62 ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 264) [C8 (wz A3_CAPC)] -> rng RNG (S1 + 264) 8 ->
    (A3_ARENA_CAP < mv_live v + 128 -> forall (m' : mem) (y10 y11 y12 y13 y14 : word),
       VAT psegs m' vA (set_bits v (Z.shiftr x 1) 7) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 y13 y14 x15 x16 x17
                                 (wz x) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A3_RC2) fc None m' (seg_rom psegs))) ->
    (mv_live v + 128 <= A3_ARENA_CAP -> forall (m' : mem) (y11 y12 y13 y14 : word),
       VAT psegs m' vA (set_bits v (Z.shiftr x 1) 7) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A3_RET_MAL) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 128) y11 y12 y13 y14 x15 x16
                                 x17 (wz x) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz x) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A3_C) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV XR UR S0 SH VFR C264 R264 KX KM.
    unfold A3_C, A3_RC2, A3_RET_MAL, A3_CAPC, A_ZCAP_80, A3_ARENA_CAP, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    pose proof (munch_refl [(vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* li a0,7 ; ld a1,184(s10) ; srl a2,s2,1 ; lui a3 ; addw a3,a3,-1 ; ld a4,264(s1) ; add a1,a1,a4 ;
       sw a2,576(s10) ; sw a0,580(s10) ; bltu a1,a3 *)
    do 10 zstep.
    destruct (Z_le_dec (mv_live v + 128) (2 ^ 22)) as [LE|GT].
    - brF_f B0. try clear B0.
      (* li a0,128 ; jal tramp_alloc_raw_malloc *)
      zstep. zstep.
      eapply KM; [exact LE| vat_close; exact V| exact MI| exact MU| exact WM].
    - brF_t B0. try clear B0.
      eapply KX; [lia| vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.

  (** [a3A_m] back from the malloc (a0 = p): p == NULL -> the rc 2 accounting | s8 = p ; s3 = s6 (the window bits) ;
      __asan_memset(p, 0, 128) *)
  Lemma a3A_m : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A3_RC2) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A3_RET_MSET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) (wz 128)
                                 x13 x14 x15 x16 x17 x18 x22 x20 x21 x22 x23 (wz p) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A3_RET_MAL)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR K0 K1. unfold A3_RET_MAL, A3_RET_MSET, A3_RC2 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x2288))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_t B0. try clear B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* mv s8,a0 ; mv s3,s6 ; li a2,128 ; li a1,0 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [a3A_k] back from the memset (s8 = p, s5 = the memory level): the node's header and its zalloc slot behind
      their three shadow checks (the shadow base from S1 + 456; each shadow byte 0), [p] = V.arena, [p + 8] = 128,
      s6 = s5 ; s5 = [S1 + 176] (the level) ; V.arena = p ; V.live += 128 ; a0 = p + 80 ; + 0x2314 *)
  Lemma a3A_k : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p used : Z) (hd n0 n1 lvw : word)
      (y1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 128 -> amem_rng vA VSIZE -> 0 <= used < 2 ^ 62 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m ->
    (p + 128 <= S1 \/ S1 + 704 <= p) ->
    u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 80) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 176) [C8 lvw] ->
    rw_cells psegs m (vA + 176) [C8 hd] -> rw_cells psegs m (vA + 184) [C8 (wz used)] ->
    rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
    (p + 128 <= vA \/ vA + VSIZE <= p) ->
    rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 80) 3 + SHB) 1 ->
    rng RNG (S1 + 496) 8 -> rng RNG (S1 + 456) 8 -> rng RNG (S1 + 176) 8 ->
    rng RNG (vA + 176) 8 -> rng RNG (vA + 184) 8 -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
    (forall (m' : mem) (y11' : word),
       munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' p [C8 hd] -> rw_cells psegs m' (p + 8) [C8 (wz 128)] ->
       rw_cells psegs m' (vA + 176) [C8 (wz p)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + 128))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 80)) y11' x12 (wz SHB) x14
                                 x15 x16 x17 x18 x19 x20 lvw x21 x23 (wz p) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A3_Z) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz p) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A3_RET_MSET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros AMP AMV UR S0 S1H MI PS SH0 SH8 SH80 C496 C456 C176 CV0 CV8 CP0 CP8 SEPV
           R0 R8 R80 R496 R456 R176 RV0 RV8 RP0 RP8 K.
    unfold A3_RET_MSET, A3_Z, VSIZE in *.
    pose proof (blk_factsS p 128 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (PSH (p + 80) ltac:(lia)) as (SA80 & SEP80).
    assert (AM80 : amem_rng (p + 80) 1) by (unfold amem_rng in *; lia).
    pose proof (a3_shapart (p + 80) vA 648 AM80 AMV) as SV80.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AMV; lia).
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x22a0))) by (cbn; lia).
    pose proof (munch_refl [(p, p + 16); (vA + 176, vA + 192)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* srl a0,s8,3 ; ld a3,456(s1) ; add a0,a0,a3 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. zstep. sh1 SH0. zstep. zstep. brF_t0 B0.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s8,8 ; sd a1,0(s8) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,a3 ; lbu a1,0(a1) ; beqz a1: the read fact is taken at the memory after the store *)
    zstep. zstep. sh1 SH8. zstep. zstep. brF_t0 B1.
    (* mv s6,s5 ; ld s5,176(s1) ; li a0,128 ; sd a0,8(s8) ; ld a1,184(s10) ; add a0,s8,80 ; add a1,a1,128 ;
       sd s8,176(s10) ; sd a1,184(s10) *)
    do 9 zstep.
    (* srl a1,a0,3 ; add a1,a1,a3 ; lbu a1,0(a1) ; beqz a1 (the zalloc slot's shadow) *)
    zstep. zstep. sh1 SH80. zstep. zstep. brF_t0 B2.
    eapply K; eassumption.
  Qed.

  (** [a3A_z] + 0x2314 (a0 = p + 80, a3 = SHB, s8 = p, s2 = x the flag's byte, s5 / s6 / s3 = the level / the memory
      level / the window bits, s4 = the op index): [S1 + 424] := s4 ; the stream's two hooks: zalloc = fa_ready ?
      fa_zalloc_hook : 0 at p + 80, zfree likewise at p + 88 (behind its shadow check; fa_ready = 1 here) ;
      s8 = p + 16 (the stream) ; [S1 + 168] := x & 1 (the plain flag) ; the flag set: deflateInit_(s, level, version,
      112), walked through its seven instructions to deflateInit2_'s entry | else deflateInit2_(s, level, Z_DEFLATED,
      wb, memLevel, strategy = [S1 + 248], version, 112) *)
  Lemma a3A_z : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p x : Z)
      (z80 z88 w168 w424 lvw mlw stw wbw kw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x14 x15 x16 x17 x23 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 128 -> amem_rng S1 704 -> AddrA.img_hi <= S1 -> 0 <= x < 256 -> (p + 128 <= S1 \/ S1 + 704 <= p) ->
    mem_inv psegs m ->
    u8ro psegs m (Z.shiftr (p + 88) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 80) [C8 z80; C8 z88] ->
    rw_cells psegs m (S1 + 168) [C8 w168] -> rw_cells psegs m (S1 + 184) [C8 (wz A3_FA)] ->
    rw_cells psegs m (S1 + 248) [C8 stw] -> rw_cells psegs m (S1 + 424) [C8 w424] ->
    rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)] ->
    rng RNG (Z.shiftr (p + 88) 3 + SHB) 1 -> rng RNG (p + 80) 16 ->
    rng RNG (S1 + 168) 8 -> rng RNG (S1 + 184) 8 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 + 424) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (Z.land x 1 = 0 -> forall m' : mem,
       munch [(p + 80, p + 96); (S1 + 168, S1 + 176); (S1 + 424, S1 + 432)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' (p + 80) [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)] ->
       rw_cells psegs m' (S1 + 168) [C8 (wz (Z.land x 1))] -> rw_cells psegs m' (S1 + 424) [C8 kw] ->
       evtF psegs RNG Q (MS (mkR (wz A3_RET_I2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 16)) lvw (wz 8) wbw mlw stw
                                 (wz A3_VERSION) (wz 112) (wz x) stw wbw lvw mlw x23 (wz (p + 16)) x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflateInit2_) fc None m' (seg_rom psegs))) ->
    (Z.land x 1 = 1 -> forall m' : mem,
       munch [(p + 80, p + 96); (S1 + 168, S1 + 176); (S1 + 424, S1 + 432)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' (p + 80) [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)] ->
       rw_cells psegs m' (S1 + 168) [C8 (wz (Z.land x 1))] -> rw_cells psegs m' (S1 + 424) [C8 kw] ->
       evtF psegs RNG Q (MS (mkR (wz A3_RET_I1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 16)) lvw (wz 8) (wz 15) (wz 8)
                                 (wz 0) (wz A3_VERSION) (wz 112) (wz x) wbw kw lvw mlw x23 (wz (p + 16))
                                 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflateInit2_) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 80)) x11 x12 (wz SHB) x14 x15 x16 x17
                              (wz x) wbw kw lvw mlw x23 (wz p) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A3_Z) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP AMS SIH XR PS MI SH88 CB C168 C184 C248 C424 CR R88 RB R168 R184 R248 R424 RIMG K0 K1.
    unfold A3_Z, A3_RET_I2, A3_RET_I1, A3_VERSION, A3_FA in *.
    pose proof (blk_factsS p 128 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 88) ltac:(lia)) as (SA88 & SEP88).
    assert (AM88 : amem_rng (p + 88) 1) by (unfold amem_rng in *; lia).
    pose proof (a3_shapart (p + 88) S1 704 AM88 AMS) as SS88.
    assert (SB : 0 <= S1 /\ S1 + 704 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia).
    assert (FLR : Z.land x 1 = 0 \/ Z.land x 1 = 1)
      by (replace (Z.land x 1) with (x mod 2) by (symmetry; apply (Z.land_ones x 1); lia);
          Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(p + 80, p + 96); (S1 + 168, S1 + 176); (S1 + 424, S1 + 432)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd s4,424(s1) ; ld a0,184(s1) ; lbu a1,260(a0) (fa_ready) ; auipc a0 ; add a0,a0,600 (fa_zalloc_hook) ;
       neg a2,a1 ; and a2,a2,a0 ; add a0,s8,88 ; sd a2,80(s8) *)
    do 9 zstep.
    (* srl a2,a0,3 ; add a2,a2,a3 ; lbu a2,0(a2) ; beqz a2: the read fact is taken at the memory after the stores *)
    zstep. zstep. sh1 SH88. zstep. zstep. brF_t0 B1.
    (* and a3,s2,1 ; add s8,s8,16 ; neg a1,a1 ; auipc a2 ; add a2,a2,692 (fa_zfree_hook) ; and a1,a1,a2 ;
       sd a1,0(a0) ; sd a3,168(s1) ; bnez a3 *)
    do 9 zstep.
    set (fl := Z.land x 1) in *. clearbody fl.
    destruct FLR as [F0|F1].
    - subst fl. brF_f B2. try clear B2.
      (* auipc a0 ; li a2,8 ; add a6,a0,1672 ; li a7,112 ; mv a0,s8 ; mv a1,s5 ; mv s4,s3 ; mv a3,s3 ; mv a4,s6 ;
         ld s3,248(s1) ; mv a5,s3 ; jal deflateInit2_ *)
      do 12 zstep.
      eapply K0; [reflexivity| exact MU| exact WM| exact MI| eassumption..].
    - subst fl. brF_t B2. try clear B2.
      (* auipc a0 ; add a2,a0,-944 ; li a3,112 ; mv a0,s8 ; mv a1,s5 ; jal deflateInit_ *)
      do 6 zstep.
      (* deflateInit_: mv a7,a3 ; mv a6,a2 ; li a2,8 ; li a3,15 ; li a4,8 ; li a5,0 ; j deflateInit2_ *)
      do 7 zstep.
      eapply K1; [reflexivity| exact MU| exact WM| exact MI| eassumption..].
  Qed.

  (** [a3A_n2] back from deflateInit2_ (a0 = rc): s2 = rc ; j + 0x2dcc ; dsl_note(V, fmt, level, wb, memLevel,
      strategy, plain = [S1 + 168], rc) *)
  Lemma a3A_n2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw lvw mlw stw flw wbw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> rw_cells psegs m (S1 + 168) [C8 flw] -> rng RNG (S1 + 168) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A3_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_def_newA) lvw wbw mlw
                              stw flw rcw rcw stw wbw lvw mlw x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 stw wbw lvw mlw x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A3_RET_I2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C168 R168 K. unfold A3_RET_I2, A3_RET_NOTE, A_FMT_def_newA in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x23a0))) by (cbn; lia).
    (* mv s2,a0 ; j + 0x2dcc ; auipc ; add a1 ; mv a0,s10 ; mv a2,s5 ; mv a3,s4 ; mv a4,s6 ; mv a5,s3 ;
       ld a6,168(s1) ; mv a7,s2 ; jal dsl_note *)
    do 12 zstep. exact K.
  Qed.

  (** [a3A_n1] back from deflateInit_ (through deflateInit2_; a0 = rc): s2 = rc ; s4 = 15 ; s3 = [S1 + 248] ;
      dsl_note(V, fmt, level, 15, memLevel, strategy, plain, rc) *)
  Lemma a3A_n1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw lvw mlw stw flw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 168) [C8 flw] -> rw_cells psegs m (S1 + 248) [C8 stw] ->
    rng RNG (S1 + 168) 8 -> rng RNG (S1 + 248) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A3_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_def_newA) lvw (wz 15)
                              mlw stw flw rcw rcw stw (wz 15) lvw mlw x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 lvw mlw x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A3_RET_I1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C168 C248 R168 R248 K. unfold A3_RET_I1, A3_RET_NOTE, A_FMT_def_newA in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x2dc0))) by (cbn; lia).
    (* mv s2,a0 ; li s4,15 ; ld s3,248(s1) ; auipc ; add a1 ; mv a0,s10 ; mv a2,s5 ; mv a3,s4 ; mv a4,s6 ; mv a5,s3 ;
       ld a6,168(s1) ; mv a7,s2 ; jal dsl_note *)
    do 13 zstep. exact K.
  Qed.

  (** [a3A_d] back from the note (s2 = rc, s4 = wb, s8 = the stream): rc == 0 -> dsl_hput(V, K_DEF, s, wb + 64) |
      s6 = [S1 + 456] (the shadow base) ; s3 = [S1 + 424] (the op index) ; note_msg(V, s) *)
  Lemma a3A_d : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r wb q : Z) (kw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= r < 2 ^ 64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 424) [C8 kw] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG (S1 + 424) 8 -> rng RNG (S1 + 456) 8 ->
    (r = 0 ->
       evtF psegs RNG Q (MS (mkR (wz A3_RET_HPUT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 3) (wz q) (wz (wb + 64))
                                 x14 x15 x16 x17 (wz r) x19 (wz wb) x21 x22 x23 (wz q) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_hput) fc None m (seg_rom psegs))) ->
    (r <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A3_RET_MSG) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz q) x12 x13
                                 x14 x15 x16 x17 (wz r) kw (wz wb) x21 (wz SHB) x23 (wz q) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_note_msg) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz r) x19 (wz wb) x21 x22 x23 (wz q) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A3_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 S1H C424 C456 R424 R456 K0 K1. unfold A3_RET_NOTE, A3_RET_HPUT, A3_RET_MSG in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x2df4))) by (cbn; lia).
    (* beqz s2 *)
    zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. brF_t B0. try clear B0.
      (* add a3,s4,64 ; li a1,3 ; mv a0,s10 ; mv a2,s8 ; jal dsl_hput *)
      do 5 zstep. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* ld s6,456(s1) ; ld s3,424(s1) ; j + 0x38c0 ; mv a0,s10 ; mv a1,s8 ; jal note_msg *)
      do 6 zstep. exact (K1 R1).
  Qed.

  (** [a3A_h0] back from dsl_hput: j + 0x29f8 ; s6 = [S1 + 456] (the shadow base) ; s4 = [S1 + 424] (the op index) ;
      j + 0x2adc *)
  Lemma a3A_h0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (kw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 424) [C8 kw] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG (S1 + 424) 8 -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 kw x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A3_ACC0) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A3_RET_HPUT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C424 C456 R424 R456 K. unfold A3_RET_HPUT, A3_ACC0 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3924))) by (cbn; lia).
    (* j + 0x29f8 ; ld s6,456(s1) ; ld s4,424(s1) ; j + 0x2adc *)
    do 4 zstep. exact K.
  Qed.

  (** [a3A_acc0] + 0x2adc (s4 = the op index): THE ARM's OWN ACCOUNTING FOR rc 0, to the join: V.digest = (digest ^ op)
      * (the FNV prime squared mod 2^64, A3_PRIME2) ; V.last_rc = 0 ; j + 0x5698: a1 = [S1 + 384] (= &V.n_ok) ;
      V.n_ok += 1 ; s8 = [S1 + 520] ; the join. The record: A_tr_tailA's acct_vmcA v op 0 (a3_dig0) *)
  Lemma a3A_acc0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (kz B160 : Z) (v : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE -> 0 <= kz < 2 ^ 64 ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 384) [C8 (wz (vA + 88))] -> rw_cells psegs m (S1 + 520) [C8 (wz B160)] ->
    rng RNG (S1 + 384) 8 -> rng RNG (S1 + 520) 8 -> mv_n_ok v + 1 < 2 ^ 64 ->
    (forall (m' : mem) (y10 y11 : word),
       VAT psegs m' vA (acct_vmcA v kz 0) -> munch [(vA + 88, vA + 120); (vA + 160, vA + 168)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz kz) x21 x22 x23 (wz B160) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_T_JOIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz kz) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A3_ACC0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF MI RV FV KR S0 S1H VFR C384 C520 R384 R520 NB K. unfold A3_ACC0, A_T_JOIN, VSIZE in *.
    pose proof (wf_digest v WF) as WD. pose proof (wf_n_ok v WF) as WN. unfold zu64 in WD, WN.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    pose proof (munch_refl [(vA + 88, vA + 120); (vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,160(s10) ; xor a0,a0,s4 ; li a1,435 ; sll a1,a1,28 ; add a1,a1,23 ; sll a1,a1,13 ; add a1,a1,809 ;
       mul a0,a0,a1 ; sw zero,116(s10) ; sd a0,160(s10) ; j + 0x5698 *)
    do 11 zstep.
    (* ld a1,384(s1) ; j + 0x56a4 ; ld a0,0(a1) ; add a0,a0,1 ; sd a0,0(a1) ; j + 0x56c8 ; ld s8,520(s1) *)
    do 7 zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA. cbn [Z.eqb orb]. rewrite <- a3_dig0. unfold A3_PRIME2. vat_close.
      rewrite Z_to_bv_mod64'. exact V.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.

  (** [a3A_x] back from note_msg (s3 = the op index): THE ARM's OWN ACCOUNTING FOR rc 1, to the join: V.digest =
      ((digest ^ op) * prime ^ 1) * prime (the prime from S1 + 528) ; V.last_rc = 1 ; + 0x56b4: V.n_liberr += 1 ;
      V.saw_liberr = 1 ; s8 = [S1 + 520] ; the join. The record: acct_vmcA v op 1 *)
  Lemma a3A_x : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (kz B160 : Z) (v : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE -> 0 <= kz < 2 ^ 64 ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 520) [C8 (wz B160)] -> rw_cells psegs m (S1 + 528) [C8 (wz A_FNV_PRIME)] ->
    rng RNG (S1 + 520) 16 -> mv_n_liberr v + 1 < 2 ^ 64 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (acct_vmcA v kz 1) -> munch [(vA + 88, vA + 120); (vA + 160, vA + 168)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 (wz kz) x20 x21 x22 x23 (wz B160) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_T_JOIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz kz) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A3_RET_MSG)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF MI RV FV KR S0 S1H VFR C520 C528 R520 NB K. unfold A3_RET_MSG, A_T_JOIN, VSIZE in *.
    pose proof (wf_digest v WF) as WD. pose proof (wf_n_liberr v WF) as WN. unfold zu64 in WD, WN.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x38cc))) by (cbn; lia).
    pose proof (munch_refl [(vA + 88, vA + 120); (vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V. unfold A_FNV_PRIME in *.
    (* ld a0,160(s10) ; xor a0,a0,s3 ; li a1,1 ; ld a2,528(s1) ; mul a0,a0,a2 ; xor a0,a0,1 ; mul a0,a0,a2 ;
       sw a1,116(s10) ; sd a0,160(s10) ; j + 0x56b4 *)
    do 10 zstep.
    (* ld a0,96(s10) ; li a1,1 ; add a0,a0,1 ; sd a0,96(s10) ; sw a1,112(s10) ; ld s8,520(s1) *)
    do 6 zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
      rewrite Z_to_bv_mod64'. exact V.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.

  (** [a3A_t2] + 0x2ba0 (s4 = the op index; the cap refused or the malloc's NULL): THE ARM's OWN ACCOUNTING FOR rc 2,
      to the join: V.digest = ((digest ^ op) * prime ^ 2) * prime ; V.last_rc = 2 ; s6 = [S1 + 456] ; + 0x56a0:
      a1 = [S1 + 416] (= &V.n_skip) ; V.n_skip += 1 ; s8 = [S1 + 520] ; the join. The record: acct_vmcA v op 2 *)
  Lemma a3A_t2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (kz B160 : Z) (v : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE -> 0 <= kz < 2 ^ 64 ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 416) [C8 (wz (vA + 104))] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 520) [C8 (wz B160)] -> rw_cells psegs m (S1 + 528) [C8 (wz A_FNV_PRIME)] ->
    rng RNG (S1 + 416) 8 -> rng RNG (S1 + 456) 8 -> rng RNG (S1 + 520) 16 -> mv_n_skip v + 1 < 2 ^ 64 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (acct_vmcA v kz 2) -> munch [(vA + 88, vA + 120); (vA + 160, vA + 168)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz kz) x21 (wz SHB) x23 (wz B160) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_T_JOIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz kz) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A3_RC2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF MI RV FV KR S0 S1H VFR C416 C456 C520 C528 R416 R456 R520 NB K.
    unfold A3_RC2, A_T_JOIN, VSIZE in *.
    pose proof (wf_digest v WF) as WD. pose proof (wf_n_skip v WF) as WN. unfold zu64 in WD, WN.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    pose proof (munch_refl [(vA + 88, vA + 120); (vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V. unfold A_FNV_PRIME in *.
    (* ld a0,160(s10) ; xor a0,a0,s4 ; li a1,2 ; ld a2,528(s1) ; mul a0,a0,a2 ; xor a0,a0,2 ; mul a0,a0,a2 ;
       sw a1,116(s10) ; sd a0,160(s10) ; ld s6,456(s1) ; j + 0x56a0 *)
    do 11 zstep.
    (* ld a1,416(s1) ; ld a0,0(a1) ; add a0,a0,1 ; sd a0,0(a1) ; j + 0x56c8 ; ld s8,520(s1) *)
    do 6 zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
      rewrite Z_to_bv_mod64'. exact V.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.
End Seg.
