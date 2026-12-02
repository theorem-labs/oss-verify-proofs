(*                     (api r2         , ASan pin          =                            , lps         ): THE MACHINE WALK
   of ARM 18 (OP_INF_HEADER) on the r2 ASan target_run, row A_A18 (               ), walk first (   ).
                   11-15 ASan walk                        (      ;           's relabel e5 base, replay-free) to the r2
   code: entry target_run+0x14f8 (op-table word 18), 472 instructions to the join target_run+0x56cc, the shared exit
   target_run+0x565c. r2 registers (ArmStmtA.arm_regsA): sp = s1 = the frame base S1, V in s10, the shadow base in s6,
   rc in s8 (li s8,2), the op index s4 spilled at S1+424. Every stage is a CPS lemma over LibA.ExecF.evtF (footprint RNG). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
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

(** the arm's stage addresses on the r2 ASan target_run (symbol plus offset) *)
Definition A18_ENTRY     : Z := (addr! (AddrA.f_target_run + 0x14f8)).   (** op-table word 18 *)
Definition A18_RET_W     : Z := (addr! (AddrA.f_target_run + 0x1508)).   (** ra of [jal want_inf] *)
Definition A18_CAP       : Z := (addr! (AddrA.f_target_run + 0x1518)).   (** s != NULL: the node's inlined dsl_zalloc *)
Definition A18_X         : Z := (addr! (AddrA.f_target_run + 0x565c)).   (** the shared exit (s8 = rc), then the join *)
Definition A18_RET_MAL1  : Z := (addr! (AddrA.f_target_run + 0x1544)).   (** ra of the node's malloc *)
Definition A18_RET_MSET1 : Z := (addr! (AddrA.f_target_run + 0x155c)).   (** ra of the node's memset *)
Definition A18_R1        : Z := (addr! (AddrA.f_target_run + 0x15b4)).   (** read 1's bounds branch *)
Definition A18_R2        : Z := (addr! (AddrA.f_target_run + 0x3a94)).   (** read 2 *)
Definition A18_R3        : Z := (addr! (AddrA.f_target_run + 0x3ad0)).   (** read 3 *)
Definition A18_R4        : Z := (addr! (AddrA.f_target_run + 0x3b08)).   (** read 4 *)
Definition A18_R5        : Z := (addr! (AddrA.f_target_run + 0x3b44)).   (** read 5 *)
Definition A18_R6        : Z := (addr! (AddrA.f_target_run + 0x3b7c)).   (** read 6 *)
Definition A18_M1        : Z := (addr! (AddrA.f_target_run + 0x3bb8)).   (** the first value % 257 ; the extra buffer *)
(* the frame's slot 264 holds ASpFrame.A_ZCAP_80 = 2^64 - (4 MiB - 127) (the vocabulary's one copy,    ) *)
Definition A18_NODE      : Z := 96.                                      (** 80 (gz_header) + the 16-byte node header *)
Definition A18_LIVE      : Z := 4194304.                                 (** dsl.c's live cap, 4 MiB *)

Definition A18_E_PRE     : Z := (addr! (AddrA.f_target_run + 0x4828)).   (** the extra buffer's inlined dsl_zalloc *)
Definition A18_M2        : Z := (addr! (AddrA.f_target_run + 0x533c)).   (** the second value % 129 ; the name buffer *)
Definition A18_N_PRE     : Z := (addr! (AddrA.f_target_run + 0x537c)).   (** the name buffer's inlined dsl_zalloc *)
Definition A18_M3        : Z := (addr! (AddrA.f_target_run + 0x542c)).   (** the third value % 129 ; the comment buffer *)
Definition A18_C_PRE     : Z := (addr! (AddrA.f_target_run + 0x5478)).   (** the comment buffer's inlined dsl_zalloc *)
Definition A18_FILL      : Z := (addr! (AddrA.f_target_run + 0x5514)).   (** the header's fields *)
Definition A18_C129      : Z := 142998016075267842.   (** the .rodata datum AddrA.a_target_run_9 (the % 129 multiplier) *)
Definition A18_CLAMP     : Z := (addr! (AddrA.f_target_run + 0x5660)).   (** the shared clamp (Tr2/Sp/A_tr_tailA.A_T_CLAMP) *)
Definition A18_RET_GH    : Z := (addr! (AddrA.f_target_run + 0x55ec)).   (** ra of [jal inflateGetHeader] *)
Definition A18_RET_NOTE  : Z := (addr! (AddrA.f_target_run + 0x5618)).   (** ra of [jal dsl_note] *)
Definition A_FMT59       : Z := AddrA.d___str__59.   (** arm 18's note format (= AddrA.p_target_run__5604 - 1740) *)
Definition A18_RET_MAL4  : Z := (addr! (AddrA.f_target_run + 0x5488)).   (** ra of the comment buffer's malloc *)
Definition A18_RET_MSET4 : Z := (addr! (AddrA.f_target_run + 0x549c)).   (** ra of its memset *)
Definition A18_RET_MAL3  : Z := (addr! (AddrA.f_target_run + 0x5394)).   (** ra of the name buffer's malloc *)
Definition A18_RET_MSET3 : Z := (addr! (AddrA.f_target_run + 0x53a8)).   (** ra of its memset *)
Definition A18_RET_MAL2  : Z := (addr! (AddrA.f_target_run + 0x4840)).   (** ra of the extra buffer's malloc *)
Definition A18_RET_MSET2 : Z := (addr! (AddrA.f_target_run + 0x4854)).   (** ra of its memset *)

(* a branch on literal operands, taken / not taken: the stepper may already have resolved it *)
Ltac brT18 := let B := fresh "B" in brF_t0 B.
Ltac brN18 := let B := fresh "B" in first [ brF_f B; try clear B | shk ].

(** r2 (        , as in the plain arm's P_A18_opt): clang's two mods by ALGEBRA, not by ASegKitA's 65536-case vm check
    (md_reg16: paid twice, tactic and Qed,    ). [u < 2^16]; the mulhu by C257 = (2^64 + 256) / 257 or C129 = (2^64 + 2) / 129
    gives [u / 257], [u / 129] exactly *)
Lemma land_ones64A : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx.
Qed.
Lemma mulhu_divA : forall x C d e, 0 <= x < 65536 -> 0 < d -> d * C = 2^64 + e -> 0 <= e -> e * (65536 / d) + (d - 1) * C < 2^64 ->
  Z.shiftr (x * C) 64 = x / d.
Proof.
  intros x C d e X D DC E B. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod x d ltac:(lia)) as DM. pose proof (Z.mod_pos_bound x d D) as MB.
  assert (QB : 0 <= x / d <= 65536 / d) by (split; [apply Z.div_pos; lia| apply Z.div_le_mono; lia]).
  assert (CP : 0 < C) by nia.
  symmetry. apply Z.div_unique with (r := e * (x / d) + C * (x mod d)).
  - left. split; [nia|].
    assert (B1 : e * (x / d) <= e * (65536 / d)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (B2 : C * (x mod d) <= C * (d - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
    replace (C * (d - 1)) with ((d - 1) * C) in B2 by ring. lia.
  - rewrite DM at 1.
    replace ((d * (x / d) + x mod d) * C) with ((x / d) * (d * C) + C * (x mod d)) by ring.
    rewrite DC. ring.
Qed.
(* the exact register form zstep leaves (      wa5) *)
Lemma mod257_uA : forall u, 0 <= u < 65536 ->
  u - Z.lor (Z.shiftl (Z.shiftr (u * 71777214294589696) 64 mod 18446744073709551616) 8 mod 18446744073709551616)
            (Z.shiftr (u * 71777214294589696) 64 mod 18446744073709551616) = u mod 257.
Proof.
  intros u U. rewrite (mulhu_divA u 71777214294589696 257 256) by lia.
  pose proof (Z.div_mod u 257 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound u 257 ltac:(lia)) as MB.
  assert (QB : 0 <= u / 257 < 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite (Z.mod_small (u / 257)) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. rewrite (Z.mod_small (u / 257 * 256)) by lia.
  rewrite lor_bytes by lia. lia.
Qed.
(* the exact register form zstep leaves (      wa8) *)
Lemma mod129_uA : forall u, 0 <= u < 65536 ->
  (u - Z.shiftr (u * 142998016075267842) 64 mod 18446744073709551616) mod 18446744073709551616
  - Z.shiftl (Z.shiftr (u * 142998016075267842) 64 mod 18446744073709551616) 7 mod 18446744073709551616 = u mod 129.
Proof.
  intros u U. rewrite (mulhu_divA u 142998016075267842 129 2) by lia.
  pose proof (Z.div_mod u 129 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound u 129 ltac:(lia)) as MB.
  assert (QB : 0 <= u / 129 < 512) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite (Z.mod_small (u / 129)) by lia.
  rewrite (Z.mod_small (u - u / 129)) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 7) with 128. rewrite (Z.mod_small (u / 129 * 128)) by lia. lia.
Qed.

Section Seg18.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)

  (** [a18A_s0]: hn := 0 (the out slot S1+568) ; a1 = &hn ; a0 = V ; jal want_inf *)
  Lemma a18A_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hv : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 568) [C8 hv] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 568) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] -> mem_inv psegs m' -> munch [(S1 + 568, S1 + 576)] m m' ->
       wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A18_RET_W) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_inf) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC MI S0 S1H RS K. unfold A18_ENTRY, A18_RET_W in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_inf *)
    zstep. zstep. zstep. zstep.
    eapply K; try eassumption.
  Qed.

  (** [a18A_s1]: back from want_inf (a0 = s): s8 = 2 ; the op index s4 spilled at S1+424 ; s == NULL -> the exit
      target_run+0x565c | -> target_run+0x1518 *)
  Lemma a18A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : Z) (w424 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= w < 2 ^ 64 -> rw_cells psegs m (S1 + 424) [C8 w424] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 424) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 424) [C8 x20] -> mem_inv psegs m' -> munch [(S1 + 424, S1 + 432)] m m' ->
       wmono psegs m m' ->
       (w = 0 ->
          evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz w) x11 x12 x13 x14 x15 x16 x17
                                    x18 x19 x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                               F (wz A18_X) fc None m' (seg_rom psegs)))
       /\ (w <> 0 ->
          evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz w) x11 x12 x13 x14 x15 x16 x17
                                    x18 x19 x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                               F (wz A18_CAP) fc None m' (seg_rom psegs)))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz w) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_W)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WR RC MI S0 S1H RS K. unfold A18_RET_W, A18_X, A18_CAP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1508))) by (cbn; lia).
    pose proof (munch_refl [(S1 + 424, S1 + 432)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* li s8,2 ; sd s4,424(s1) ; bnez a0 *)
    zstep. zstep. zstep.
    destruct (Z.eq_dec w 0) as [W0|W1].
    - subst w. brF_f B0. try clear B0.
      (* j +0x565c *)
      zstep. eapply (proj1 (K _ ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption))). reflexivity.
    - brF_t B0. try clear B0.
      eapply (proj2 (K _ ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption))). exact W1.
  Qed.

  (** [a18A_cap]: the node's inlined dsl_zalloc, its head: s5 = s ; a0 = the live bytes + [S1 + 264] - 32 against
      - (4 MiB + 1): live + 96 over 4 MiB -> the exit (s8 still 2) | a0 = 96 ; jal tramp_alloc_raw_malloc *)
  Lemma a18A_cap : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (wv : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= mv_live v < 2 ^ 62 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> amem_rng vA VSIZE ->
    VAT psegs m vA v -> rw_cells psegs m (S1 + 264) [C8 (wz ASpFrame.A_ZCAP_80)] ->
    rng RNG vA VSIZE -> rng RNG (S1 + 264) 8 ->
    (A18_LIVE < mv_live v + A18_NODE -> forall y10 y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 wv x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_X) fc None m (seg_rom psegs))) ->
    (mv_live v + A18_NODE <= A18_LIVE -> forall y11 y12 : word,
       evtF psegs RNG Q (MS (mkR (wz A18_RET_MAL1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A18_NODE) y11 y12 x13 x14
                                 x15 x16 x17 x18 x19 x20 wv x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) wv x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_CAP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros UR S0 S1H RV V CC FV RC KX KM.
    unfold A18_CAP, A18_X, A18_RET_MAL1, ASpFrame.A_ZCAP_80, A18_NODE, A18_LIVE, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    vat_open V.
    (* mv s5,a0 ; ld a0,184(s10) ; lui a1 ; ld a2,264(s1) ; add a0,a2,a0 ; add a0,a0,-32 ; addw a1,a1,-1 ; bgeu a0,a1 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z_le_dec (mv_live v + 96) 4194304) as [LE|GT].
    - brF_t B0. try clear B0.
      (* li a0,96 ; jal tramp_alloc_raw_malloc *)
      zstep. zstep. eapply KM. exact LE.
    - brF_f B0. try clear B0.
      (* j +0x565c *)
      zstep. eapply KX. lia.
  Qed.

  (** [a18A_mal1]: back from the malloc (a0 = p): p == NULL -> the exit | s4 = p ; __asan_memset(p, 0, 96) *)
  Lemma a18A_mal1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_X) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A18_RET_MSET1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) (wz A18_NODE)
                                 x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_MAL1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR K0 K1. unfold A18_RET_MAL1, A18_RET_MSET1, A18_X, A18_NODE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1544))) by (cbn; lia).
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_f B0. try clear B0.
      (* j +0x565c *)
      zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      (* mv s4,a0 ; li a2,96 ; li a1,0 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [a18A_link1]: back from the memset (s4 = p): the node's two header words behind their shadow checks (the shadow
      base in s6), V's list head (through the frame word S1+496 = &V.arena) and live bytes ; FUSED WITH THE FIRST READ:
      a0 = the position, a2 = the program's end, loaded before the two stores into V ; to read 1's bounds branch *)
  Lemma a18A_link1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (p : Z) (n0 n1 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 0 <= mv_live v < 2 ^ 62 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> amem_rng vA VSIZE ->
    mem_inv psegs m ->
    p + 96 <= S1 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> (p + 96 <= vA \/ vA + VSIZE <= p) ->
    VAT psegs m vA v ->
    u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
    rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 -> rng RNG (S1 + 496) 8 ->
    rng RNG vA VSIZE -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
    (forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' p [C8 (wz (mv_arena v))] -> rw_cells psegs m' (p + 8) [C8 (wz A18_NODE)] ->
       VAT psegs m' vA (set_arena v p (mv_live v + A18_NODE)) ->
       forall (y11 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_pc v)) y11 (wz (mv_frame_end v)) x13 x14
                                 x15 x16 x17 x18 x19 (wz p) x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_R1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz p) x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_MSET1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP UR S0 S1H RV MI PS VFR SEPV V SH0 SH8 C496 CP0 CP8 R0 R8 R496 FV RP0 RP8 K.
    unfold A18_RET_MSET1, A18_R1, A18_NODE, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x155c))) by (cbn; lia).
    pose proof (munch_refl [(p, p + 16); (vA + 176, vA + 192)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* srl a0,s4,3 ; add a0,a0,s6 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. sh1 SH0. zstep. zstep. brT18.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s4,8 ; sd a1,0(s4) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,s6 ; lbu a1,0(a1) ; beqz a1 *)
    zstep. zstep. sh1 SH8. zstep. zstep. brT18.
    (* li a0,96 ; sd a0,8(s4) ; ld a1,184(s10) ; ld a0,16(s10) ; ld a2,32(s10) ; add a1,a1,96 ; sd s4,176(s10) ;
       sd a1,184(s10) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU| exact WM| exact MI| eassumption| eassumption| vat_close; exact V].
  Qed.

  (* the stepper's `x << 8` as x * 256 *)
  Local Ltac shl18 := rewrite ?Z.shiftl_mul_pow2 by lia; change (2 ^ 8) with 256.
  (* a read's end: the continuation K with V's record closed *)
  Local Ltac rdK18 K V PB MI MU WM := eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].

  (** [a18A_r1]: read 1's bounds branch (a0 = the position, a2 = the program's end): THE FIRST inlined byte read:
      a1 = the byte, or 0 ; to read 2 *)
  Lemma a18A_r1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    (forall (m' : mem) (y10 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (u8_val v P))
                                 (wz (mv_frame_end v)) y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_R2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_pc v)) x11 (wz (mv_frame_end v)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_R1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR K. unfold A18_R1, A18_R2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* bltu a0,a2 *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      (* ld a1,0(s10) ; add a3,a0,1 ; sd a3,16(s10) ; add a0,a1,a0 ; srl a1,a0,3 ; add a1,a1,s6 ; lb a1,0(a1) *)
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a1,0(a0) ; j +0x3a94 *)
        zstep. zstep.
        rdK18 K V PB MI MU WM.
      + rd_slowS v ks.
        zstep. zstep.
        rdK18 K V PB MI MU WM.
    - (* the program is exhausted: bltu not taken ; j +0x3a90 ; li a1,0 *)
      brF_f K2. clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      rdK18 K V PB MI MU WM.
  Qed.

  (** [a18A_r2]: read 2 (a2 = the program's end): a3 = the byte * 256, or 0 ; to read 3 *)
  Lemma a18A_r2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11
                                 (wz (mv_frame_end v)) (wz (u8_val v P * 256)) y14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_R3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz (mv_frame_end v)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_R2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR K. unfold A18_R2, A18_R3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) ; bgeu a0,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a3,0(a0) ; sll a3,a3,8 ; j +0x3ad0 *)
        zstep. zstep. zstep. shl18.
        rdK18 K V PB MI MU WM.
      + rd_slowS v ks.
        zstep. zstep. zstep. shl18.
        rdK18 K V PB MI MU WM.
    - (* the program is exhausted: bgeu taken ; li a3,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      rdK18 K V PB MI MU WM.
  Qed.

  (** [a18A_r3]: read 3: a6 = the byte, or 0 ; to read 4 *)
  Lemma a18A_r3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    (forall (m' : mem) (y10 y14 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11
                                 (wz (mv_frame_end v)) x13 y14 y15 (wz (u8_val v P)) x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_R4) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz (mv_frame_end v)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_R3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR K. unfold A18_R3, A18_R4 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) ; bgeu a0,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a6,0(a0) ; j +0x3b08 *)
        zstep. zstep.
        rdK18 K V PB MI MU WM.
      + rd_slowS v ks.
        zstep. zstep.
        rdK18 K V PB MI MU WM.
    - (* the program is exhausted: bgeu taken ; li a6,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      rdK18 K V PB MI MU WM.
  Qed.

  (** [a18A_r4]: read 4: s8 = the byte * 256, or 0 ; to read 5 *)
  Lemma a18A_r4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    (forall (m' : mem) (y10 y14 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11
                                 (wz (mv_frame_end v)) x13 y14 y15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 (wz (u8_val v P * 256)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_R5) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz (mv_frame_end v)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_R4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR K. unfold A18_R4, A18_R5 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) ; bgeu a0,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu s8,0(a0) ; sll s8,s8,8 ; j +0x3b44 *)
        zstep. zstep. zstep. shl18.
        rdK18 K V PB MI MU WM.
      + rd_slowS v ks.
        zstep. zstep. zstep. shl18.
        rdK18 K V PB MI MU WM.
    - (* the program is exhausted: bgeu taken ; li s8,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      rdK18 K V PB MI MU WM.
  Qed.

  (** [a18A_r5]: read 5: a7 = the byte, or 0 ; to read 6 *)
  Lemma a18A_r5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    (forall (m' : mem) (y10 y14 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11
                                 (wz (mv_frame_end v)) x13 y14 y15 x16 (wz (u8_val v P))
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_R6) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz (mv_frame_end v)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_R5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR K. unfold A18_R5, A18_R6 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) ; bgeu a0,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a7,0(a0) ; j +0x3b7c *)
        zstep. zstep.
        rdK18 K V PB MI MU WM.
      + rd_slowS v ks.
        zstep. zstep.
        rdK18 K V PB MI MU WM.
    - (* the program is exhausted: bgeu taken ; li a7,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      rdK18 K V PB MI MU WM.
  Qed.

  (** [a18A_r6]: read 6 (the last: its base goes into a2): t0 = the byte * 256, or 0 ; to the first value % 257 *)
  Lemma a18A_r6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    (forall (m' : mem) (y10 y12 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 (wz (u8_val v P * 256)) x6 x7 x8 (wz S1) y10 x11
                                 y12 x13 y14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_M1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz (mv_frame_end v)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_R6) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR K. unfold A18_R6, A18_M1 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) ; bgeu a0,a2 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; sll t0,a0,8 ; j +0x3bb8 *)
        zstep. zstep. zstep. shl18.
        rdK18 K V PB MI MU WM.
      + rd_slowS v ks.
        zstep. zstep. zstep. shl18.
        rdK18 K V PB MI MU WM.
    - (* the program is exhausted: bgeu taken ; li t0,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      rdK18 K V PB MI MU WM.
  Qed.

  (* the first value as one u16 (the base's u16_18, unchanged) *)
  Local Ltac u16_18 hi lo u U16 :=
    rewrite ?(Z.mod_small (hi * 256) 18446744073709551616) by lia;
    rewrite (lor_shl8S hi lo) by lia;
    set (u := hi * 256 + lo) in *;
    assert (U16 : 0 <= u < 65536) by (subst u; lia);
    clearbody u.

  (** [a18A_m1]: (a1 = the first value's low byte, a3 = its high byte * 256): em = the value % 257 (mulhu by the .rodata
      word AddrA.a_target_run_8, times 257, subtracted) into a4 ; em = 0, or the live bytes + em + 16 over 4 MiB ->
      s3 = 0 (no extra buffer), to the second value | s2 = em + 16, to the extra buffer's dsl_zalloc *)
  Lemma a18A_m1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (lo hi : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= lo < 256 -> 0 <= hi < 256 -> 0 <= mv_live v < 2 ^ 62 ->
    VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (((hi * 256 + lo) mod 257 = 0 \/ A18_LIVE < mv_live v + ((hi * 256 + lo) mod 257 + 16)) ->
     forall y10 y11 y12 y18 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 (wz (hi * 256))
                                 (wz ((hi * 256 + lo) mod 257)) x15 x16 x17
                                 y18 (wz 0) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_M2) fc None m (seg_rom psegs))) ->
    ((hi * 256 + lo) mod 257 <> 0 -> mv_live v + ((hi * 256 + lo) mod 257 + 16) <= A18_LIVE ->
     forall y10 y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 (wz (hi * 256))
                                 (wz ((hi * 256 + lo) mod 257)) x15 x16 x17
                                 (wz ((hi * 256 + lo) mod 257 + 16)) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A18_E_PRE) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz lo) x12 (wz (hi * 256)) x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_M1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LR HR UR V MI RV FV FIMG K0 K1.
    unfold A18_M1, A18_M2, A18_E_PRE, A18_LIVE, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    vat_open V.
    (* auipc a0 ; ld a0,512(a0) (.rodata: the % 257 multiplier) ; or a1,a3,a1 *)
    zstep. zstep. zstep.
    u16_18 hi lo u U16.
    (* mulhu a0,a1,a0 ; sll a2,a0,8 ; or a0,a2,a0 ; sub a4,a1,a0 *)
    zstep. zstep. zstep. zstep.
    first [ rewrite (mod257_uA u U16)
          | let w := getreg 14 in idtac "PROBE-REG14" w; fail 1 "PROBE m1" ].
    pose proof (Z.mod_pos_bound u 257 ltac:(lia)) as EMR.
    set (em := u mod 257) in *. clearbody em.
    (* beqz a4 *)
    zstep.
    destruct (Z.eq_dec em 0) as [E0|EN].
    - subst em. brT18.
      (* li s3,0 ; j +0x533c *)
      zstep. zstep.
      eapply K0. left. reflexivity.
    - brN18.
      (* ld a0,184(s10) ; add s2,a4,16 ; add a0,a0,s2 ; lui a1,0x400 ; bgeu a1,a0 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z_le_dec (mv_live v + (em + 16)) 4194304) as [LE|GT].
      + brF_t B0. try clear B0. eapply K1; [exact EN| exact LE].
      + brF_f B0. try clear B0.
        (* li s3,0 ; j +0x533c *)
        zstep. zstep.
        eapply K0. right. lia.
  Qed.

  (** [a18A_epre]: the extra buffer's inlined dsl_zalloc: 168(s1) := t0, 160(s1) := a6, 248(s1) := a7, 176(s1) := a4 (the
      values parked over the calls) ; a0 = s2 (em + 16) ; jal tramp_alloc_raw_malloc *)
  Lemma a18A_epre : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w160 w168 w176 w248 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 160) 8 -> rng RNG (S1 + 168) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 248) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 160) [C8 x16] -> rw_cells psegs m' (S1 + 168) [C8 x5] ->
       rw_cells psegs m' (S1 + 176) [C8 x14] -> rw_cells psegs m' (S1 + 248) [C8 x17] ->
       mem_inv psegs m' -> munch [(S1 + 160, S1 + 184); (S1 + 248, S1 + 256)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A18_RET_MAL2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x18 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_E_PRE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros C160 C168 C176 C248 MI S0 S1H R160 R168 R176 R248 K. unfold A18_E_PRE, A18_RET_MAL2 in *.
    pose proof (munch_refl [(S1 + 160, S1 + 184); (S1 + 248, S1 + 256)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd t0,168(s1) ; sd a6,160(s1) ; sd a7,248(s1) ; sd a4,176(s1) ; mv a0,s2 ; jal tramp_alloc_raw_malloc *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [a18A_mal2]: back from the extra buffer's malloc (a0 = p): p == NULL -> s3 = 0, the four parked values back, to the
      second value | s3 = p ; __asan_memset(p, 0, s2) *)
  Lemma a18A_mal2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w160 w168 w176 w248 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 160) 8 -> rng RNG (S1 + 168) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 248) 8 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 w168 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 w176 x15 w160 w248
                                 x18 (wz 0) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_M2) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A18_RET_MSET2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) x18 x13 x14 x15 x16 x17
                                 x18 (wz p) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_MAL2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR C160 C168 C176 C248 MI S0 S1H R160 R168 R176 R248 K0 K1.
    unfold A18_RET_MAL2, A18_RET_MSET2, A18_M2 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4840))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_t B0. try clear B0.
      (* li s3,0 ; ld a4,176(s1) ; ld a7,248(s1) ; ld a6,160(s1) ; ld t0,168(s1) *)
      zstep. zstep. zstep. zstep. zstep. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* mv s3,a0 ; li a1,0 ; mv a2,s2 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (* the head of a buffer's link (the shadow base in s6): srl ; add s6 ; lbu ; beqz (the block's first granule) *)
  Local Ltac lkh18 SH0 := zstep; zstep; sh1 SH0; zstep; zstep; brT18.

  (** [a18A_link2]: back from the extra buffer's memset (s3 = p, s2 = n): the block's two header words behind their
      shadow checks, the parked values back (between the second check's load and its branch), V's list head and live
      bytes ; s3 = p + 16 ; to the second value *)
  Lemma a18A_link2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (p n : Z)
      (n0 n1 w160 w168 w176 w248 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    16 <= n < 2 ^ 32 -> amem_rng p n -> 0 <= mv_live v < 2 ^ 62 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    amem_rng vA VSIZE -> mem_inv psegs m ->
    p + n <= S1 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> (p + n <= vA \/ vA + VSIZE <= p) ->
    VAT psegs m vA v ->
    u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
    rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 -> rng RNG (S1 + 496) 8 ->
    rng RNG (S1 + 160) 8 -> rng RNG (S1 + 168) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 248) 8 ->
    rng RNG vA VSIZE -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
    (forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' p [C8 (wz (mv_arena v))] -> rw_cells psegs m' (p + 8) [C8 (wz n)] ->
       VAT psegs m' vA (set_arena v p (mv_live v + n)) ->
       forall (y10 y11 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 w168 x6 x7 x8 (wz S1) y10 y11 x12 x13 w176 x15 w160 w248
                                 (wz n) (wz (p + 16)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_M2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz n) (wz p) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_MSET2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR AMP UR S0 S1H RV MI PS VFR SEPV V SH0 SH8 C496 C160 C168 C176 C248 CP0 CP8
      R0 R8 R496 R160 R168 R176 R248 FV RP0 RP8 K.
    unfold A18_RET_MSET2, A18_M2, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    pose proof (blk_factsS p n ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4854))) by (cbn; lia).
    pose proof (munch_refl [(p, p + 16); (vA + 176, vA + 192)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* srl a0,s3,3 ; add a0,a0,s6 ; lbu a0,0(a0) ; beqz a0 *)
    lkh18 SH0.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s3,8 ; sd a1,0(s3) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,s6 ; lbu a1,0(a1) ; ld a4,176(s1) ; ld a7,248(s1) ; ld a6,160(s1) ; ld t0,168(s1) ; beqz a1 *)
    zstep. zstep. sh1 SH8. zstep. zstep. zstep. zstep. zstep. zstep. brT18.
    (* sd s2,8(s3) ; ld a0,184(s10) ; add a0,a0,s2 ; sd s3,176(s10) ; sd a0,184(s10) ; add s3,s3,16 ; j +0x533c *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU| exact WM| exact MI| eassumption| eassumption| vat_close; exact V].
  Qed.

  (** [a18A_m2]: (s8 = the second value's high byte * 256, a6 = its low byte): s6 = the .rodata word AddrA.a_target_run_9
      (the % 129 multiplier; THE SHADOW BASE REGISTER IS OVERWRITTEN, the later checks reload it from S1+456) ; nm = the
      value % 129 into a5 ; 176(s1) := s3 (the extra pointer) ; nm = 0, or the live bytes + nm + 16 over 4 MiB -> a6 = 0
      (no name buffer), to the third value | s2 = nm + 16, to the name buffer's dsl_zalloc *)
  Lemma a18A_m2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (lo hi : Z) (w176 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= lo < 256 -> 0 <= hi < 256 -> 0 <= mv_live v < 2 ^ 62 ->
    VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rng RNG (S1 + 176) 8 ->
    (forall m' : mem, rw_cells psegs m' (S1 + 176) [C8 x19] -> mem_inv psegs m' -> munch [(S1 + 176, S1 + 184)] m m' ->
       wmono psegs m m' ->
       (((hi * 256 + lo) mod 129 = 0 \/ A18_LIVE < mv_live v + ((hi * 256 + lo) mod 129 + 16)) ->
        forall y10 y11 y12 y18 : word,
          evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14
                                    (wz ((hi * 256 + lo) mod 129)) (wz 0) x17
                                    y18 x19 x20 x21 (wz A18_C129) x23 (wz (hi * 256)) x25 (wz vA) x27 x28 x29 x30 x31)
                               F (wz A18_M3) fc None m' (seg_rom psegs)))
       /\ ((hi * 256 + lo) mod 129 <> 0 -> mv_live v + ((hi * 256 + lo) mod 129 + 16) <= A18_LIVE ->
        forall y10 y11 y12 : word,
          evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14
                                    (wz ((hi * 256 + lo) mod 129)) (wz lo) x17
                                    (wz ((hi * 256 + lo) mod 129 + 16)) x19 x20 x21 (wz A18_C129) x23 (wz (hi * 256)) x25 (wz vA)
                                    x27 x28 x29 x30 x31)
                               F (wz A18_N_PRE) fc None m' (seg_rom psegs)))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 (wz lo) x17
                              x18 x19 x20 x21 x22 x23 (wz (hi * 256)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_M2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LR HR UR V MI RV FV FIMG S0 S1H VFR C176 R176 K.
    unfold A18_M2, A18_M3, A18_N_PRE, A18_LIVE, A18_C129, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    pose proof (munch_refl [(S1 + 176, S1 + 184)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* auipc a0 ; ld s6,-1428(a0) (.rodata: the % 129 multiplier) ; or a0,s8,a6 *)
    zstep. zstep. zstep.
    u16_18 hi lo u U16.
    (* mulhu a1,a0,s6 ; sll a2,a1,7 ; sub a0,a0,a1 ; sub a5,a0,a2 *)
    zstep. zstep. zstep. zstep.
    first [ rewrite (mod129_uA u U16)
          | let w := getreg 15 in idtac "PROBE-REG15" w; fail 1 "PROBE m2" ].
    pose proof (Z.mod_pos_bound u 129 ltac:(lia)) as NMR.
    set (nm := u mod 129) in *. clearbody nm.
    (* sd s3,176(s1) ; beqz a5 *)
    zstep. zstep.
    destruct (K _ ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as [K0 K1].
    destruct (Z.eq_dec nm 0) as [E0|EN].
    - subst nm. brT18.
      (* li a6,0 ; j +0x542c *)
      zstep. zstep.
      eapply K0. left. reflexivity.
    - brN18.
      (* ld a0,184(s10) ; add s2,a5,16 ; add a0,a0,s2 ; lui a1,0x400 ; bgeu a1,a0 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z_le_dec (mv_live v + (nm + 16)) 4194304) as [LE|GT].
      + brF_t B0. try clear B0. eapply K1; [exact EN| exact LE].
      + brF_f B0. try clear B0.
        (* li a6,0 ; j +0x542c *)
        zstep. zstep.
        eapply K0. right. lia.
  Qed.

  (** [a18A_npre]: the name buffer's inlined dsl_zalloc: 168(s1) := t0, 248(s1) := a7, 160(s1) := a5 (nm) ; s8 = a4 (the
      extra buffer's em kept over the calls) ; a0 = s2 (nm + 16) ; jal tramp_alloc_raw_malloc *)
  Lemma a18A_npre : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w160 w168 w248 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 160) 8 -> rng RNG (S1 + 168) 8 -> rng RNG (S1 + 248) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 160) [C8 x15] -> rw_cells psegs m' (S1 + 168) [C8 x5] -> rw_cells psegs m' (S1 + 248) [C8 x17] ->
       mem_inv psegs m' -> munch [(S1 + 160, S1 + 176); (S1 + 248, S1 + 256)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A18_RET_MAL3) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x18 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x14 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_N_PRE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros C160 C168 C248 MI S0 S1H R160 R168 R248 K. unfold A18_N_PRE, A18_RET_MAL3 in *.
    pose proof (munch_refl [(S1 + 160, S1 + 176); (S1 + 248, S1 + 256)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd t0,168(s1) ; sd a7,248(s1) ; sd a5,160(s1) ; mv s8,a4 ; mv a0,s2 ; jal tramp_alloc_raw_malloc *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [a18A_mal3]: back from the name buffer's malloc (a0 = p): p == NULL -> a6 = 0 ; s3 (the extra pointer), a4 (em),
      a5 (nm), a7, t0 back ; to the third value | s3 = p ; __asan_memset(p, 0, s2) *)
  Lemma a18A_mal3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w160 w168 w176 w248 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 160) 8 -> rng RNG (S1 + 168) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 248) 8 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 w168 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x24 w160 (wz 0) w248
                                 x18 w176 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_M3) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A18_RET_MSET3) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) x18 x13 x14 x15 x16 x17
                                 x18 (wz p) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_MAL3)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR C160 C168 C176 C248 MI S0 S1H R160 R168 R176 R248 K0 K1.
    unfold A18_RET_MAL3, A18_RET_MSET3, A18_M3 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x5394))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_t B0. try clear B0.
      (* li a6,0 ; ld s3,176(s1) ; mv a4,s8 ; ld a5,160(s1) ; ld a7,248(s1) ; ld t0,168(s1) *)
      zstep. zstep. zstep. zstep. zstep. zstep. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* mv s3,a0 ; li a1,0 ; mv a2,s2 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [a18A_link3]: back from the name buffer's memset (s3 = p, s2 = n): the shadow base from S1+456 into a2 ; the block's
      two header words behind their shadow checks ; a5, a7, t0 back ; a4 = s8 ; V's list head and live bytes ;
      a6 = p + 16 ; s3 back (the extra pointer) ; to the third value *)
  Lemma a18A_link3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (p n : Z)
      (n0 n1 w160 w168 w176 w248 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    16 <= n < 2 ^ 32 -> amem_rng p n -> 0 <= mv_live v < 2 ^ 62 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    amem_rng vA VSIZE -> mem_inv psegs m ->
    p + n <= S1 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> (p + n <= vA \/ vA + VSIZE <= p) ->
    VAT psegs m vA v ->
    u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
    rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 -> rng RNG (S1 + 456) 8 -> rng RNG (S1 + 496) 8 ->
    rng RNG (S1 + 160) 8 -> rng RNG (S1 + 168) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 248) 8 ->
    rng RNG vA VSIZE -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
    (forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' p [C8 (wz (mv_arena v))] -> rw_cells psegs m' (p + 8) [C8 (wz n)] ->
       VAT psegs m' vA (set_arena v p (mv_live v + n)) ->
       forall (y10 y11 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 w168 x6 x7 x8 (wz S1) y10 y11 (wz SHB) x13 x24 w160 (wz (p + 16)) w248
                                 (wz n) w176 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_M3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz n) (wz p) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_MSET3)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR AMP UR S0 S1H RV MI PS VFR SEPV V SH0 SH8 C456 C496 C160 C168 C176 C248 CP0 CP8
      R0 R8 R456 R496 R160 R168 R176 R248 FV RP0 RP8 K.
    unfold A18_RET_MSET3, A18_M3, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    pose proof (blk_factsS p n ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x53a8))) by (cbn; lia).
    pose proof (munch_refl [(p, p + 16); (vA + 176, vA + 192)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* srl a0,s3,3 ; ld a2,456(s1) ; add a0,a0,a2 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. zstep. sh1 SH0. zstep. zstep. brT18.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s3,8 ; sd a1,0(s3) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,a2 ; lbu a1,0(a1) ; ld a5,160(s1) ; ld a7,248(s1) ; ld t0,168(s1) ; beqz a1 *)
    zstep. zstep. sh1 SH8. zstep. zstep. zstep. zstep. zstep. brT18.
    (* mv a4,s8 ; sd s2,8(s3) ; ld a0,184(s10) ; add a0,a0,s2 ; sd s3,176(s10) ; sd a0,184(s10) ; add a6,s3,16 ;
       ld s3,176(s1) ; j +0x542c *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU| exact WM| exact MI| eassumption| eassumption| vat_close; exact V].
  Qed.

  (** [a18A_m3]: (t0 = the third value's high byte * 256, a7 = its low byte, s6 = the % 129 multiplier): 248(s1) := s5 (the
      stream) ; cm = the value % 129 into s8 ; 168(s1) := a6 (the name pointer) ; s5 = the shadow base from S1+456 ; cm = 0, or
      the live bytes + cm + 16 over 4 MiB -> a7 = 0 (no comment buffer), to the header's fields | s2 = cm + 16, to the
      comment buffer's dsl_zalloc *)
  Lemma a18A_m3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (lo hi : Z) (w168 w248 : word)
      (y1 x3 x4 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= lo < 256 -> 0 <= hi < 256 -> 0 <= mv_live v < 2 ^ 62 ->
    VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 168) [C8 w168] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG (S1 + 168) 8 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 + 456) 8 ->
    (forall m' : mem, rw_cells psegs m' (S1 + 168) [C8 x16] -> rw_cells psegs m' (S1 + 248) [C8 x21] -> mem_inv psegs m' ->
       munch [(S1 + 168, S1 + 176); (S1 + 248, S1 + 256)] m m' -> wmono psegs m m' ->
       (((hi * 256 + lo) mod 129 = 0 \/ A18_LIVE < mv_live v + ((hi * 256 + lo) mod 129 + 16)) ->
        forall y10 y11 y12 y18 : word,
          evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 (wz (hi * 256)) x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 (wz 0)
                                    y18 x19 x20 (wz SHB) (wz A18_C129) x23 (wz ((hi * 256 + lo) mod 129)) x25 (wz vA)
                                    x27 x28 x29 x30 x31)
                               F (wz A18_FILL) fc None m' (seg_rom psegs)))
       /\ ((hi * 256 + lo) mod 129 <> 0 -> mv_live v + ((hi * 256 + lo) mod 129 + 16) <= A18_LIVE ->
        forall y10 y11 y12 : word,
          evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 (wz (hi * 256)) x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 (wz lo)
                                    (wz ((hi * 256 + lo) mod 129 + 16)) x19 x20 (wz SHB) (wz A18_C129) x23
                                    (wz ((hi * 256 + lo) mod 129)) x25 (wz vA) x27 x28 x29 x30 x31)
                               F (wz A18_C_PRE) fc None m' (seg_rom psegs)))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 (wz (hi * 256)) x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 (wz lo)
                              x18 x19 x20 x21 (wz A18_C129) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_M3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LR HR UR V MI RV FV S0 S1H VFR C168 C248 C456 R168 R248 R456 K.
    unfold A18_M3, A18_FILL, A18_C_PRE, A18_LIVE, A18_C129, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    pose proof (munch_refl [(S1 + 168, S1 + 176); (S1 + 248, S1 + 256)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* sd s5,248(s1) ; or a0,t0,a7 *)
    zstep. zstep.
    u16_18 hi lo u U16.
    (* mulhu a1,a0,s6 ; sll a2,a1,7 ; sub a0,a0,a1 ; sub s8,a0,a2 *)
    zstep. zstep. zstep. zstep.
    first [ rewrite (mod129_uA u U16)
          | let w := getreg 24 in idtac "PROBE-REG24" w; fail 1 "PROBE m3" ].
    pose proof (Z.mod_pos_bound u 129 ltac:(lia)) as CMR.
    set (cm := u mod 129) in *. clearbody cm.
    (* sd a6,168(s1) ; beqz s8 *)
    zstep. zstep.
    destruct (K _ ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as [K0 K1].
    destruct (Z.eq_dec cm 0) as [E0|EN].
    - subst cm. brT18.
      (* li a7,0 ; ld s5,456(s1) ; j +0x5514 *)
      zstep. zstep. zstep.
      eapply K0. left. reflexivity.
    - brN18.
      (* ld a0,184(s10) ; add s2,s8,16 ; add a0,a0,s2 ; lui a1,0x400 ; ld s5,456(s1) ; bgeu a1,a0 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      destruct (Z_le_dec (mv_live v + (cm + 16)) 4194304) as [LE|GT].
      + brF_t B0. try clear B0. eapply K1; [exact EN| exact LE].
      + brF_f B0. try clear B0.
        (* li a7,0 ; j +0x5514 *)
        zstep. zstep.
        eapply K0. right. lia.
  Qed.

  (** [a18A_cpre]: the comment buffer's inlined dsl_zalloc: 160(s1) := a5 (nm) ; s6 = a4 (em kept over the calls) ;
      a0 = s2 (cm + 16) ; jal tramp_alloc_raw_malloc *)
  Lemma a18A_cpre : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w160 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 160) [C8 w160] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> rng RNG (S1 + 160) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 160) [C8 x15] -> mem_inv psegs m' -> munch [(S1 + 160, S1 + 168)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A18_RET_MAL4) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x18 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x14 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_C_PRE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros C160 MI S0 S1H R160 K. unfold A18_C_PRE, A18_RET_MAL4 in *.
    pose proof (munch_refl [(S1 + 160, S1 + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd a5,160(s1) ; mv s6,a4 ; mv a0,s2 ; jal tramp_alloc_raw_malloc *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [a18A_mal4]: back from the comment buffer's malloc (a0 = p): p == NULL -> a7 = 0 ; s3 (the extra pointer), a4 (em),
      a5 (nm), a6 (the name pointer) back ; to the header's fields | s3 = p ; __asan_memset(p, 0, s2) *)
  Lemma a18A_mal4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w160 w168 w176 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] -> rw_cells psegs m (S1 + 176) [C8 w176] ->
    mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 160) 8 -> rng RNG (S1 + 168) 8 -> rng RNG (S1 + 176) 8 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x22 w160 w168 (wz 0)
                                 x18 w176 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_FILL) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A18_RET_MSET4) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) x18 x13 x14 x15 x16 x17
                                 x18 (wz p) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_MAL4)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR C160 C168 C176 MI S0 S1H R160 R168 R176 K0 K1.
    unfold A18_RET_MAL4, A18_RET_MSET4, A18_FILL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x5488))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_t B0. try clear B0.
      (* li a7,0 ; ld s3,176(s1) ; mv a4,s6 ; ld a5,160(s1) ; ld a6,168(s1) *)
      zstep. zstep. zstep. zstep. zstep. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* mv s3,a0 ; li a1,0 ; mv a2,s2 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [a18A_link4]: back from the comment buffer's memset (s3 = p, s2 = n, the shadow base in s5): the block's two header
      words behind their shadow checks ; a5, a6 back ; a4 = s6 ; V's list head and live bytes ; a7 = p + 16 ; s3 back ;
      to the header's fields *)
  Lemma a18A_link4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (p n : Z)
      (n0 n1 w160 w168 w176 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    16 <= n < 2 ^ 32 -> amem_rng p n -> 0 <= mv_live v < 2 ^ 62 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    amem_rng vA VSIZE -> mem_inv psegs m ->
    p + n <= S1 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> (p + n <= vA \/ vA + VSIZE <= p) ->
    VAT psegs m vA v ->
    u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] -> rw_cells psegs m (S1 + 176) [C8 w176] ->
    rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
    rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 -> rng RNG (S1 + 496) 8 ->
    rng RNG (S1 + 160) 8 -> rng RNG (S1 + 168) 8 -> rng RNG (S1 + 176) 8 ->
    rng RNG vA VSIZE -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
    (forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' p [C8 (wz (mv_arena v))] -> rw_cells psegs m' (p + 8) [C8 (wz n)] ->
       VAT psegs m' vA (set_arena v p (mv_live v + n)) ->
       forall (y10 y11 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x22 w160 w168 (wz (p + 16))
                                 (wz n) w176 x20 (wz SHB) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_FILL) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz n) (wz p) x20 (wz SHB) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_MSET4)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR AMP UR S0 S1H RV MI PS VFR SEPV V SH0 SH8 C496 C160 C168 C176 CP0 CP8
      R0 R8 R496 R160 R168 R176 FV RP0 RP8 K.
    unfold A18_RET_MSET4, A18_FILL, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    pose proof (blk_factsS p n ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x549c))) by (cbn; lia).
    pose proof (munch_refl [(p, p + 16); (vA + 176, vA + 192)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* srl a0,s3,3 ; add a0,a0,s5 ; lbu a0,0(a0) ; beqz a0 *)
    lkh18 SH0.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s3,8 ; sd a1,0(s3) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,s5 ; lbu a1,0(a1) ; ld a5,160(s1) ; ld a6,168(s1) ; beqz a1 *)
    zstep. zstep. sh1 SH8. zstep. zstep. zstep. zstep. brT18.
    (* mv a4,s6 ; sd s2,8(s3) ; ld a0,184(s10) ; add a0,a0,s2 ; sd s3,176(s10) ; sd a0,184(s10) ; add a7,s3,16 ;
       ld s3,176(s1) ; j +0x5514 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU| exact WM| exact MI| eassumption| eassumption| vat_close; exact V].
  Qed.

  (** [a18A_fill]: the header's fields (s4 = the node p ; s3 = the extra pointer ep, a4 = em ; a6 = the name pointer np,
      a5 = nm ; a7 = the comment pointer cp, s8 = cm ; the shadow base in s5, then a3): each store behind its shadow check:
      extra = ep (node + 40), extra_max = cap(ep, em) (+ 52), name = np (+ 56), name_max = cap(np, nm) (+ 64),
      comment = cp (+ 72), comm_max = cap(cp, cm) (+ 80) ; s4 = hb = the node + 16 ; inflateGetHeader([S1 + 248], hb) *)
  Lemma a18A_fill : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p em nm cm ep np cp : Z) (ww : word)
      (j48 j68 : list byte) (w40 w52 w56 w64 w72 w80 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x18 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 0 <= em < 2 ^ 31 -> 0 <= nm < 2 ^ 31 -> 0 <= cm < 2 ^ 31 ->
    0 <= ep < 2 ^ 64 -> 0 <= np < 2 ^ 64 -> 0 <= cp < 2 ^ 64 ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> p + 96 <= S1 -> mem_inv psegs m ->
    u8ro psegs m (Z.shiftr (p + 40) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 52) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 56) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 64) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 72) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 80) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 248) [C8 ww] ->
    rw_cells psegs m (p + 40) [C8 w40; CB 4 j48; C4 w52; C8 w56; C4 w64; CB 4 j68; C8 w72; C4 w80] ->
    rng RNG (Z.shiftr (p + 40) 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 52) 3 + SHB) 1 ->
    rng RNG (Z.shiftr (p + 56) 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 64) 3 + SHB) 1 ->
    rng RNG (Z.shiftr (p + 72) 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 80) 3 + SHB) 1 ->
    rng RNG (S1 + 248) 8 -> rng RNG (p + 40) 44 ->
    (forall m' : mem, munch [(p + 40, p + 84)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (p + 40) [C8 (wz ep); CB 4 j48; C4 (wz (cap_ifA ep em)); C8 (wz np);
                                   C4 (wz (cap_ifA np nm)); CB 4 j68; C8 (wz cp); C4 (wz (cap_ifA cp cm))] ->
       evtF psegs RNG Q (MS (mkR (wz A18_RET_GH) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) ww (wz (p + 16)) x12 (wz SHB)
                                 (wz em) (wz nm) (wz np) (wz cp)
                                 x18 (wz (cap_ifA cp cm)) (wz (p + 16)) (wz (cap_ifA np nm)) (wz (cap_ifA ep em)) x23
                                 (wz cp) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateGetHeader) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 (wz em) (wz nm) (wz np) (wz cp)
                              x18 (wz ep) (wz p) (wz SHB) x22 x23 (wz cm) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_FILL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP EMR NMR CMR EPR NPR CPR S0 S1H PS MI SH40 SH52 SH56 SH64 SH72 SH80 C248 CN
      R40 R52 R56 R64 R72 R80 R248 RN K.
    unfold A18_FILL, A18_RET_GH in *.
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 40) ltac:(lia)) as (SA40 & SEP40). pose proof (PSH (p + 52) ltac:(lia)) as (SA52 & SEP52).
    pose proof (PSH (p + 56) ltac:(lia)) as (SA56 & SEP56). pose proof (PSH (p + 64) ltac:(lia)) as (SA64 & SEP64).
    pose proof (PSH (p + 72) ltac:(lia)) as (SA72 & SEP72). pose proof (PSH (p + 80) ltac:(lia)) as (SA80 & SEP80).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (munch_refl [(p + 40, p + 84)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add a0,s4,40 ; srl a1,a0,3 ; add a1,a1,s5 ; lbu a1,0(a1) ; beqz a1 ; sd s3,40(s4) *)
    zstep. zstep. zstep. sh1 SH40. zstep. zstep. brT18. zstep.
    (* add a0,s4,52 ; srl a1,a0,3 ; add a1,a1,s5 ; lb a1,0(a1) ; mv a3,s5 ; bnez a1 (not taken) *)
    zstep. zstep. zstep. sh1 SH52. zstep. zstep. zstep. brN18.
    (* seqz a1,s3 ; add a0,s4,56 ; add a1,a1,-1 ; and s6,a1,a4 ; srl a1,a0,3 ; sw s6,52(s4) ; add a1,a1,a3 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* lbu a1,0(a1) ; beqz a1 ; sd a6,56(s4) *)
    sh1 SH56. zstep. zstep. brT18. zstep.
    (* add a0,s4,64 ; srl a1,a0,3 ; add a1,a1,a3 ; lb a1,0(a1) ; bnez a1 (not taken) *)
    zstep. zstep. zstep. sh1 SH64. zstep. zstep. brN18.
    (* seqz a1,a6 ; add a0,s4,72 ; add a1,a1,-1 ; and s5,a1,a5 ; srl a1,a0,3 ; sw s5,64(s4) ; add a1,a1,a3 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* lbu a1,0(a1) ; beqz a1 ; sd a7,72(s4) *)
    sh1 SH72. zstep. zstep. brT18. zstep.
    (* add a0,s4,80 ; srl a1,a0,3 ; add a1,a1,a3 ; lb a1,0(a1) ; bnez a1 (not taken) *)
    zstep. zstep. zstep. sh1 SH80. zstep. zstep. brN18.
    (* add s4,s4,16 ; seqz a1,a7 ; add a1,a1,-1 ; and s3,a1,s8 ; sw s3,0(a0) ; ld a0,248(s1) ; mv a1,s4 ; mv s8,a7 ;
       jal inflateGetHeader *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite !cap_exprA in CN |- * by lia.
    eapply K; eassumption.
  Qed.

  (** [a18A_gh]: back from inflateGetHeader (a0 = rc ; s6, s5, s3 = the three caps): s2 = rc ; the note's arguments (V,
      .str.59, hn's low byte - 64, the three caps sign-extended, rc) ; jal dsl_note *)
  Lemma a18A_gh : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hn emx nmx cmx : Z) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= hn < 2 ^ 64 -> 0 <= emx < 2 ^ 31 -> 0 <= nmx < 2 ^ 31 -> 0 <= cmx < 2 ^ 31 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> rng RNG (S1 + 568) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A18_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT59)
                              (wz (DslZlib.WB_OF hn)) (wz emx) (wz nmx) (wz cmx) rcw x17
                              rcw (wz cmx) x20 (wz nmx) (wz emx) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 (wz cmx) x20 (wz nmx) (wz emx) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_GH)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros HR ER NR CR MI C568 S0 S1H R568 K. unfold A18_RET_GH, A18_RET_NOTE, A_FMT59 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x55ec))) by (cbn; lia).
    pose proof (c8_split1A psegs m (S1 + 568) _ C568) as NB. rewrite Z_to_bv_unsigned in NB. clear C568.
    (* mv s2,a0 ; lbu a0,568(s1) ; add a2,a0,-64 ; sext.w a3,s6 ; sext.w a4,s5 ; sext.w a5,s3 ; auipc a0 ;
       add a1,a0,-1740 (.str.59) ; mv a0,s10 ; mv a6,s2 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (wb_of_byteA hn HR), !sext_smallA by lia. exact K.
  Qed.

  (** [a18A_noted]: back from the note (s2 = rc ; s4 = hb, s8 = the comment pointer, s6 / s5 / s3 = the three caps):
      rc != 0 -> s8 = 1 | s8 = 0 and the ihdr record at [S1 + 376] = &ihdr: (hb, [S1 + 176] = the extra pointer,
      [S1 + 168] = the name pointer, the comment pointer, the three caps, 0) ; then s6 := [S1 + 456] (the shadow base back) ;
      to the shared exit *)
  Lemma a18A_noted : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcz : Z)
      (r0 r1 r2 r3 r4 r5 r6 r7 w168 w176 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2 ^ 31 <= rcz < 2 ^ 31 -> mem_inv psegs m -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> AddrA.img_hi <= S1 ->
    rw_cells psegs m AddrA.d_ihdr [C8 r0; C8 r1; C8 r2; C8 r3; C4 r4; C4 r5; C4 r6; C4 r7] ->
    rw_cells psegs m (S1 + 376) [C8 (wz AddrA.d_ihdr)] ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG (S1 + 376) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 168) 8 -> rng RNG (S1 + 456) 8 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (rcz <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz rcz) x19 x20 x21 (wz SHB) x23 (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_X) fc None m (seg_rom psegs))) ->
    (rcz = 0 ->
     forall (m' : mem) (y10 y11 : word),
       munch [(AddrA.d_ihdr, AddrA.d_ihdr + 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' AddrA.d_ihdr [C8 x20; C8 w176; C8 w168; C8 x24; C4 x22; C4 x21; C4 x19; C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x24 x13 x14 x15 x16 x17
                                 (wz rcz) x19 x20 x21 (wz SHB) x23 (wz 0) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A18_X) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcz) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A18_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR MI S0 S1H SIM RIH C376 C176 C168 C456 R376 R176 R168 R456 FIMG K1 K0.
    unfold A18_RET_NOTE, A18_X in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x5618))) by (cbn; lia).
    (* beqz s2 *)
    zstep.
    destruct (Z.eq_dec rcz 0) as [R0|R1].
    - subst rcz. brF_t B0. try clear B0.
      pose proof (munch_refl [(AddrA.d_ihdr, AddrA.d_ihdr + 48)] m) as MU. pose proof (wmono_refl psegs m) as WM.
      (* mv a2,s8 ; li s8,0 ; ld a0,376(s1) ; sd s4,0(a0) ; ld a1,176(s1) ; sd a1,8(a0) ; ld a1,168(s1) ; sd a1,16(a0) ;
         sd a2,24(a0) ; sw s6,32(a0) ; sw s5,36(a0) ; sw s3,40(a0) ; sw zero,44(a0) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      (* ld s6,456(s1) *)
      zstep.
      exact (K0 eq_refl _ _ _ MU WM MI RIH).
    - brF_f B0. try clear B0.
      (* li s8,1 ; j +0x5658 ; ld s6,456(s1) *)
      zstep. zstep. zstep.
      exact (K1 R1).
  Qed.

  (** [a18A_x]: the shared exit target_run+0x565c (every way out of the arm lands here with s8 = rc): s4 := [S1 + 424] (the
      op index back) ; to the shared clamp target_run+0x5660 (Tr2/Sp/A_tr_tailA.A_tr_clamp, then A_tr_tail to the join) *)
  Lemma a18A_x : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w424 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 424) [C8 w424] -> rng RNG (S1 + 424) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 w424 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_CLAMP) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A18_X) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C424 R424 K. unfold A18_X, A18_CLAMP in *.
    (* ld s4,424(s1) *)
    zstep. exact K.
  Qed.
End Seg18.
