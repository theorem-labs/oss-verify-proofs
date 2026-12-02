(*                      (row A_A12,                     ,               ; api r2         , ASan pin          =
                              , lps         ): THE MACHINE WALK OF ARM 12 (OP_DEF_COPY) on the r2 ASan image, inlined in
   target_run, in the footprint form (evtF over RNG). Symbol plus offset only.
   ROUTE: the 11-15 D17b/DUA/Sp/A12_segA.v (       ;           's relabel e7 base, replay-free by grep -c), the same
   segments and the same steps, at the r2 instructions (         's dis/target_run_a.dis;                        asan):
     dcA_s0     + 0xcf4: hn := 0 (sd zero,568(s1)) ; a1 = &hn ; a0 = V ; jal want_def                 (ra + 0xd04)
     dcA_s1     + 0xd04: s8 = 2 ; s == NULL -> the clamp + 0x5660 | -> + 0xd10
     dcA_cap    + 0xd10: s2 = s ; the live cap: used + [s1 + 264] <u (lui/addw) -> the clamp |
                + 0xd30: a0 = 128 ; jal tramp_alloc_raw_malloc                                        (ra + 0xd38)
     dcA_mal    + 0xd38: p == NULL -> the clamp | + 0xd40: s3 = p ; __asan_memset(p, 0, 128)             (ra + 0xd50)
     dcA_link   + 0xd50: [p] := [[s1 + 496]] (= [V + 176]) ; [p + 8] := 128, each behind its shadow check (a nonzero
                         shadow byte goes to the report stubs + 0x63d4 / + 0x63dc) ; V + 176 := p ;
                         V + 184 := used + 128 ; s3 = d = p + 16 ; deflateCopy(d, s)                   (ra + 0xdb0)
     dcA_cpy    + 0xdb0: s2 = rc ; dsl_note(V, "def_copy rc=%d\n", rc) (the format: AddrA.d___str__53 =
                         AddrA.p_target_run__db4 + 36)                                                  (ra + 0xdc8)
     dcA_noted  + 0xdc8: rc != 0 -> + 0x1954: s8 = 1 ; the clamp | a3 = hn ; a1 = 3 (K_DEF) ; j + 0x4310 ;
                + 0x4310: a0 = V ; a2 = d ; jal dsl_hput                                               (ra + 0x431c)
     dcA_put    + 0x431c: s8 = 0 ; the clamp
     dcA_malj   tramp_alloc_raw_malloc: one jump to __interceptor_trampoline_malloc
   The clamp + 0x5660 .. the join + 0x56cc is         's Tr2/Sp/A_tr_tailA (A_tr_clamp, A_tr_tail), not walked here.
   WHAT DIFFERS FROM 11-15 (read from the r2 listing): V in s10 (11-15: s11); the arm's result in s8 (11-15: s6); the shadow
   base in s6 (11-15: s8); the slot holding V + 176 is 496(s1) (11-15: 472); every exit goes to the clamp + 0x5660
   (11-15: + 0x58e8); the rc != 0 path is + 0x1954 (11-15: + 0x413c) and its branch is bnez (11-15: beqz); the dsl_hput
   piece is + 0x4310 (11-15: + 0x1974); the live-cap constant at 264(s1) is ASpFrame.A_ZCAP_80 (the same value).
   The 11-15 premise p + 128 <= S1 of dcA_link is dropped: no frame word is read after the node's stores. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.   (* brF_t0, sh1 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation A_DC12_EXIT := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_tailA.A_T_CLAMP.
Local Notation A_DC12_CAPC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ASpFrame.A_ZCAP_80.

Definition A_DC12_ENTRY : Z := (addr! (AddrA.f_target_run + 0xcf4)).      (** = A_ARM_ENTRY 12 (op-table word 12) *)
Definition A_DC12_RET_WD : Z := (addr! (AddrA.f_target_run + 0xd04)).     (** ra of [jal want_def] *)
Definition A_DC12_CAP : Z := (addr! (AddrA.f_target_run + 0xd10)).        (** s != NULL: the inlined dsl_zalloc *)
Definition A_DC12_RET_MAL : Z := (addr! (AddrA.f_target_run + 0xd38)).    (** ra of [jal tramp_alloc_raw_malloc] *)
Definition A_DC12_RET_MSET : Z := (addr! (AddrA.f_target_run + 0xd50)).   (** ra of [jal __asan_memset] *)
Definition A_DC12_RET_CPY : Z := (addr! (AddrA.f_target_run + 0xdb0)).    (** ra of [jal deflateCopy] *)
Definition A_DC12_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0xdc8)).   (** ra of [jal dsl_note] *)
Definition A_DC12_RET_HPUT : Z := (addr! (AddrA.f_target_run + 0x431c)).  (** ra of the shared [jal dsl_hput] *)
Definition A_DC12_NODE : Z := 128.                                        (** 112 + the 16-byte node header *)
Definition A_DC12_LIVE : Z := 4194304.                                    (** dsl.c's live cap, 4 MiB *)
Definition A_FMT_defcopy12A : Z := AddrA.d___str__53.                     (** "def_copy rc=%d\n" = p_target_run__db4 + 36 *)

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** a 128-byte block in LowMem or HighMem: its bounds, and the shadow byte of each of its addresses apart from it
    (for the store kit: the node's header stores come before the second shadow load) (11-15 text) *)
Lemma node_facts12 : forall B, amem_rng B 128 ->
  0 <= B /\ B + 128 <= 2 ^ 47
  /\ (forall x, B <= x < B + 128 ->
        0 <= Z.shiftr x 3 /\ (Z.shiftr x 3 + SHB + 1 <= B \/ B + 128 <= Z.shiftr x 3 + SHB)).
Proof.
  intros B H. unfold amem_rng, SHB, HIGHMEM_LO in *. change (2 ^ 47) with 140737488355328 in *.
  split; [destruct H as [H|H]; lia|]. split; [destruct H as [H|H]; lia|].
  intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  destruct H as [H|H]; Z.div_mod_to_equations; lia.
Qed.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (s1 = sp), V (s10) *)

  (* the register file between the arm's segments (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11
     t3 .. t6): sp = s1 = S1, s10 = V; s6 = SHB where the segment reads the shadow; the arm's result goes to s8; the
     registers this arm does not touch stay variables *)

  (** [dcA_s0]: hn := 0 ; a1 = &hn ; a0 = V ; jal want_def *)
  Lemma dcA_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hv : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 568) [C8 hv] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 568) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] -> mem_inv psegs m' -> munch [(S1 + 568, S1 + 576)] m m' ->
       wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A_DC12_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_def) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_DC12_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC MI S0 S1H RS K. unfold A_DC12_ENTRY, A_DC12_RET_WD in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    eapply K; try eassumption.
  Qed.

  (** [dcA_s1]: back from want_def (a0 = s): s8 = 2 ; s == NULL -> the clamp | -> + 0xd10 *)
  Lemma dcA_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= w < 2 ^ 64 ->
    (w = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz w) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_DC12_EXIT) fc None m (seg_rom psegs))) ->
    (w <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz w) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_DC12_CAP) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz w) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_DC12_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WR K0 K1.
    unfold A_DC12_RET_WD, A_DC12_CAP, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_tailA.A_T_CLAMP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xd04))) by (cbn; lia).
    (* li s8,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec w 0) as [W0|W1].
    - subst w. brF_f B0. try clear B0.
      (* j the clamp *)
      zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0. exact (K1 W1).
  Qed.

  (** [dcA_cap]: the inlined dsl_zalloc's head: s2 = s ; a0 = used + [S1 + 264] ; the live cap (used + 128 over
      4 MiB -> the clamp, s8 still 2) | + 0xd30: a0 = 128 ; jal tramp_alloc_raw_malloc. The three temporaries a0, a1, a2
      are dead at the clamp and a1, a2 at the call: the continuations take them as they come *)
  Lemma dcA_cap : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (used : Z) (wv : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= used < 2 ^ 62 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
    rw_cells psegs m (vA + 184) [C8 (wz used)] -> rw_cells psegs m (S1 + 264) [C8 (wz A_DC12_CAPC)] ->
    rng RNG (vA + 184) 8 -> rng RNG (S1 + 264) 8 ->
    (A_DC12_LIVE < used + A_DC12_NODE -> forall y10 y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 wv x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_DC12_EXIT) fc None m (seg_rom psegs))) ->
    (used + A_DC12_NODE <= A_DC12_LIVE -> forall y11 y12 : word,
       evtF psegs RNG Q (MS (mkR (wz A_DC12_RET_MAL) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_DC12_NODE) y11 y12 x13 x14
                                 x15 x16 x17 wv x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) wv x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_DC12_CAP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros UR S0 S1H V0 VH CU CC RU RC KX KM.
    unfold A_DC12_CAP, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_tailA.A_T_CLAMP, A_DC12_RET_MAL,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ASpFrame.A_ZCAP_80, A_DC12_NODE, A_DC12_LIVE in *.
    (* mv s2,a0 ; ld a0,184(s10) ; lui a1 ; ld a2,264(s1) ; add a0,a0,a2 ; addw a1,a1,-1 ; bgeu a0,a1 -> + 0xd30 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z_le_dec (used + 128) 4194304) as [LE|GT].
    - brF_t B0. try clear B0.
      (* li a0,128 ; jal tramp_alloc_raw_malloc *)
      zstep. zstep. eapply KM. exact LE.
    - brF_f B0. try clear B0.
      (* j the clamp *)
      zstep. eapply KX. lia.
  Qed.

  (** [dcA_mal]: back from the malloc (a0 = p): p == NULL -> the clamp | + 0xd40: s3 = p ; __asan_memset(p, 0, 128) *)
  Lemma dcA_mal : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_DC12_EXIT) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A_DC12_RET_MSET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) (wz A_DC12_NODE)
                                 x13 x14 x15 x16 x17 x18 (wz p) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_DC12_RET_MAL)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR K0 K1.
    unfold A_DC12_RET_MAL, A_DC12_RET_MSET, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_tailA.A_T_CLAMP,
      A_DC12_NODE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xd38))) by (cbn; lia).
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_f B0. try clear B0.
      (* j the clamp *)
      zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      (* mv s3,a0 ; li a2,128 ; li a1,0 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [dcA_link]: back from the memset (s3 = p, s2 = s): the node's header behind its two shadow checks (each
      shadow byte 0: the block is addressable; a nonzero one would go to a report stub), the list head and the used
      bytes of V, d = p + 16 ; deflateCopy(d, s) *)
  Lemma dcA_link : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p used : Z) (hd n0 n1 wv : word)
      (y1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 128 -> 0 <= used < 2 ^ 62 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
    mem_inv psegs m ->
    u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (vA + 176) [C8 hd] -> rw_cells psegs m (vA + 184) [C8 (wz used)] ->
    rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
    (p + 16 <= vA + 176 \/ vA + 192 <= p) ->
    rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 -> rng RNG (S1 + 496) 8 ->
    rng RNG (vA + 176) 8 -> rng RNG (vA + 184) 8 -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
    (forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' p [C8 hd] -> rw_cells psegs m' (p + 8) [C8 (wz A_DC12_NODE)] ->
       rw_cells psegs m' (vA + 176) [C8 (wz p)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + A_DC12_NODE))] ->
       evtF psegs RNG Q (MS (mkR (wz A_DC12_RET_CPY) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 16)) wv x12 x13 x14
                                 x15 x16 x17 wv (wz (p + 16)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflateCopy) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                              wv (wz p) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_DC12_RET_MSET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP UR S0 S1H V0 VH MI SH0 SH8 C496 CV0 CV8 CP0 CP8 SEPV R0 R8 R496 RV0 RV8 RP0 RP8 K.
    unfold A_DC12_RET_MSET, A_DC12_RET_CPY, A_DC12_NODE in *.
    pose proof (node_facts12 p AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xd50))) by (cbn; lia).
    pose proof (munch_refl [(p, p + 16); (vA + 176, vA + 192)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* srl a0,s3,0x3 ; add a0,a0,s6 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. sh1 SH0. zstep. zstep. brF_t0 B0.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s3,8 ; sd a1,0(s3) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,0x3 ; add a1,a1,s6 ; lbu a1,0(a1) ; beqz a1: the read fact is taken at the memory after the store *)
    zstep. zstep. sh1 SH8. zstep. zstep. brF_t0 B1.
    (* li a0,128 ; sd a0,8(s3) ; ld a0,184(s10) ; add a0,a0,128 ; sd s3,176(s10) ; sd a0,184(s10) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* add s3,s3,16 ; mv a0,s3 ; mv a1,s2 ; jal deflateCopy *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [dcA_cpy]: back from deflateCopy (a0 = rc): s2 = rc ; dsl_note(V, "def_copy rc=%d\n", rc) *)
  Lemma dcA_cpy : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rv : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A_DC12_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_defcopy12A) rv
                              x13 x14 x15 x16 x17 rv x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rv x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_DC12_RET_CPY)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_DC12_RET_CPY, A_DC12_RET_NOTE, A_FMT_defcopy12A in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xdb0))) by (cbn; lia).
    (* mv s2,a0 ; auipc a0 ; add a1,a0,36 ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [dcA_noted]: back from the note (s2 = rc, s3 = d): rc != 0 -> + 0x1954: s8 = 1, the clamp |
      a3 = hn ; a1 = 3 (K_DEF) ; j + 0x4310 ; a0 = V ; a2 = d ; jal dsl_hput *)
  Lemma dcA_noted : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv : Z) (hv dv : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2 ^ 31 <= rcv < 2 ^ 31 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 568) [C8 hv] -> rng RNG (S1 + 568) 8 ->
    (rcv <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz rcv) dv x20 x21 x22 x23 (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_DC12_EXIT) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       evtF psegs RNG Q (MS (mkR (wz A_DC12_RET_HPUT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 3) dv hv x14 x15
                                 x16 x17 (wz 0) dv x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_hput) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcv) dv x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_DC12_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 S1H CH RH K1 K0.
    unfold A_DC12_RET_NOTE, A_DC12_RET_HPUT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_tailA.A_T_CLAMP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xdc8))) by (cbn; lia).
    (* bnez s2 -> + 0x1954 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_f B0. try clear B0.
      (* ld a3,568(s1) ; li a1,3 ; j + 0x4310 ; mv a0,s10 ; mv a2,s3 ; jal dsl_hput *)
      zstep. zstep. zstep. zstep. zstep. zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      (* li s8,1 ; j the clamp *)
      zstep. zstep. exact (K1 R1).
  Qed.

  (** [dcA_put]: back from dsl_hput: s8 = 0 ; the clamp *)
  Lemma dcA_put : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz 0) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_DC12_EXIT) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_DC12_RET_HPUT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K.
    unfold A_DC12_RET_HPUT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_tailA.A_T_CLAMP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x431c))) by (cbn; lia).
    (* li s8,0 ; j the clamp *)
    zstep. zstep. exact K.
  Qed.

  (** [dcA_malj]: tramp_alloc_raw_malloc is ONE jump to __interceptor_trampoline_malloc (the entry
      AMalloc_iface.AI_malloc is stated at): every register as it comes *)
  Lemma dcA_malj : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrA.f___interceptor_trampoline_malloc) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K.
    (* j __interceptor_trampoline_malloc *)
    zstep. exact K.
  Qed.
End Seg.
