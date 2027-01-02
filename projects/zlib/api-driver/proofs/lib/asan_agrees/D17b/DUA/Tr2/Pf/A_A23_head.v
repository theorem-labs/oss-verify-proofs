(*                      (            ;    ,     ): THE MACHINE SEGMENTS OF ASan ARM 23 (dsl.c OP_INF_COPY) OF THE r2
   ASan IMAGE (pin         ), inlined in target_run. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A23_head.
   11-15 route:         D17b/DUA/Sp/A23_segA.v (replay-free), its eight segment lemmas carried to r2 BY HAND, statement and
   step script each, with these r2 changes (listing: my dis/asan_target_run.dis, function-relative):
   - code points (symbol plus offset): entry target_run+0x1878 (= ArmStmtA.A_ARM_ENTRY 23), want_inf's ra +0x1888, the
     inlined dsl_zalloc +0x1894, malloc's ra +0x18bc, memset's ra +0x18d4, inflateCopy's ra +0x1934, dsl_note's ra
     +0x194c, the shared put piece +0x4308 with dsl_hput's ra +0x431c; the arm exit is the head of the accounting tail
     +0x5660 (the rc clamp; 11-15: the clamp +0x58e8).
   - registers (ArmStmtA.arm_regsA): rc in s8 (11-15 s6), the shadow base SHB in s6 (11-15 s8), V in s10 (11-15 s11);
     s11 (= V + 192) passes through as a variable here.
   - the frame slot holding &V.arena is 496(s1) (11-15 472(s1)); ArmStmtA.aflo_cells: slot 496 = FB + A_V_OFF + 176.
   - the allocator call is tramp_alloc_raw_malloc (11-15                     ); the note format is .str.66
     ("inf_copy rc=%d\n", AddrA.d___str__66; 11-15 .str.67); its auipc pair at +0x1938 (                  ).
   - icA_noted: r2 branches `bnez s2` to the rc != 0 path (li s8,1 ; j the exit) and falls into `j +0x4308` (the shared
     put piece: ld a3,568(s1) ; li a1,4 ; mv a0,s10 ; mv a2,s3 ; jal dsl_hput); 11-15 branched `beqz s2` to the put.
   - the two shadow checks (+0x18d4 on p, +0x18f8 on p + 8) go to the report stubs target_run+0x6408 / +0x6410 when
     taken; the shadow premises cut them.
   - icA_link drops the 11-15 premise p + 128 <= S1 (r2 reads no frame word after the node's stores: 496(s1) is loaded
     before them), so icA_cap / icA_mal / icA_link are exactly          's A_copyZA hypotheses ZC / ZM / ZL (d5b90482)
     at zc, exitpc, rmal, rmset, cb, ent := A_IC23_CAP, A_IC23_EXIT, A_IC23_RET_MAL, A_IC23_RET_MSET, A_IC23_RET_CPY,
     AddrA.f_inflateCopy (r1 of this text; r0 ded39b3a kept the premise).
   The kit items blk_factsS, shr3_leA, sh1, brF_t0 are ASegKitA's (         's r2 twin                         ,         ,
   the 11-15 names and statements). Closed proofs, kernel primitives only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_IC23_ENTRY : Z := (addr! (AddrA.f_target_run + 0x1878)).      (** = A_ARM_ENTRY 23 *)
Definition A_IC23_RET_WD : Z := (addr! (AddrA.f_target_run + 0x1888)).     (** ra of [jal want_inf] *)
Definition A_IC23_CAP : Z := (addr! (AddrA.f_target_run + 0x1894)).        (** s != NULL: the inlined dsl_zalloc *)
Definition A_IC23_RET_MAL : Z := (addr! (AddrA.f_target_run + 0x18bc)).    (** ra of [jal tramp_alloc_raw_malloc] *)
Definition A_IC23_RET_MSET : Z := (addr! (AddrA.f_target_run + 0x18d4)).   (** ra of [jal __asan_memset] *)
Definition A_IC23_RET_CPY : Z := (addr! (AddrA.f_target_run + 0x1934)).    (** ra of [jal inflateCopy] *)
Definition A_IC23_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x194c)).   (** ra of [jal dsl_note] *)
Definition A_IC23_RET_HPUT : Z := (addr! (AddrA.f_target_run + 0x431c)).   (** ra of the shared [jal dsl_hput] *)
Definition A_IC23_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).      (** the arm exit: the accounting tail's head *)
Definition A_IC23_CAPC : Z := ASpFrame.A_ZCAP_80.                         (** frame slot 264 (ArmStmtA.aflo_cells) *)
Definition A_IC23_NODE : Z := 128.                                        (** 112 + the 16-byte node header *)
Definition A_IC23_LIVE : Z := 4194304.                                    (** dsl.c's live cap, 4 MiB *)
Definition A_FMT_infcopy23A : Z := AddrA.d___str__66.                     (** arm 23's note format "inf_copy rc=%d\n" *)

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (* the register file between the arm's segments (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11
     t3 .. t6): sp = s1 = S1, s10 = V; s6 = SHB where the segment reads the shadow; s8 = rc; s5 (= k), s7, s9, s11 are
     not touched by this arm and stay variables *)

  (** [icA_s0]: hn := 0 ; a1 = &hn ; a0 = V ; jal want_inf *)
  Lemma icA_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hv : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 568) [C8 hv] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 568) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] -> mem_inv psegs m' -> munch [(S1 + 568, S1 + 576)] m m' ->
       wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A_IC23_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_inf) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_IC23_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC MI S0 S1H RS K. unfold A_IC23_ENTRY, A_IC23_RET_WD in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_inf *)
    zstep. zstep. zstep. zstep.
    eapply K; try eassumption.
  Qed.

  (** [icA_s1]: back from want_inf (a0 = s): s8 = 2 ; s == NULL -> the exit | -> + 0x1894 *)
  Lemma icA_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= w < 2 ^ 64 ->
    (w = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz w) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_IC23_EXIT) fc None m (seg_rom psegs))) ->
    (w <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz w) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_IC23_CAP) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz w) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_IC23_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WR K0 K1. unfold A_IC23_RET_WD, A_IC23_EXIT, A_IC23_CAP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1888))) by (cbn; lia).
    (* li s8,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec w 0) as [W0|W1].
    - subst w. brF_f B0. try clear B0.
      (* j the exit *)
      zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0. exact (K1 W1).
  Qed.

  (** [icA_cap]: the inlined dsl_zalloc's head: s2 = s ; a0 = used + [S1 + 264] ; the live cap (used + 128 over
      4 MiB -> the exit, s8 still 2) | a0 = 128 ; jal tramp_alloc_raw_malloc. The three temporaries a0, a1, a2 are
      dead at the exit and a1, a2 at the call: the continuations take them as they come *)
  Lemma icA_cap : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (used : Z) (wv : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= used < 2 ^ 62 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
    rw_cells psegs m (vA + 184) [C8 (wz used)] -> rw_cells psegs m (S1 + 264) [C8 (wz A_IC23_CAPC)] ->
    rng RNG (vA + 184) 8 -> rng RNG (S1 + 264) 8 ->
    (A_IC23_LIVE < used + A_IC23_NODE -> forall y10 y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 wv x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_IC23_EXIT) fc None m (seg_rom psegs))) ->
    (used + A_IC23_NODE <= A_IC23_LIVE -> forall y11 y12 : word,
       evtF psegs RNG Q (MS (mkR (wz A_IC23_RET_MAL) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A_IC23_NODE) y11 y12 x13 x14
                                 x15 x16 x17 wv x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) wv x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_IC23_CAP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros UR S0 S1H V0 VH CU CC RU RC KX KM.
    unfold A_IC23_CAP, A_IC23_EXIT, A_IC23_RET_MAL, A_IC23_CAPC, ASpFrame.A_ZCAP_80, A_IC23_NODE, A_IC23_LIVE in *.
    (* mv s2,a0 ; ld a0,184(s10) ; lui a1 ; ld a2,264(s1) ; add a0,a0,a2 ; addw a1,a1,-1 ; bgeu a0,a1 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z_le_dec (used + 128) 4194304) as [LE|GT].
    - brF_t B0. try clear B0.
      (* li a0,128 ; jal tramp_alloc_raw_malloc *)
      zstep. zstep. eapply KM. exact LE.
    - brF_f B0. try clear B0.
      (* j the exit *)
      zstep. eapply KX. lia.
  Qed.

  (** [icA_mal]: back from the malloc (a0 = p): p == NULL -> the exit | s3 = p ; __asan_memset(p, 0, 128) *)
  Lemma icA_mal : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_IC23_EXIT) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A_IC23_RET_MSET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) (wz A_IC23_NODE)
                                 x13 x14 x15 x16 x17 x18 (wz p) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_IC23_RET_MAL)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR K0 K1. unfold A_IC23_RET_MAL, A_IC23_RET_MSET, A_IC23_EXIT, A_IC23_NODE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x18bc))) by (cbn; lia).
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_f B0. try clear B0.
      (* j the exit *)
      zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      (* mv s3,a0 ; li a2,128 ; li a1,0 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [icA_link]: back from the memset (s3 = p, s2 = s): the node's header behind its two shadow checks (each
      shadow byte 0: the block is addressable; a nonzero one would go to the report stub at target_run+0x6408 /
      +0x6410), the list head and the used bytes of V, d = p + 16 ; inflateCopy(d, s) *)
  Lemma icA_link : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p used : Z) (hd n0 n1 wv : word)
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
       rw_cells psegs m' p [C8 hd] -> rw_cells psegs m' (p + 8) [C8 (wz A_IC23_NODE)] ->
       rw_cells psegs m' (vA + 176) [C8 (wz p)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + A_IC23_NODE))] ->
       evtF psegs RNG Q (MS (mkR (wz A_IC23_RET_CPY) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 16)) wv x12 x13 x14
                                 x15 x16 x17 wv (wz (p + 16)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateCopy) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                              wv (wz p) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_IC23_RET_MSET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP UR S0 S1H V0 VH MI SH0 SH8 C496 CV0 CV8 CP0 CP8 SEPV R0 R8 R496 RV0 RV8 RP0 RP8 K.
    unfold A_IC23_RET_MSET, A_IC23_RET_CPY, A_IC23_NODE in *.
    pose proof (blk_factsS p 128 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x18d4))) by (cbn; lia).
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
    (* add s3,s3,16 ; mv a0,s3 ; mv a1,s2 ; jal inflateCopy *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [icA_cpy]: back from inflateCopy (a0 = rc): s2 = rc ; dsl_note(V, .str.66, rc) *)
  Lemma icA_cpy : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rv : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A_IC23_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_infcopy23A) rv
                              x13 x14 x15 x16 x17 rv x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rv x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_IC23_RET_CPY)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_IC23_RET_CPY, A_IC23_RET_NOTE, A_FMT_infcopy23A in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1934))) by (cbn; lia).
    (* mv s2,a0 ; auipc a0 ; add a1,a0,-2048 ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [icA_noted]: back from the note (s2 = rc, s3 = d): rc != 0 -> s8 = 1, the exit |
      j + 0x4308 (the shared put piece): a3 = hn ; a1 = 4 (K_INF) ; a0 = V ; a2 = d ; jal dsl_hput *)
  Lemma icA_noted : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv : Z) (hv dv : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2 ^ 31 <= rcv < 2 ^ 31 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 568) [C8 hv] -> rng RNG (S1 + 568) 8 ->
    (rcv <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz rcv) dv x20 x21 x22 x23 (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_IC23_EXIT) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       evtF psegs RNG Q (MS (mkR (wz A_IC23_RET_HPUT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 4) dv hv x14 x15
                                 x16 x17 (wz 0) dv x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_hput) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcv) dv x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_IC23_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 S1H CH RH K1 K0. unfold A_IC23_RET_NOTE, A_IC23_RET_HPUT, A_IC23_EXIT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x194c))) by (cbn; lia).
    (* bnez s2 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_f B0. try clear B0.
      (* j + 0x4308 ; ld a3,568(s1) ; li a1,4 ; mv a0,s10 ; mv a2,s3 ; jal dsl_hput *)
      zstep. zstep. zstep. zstep. zstep. zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      (* li s8,1 ; j the exit *)
      zstep. zstep. exact (K1 R1).
  Qed.

  (** [icA_put]: back from dsl_hput: s8 = 0 ; the exit *)
  Lemma icA_put : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz 0) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_IC23_EXIT) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_IC23_RET_HPUT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_IC23_RET_HPUT, A_IC23_EXIT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x431c))) by (cbn; lia).
    (* li s8,0 ; j the exit *)
    zstep. zstep. exact K.
  Qed.
End Seg.
