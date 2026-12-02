(*                      (             , reclaimed by            ;     ): the machine pieces of ARM 1 (OP_COMPRESS) inlined in
   target_run on the r2 ASAN+UBSAN pin (            api-driver.asan-ubsan, lps         ), in the footprint model
   (LibA.ExecF.evtF), between the calls (         's AU_A17_walk shape;          's AU_A26_walk premise form). Used by the
   row proof of AU_A01 (             ) and by          's compress call piece Sp/A1_callA (au01_c2 / c1 / r2 / r1 inside it),
   with the AU sites (stage_siteAo_r2, dsl_u8 / dsl_flag specs, note / report sites) and Zc/ZcStmtA's compress contracts.
   The r2 AU listing (                           ,             ,             ; target_run-relative):
     +0x1378 unpoison destLen (sb 0 at shadow_of F + 4) ; sc_in := A_SCI_BASE(slot 440) + 1192, NULL -> +0x2cb8 (not taken) ;
             sc_out := A_SCO_BASE(slot 424) + 1216, NULL -> +0x2cb8 (not taken) ; rc := 2 (s4) ; stage_bytes(V, sc_in, 0x2000, 1)
     +0x13b0 s2 := n ; compressBound(n) ; +0x13b8 s3 := bound ; dsl_flag(V)
     +0x13c4 flag -> s3 := min(bound, 0x4000), j +0x2b90 | no flag -> j +0x2b4c: two dsl_u8 -> s3 := (hi << 8 | lo) mod 16385
     +0x2b90 *slot 80 (= &destLen) := s3 ; dsl_u8 -> s3 (level byte) ; dsl_flag
     +0x2bac flag -> compress2(sc_out, &destLen, sc_in, n, level mod 11 - 1) | no flag -> compress(sc_out, &destLen, sc_in, n),
             s4 := -1
     +0x2c34 note(V, "compress lvl=%d in=%lu\n", s4, n)
     +0x2c4c rc != 0 or destLen > 0x4000 -> +0x2c9c note(V, "  rc=%d dlen=%lu\n", rc, destLen) |
             else report(V, "  out", 0, sc_out, destLen) ; keep(V, 2, sc_out, destLen)
     +0x2cb4 s4 := (rc != 0) ; +0x2cb8 poison destLen (sb 0xf8) ; j +0x35e4 (the rc clamp, sites/au/acct_tailK_r2 tail_clamp_r2)
   Registers (D17b/DUAU/Tr2/ArmStmtA.arm_regsA: ac_s1 F = ac_sp F): s1 = sp = the slot base, s7 = shadow_of F (F the fake
   frame), s10 = V, s6 = op. Strings by content (    ;                           ,                        ):
   "compress lvl=%d in=%lu\n" = AddrAU.d___str__39, "  out" = d___str__40, "  rc=%d dlen=%lu\n" = d___str__41.
   The frame facts are ONE explicit premise au01_ctx (no Section hypothesis). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition AU1_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x1378)).   (** = ArmStmtA.A_ARM_ENTRY 1 *)
Definition AU1_RET_ST : Z := (addr! (AddrAU.f_target_run + 0x13b0)).
Definition AU1_RET_BD : Z := (addr! (AddrAU.f_target_run + 0x13b8)).
Definition AU1_RET_F1 : Z := (addr! (AddrAU.f_target_run + 0x13c4)).
Definition AU1_RET_U1 : Z := (addr! (AddrAU.f_target_run + 0x2b54)).
Definition AU1_RET_U2 : Z := (addr! (AddrAU.f_target_run + 0x2b60)).
Definition AU1_DSET : Z := (addr! (AddrAU.f_target_run + 0x2b90)).
Definition AU1_RET_LV : Z := (addr! (AddrAU.f_target_run + 0x2ba0)).
Definition AU1_RET_F2 : Z := (addr! (AddrAU.f_target_run + 0x2bac)).
Definition AU1_RET_C2 : Z := (addr! (AddrAU.f_target_run + 0x2c08)).
Definition AU1_RET_C1 : Z := (addr! (AddrAU.f_target_run + 0x2c2c)).
Definition AU1_RET_N : Z := (addr! (AddrAU.f_target_run + 0x2c4c)).
Definition AU1_RET_REP : Z := (addr! (AddrAU.f_target_run + 0x2c84)).
Definition AU1_RET_KP : Z := (addr! (AddrAU.f_target_run + 0x2c98)).
Definition AU1_RET_FAIL : Z := (addr! (AddrAU.f_target_run + 0x2cb4)).   (** = the snez *)
Definition AU1_TAIL : Z := (addr! (AddrAU.f_target_run + 0x35e4)).       (** sites/au/acct_tailK_r2 A_TAIL_CLAMP *)
Definition AU1_FMT_C : Z := AddrAU.d___str__39.    (** "compress lvl=%d in=%lu\n" *)
Definition AU1_W_out : Z := AddrAU.d___str__40.    (** "  out" *)
Definition AU1_FMT_RC : Z := AddrAU.d___str__41.   (** "  rc=%d dlen=%lu\n" *)

(** (11-15 Both/DUA/Sp/ShadowKitA.v le1_Z, RULING    , as          's AU_A17_walk) the low byte of a 64-bit literal *)
Lemma le1_Z : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

(** (11-15 P_getdict_head.land64_nzO, as          's land64_nzA, RULING    ) *)
Lemma land64_nzA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** clang's reciprocal for x mod 16385 on [0, 65536): q = (65533 x) >> 30 (          U_A01_walk.u16mod_core, the same
    instruction sequence on the UBSan pin; copied with its name) *)
Lemma u16mod_core : forall X, 0 <= X < 65536 ->
  0 <= X * 65533 / 1073741824 <= 3
  /\ Z.lor (X * 65533 / 1073741824 * 16384) (X * 65533 / 1073741824) = X * 65533 / 1073741824 * 16385
  /\ X - X * 65533 / 1073741824 * 16385 = X mod 16385
  /\ 0 <= X - X * 65533 / 1073741824 * 16385 < 16385.
Proof.
  intros X XR.
  pose proof (Z.div_mod (X * 65533) 1073741824 ltac:(lia)) as DM.
  pose proof (Z.mod_pos_bound (X * 65533) 1073741824 ltac:(lia)) as MB.
  set (q := X * 65533 / 1073741824) in *.
  assert (QR : 0 <= q <= 3) by lia.
  assert (QX : q * 16385 <= X < q * 16385 + 16385).
  { assert (q = 0 \/ q = 1 \/ q = 2 \/ q = 3) as [E|[E|[E|E]]] by lia; rewrite E in DM |- *; lia. }
  assert (XD : X / 16385 = q).
  { symmetry. apply (Z.div_unique X 16385 q (X - q * 16385)); lia. }
  split; [exact QR|]. split.
  { assert (q = 0 \/ q = 1 \/ q = 2 \/ q = 3) as [E|[E|[E|E]]] by lia; rewrite E; reflexivity. }
  split; [| lia].
  rewrite Z.mod_eq by lia. rewrite XD. lia.
Qed.

                                             
Lemma bv_wrap32_small : forall z, 0 <= z < 2^32 -> bv_wrap 32 z = z.
Proof. intros z H. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). apply Z.mod_small. exact H. Qed.

(** the u16 register as zstep leaves it, rewritten step by step (          U_A01_walk.u16mod_solve) *)
Ltac u16mod_solve x y :=
  let Y8 := fresh "Y8" in let XR := fresh "XR" in let QR := fresh "QR" in let LQ := fresh "LQ" in
  let QX := fresh "QX" in let QB := fresh "QB" in let X := fresh "X" in let q := fresh "q" in
  assert (Y8 : Z.shiftl y 8 = 256 * y) by (rewrite Z.shiftl_mul_pow2 by lia; lia);
  rewrite Y8;
  rewrite (swrap32_id (256 * y)) by lia;
  rewrite (Z.mod_small (256 * y) 18446744073709551616) by lia;
  replace (Z.lor (256 * y) x) with (x + 256 * y)
    by (rewrite Z.lor_comm, <- (lor_shiftl8_add x y) by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia);
  assert (XR : 0 <= x + 256 * y < 65536) by lia;
  pose proof (u16mod_core (x + 256 * y) XR) as (QR & LQ & QX & QB);
  set (X := x + 256 * y) in *;
  rewrite (Z.mod_small (X * 65533) 18446744073709551616) by lia;
  rewrite (bv_wrap32_small (X * 65533)) by lia;
  rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 30) with 1073741824;
  set (q := X * 65533 / 1073741824) in *;
  rewrite (swrap32_id q) by lia; rewrite (Z.mod_small q 18446744073709551616) by lia;
  rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 14) with 16384;
  rewrite (Z.mod_small (q * 16384) 18446744073709551616) by lia;
  rewrite LQ;
  rewrite (swrap32_id (X - q * 16385)) by lia;
  rewrite (Z.mod_small (X - q * 16385) 18446744073709551616) by lia;
  rewrite (Z.mod_small (X - q * 16385) 65536) by lia;
  exact QX.

(** a stored shadow byte, whatever closed form the kit left for it (         's shadow_f8, any literal) *)
Ltac shadow_lit :=
  lazymatch goal with
  | H : rw_cells _ _ ?A [C1 ?b] |- rw_cells _ _ ?A [C1 (Z_to_bv 8 ?z)] =>
      replace (Z_to_bv 8 z) with b; [exact H| apply bv_eq; vm_compute; reflexivity]
  end.


(** the context every piece takes as ONE explicit premise: the slot base, the two statics, the destLen cell P and its shadow
    byte SB + 4 in range, the shadow byte apart from the slots and statics, sc_in / sc_out nonzero, and the footprint *)
Definition au01_ctx (RNG : LibA.ExecF.footprint) (SP SCI SCO D DO P SB : Z) : Prop :=
  0 <= SP /\ SP + 480 <= 2^64 /\ 0 <= SCI /\ SCI + 1200 <= 2^64 /\ 0 <= SCO /\ SCO + 1224 <= 2^64
  /\ 0 < D < 2^64 /\ 0 < DO < 2^64 /\ 0 <= P /\ P + 8 <= 2^64 /\ 0 <= SB /\ SB + 5 <= 2^64
  /\ (SB + 5 <= SP \/ SP + 480 <= SB + 4) /\ (SB + 5 <= SCI + 1192 \/ SCI + 1200 <= SB + 4)
  /\ (SB + 5 <= SCO + 1216 \/ SCO + 1224 <= SB + 4)
  /\ LibA.ExecF.rng RNG SP 480 /\ LibA.ExecF.rng RNG (SCI + 1192) 8 /\ LibA.ExecF.rng RNG (SCO + 1216) 8
  /\ LibA.ExecF.rng RNG P 8 /\ LibA.ExecF.rng RNG (SB + 4) 1.

Ltac ctx01 CTX := destruct CTX as (SP0 & SPB & SCI0 & SCIB & SCO0 & SCOB & DR & DOR & P0 & PB & SB0 & SBB & SEP1 & SEP2 & SEP3
                                   & RS & RI & RO & RP & RSB).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA B SCI SCO D DO P : Z).
  Let SB : Z := shadow_of B.

  (** [au01_e] +0x1378: unpoison destLen ; sc_in, sc_out non-NULL (both bnez taken) ; rc := 2 ; stage_bytes(V, sc_in, 0x2000, 1) *)
  Lemma au01_e : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b4 : byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    au01_ctx RNG SP SCI SCO D DO P SB -> mem_inv psegs m ->
    rw_cells psegs m (SB + 4) [C1 b4] ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    (forall m', munch [(SB + 4, SB + 5)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SB + 4) [C1 (Z_to_bv 8 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_ST) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz D) (wz 8192) (wz 1) x14 x15 x16 x17
                                 x18 x19 (wz 2) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_stage_bytes) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI C4 S440 SCC S424 SOC K. unfold AU1_ENTRY, AU1_RET_ST in *. ctx01 CTX.
    pose proof (munch_refl [(SB + 4, SB + 5)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sb zero,4(s7) *)
    zstep. try rewrite le1_Z. try mem_after_store.
    (* ld a0,440(s1) ; ld a1,1192(a0) ; li s4,2 ; bnez a1 (taken) *)
    zstep. zstep. zstep. zstep. brF_t B1. try clear B1.
    (* ld a0,424(s1) ; ld a0,1216(a0) ; bnez a0 (taken) *)
    zstep. zstep. zstep. brF_t B2. try clear B2.
    (* lui a2,0x2 ; li a3,1 ; mv a0,s10 ; jal stage_bytes *)
    zstep. zstep. zstep. zstep.
    eapply K; first [eassumption| shadow_lit].
  Qed.

  (** [au01_b] +0x13b0 (a0 = n, staged): s2 := n ; compressBound(n) *)
  Lemma au01_b : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_BD) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x10 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_compressBound) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_ST) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold AU1_RET_ST, AU1_RET_BD in *. (* mv s2,a0 ; jal compressBound *) do 2 zstep. exact K. Qed.

  (** a call's result to s3, then [mv a0,s10 ; jal f]: +0x13b8 (bound, dsl_flag), +0x2b54 (lo byte, dsl_u8),
      +0x2ba0 (level byte, dsl_flag) *)
  Lemma au01_s3 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc ra fn : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (pc, ra, fn) = (AU1_RET_BD, AU1_RET_F1, AddrAU.f_dsl_flag) \/ (pc, ra, fn) = (AU1_RET_U1, AU1_RET_U2, AddrAU.f_dsl_u8)
    \/ (pc, ra, fn) = (AU1_RET_LV, AU1_RET_F2, AddrAU.f_dsl_flag) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz ra) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x10 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz fn) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE K.
    destruct CASE as [E|[E|E]]; injection E as -> -> ->;
      unfold AU1_RET_BD, AU1_RET_F1, AU1_RET_U1, AU1_RET_U2, AU1_RET_LV, AU1_RET_F2 in *;
      (* mv s3,a0 ; mv a0,s10 ; jal f *)
      do 3 zstep; exact K.
  Qed.

  (** [au01_g1] +0x13c4, dsl_flag true: s3 := min(bound, 0x4000) ; j +0x2b90 *)
  Lemma au01_g1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (fl bd : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= fl < 2^64 -> fl <> 0 -> 0 <= bd < 2^64 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 16384) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz (Z.min bd 16384)) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_DSET) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz fl) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz bd) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_F1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros FLR FLN BDR K. unfold AU1_RET_F1, AU1_DSET in *.
    (* bnez a0 (taken) ; lui a0,0x4 ; bgeu s3,a0 *)
    zstep. brF_t B1. try clear B1. zstep. zstep.
    destruct (Z_le_gt_dec 16384 bd) as [GE|LT].
    - (* taken: lui s3,0x4 ; j +0x2b90 *)
      replace (Z.min bd 16384) with 16384 in K by lia.
      brF_t B2. try clear B2. zstep. zstep. exact K.
    - (* not taken: j +0x2b90 *)
      replace (Z.min bd 16384) with bd in K by lia.
      brF_f B2. try clear B2. zstep. exact K.
  Qed.

  (** [au01_g0] +0x13c4, dsl_flag false: j +0x2b4c ; dsl_u8(V) *)
  Lemma au01_g0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_U1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_F1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU1_RET_F1, AU1_RET_U1 in *.
    (* bnez a0 (not taken) ; j +0x2b4c ; mv a0,s10 ; jal dsl_u8 *)
    zstep. brF_f B1. try clear B1. do 3 zstep. exact K.
  Qed.

  (** [au01_d] +0x2b90 (s3 = the destLen cap): destLen := s3 (through slot 80 = &destLen) ; dsl_u8(V) *)
  Lemma au01_d : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (cap : Z) (wd : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    au01_ctx RNG SP SCI SCO D DO P SB -> 0 <= cap < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 80) [C8 (wz P)] -> rw_cells psegs m P [C8 wd] ->
    (forall m', munch [(P, P + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' P [C8 (wz cap)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_LV) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz cap) x20 (wz P) x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz cap) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_DSET) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX CR MI S80 SD K. unfold AU1_DSET, AU1_RET_LV in *. ctx01 CTX.
    pose proof (munch_refl [(P, P + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld s5,80(s1) ; sd s3,0(s5) ; mv a0,s10 ; jal dsl_u8 *)
    do 4 zstep. eapply K; eassumption.
  Qed.

  (** [au01_c1] +0x2bac, dsl_flag false: compress(sc_out, &destLen, sc_in, n) *)
  Lemma au01_c1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    au01_ctx RNG SP SCI SCO D DO P SB -> mem_inv psegs m ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_C1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz DO) x21 (wz D) x18 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_compress) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_F2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S440 SCC S424 SOC K. unfold AU1_RET_F2, AU1_RET_C1 in *. ctx01 CTX.
    (* beqz a0 (taken) ; ld a0,424(s1) ; ld a0,1216(a0) ; ld a1,440(s1) ; ld a2,1192(a1) ; mv a1,s5 ; mv a3,s2 ; jal compress *)
    zstep. brF_t B1. try clear B1. do 7 zstep. exact K.
  Qed.

  (** [au01_r] the call's rc to s3, then note(V, "compress lvl=%d in=%lu\n", s4, n): +0x2c08 (compress2: s4 = level),
      +0x2c2c (compress: s4 := -1) *)
  Lemma au01_r2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_N) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU1_FMT_C) x20 x18 x14 x15 x16 x17
                              x18 x10 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_C2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU1_RET_C2, AU1_RET_N, AU1_FMT_C in *.
    (* mv s3,a0 ; j +0x2c34 ; auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; mv a2,s4 ; mv a3,s2 ; jal dsl_note *)
    do 8 zstep. exact K.
  Qed.

  Lemma au01_r1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_N) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU1_FMT_C) (wz (-1)) x18 x14 x15 x16 x17
                              x18 x10 (wz (-1)) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_C1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU1_RET_C1, AU1_RET_N, AU1_FMT_C in *.
    (* mv s3,a0 ; li s4,-1 ; auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; mv a2,s4 ; mv a3,s2 ; jal dsl_note *)
    do 8 zstep. exact K.
  Qed.

  (** [au01_k] +0x2c4c: rc = 0 and destLen <= 0x4000 -> report(V, "  out", 0, sc_out, destLen) | else
      note(V, "  rc=%d dlen=%lu\n", rc, destLen) (a4 is destLen on the rc = 0 path, untouched otherwise) *)
  Lemma au01_k : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcz dl v368 : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    au01_ctx RNG SP SCI SCO D DO P SB -> -2^31 <= rcz < 2^31 -> 0 <= dl < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 80) [C8 (wz P)] -> rw_cells psegs m (SP + 368) [C8 (wz v368)] -> rw_cells psegs m P [C8 (wz dl)] ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    (rcz = 0 -> dl <= 16384 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_REP) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU1_W_out) (wz 0) (wz DO) (wz dl)
                                 x15 x16 x17 (wz P) (wz rcz) (wz SCO) (wz v368) x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs))) ->
    (~ (rcz = 0 /\ dl <= 16384) -> forall y14,
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_FAIL) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU1_FMT_RC) (wz rcz) (wz dl) y14
                                 x15 x16 x17 x18 (wz rcz) x20 (wz v368) x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz rcz) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_N) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX RC DLR MI S80 S368 SD S424 SOC KOK KF.
    unfold AU1_RET_N, AU1_RET_REP, AU1_RET_FAIL, AU1_W_out, AU1_FMT_RC in *. ctx01 CTX.
    (* ld a1,80(s1) ; ld s5,368(s1) ; bnez s3 *)
    zstep. zstep. zstep.
    destruct (Z.eq_dec rcz 0) as [R0|RN].
    - subst rcz. brF_f B1. try clear B1.
      (* ld a4,0(a1) ; lui a0,0x4 ; bltu a0,a4 *)
      zstep. zstep. zstep.
      destruct (Z_le_gt_dec dl 16384) as [DLE|DGT].
      + brF_f B2. try clear B2.
        (* ld s4,424(s1) ; ld a3,1216(s4) ; auipc a0 ; mv s2,a1 ; add a1,a0,fmt ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
        do 8 zstep. exact (KOK eq_refl DLE).
      + brF_t B2. try clear B2.
        (* +0x2c9c: ld a3,0(a1) ; auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; mv a2,s3 ; jal dsl_note *)
        do 6 zstep. eapply KF; lia.
    - brF_t_by B1 ltac:(first [ lia | (pose proof (land64_nzA rcz ltac:(lia) RN); lia)
                                       | (Z.div_mod_to_equations; lia) ]). try clear B1.
      (* +0x2c9c: ld a3,0(a1) ; auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; mv a2,s3 ; jal dsl_note *)
      do 6 zstep. eapply KF; lia.
  Qed.

  (** [au01_kp] +0x2c84: keep(V, 2, sc_out, destLen) *)
  Lemma au01_kp : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (dl : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au01_ctx RNG SP SCI SCO D DO P SB -> mem_inv psegs m ->
    rw_cells psegs m (SCO + 1216) [C8 (wz DO)] -> rw_cells psegs m P [C8 (wz dl)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_KP) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz 2) (wz DO) (wz dl) x14 x15 x16 x17
                              (wz P) x19 (wz SCO) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_keep) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz P) x19 (wz SCO) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_REP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI SOC SD K. unfold AU1_RET_REP, AU1_RET_KP in *. ctx01 CTX.
    (* ld a2,1216(s4) ; ld a3,0(s2) ; li a1,2 ; mv a0,s10 ; jal keep *)
    do 5 zstep. exact K.
  Qed.

  (** [au01_x] +0x2c98 (keep's return: j +0x2cb4) or +0x2cb4 (the fail note's return): s4 := (rc != 0) ; poison destLen
      (sb 0xf8) ; j +0x35e4 *)
  Lemma au01_x : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc rcz : Z) (b4 : byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    pc = AU1_RET_KP \/ pc = AU1_RET_FAIL ->
    au01_ctx RNG SP SCI SCO D DO P SB -> -2^31 <= rcz < 2^31 -> mem_inv psegs m -> rw_cells psegs m (SB + 4) [C1 b4] ->
    (forall m', munch [(SB + 4, SB + 5)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 4) [C1 (Z_to_bv 8 (-8))] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz rcz) (wz (if rcz =? 0 then 0 else 1)) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU1_TAIL) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz rcz) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE CTX RC MI C4 K. ctx01 CTX.
    pose proof (munch_refl [(SB + 4, SB + 5)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold AU1_RET_KP, AU1_RET_FAIL, AU1_TAIL in *.
    destruct CASE as [->| ->]; [ (* j +0x2cb4 *) zstep | idtac ].
    all: (* snez s4,s3 *) zstep;
      lazymatch goal with |- context [Z.b2z ?c] =>
        replace (Z.b2z c) with (if rcz =? 0 then 0 else 1);
        [| destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|];
           replace c with true; [reflexivity| symmetry; apply Z.ltb_lt;
             first [ (pose proof (land64_nzA rcz ltac:(lia) NE); pose proof (Z.land_nonneg rcz 18446744073709551615); lia)
                   | (clear - RC NE; Z.div_mod_to_equations; lia) ]]]
      end;
      (* li a0,-8 ; sb a0,4(s7) ; j +0x35e4 *)
      zstep; zstep; try rewrite le1_Z; try mem_after_store; zstep;
      eapply K; first [eassumption| shadow_lit].
  Qed.

  (** [au01_u2] +0x2b60 (a0 = hi, s3 = lo): s3 := (lo | hi << 8) mod 16385 (dsl_bounded(SC_OUT) inlined: the 65533
      reciprocal, as          's u1_s5 on the UBSan pin) ; on to +0x2b90 *)
  Lemma au01_u2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (lo hi : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= lo < 256 -> 0 <= hi < 256 ->
    (forall y10 y11 y12, LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) y10 y11 y12 x13 x14 x15 x16 x17
                              x18 (wz ((lo + 256 * hi) mod 16385)) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_DSET) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz hi) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz lo) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_U2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LOR HIR K. unfold AU1_RET_U2, AU1_DSET in *.
    (* sllw a0,a0,8 ; lui a1,0x10 ; or a0,a0,s3 ; addw a1,a1,-3 ; mul a1,a0,a1 ; srlw a2,a1,30 ; srl a1,a1,30 ; sll a1,a1,14 ;
       or a1,a1,a2 ; subw a0,a0,a1 ; sll a0,a0,48 ; srl s3,a0,48 *)
    do 6 zstep. do 6 zstep.
    lazymatch goal with
      | |- context [Z_to_bv 64 (?e mod 65536)] =>
          let fe := eval pattern lo, hi in e in
          lazymatch fe with
          | ?g _ _ =>
              let E := fresh "E" in
              assert (E : forall x y, 0 <= x < 256 -> 0 <= y < 256 -> g x y mod 65536 = (x + 256 * y) mod 16385);
              [ intros x y Hx Hy; cbv beta; u16mod_solve x y
              | rewrite (E lo hi LOR HIR); clear E ]
          end
      end.
    exact (K _ _ _).
  Qed.

  (** [au01_c2] +0x2bac, dsl_flag true (s3 = the level byte): level := lv mod 11 - 1 (dsl_choice(11), the mul-117
      reciprocal, checked on the 256 bytes as          's u1_s8) ; compress2(sc_out, &destLen, sc_in, n, level) *)
  Lemma au01_c2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (fl lv : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    au01_ctx RNG SP SCI SCO D DO P SB -> 0 <= fl < 2^64 -> fl <> 0 -> 0 <= lv < 256 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU1_RET_C2) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz DO) x21 (wz D) x18
                              (wz (lv mod 11 - 1)) x15 x16 x17
                              x18 (wz lv) (wz (lv mod 11 - 1)) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_compress2) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz fl) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz lv) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU1_RET_F2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX FLR FLN LVR MI S440 SCC S424 SOC K. unfold AU1_RET_F2, AU1_RET_C2 in *. ctx01 CTX.
    (* beqz a0 (not taken) *)
    zstep. brF_f B1. try clear B1.
    (* zext.b a0,s3 ; li a1,117 ; li a2,11 ; mul a0,a0,a1 ; srl a0,a0,8 ; subw a1,s3,a0 ; sll a1,a1,56 ; srl a1,a1,57 ;
       add a1,a1,a0 ; ld a0,424(s1) ; ld a0,1216(a0) ; srl a1,a1,3 ; mul a1,a1,a2 ; ld a2,440(s1) ; ld a2,1192(a2) ;
       subw a1,s3,a1 ; zext.b s4,a1 ; add s4,s4,-1 ; mv a1,s5 ; mv a3,s2 ; mv a4,s4 ; jal compress2 *)
    do 11 zstep. do 11 zstep.
    lazymatch goal with
      | |- context [Z_to_bv 64 (Z.land ?e 255 + -1)] =>
          let fe := eval pattern lv in (Z.land e 255 + -1) in
          lazymatch fe with
          | ?g _ =>
              let E := fresh "E" in
              assert (E : g lv = lv mod 11 - 1)
                by (pose proof (zforallb_spec 256 0 (fun x => Z.eqb (g x) (x mod 11 - 1)) ltac:(vm_compute; reflexivity) lv
                                  ltac:(change (0 + Z.of_nat 256) with 256; lia)) as E1;
                    cbv beta in E1; apply Z.eqb_eq in E1; exact E1);
              cbv beta in E; rewrite E; clear E
          end
      end.
    exact K.
  Qed.
End Seg.
