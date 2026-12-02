(*                      (              reclaim       ,     ; WALK ONLY, the proof waits on the AU proof library,     ):
            's part-1 draft (md5         , frozen       ), completed: the staged       au20_z dropped; au20_zf built to
   inflate's call (the          guard fixed: a lazymatch with no matching clause fails); the flush table by its name
   AddrAU.d_dsl_step__flushes__62 (     no decimal image address);     speed: the separation / mod / shiftr facts hidden
   (au_hide) around the ALU run and per store, shadow-read facts cleared after their checks (115 s -> 23 s u).
                        (             ,     ; first right          's): the machine pieces of ARM 20 (OP_INF_PUSH) inlined in
   target_run on the r2 ASAN+UBSAN pin (            api-driver.asan-ubsan, lps         ), in the footprint model
   (LibA.ExecF.evtF), between the calls, PART 1: the entry to inflate's call. WALK FIRST: the proof waits on the AU proof
   library (    ). The 11-15 route (unbuilt Both/DUA/Sp/A_tr_20A.v a20A_s1 .. a20A_s4, a different image) is the guide for the
   shadow checks; every offset and register here is read off the r2 listing (                           ,             ).
     +0x1488 hn := 0 (slot 504) ; want_inf(V, &hn)
     +0x1498 rc := 2 (s4) ; s == NULL -> +0x35e4 (au20_w0) | s2 := s ; sc_in, sc_out non-NULL (not taken: premise) ;
             slot 360 := op ; stage_bytes(V, sc_in, 0x2000, 2)
     +0x14dc s8 := n ; dsl_u8 -> +0x14e8 s3 := lo ; dsl_u8 -> +0x14f4 s5 := hi ; dsl_u8 -> +0x1500 (a0 = b)
     +0x1500 the stream's 8-alignment (UBSan) ; next_in := sc_in, avail_in := n, next_out := sc_out, each behind its shadow
             check ; six words parked (slots 136 .. 168, 232) ; cap := (lo | hi << 8) mod 16385 -> s3 ; fl := b mod 5 ;
             &flushes[fl] (its UBSan address check and its shadow check, the last granule partial: stub +0x38d0) ;
             avail_out := cap ; inflate(s, flushes[fl])
   Registers (D17b/DUAU/Tr2/ArmStmtA.arm_regsA): s1 = sp = the slot base, s10 = V, s6 = op. Slot 392 = the shadow base SHB
   (the instrumented code's cached copy). The flushes table: AddrAU.d_dsl_step__flushes__62 (                ). *)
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

Definition AU20_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x1488)).   (** = ArmStmtA.A_ARM_ENTRY 20 *)
Definition AU20_RET_WI : Z := (addr! (AddrAU.f_target_run + 0x1498)).
Definition AU20_RET_ST : Z := (addr! (AddrAU.f_target_run + 0x14dc)).
Definition AU20_RET_U1 : Z := (addr! (AddrAU.f_target_run + 0x14e8)).
Definition AU20_RET_U2 : Z := (addr! (AddrAU.f_target_run + 0x14f4)).
Definition AU20_RET_U3 : Z := (addr! (AddrAU.f_target_run + 0x1500)).
Definition AU20_RET_INF : Z := (addr! (AddrAU.f_target_run + 0x1634)).
Definition AU20_TAIL : Z := (addr! (AddrAU.f_target_run + 0x35e4)).   (** sites/au/acct_tailK_r2 A_TAIL_CLAMP *)
Definition AU20_FLUSHES : Z := AddrAU.d_dsl_step__flushes__62.         (** dsl.c's inflate flushes[5] (rodata) *)

(** (                                 shr3_leA, image free,             no AU twin placed yet) *)
Lemma shr3_leA : forall x, 0 <= x -> 0 <= Z.shiftr x 3 /\ 8 * Z.shiftr x 3 <= x.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
  apply Z.mul_div_le. lia.
Qed.

(** the shadow granule of a field at offset c <= 104 of a block at x lies among the block's first 14 shadow bytes
    (11-15 Both/DUA/Sp/A_tr_20A.v shr3_rng14_20, RULING    ) *)
Lemma shr3_rng14_20 : forall x c, 0 <= x -> 0 <= c <= 104 -> Z.shiftr x 3 <= Z.shiftr (x + c) 3 < Z.shiftr x 3 + 14.
Proof.
  intros x c Hx Hc. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** (      D17b/DUA/Tr2/Sp/ASegKitA.v land7_mod8A, image free, RULING    ) *)
Lemma land7_mod8A : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

(** (      D17b/DUA/Tr2/Sp/ASegKitA.v, image free) a shadow check's beqz on a literal 0 byte: zstep may already have taken it *)
Ltac brF_t0 K :=
  first [ brF_t K; try clear K
        | lazymatch goal with |- LibA.ExecF.evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (LibA.ExecF.evtF s r q (MS R Fr a x y z w)) end
        | idtac ].

(** (      D17b/DUA/Tr2/Sp/ASegKitA.v, image free) a read fact for a one-byte shadow cell (the u8ro form of ShadowA) *)
Ltac sh1 H :=
  lazymatch type of H with u8ro ?segs ?m ?A [?b] =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m A [b] 0 b (wa A) H eq_refl ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD
  end.

(** (      D17b/DUA/Tr2/Sp/ASegKitA.v sxb_small, image free, RULING    ) lb of a shadow byte k (0 <= k < 128) leaves k *)
Lemma sxb_small : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

(** the partial-granule test of a 4-byte access, (x & 7) + 3 < k, as bge sees it (11-15 Both/DUA/Sp/A_tr_20A.v
    lts_land7p3_20, RULING    ) *)
Lemma lts_land7p3_20 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 + 3 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7 + 3)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8 + 3)) = x mod 8 + 3)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

(** [Z_to_bv 64 r = Z_to_bv 64 e] for two expressions in a byte [b] (0 <= b < 256, the fact BR), by its 256 cases
    (11-15 Both/DUA/Sp/A_tr_20A.v byte_word20; USpTac.byte_cases) *)
Ltac byte_word20 b BR :=
  f_equal; apply Z.eqb_eq;
  lazymatch goal with |- ?t = true =>
    let g := eval pattern b in t in
    lazymatch g with ?f b => apply (byte_cases f); [vm_compute; reflexivity| exact BR] end
  end.

(** clang's reciprocal for x mod 16385 on [0, 65536) (          U_A01_walk.u16mod_core, as my AU_A01_walk) *)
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

Ltac au20_show tag :=
  idtac "AU20-PROBE"; idtac tag;
  lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end.
Ltac au20_probe tag := au20_show tag; fail 1.

(** the frame context every piece takes as ONE explicit premise: the slot run [SP, SP + 512) (slot 504 = hn), the two
    statics, sc_in / sc_out nonzero, and the footprint *)
Definition au20_ctx (RNG : LibA.ExecF.footprint) (SP SCI SCO D DO : Z) : Prop :=
  0 <= SP /\ SP + 512 <= 2^64 /\ 0 <= SCI /\ SCI + 1200 <= 2^64 /\ 0 <= SCO /\ SCO + 1224 <= 2^64
  /\ 0 < D < 2^64 /\ 0 < DO < 2^64
  /\ LibA.ExecF.rng RNG SP 512 /\ LibA.ExecF.rng RNG (SCI + 1192) 8 /\ LibA.ExecF.rng RNG (SCO + 1216) 8.

Ltac ctx20 CTX := destruct CTX as (SP0 & SPB & SCI0 & SCIB & SCO0 & SCOB & DR & DOR & RS & RI & RO).

(**     (         ): a fact kept out of zstep's internal lia calls (a separation disjunction, a mod / shiftr fact) while a
    run does not need it; [unfold au_hide in *] gives it back *)
Definition au_hide (P : Prop) : Prop := P.
Ltac hideH H := let T := type of H in change (au_hide T) in H.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA SCI SCO D DO : Z).

  (** [au20_e] +0x1488: hn := 0 (slot 504) ; want_inf(V, &hn) *)
  Lemma au20_e : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (w504 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx RNG SP SCI SCO D DO -> mem_inv psegs m -> rw_cells psegs m (SP + 504) [C8 w504] ->
    (forall m', munch [(SP + 504, SP + 512)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 504) [C8 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_WI) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz (SP + 504)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_want_inf) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S504 K. unfold AU20_ENTRY, AU20_RET_WI in *. ctx20 CTX.
    pose proof (munch_refl [(SP + 504, SP + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_inf *)
    do 4 zstep. first [ eapply K; eassumption | au20_probe 1 ].
  Qed.

  (** [au20_w0] +0x1498, want_inf returned NULL: rc := 2 ; j +0x35e4 *)
  Lemma au20_w0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_TAIL) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_WI) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU20_RET_WI, AU20_TAIL in *.
    (* li s4,2 ; bnez a0 (not taken) ; j +0x35e4 *)
    zstep. zstep. brF_f B1. try clear B1. zstep. first [ exact K | au20_probe 2 ].
  Qed.

  (** [au20_w] +0x1498, want_inf returned s <> NULL: rc := 2 ; s2 := s ; sc_in, sc_out non-NULL ; slot 360 := op ;
      stage_bytes(V, sc_in, 0x2000, 2) *)
  Lemma au20_w : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv op : Z) (w360 : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx RNG SP SCI SCO D DO -> 0 < pv < 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    rw_cells psegs m (SP + 360) [C8 w360] ->
    (forall m', munch [(SP + 360, SP + 368)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 360) [C8 (wz op)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_ST) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz D) (wz 8192) (wz 2) x14 x15 x16 x17
                                 (wz pv) x19 (wz 2) x21 (wz op) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_stage_bytes) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz op) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_WI) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX PVR OPR MI S440 SCC S424 SOC S360 K. unfold AU20_RET_WI, AU20_RET_ST in *. ctx20 CTX.
    pose proof (munch_refl [(SP + 360, SP + 368)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* li s4,2 ; bnez a0 (taken) *)
    zstep. zstep. brF_t B1. try clear B1.
    (* mv s2,a0 ; ld a0,440(s1) ; ld a1,1192(a0) ; bnez a1 (taken) *)
    zstep. zstep. zstep. zstep. brF_t B2. try clear B2.
    (* ld a0,424(s1) ; ld a0,1216(a0) ; bnez a0 (taken) *)
    zstep. zstep. zstep. brF_t B3. try clear B3.
    (* sd s6,360(s1) ; lui a2,0x2 ; li a3,2 ; mv a0,s10 ; jal stage_bytes *)
    do 5 zstep. first [ eapply K; eassumption | au20_probe 3 ].
  Qed.

  (** the three dsl_u8 reads: a call's result to a register, then [mv a0,s10 ; jal dsl_u8]: +0x14dc (n to s8),
      +0x14e8 (lo to s3), +0x14f4 (hi to s5) *)
  Lemma au20_u8 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_U1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x10 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_ST) fc None m (seg_rom psegs)))
    /\ (LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_U2) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x10 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_U1) fc None m (seg_rom psegs)))
    /\ (LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_U3) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x10 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_U2) fc None m (seg_rom psegs))).
  Proof.
    intros until x31. unfold AU20_RET_ST, AU20_RET_U1, AU20_RET_U2, AU20_RET_U3.
    (* mv rX,a0 ; mv a0,s10 ; jal dsl_u8 *)
    split; [|split]; intros K; do 3 zstep; exact K.
  Qed.

  (*                     's staged       au20_z (never closed) is dropped; au20_zf below is the piece. *)

  (** [au20_zf] the full piece (the staged one above prints the forms) *)
  Lemma au20_zf : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv n lo hi b kf : Z)
      (w0 w8 w24 w32 w136 w144 w152 w160 w168 w232 : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx RNG SP SCI SCO D DO -> 0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 ->
    (pv + 112 <= SP \/ SP + 512 <= pv) ->
    (Z.shiftr pv 3 + SHB + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB) ->
    (Z.shiftr pv 3 + SHB + 14 <= SP \/ SP + 512 <= Z.shiftr pv 3 + SHB) ->
    (* the sc_out word and the flush entry's shadow byte apart from every store (the stream block, the slot run) *)
    (SCO + 1224 <= pv \/ pv + 112 <= SCO + 1216) -> (SCO + 1224 <= SP \/ SP + 512 <= SCO + 1216) ->
    (Z.shiftr (AU20_FLUSHES + 4 * (b mod 5)) 3 + SHB + 1 <= pv \/ pv + 112 <= Z.shiftr (AU20_FLUSHES + 4 * (b mod 5)) 3 + SHB) ->
    (Z.shiftr (AU20_FLUSHES + 4 * (b mod 5)) 3 + SHB + 1 <= SP \/ SP + 512 <= Z.shiftr (AU20_FLUSHES + 4 * (b mod 5)) 3 + SHB) ->
    0 <= n < 2^32 -> 0 <= lo < 256 -> 0 <= hi < 256 -> 0 <= b < 256 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 392) [C8 (wz SHB)] ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    rw_cells psegs m (SP + 136) [C8 w136; C8 w144; C8 w152; C8 w160; C8 w168] -> rw_cells psegs m (SP + 232) [C8 w232] ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (AU20_FLUSHES + 4 * (b mod 5)) 3 + SHB) [Z_to_bv 8 kf] ->
    (kf = 0 \/ (1 <= kf <= 7 /\ (AU20_FLUSHES + 4 * (b mod 5)) mod 8 + 3 < kf)) ->
    LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    LibA.ExecF.rng RNG pv 40 -> LibA.ExecF.rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    LibA.ExecF.rng RNG (Z.shiftr (AU20_FLUSHES + 4 * (b mod 5)) 3 + SHB) 1 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36); (SP + 136, SP + 176); (SP + 232, SP + 240)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz D); C4 (wz n)] ->
       rw_cells psegs m' (pv + 24) [C8 (wz DO); C4 (wz ((lo + 256 * hi) mod 16385))] ->
       rw_cells psegs m' (SP + 136) [C8 (wz (Z.shiftr pv 3 + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 8));
                                     C8 (wz (Z.shiftr (pv + 32) 3 + SHB)); C8 (wz (Z.shiftr (pv + 8) 3 + SHB))] ->
       rw_cells psegs m' (SP + 232) [C8 (wz (pv + 32))] ->
       forall (y12 y13 y14 y15 : word),
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_INF) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz pv)
                                 (wz (match b mod 5 with 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6 end))
                                 y12 y13 y14 y15 x16 x17
                                 (wz pv) (wz ((lo + 256 * hi) mod 16385)) (wz (Z.shiftr (pv + 24) 3 + SHB))
                                 (wz (AU20_FLUSHES + 4 * (b mod 5))) x22 x23 (wz n)
                                 (wz (match b mod 5 with 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6 end)) (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_inflate) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz b) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz lo) x20 (wz hi) x22 x23 (wz n) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_U3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX PV0 PVH P8 SEPS SEPSH SEPSHS SEPO1 SEPO2 SEPF1 SEPF2 NR LOR HIR BR MI S392 S440 SCC S424 SOC
      SPK S232 C0 C24 SH0 SH8 SH24 SH32 SHF KF RIMG RPV RSH RSF K.
    unfold AU20_RET_U3, AU20_RET_INF, AU20_FLUSHES in *. ctx20 CTX.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rng14_20 pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rng14_20 pv 24 ltac:(lia) ltac:(lia)) as G24.
    pose proof (shr3_rng14_20 pv 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (Z.mod_pos_bound b 5 ltac:(lia)) as FLR.
    pose proof (shr3_leA (AddrAU.d_dsl_step__flushes__62 + 4 * (b mod 5)) ltac:(lia)) as QF.
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36); (SP + 136, SP + 176); (SP + 232, SP + 240)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* and a1,s2,7 ; beqz a1 (taken: 8-aligned) *)
    zstep. rewrite ?(land7_mod8A pv) by lia. zstep. brF_t0 G9.
    sh1 SH0.
    (* srl a1,s2,3 ; ld a3,392(s1) ; add a5,a1,a3 ; lbu shadow(s) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 G0.
    (*      the stores keep only what they must carry (KF, the alignment, the flush index range and QF are not needed here;
       each shadow-read fact is dropped once its check is done) *)
    try clear SH0. hideH KF. hideH P8. hideH FLR. hideH QF.
    (* ld a1,440(s1) ; ld a1,1192(a1) ; add a4,s2,8 ; srl a2,a4,3 ; sd a1,0(s2) ; add a2,a2,a3 ; sd a2,168(s1) *)
    zstep. zstep. zstep. zstep.
    (*      sd a1,0(s2) stores into the stream: the slot-run-only separations are hidden for it *)
    hideH SEPSHS. hideH SEPO2. hideH SEPF2. zstep. unfold au_hide in SEPSHS, SEPO2, SEPF2.
    zstep.
    (*      sd a2,168(s1) stores into the slot run: the stream-only separations are hidden for it *)
    hideH SEPSH. hideH SEPO1. hideH SEPF1. zstep. unfold au_hide in SEPSH, SEPO1, SEPF1.
    try clear S440. try clear SCC.
    sh1 SH8.
    (* lb shadow(s+8) ; beqz ; sw s8,8(s2) (a store into the stream) *)
    zstep. zstep. brF_t0 G1. try clear SH8.
    hideH SEPSHS. hideH SEPO2. hideH SEPF2. zstep. unfold au_hide in SEPSHS, SEPO2, SEPF2.
    sh1 SH24.
    (* add a2,s2,24 ; srl s4,a2,3 ; add s4,s4,a3 ; lbu shadow(s+24) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 G2. try clear SH24.
    (* sd a5,136(s1) ; sd a2,144(s1) ; sd a4,152(s1) ; ld a1,424(s1) ; ld a1,1216(a1) ; add a4,s2,32 ; srl a2,a4,3 ;
       sd a1,24(s2) ; add a2,a2,a3 ; sd a2,160(s1) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    sh1 SH32.
    (* lb shadow(s+32) ; beqz *)
    zstep. zstep. brF_t0 G3. try clear SH32. try clear S424. try clear SOC.
    (*      the ALU run below needs no separation fact: hide them all (zstep's internal lia then has none to split on) *)
    hideH SEPS. hideH SEPSH. hideH SEPSHS. hideH SEPO1. hideH SEPO2. hideH SEPF1. hideH SEPF2.
    hideH Q0. hideH G8. hideH G24. hideH G32.
    (* the cap and the flush index, interleaved (+0x159c .. +0x15f8): sllw a1,s5,8 ; zext.b a2,a0 ; or a1,a1,s3 ; li a3,205 ;
       mul a2,a2,a3 ; lui a3,0x10 ; addw a3,a3,-3 ; mul a3,a1,a3 ; srl a2,a2,10 ; sub a0,a0,a2 ; sll a2,a2,2 ; sub a0,a0,a2 ;
       srlw a2,a3,30 ; srl a3,a3,30 ; sll a3,a3,14 ; or a2,a3,a2 ; auipc a3 ; add s5,a3,fl ; zext.b a0,a0 ; subw a1,a1,a2 ;
       sll a0,a0,2 ; sll a1,a1,48 ; srl s3,a1,48 ; add s5,a0,s5 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* s3 = the u16 mod 16385 (         's method) *)
    first [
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
      end
    | au20_probe 12 ].
    (* every register expression in the byte b with the 205 reciprocal: 4 (b mod 5), or the table address flushes + 4 (b mod 5) *)
    repeat match goal with |- context [Z_to_bv 64 ?e] =>
      (lazymatch e with context [205] => idtac end);
      first [ replace (Z_to_bv 64 e) with (Z_to_bv 64 (AddrAU.d_dsl_step__flushes__62 + 4 * (b mod 5))) by (byte_word20 b BR)
            | replace (Z_to_bv 64 e) with (Z_to_bv 64 (4 * (b mod 5))) by (byte_word20 b BR) ]
    end.
    first [ (lazymatch goal with |- context [205] => fail | _ => idtac end) | au20_probe 13 ].
    unfold au_hide in *.
    (* sw s3,0(a4) (avail_out = cap) ; bgeu s5,a0 (taken: no wrap, UBSan) *)
    zstep. zstep. first [ brF_t G5; try clear G5 | au20_probe 14 ].
    (* sd a4,232(s1) ; srl a0,s5,3 ; ld a1,392(s1) ; add a0,a0,a1 *)
    zstep. zstep. zstep. zstep.
    rewrite ?(Z.mod_small (AddrAU.d_dsl_step__flushes__62 + 4 * (b mod 5)) 18446744073709551616) by lia.
    set (fl := b mod 5) in *. clearbody fl.
    (* the flush entry's shadow byte (found by its type: a store may have renamed it) *)
    match goal with H : u8ro _ _ _ [Z_to_bv 8 kf] |- _ => sh1 H end.
    (* lb shadow(flushes[fl]) ; beqz *)
    zstep. zstep.
    destruct KF as [K0|(K1 & K2)].
    - subst kf. brF_t0 G4.
      (* lw s9,0(s5) (rodata, one literal address per flush) ; mv a0,s2 ; mv a1,s9 ; jal inflate *)
      assert (C5 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
      destruct C5 as [E|[E|[E|[E|E]]]]; subst fl;
        (zstep; zstep; zstep; zstep; first [ eapply K; eassumption | au20_probe 15 ]).
    - rewrite ?(sxb_small kf) by lia.
      brF_f G4. try clear G4.
      (* j +0x38d0 ; and a1,s5,7 ; add a1,a1,3 ; bge a1,a0 (not taken) ; j +0x1624 *)
      zstep. zstep. zstep. zstep.
      rewrite ?(lts_land7p3_20 (AddrAU.d_dsl_step__flushes__62 + 4 * fl) kf) by lia.
      cbn [negb]. zstep.
      assert (C5 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
      destruct C5 as [E|[E|[E|[E|E]]]]; subst fl;
        (zstep; zstep; zstep; zstep; first [ eapply K; eassumption | au20_probe 16 ]).
  Qed.
End Seg.
