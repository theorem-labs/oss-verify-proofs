(*                      (             ,     ): D17b/DUAU/Tr2/Pf/AU_A02_walk.v, the MACHINE WALK of row AU_A02 (ASan+UBSan
   arm 2, uncompress; api r2         , ASAN+UBSAN pin             82286177, lps         ), a LIBRARY PIECE of
   D17b/DUAU/Tr2/Pf/AU_A02_proof.v: au2_s0 (entry target_run+0x1144 .. stage_bytes), au2_s1a / s1b (the two dsl_u8 calls),
   au2_s1c (the u16 mod 16385, dlen / slen stores, dsl_flag), au2_s1d .. au2_s5 (the CALL site's part, not used by the
   row proof). Symbol + offset only; imports placed       modules only. *)
(*                              AU_A02 (ASan+UBSan arm 2, uncompress) MACHINE WALK on the r2 AU pin (                    ),
   symbol + offset only, in the ExecF footprint style of          's AU_A17_walk.v (      l0t, AU vocabulary f41febea).
   Listing (my tr_au.dis): entry target_run+0x1144: sb zero,8(s7) ; sb zero,12(s7) (unpoison the two scoped locals) ;
   ld a0,440(s1) ; ld a1,1192(a0) (sc_in) ; li s4,2 ; bnez ; [j +0x2b3c] ; +0x1160 ld a0,424(s1) ; ld a0,1216(a0) (sc_out) ;
   ld s9,176(s1) (&dlen) ; bnez ; [j +0x2b3c] ; +0x1174 lui a2,2 ; li a3,2 ; mv a0,s10 ; jal stage_bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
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

Definition AU_UU_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x1144)).
Definition AU_UU_SKIP : Z := (addr! (AddrAU.f_target_run + 0x2b3c)).       (** re-poison, then the tail *)
Definition AU_UU_RET_STAGE : Z := (addr! (AddrAU.f_target_run + 0x1184)).
Definition AU_UU_RET_U8A : Z := (addr! (AddrAU.f_target_run + 0x1190)).     (** ra of the first jal dsl_u8 *)
Definition AU_UU_RET_U8B : Z := (addr! (AddrAU.f_target_run + 0x119c)).     (** ra of the second jal dsl_u8 *)
Definition AU_UU_RET_FLAG : Z := (addr! (AddrAU.f_target_run + 0x11e0)).    (** ra of the jal dsl_flag *)
Definition AU_UU_RET_UNC2 : Z := (addr! (AddrAU.f_target_run + 0x120c)).    (** ra of the jal uncompress2: j +0x2ac8 *)
Definition AU_UU_RET_UNC : Z := (addr! (AddrAU.f_target_run + 0x2ac8)).     (** ra of the jal uncompress; both calls join here *)
Definition AU_UU_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x2aec)).
Definition AU_UU_RET_REP : Z := (addr! (AddrAU.f_target_run + 0x2b1c)).
Definition AU_UU_TAIL : Z := (addr! (AddrAU.f_target_run + 0x2b34)).        (** ra of the jal keep = the snez *)
Definition AU_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35e4)).           (** the accounting tail *)
Definition AU_UU_FMT : Z := AddrAU.d___str__42.   (** "uncompress two=%d in=%lu used=%lu rc=%d\n" (checked by content) *)
Definition AU_UU_OUT : Z := AddrAU.d___str__40.   (** "  out" (checked by content) *)

(**                                         (the UBSan walk, md5             ): pure, image-free (   ) *)
(** the u16 bounded by SC_OUT, clang's form: x = lo + 256 hi ; q = (x * 65533) >> 30 ; x - (q << 14 | q mod 4), as a 32-bit
    word, zero-extended from 16 bits = x mod 16385, on all 65536 byte pairs *)
Lemma two_bytes_mod16385 : forall g : Z -> Z -> Z,
  zforallb 256 0 (fun x => zforallb 256 0 (fun y => Z.eqb (g x y) ((x + 256 * y) mod 16385))) = true ->
  forall x y, 0 <= x < 256 -> 0 <= y < 256 -> g x y = (x + 256 * y) mod 16385.
Proof.
  intros g H x y Hx Hy.
  pose proof (zforallb_spec 256 0 _ H x ltac:(change (0 + Z.of_nat 256) with 256; lia)) as Hx'. cbv beta in Hx'.
  pose proof (zforallb_spec 256 0 _ Hx' y ltac:(change (0 + Z.of_nat 256) with 256; lia)) as Hy'. cbv beta in Hy'.
  apply Z.eqb_eq in Hy'. exact Hy'.
Qed.

Lemma bv_wrap32_smallU : forall z, 0 <= z < 2^32 -> bv_wrap 32 z = z.
Proof.
  intros z H. unfold bv_wrap. replace (bv_modulus 32) with (2^32) by reflexivity. apply Z.mod_small; exact H.
Qed.

(** the same identity in the exact form the walk leaves in a0 after +0xc28 .. +0xc54 (x = lo | (hi << 8) as a 32-bit
    word; q = (x * 65533 mod 2^64) >> 30; a0 = zext16 (sext32 (x - ((q << 14) | sext32 (wrap32 (x * 65533) >> 30))))),
    proved symbolically: q = x / 16385 <= 3, so (q << 14) | q = 16385 q *)
Lemma mod16385_clang : forall a b, 0 <= a < 256 -> 0 <= b < 256 ->
  (bv_swrap 32
     (Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a -
      Z.lor (Z.shiftl (Z.shiftr ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                   mod 18446744073709551616) 30) 14 mod 18446744073709551616)
            (bv_swrap 32 (Z.shiftr (bv_wrap 32 ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                                  mod 18446744073709551616)) 30) mod 18446744073709551616))
     mod 18446744073709551616) mod 65536
  = (a + 256 * b) mod 16385.
Proof.
  intros a b Ha Hb.
  pose proof (byte_cases (fun c => Z.eqb (bv_swrap 32 (Z.shiftl c 8) mod 18446744073709551616) (c * 256))
                ltac:(vm_compute; reflexivity) b Hb) as E1.
  cbv beta in E1. apply Z.eqb_eq in E1. rewrite E1. clear E1.
  rewrite (lor_bytes a b) by lia.
  set (X := a + 256 * b). assert (XR : 0 <= X < 65536) by (subst X; lia). clearbody X.
  rewrite (Z.mod_small (X * 65533) 18446744073709551616) by lia.
  rewrite (bv_wrap32_smallU (X * 65533)) by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 30) with 1073741824.
  assert (Q : (X * 65533) / 1073741824 = X / 16385 /\ 0 <= X / 16385 <= 3).
  { pose proof (Z.div_mod (X * 65533) 1073741824 ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound (X * 65533) 1073741824 ltac:(lia)) as M1.
    pose proof (Z.div_mod X 16385 ltac:(lia)) as D2.
    pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
    set (q1 := (X * 65533) / 1073741824) in *. set (r1 := (X * 65533) mod 1073741824) in *.
    set (q2 := X / 16385) in *. set (r2 := X mod 16385) in *.
    clearbody q1 r1 q2 r2. lia. }
  destruct Q as [Q QR]. rewrite Q.
  set (q := X / 16385) in *.
  rewrite (swrap32_id q) by lia. rewrite (Z.mod_small q 18446744073709551616) by lia.
  rewrite (Z.shiftl_mul_pow2 q 14) by lia. rewrite (Z.mod_small (q * 2 ^ 14) 18446744073709551616) by lia.
  rewrite (lor_pow2 14 q q) by lia.
  pose proof (Z.div_mod X 16385 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
  fold q in D2. change (2 ^ 14) with 16384 in *.
  rewrite (swrap32_id (X - (q + q * 16384))) by lia.
  rewrite (Z.mod_small (X - (q + q * 16384)) 18446744073709551616) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** the value in a0 (a function of the two bytes [a] [b]) is [(a + 256 * b) mod 16385]: EQ, by [mod16385_clang], else by
    the 65536 cases *)
Ltac a0_mod16385 a b Ra Rb EQ :=
  match goal with
  | |- context [Z_to_bv 64 (?E0 mod 65536)] =>
      let E := constr:(E0 mod 65536) in
      lazymatch E with context [a] => idtac end;
      lazymatch E with context [b] => idtac end;
      first [ assert (EQ : E = (a + 256 * b) mod 16385) by exact (mod16385_clang a b Ra Rb)
            | idtac "a0_mod16385: mod16385_clang did not match, 65536 cases";
              let f := eval pattern a, b in E in
              lazymatch f with
              | ?g _ _ =>
                  pose proof (two_bytes_mod16385 g ltac:(vm_compute; reflexivity) a b Ra Rb) as EQ;
                  cbv beta in EQ
              end ]
  end.

(** (11-15 Both/DUA/Sp/ShadowKitA.v:25 le1_Z, RULING    , as          's AU_A17_walk.v l.49-55) the low byte of a 64-bit literal *)
Lemma le1_Z : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

(** the poisoned shadow byte of [li a0,-8 ; sb a0,k(s7)], whatever closed form the kit left (         's AU_A17_walk.v l.58-62) *)
Ltac shadow_f8 :=
  lazymatch goal with
  | H : rw_cells _ _ ?A [C1 ?b] |- rw_cells _ _ ?A [C1 (Z_to_bv 8 (-8))] =>
      replace (Z_to_bv 8 (-8)) with b; [exact H| apply bv_eq; vm_compute; reflexivity]
  end.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA SB : Z).

  (** [au2_s0]: +0x1144 .. the stage_bytes call: unpoison SB+8 / SB+12, the two NULL tests (sc_in, sc_out through their
      pointer slots), s4 = 2, s9 = &dlen, a0 = V, a2 = 8192, a3 = K_ZBUF *)
  Lemma au2_s0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SCI SCO sin sout DL : Z) (b8 b12 : byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SP -> SP + 448 <= 2^64 -> 0 <= SB -> SB + 13 <= 2^64 -> 0 <= SCI -> SCI + 1200 <= 2^64 -> 0 <= SCO -> SCO + 1224 <= 2^64 ->
    0 <= sin < 2^64 -> 0 <= sout < 2^64 -> 0 <= DL < 2^64 -> 0 <= vA < 2^64 ->
    (SB + 13 <= SP \/ SP + 448 <= SB + 8) -> (SB + 13 <= SCI + 1192 \/ SCI + 1200 <= SB + 8) -> (SB + 13 <= SCO + 1216 \/ SCO + 1224 <= SB + 8) ->
    mem_inv psegs m ->
    rw_cells psegs m (SB + 8) [C1 b8] -> rw_cells psegs m (SB + 12) [C1 b12] ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz sin)] ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz sout)] ->
    rw_cells psegs m (SP + 176) [C8 (wz DL)] ->
    LibA.ExecF.rng RNG (SB + 8) 1 -> LibA.ExecF.rng RNG (SB + 12) 1 -> LibA.ExecF.rng RNG (SP + 440) 8 -> LibA.ExecF.rng RNG (SCI + 1192) 8 ->
    LibA.ExecF.rng RNG (SP + 424) 8 -> LibA.ExecF.rng RNG (SCO + 1216) 8 -> LibA.ExecF.rng RNG (SP + 176) 8 ->
    (* a scratch buffer is NULL: skip (s4 = 2) *)
    (forall m' (y10 y11 y25 : word), (sin = 0 \/ sout = 0) ->
       munch [(SB + 8, SB + 9); (SB + 12, SB + 13)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 8) [C1 (Z_to_bv 8 0)] -> rw_cells psegs m' (SB + 12) [C1 (Z_to_bv 8 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) y10 y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz 2) x21 x22 (wz SB) x24 y25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU_UU_SKIP) fc None m' (seg_rom psegs))) ->
    (* both live: at stage_bytes's entry *)
    (forall m', sin <> 0 -> sout <> 0 ->
       munch [(SB + 8, SB + 9); (SB + 12, SB + 13)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 8) [C1 (Z_to_bv 8 0)] -> rw_cells psegs m' (SB + 12) [C1 (Z_to_bv 8 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_UU_RET_STAGE) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz sin) (wz 8192) (wz 2)
                                 x14 x15 x16 x17 x18 x19 (wz 2) x21 x22 (wz SB) x24 (wz DL) (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_stage_bytes) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB SB0 SBB CI0 CIB CO0 COB SIR SOR DLR VR D1 D2 D3 MI C8 C12 S440 SIN S424 SOUT S176
           R8 R12 R440 RSIN R424 RSOUT R176 KS KC.
    unfold AU_UU_ENTRY, AU_UU_SKIP, AU_UU_RET_STAGE in *.
    pose proof (munch_refl [(SB + 8, SB + 9); (SB + 12, SB + 13)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sb zero,8(s7) ; sb zero,12(s7) ; ld a0,440(s1) ; ld a1,1192(a0) ; li s4,2 ; bnez a1 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec sin 0) as [Z0|NZ0].
    - subst sin. brF_f B0. try clear B0. (* j +0x2b3c *) zstep.
      eapply KS; [left; reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption].
    - brF_t B0. try clear B0.
      (* ld a0,424(s1) ; ld a0,1216(a0) ; ld s9,176(s1) ; bnez a0 *)
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec sout 0) as [Z1|NZ1].
      + subst sout. brF_f B1. try clear B1. (* j +0x2b3c *) zstep.
        eapply KS; [right; reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption].
      + brF_t B1. try clear B1.
        (* lui a2,2 ; li a3,2 ; mv a0,s10 ; jal stage_bytes *)
        zstep. zstep. zstep. zstep.
        eapply KC; [exact NZ0| exact NZ1| eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** [au2_s1a]: +0x1184 back from stage_bytes (a0 = n): s2 = n ; a0 = V ; jal dsl_u8 *)
  Lemma au2_s1a : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (n : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_UU_RET_U8A) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              (wz n) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz n) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_RET_STAGE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU_UU_RET_STAGE, AU_UU_RET_U8A in *.
    (* mv s2,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au2_s1b]: +0x1190 back from the first dsl_u8 (a0 = lo): s3 = lo ; a0 = V ; jal dsl_u8 *)
  Lemma au2_s1b : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (lo : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_UU_RET_U8B) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz lo) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz lo) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_RET_U8A) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU_UU_RET_U8A, AU_UU_RET_U8B in *.
    (* mv s3,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au2_s1c]: +0x119c back from the second dsl_u8 (a0 = hi, s3 = lo): the u16 mod 16385 (clang's form, mod16385_clang) ;
      dlen := it at DL (= slot 176(s1), in s9) ; s5 = slot 56(s1) = SL ; slen := n at SL ; a0 = V ; jal dsl_flag *)
  Lemma au2_s1c : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (n a b DL SL : Z) (w1 w2 : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x27 x28 x29 x30 x31 : word),
    0 <= a < 256 -> 0 <= b < 256 -> 0 <= n < 2^64 -> 0 <= SP -> SP + 64 <= 2^64 -> 0 <= DL -> DL + 8 <= 2^64 -> 0 <= SL -> SL + 8 <= 2^64 ->
    (DL + 8 <= SL \/ SL + 8 <= DL) -> (DL + 8 <= SP + 56 \/ SP + 64 <= DL) -> (SL + 8 <= SP + 56 \/ SP + 64 <= SL) ->
    mem_inv psegs m ->
    rw_cells psegs m DL [C8 w1] -> rw_cells psegs m (SP + 56) [C8 (wz SL)] -> rw_cells psegs m SL [C8 w2] ->
    LibA.ExecF.rng RNG DL 8 -> LibA.ExecF.rng RNG (SP + 56) 8 -> LibA.ExecF.rng RNG SL 8 ->
    (forall (m' : mem) (z11 z12 : word),
       munch [(DL, DL + 8); (SL, SL + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' DL [C8 (wz ((a + 256 * b) mod 16385))] -> rw_cells psegs m' SL [C8 (wz n)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_UU_RET_FLAG) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) z11 z12 x13 x14 x15 x16 x17
                                 (wz n) (wz a) x20 (wz SL) x22 (wz SB) x24 (wz DL) (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz b) x11 x12 x13 x14 x15 x16 x17
                              (wz n) (wz a) x20 x21 x22 (wz SB) x24 (wz DL) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_RET_U8B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros Ra Rb NR SP0 SPB DL0 DLB SL0 SLB D1 D2 D3 MI CDL CS56 CSL RDL RS56 RSL K.
    unfold AU_UU_RET_U8B, AU_UU_RET_FLAG in *.
    pose proof (munch_refl [(DL, DL + 8); (SL, SL + 8)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* slliw ; lui ; or ; addiw ; mul ; srliw ; srli ; slli ; or ; subw ; slli ; srli *)
    do 6 zstep.
    do 6 zstep.
    a0_mod16385 a b Ra Rb EQ.
    (* sd a0,0(s9) ; ld s5,56(s1) ; sd s2,0(s5) ; mv a0,s10 ; jal dsl_flag *)
    zstep. zstep. zstep. zstep. zstep.
    rewrite EQ in *. clear EQ.
    eapply K; eassumption.
  Qed.

  (** [au2_s1d]: +0x11e0 back from dsl_flag (a0 = two, 0 or 1): a1 = sc_out, a2 = sc_in (through their slots), s4 = two ;
      two = 0: j +0x2ab8 ; a0 = sc_out ; a1 = s9 (&dlen) ; a3 = s2 (n) ; jal uncompress ;
      two = 1: a0 = sc_out ; a1 = s9 ; a3 = s5 (&slen) ; jal uncompress2 *)
  Lemma au2_s1d : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (tw SCI SCO sin sout : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    (tw = 0 \/ tw = 1) -> 0 <= SP -> SP + 448 <= 2^64 -> 0 <= SCI -> SCI + 1200 <= 2^64 -> 0 <= SCO -> SCO + 1224 <= 2^64 ->
    0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz sin)] ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz sout)] ->
    LibA.ExecF.rng RNG (SP + 440) 8 -> LibA.ExecF.rng RNG (SCI + 1192) 8 -> LibA.ExecF.rng RNG (SP + 424) 8 -> LibA.ExecF.rng RNG (SCO + 1216) 8 ->
    (tw = 0 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_UU_RET_UNC) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz sout) x25 (wz sin) x18 x14 x15 x16 x17
                                 x18 x19 (wz tw) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_uncompress) fc None m (seg_rom psegs))) ->
    (tw = 1 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_UU_RET_UNC2) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz sout) x25 (wz sin) x21 x14 x15 x16 x17
                                 x18 x19 (wz tw) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_uncompress2) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz tw) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_RET_FLAG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros TW SP0 SPB CI0 CIB CO0 COB SIR SOR MI S440 SIN S424 SOUT R440 RSIN R424 RSOUT K0 K1.
    unfold AU_UU_RET_FLAG, AU_UU_RET_UNC, AU_UU_RET_UNC2 in *.
    (* ld a1,424(s1) ; ld a1,1216(a1) ; ld a2,440(s1) ; ld a2,1192(a2) ; mv s4,a0 ; bnez a0 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct TW as [T0|T1].
    - subst tw. brF_f B0. try clear B0.
      (* j +0x2ab8 ; mv a0,a1 ; mv a1,s9 ; mv a3,s2 ; jal uncompress *)
      zstep. zstep. zstep. zstep. zstep. exact (K0 eq_refl).
    - subst tw. brF_t B0. try clear B0.
      (* mv a0,a1 ; mv a1,s9 ; mv a3,s5 ; jal uncompress2 *)
      zstep. zstep. zstep. zstep. exact (K1 eq_refl).
  Qed.

  (** [au2_s2r]: +0x120c back from uncompress2: j +0x2ac8 *)
  Lemma au2_s2r : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_UU_RET_UNC) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_UU_RET_UNC2) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold AU_UU_RET_UNC2, AU_UU_RET_UNC in *. zstep. exact K. Qed.

  (** [au2_s2]: +0x2ac8 back from either call (a0 = rc): s3 = rc ; a4 = slen' (0(s5)) ; a1 = the fmt ; a0 = V ; a2 = s4 (two) ;
      a3 = s2 (n) ; a5 = rc ; jal dsl_note *)
  Lemma au2_s2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SL sl : Z) (rc two n : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SL -> SL + 8 <= 2^64 -> 0 <= sl < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m SL [C8 (wz sl)] -> LibA.ExecF.rng RNG SL 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_UU_RET_NOTE) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU_UU_FMT) two n (wz sl) rc x16 x17
                              n rc two (wz SL) x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) rc x11 x12 x13 x14 x15 x16 x17
                              n x19 two (wz SL) x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_RET_UNC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SL0 SLB SLR MI CSL RSL K. unfold AU_UU_RET_UNC, AU_UU_RET_NOTE, AU_UU_FMT in *.
    (* mv s3,a0 ; ld a4,0(s5) ; auipc a0 ; addi a1 ; mv a0,s10 ; mv a2,s4 ; mv a3,s2 ; mv a5,s3 ; jal dsl_note *)
    do 9 zstep. exact K.
  Qed.

  (** [au2_s3]: +0x2aec back from the note: s9 = &dlen (slot 176(s1)) ; rc <> 0 or dlen' > 16384: +0x2b34 ;
      else s2 = sc_out's slot, a3 = sc_out, a1 = "  out", a0 = V, a2 = 0 ; jal dsl_report *)
  Lemma au2_s3 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcz DL dl SCO sout : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= SP -> SP + 432 <= 2^64 -> 0 <= DL -> DL + 8 <= 2^64 -> 0 <= dl < 2^31 ->
    0 <= SCO -> SCO + 1224 <= 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 176) [C8 (wz DL)] -> rw_cells psegs m DL [C8 (wz dl)] ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz sout)] ->
    LibA.ExecF.rng RNG (SP + 176) 8 -> LibA.ExecF.rng RNG DL 8 -> LibA.ExecF.rng RNG (SP + 424) 8 -> LibA.ExecF.rng RNG (SCO + 1216) 8 ->
    (~ (rcz = 0 /\ dl <= 16384) ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (if rcz =? 0 then 16384 else bv_unsigned x10))
                                 x11 x12 x13 (wz (if rcz =? 0 then dl else bv_unsigned x14)) x15 x16 x17
                                 x18 (wz rcz) x20 x21 x22 (wz SB) x24 (wz DL) (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU_UU_TAIL) fc None m (seg_rom psegs))) ->
    (rcz = 0 -> dl <= 16384 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_UU_RET_REP) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU_UU_OUT) (wz 0) (wz sout) (wz dl)
                                 x15 x16 x17 (wz SCO) (wz rcz) x20 x21 x22 (wz SB) x24 (wz DL) (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz rcz) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC SP0 SPB DL0 DLB DLR CO0 COB SOR MI S176 CDL S424 SOUT R176 RDL R424 RSOUT KF KR.
    unfold AU_UU_RET_NOTE, AU_UU_RET_REP, AU_UU_TAIL, AU_UU_OUT in *.
    (* ld s9,176(s1) ; bnez s3 *)
    zstep. zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_f B0. try clear B0.
      (* ld a4,0(s9) ; lui a0,4 ; bltu a0,a4 *)
      zstep. zstep. zstep.
      destruct (Z.lt_ge_cases 16384 dl) as [GT|LE].
      + brF_t B1. try clear B1. cbn [Z.eqb] in KF. apply KF. lia.
      + brF_f B1. try clear B1.
        (* ld s2,424(s1) ; ld a3,1216(s2) ; auipc a0 ; addi a1 ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
        do 7 zstep. apply KR; [reflexivity| exact LE].
    - brF_t B0. try clear B0.
      replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
      try rewrite !MState.Z_to_bv_bv_unsigned in KF.
      apply KF. lia.
  Qed.

  (** [au2_s4]: +0x2b1c back from the report: a2 = sc_out (s2 = its slot) ; a3 = dlen' (through slot 176(s1)) ; a1 = K_RAW ;
      a0 = V ; jal keep (keep returns to +0x2b34) *)
  Lemma au2_s4 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (DL dl SCO sout : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SP -> SP + 184 <= 2^64 -> 0 <= DL -> DL + 8 <= 2^64 -> 0 <= dl < 2^31 -> 0 <= SCO -> SCO + 1224 <= 2^64 -> 0 <= sout < 2^64 ->
    mem_inv psegs m ->
    rw_cells psegs m (SP + 176) [C8 (wz DL)] -> rw_cells psegs m DL [C8 (wz dl)] -> rw_cells psegs m (SCO + 1216) [C8 (wz sout)] ->
    LibA.ExecF.rng RNG (SP + 176) 8 -> LibA.ExecF.rng RNG DL 8 -> LibA.ExecF.rng RNG (SCO + 1216) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_UU_TAIL) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz 1) (wz sout) (wz dl) x14 x15 x16 x17
                              (wz SCO) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_keep) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz SCO) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_RET_REP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB DL0 DLB DLR CO0 COB SOR MI S176 CDL SOUT R176 RDL RSOUT K.
    unfold AU_UU_RET_REP, AU_UU_TAIL in *.
    (* ld a2,1216(s2) ; ld a0,176(s1) ; ld a3,0(a0) ; li a1,1 ; mv a0,s10 ; jal keep *)
    do 6 zstep. exact K.
  Qed.

  (** [au2_x]: +0x2b3c (the snez's successor and both NULL tests' skip target): li a0,-8 ; sb a0,8(s7) ; sb a0,12(s7) (re-poison the
      two scoped locals: 0xf8, use-after-scope) ; j +0x35e4 (the accounting tail) *)
  Lemma au2_x : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b8 b12 : byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 13 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 8) [C1 b8] -> rw_cells psegs m (SB + 12) [C1 b12] ->
    LibA.ExecF.rng RNG (SB + 8) 1 -> LibA.ExecF.rng RNG (SB + 12) 1 ->
    (forall m', munch [(SB + 8, SB + 9); (SB + 12, SB + 13)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 8) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (SB + 12) [C1 (Z_to_bv 8 (-8))] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU_ACCT) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_SKIP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C8 C12 R8 R12 K. unfold AU_UU_SKIP, AU_ACCT in *.
    pose proof (munch_refl [(SB + 8, SB + 9); (SB + 12, SB + 13)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,8(s7) ; sb a0,12(s7) ; j +0x35e4 (         's recipe for a byte store of a negative word) *)
    zstep.
    zstep. rewrite le1_Z. mem_after_store.
    zstep. rewrite le1_Z. mem_after_store.
    zstep.
    eapply K; first [ eassumption | shadow_f8 ].
  Qed.

  (** [au2_s5]: +0x2b34 (keep's return, and the no-report branch): snez s4,s3 (the rc flag) ; ld s5,368(s1) ; then +0x2b3c *)
  Lemma au2_s5 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcz : Z) (w368 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= SP -> SP + 376 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 368) [C8 w368] -> LibA.ExecF.rng RNG (SP + 368) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz rcz) (wz (if rcz =? 0 then 0 else 1)) w368 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_SKIP) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz rcz) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_UU_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC SP0 SPB MI C368 R368 K. unfold AU_UU_TAIL, AU_UU_SKIP in *.
    (* snez s4,s3 *)
    zstep.
    lazymatch goal with |- context [Z.b2z (0 <? ?E)] =>
      replace (Z.b2z (0 <? E)) with (if rcz =? 0 then 0 else 1);
      [ (* ld s5,368(s1) *) zstep; exact K
      | destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|];
        assert (EE : E = rcz mod 18446744073709551616)
          by first [ reflexivity
                   | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity ];
        try rewrite EE;
        assert (L : rcz mod 18446744073709551616 <> 0)
          by (change 18446744073709551616 with (2^64); destruct (Z.lt_ge_cases rcz 0);
              [rewrite <- (Z.mod_add rcz 1 (2^64)) by lia; rewrite Z.mod_small by lia; lia | rewrite Z.mod_small by lia; lia]);
        pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as MB;
        replace (0 <? rcz mod 18446744073709551616) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity ]
    end.
  Qed.
End Seg.
