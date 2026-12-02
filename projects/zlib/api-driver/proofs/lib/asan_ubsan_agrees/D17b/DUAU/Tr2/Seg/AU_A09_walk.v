(*                      (             ,      reclaim       ;            ,     ,    ,    ): the MACHINE WALK of AU arm 9
   [def_prime] on the r2 ASan+UBSan pin (api r2         ,             api-driver.asan-ubsan 82286177, lps         ), in the
   footprint form (LibA.ExecF.evtF, DUA/Sp/FpKitA), between the calls. Tree path D17b/DUAU/Tr2/Seg/AU_A09_walk.v.
   ROUTE: my r2 UBSan arm-9 walk (D17b/DU/Tr2/Pf/U_A09_proof.v, pieces u_s0 .. u_s10, u_x) carried to the AU code by symbol plus
   offset, cut as          's AU_A11 walk (the same use-after-scope pattern: two arm locals of target_run's fake frame F
   unpoisoned, zeroed, used by deflatePending and re-poisoned). AU against UBSan: dsl_step is inlined in target_run with the loop
   file ArmStmtA.arm_regsA (s1 = the slot base S1, s7 = F's shadow SB = (F >> 3) + SHB, s10 = V); hn at S1 + 504 (A_SCR4);
   &pending360.i = F + 176 and &pbits.i = F + 192 come from the slots S1 + 184 / S1 + 192 (ASpFrame ta_pend360 / ta_pbits), their
   shadow bytes are SB + 22 / SB + 24 (4 = addressable, 0xf8 = out of scope); the op k is parked in s9 and handed back in s6 at
   +0x3438; s5 is reloaded from the slot S1 + 368 (F + 160) before the accounting tail (+0x35e4, sites/au/acct_tailK_r2's
   A_TAIL_CLAMP). No ASan check and no UBSan trap on this arm's own code (         ub 0, asan 0, shadow sb 4).
   r2 code (symbol + offset, dis/target_run.au.dis):
     au9_s0   +0xe6c  mv s9,s6 ; sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def (ra +0xe80)
     au9_s1   +0xe80  mv s2,a0 ; mv a0,s10 ; jal dsl_u8 (ra +0xe8c)
     au9_s2   +0xe8c  mv s3,a0 ; mv a0,s10 ; jal dsl_u8 (ra +0xe98)
     au9_s3   +0xe98  mv s6,a0 ; mv a0,s10 ; jal dsl_u8 (ra +0xea4)
     au9_s4   +0xea4  mv s5,a0 ; li a0,4 ; sb a0,22(s7) ; ld s8,184(s1) ; sw zero,0(s8) ; sb a0,24(s7) ; ld a2,192(s1) ;
                      sw zero,0(a2) ; li s4,2 ; beqz s2 -> +0xf9c | mv a0,s2 ; mv a1,s8 ; jal deflatePending (ra +0xed8)
     au9_s5   +0xed8  lbu a0,505(s1) ; and a0,a0,1 ; bnez a0 -> +0xeec ; lw a0,0(s8) ; beqz a0 -> +0xf1c (the join) ;
                      +0xeec mv a0,s2 ; jal deflateReset (ra +0xef4)
     au9_s6   +0xef4  li s8,1 ; bnez a0 -> +0xfa0 ; ld a0,504(s1) ; and a4,a0,-257 ; li a1,3 ; mv a0,s10 ; mv a2,s2 ; mv a3,s2 ;
                      jal dsl_hset (ra +0xf18)
     au9_s7h  +0xf18  ld s8,184(s1) ; falls into the join +0xf1c
     au9_s7   +0xf1c  bits = s3 mod 18 (clang's 57 >> 10, subw, zext.b) ; value = s5 << 8 | s6 ; pend := 0 ; pbits := 0 ;
                      deflatePrime(s, bits, value) (ra +0xf60)
     au9_s8   +0xf60  mv s5,a0 ; deflatePending(s, &pend, &pbits) (ra +0xf74)
     au9_s9   +0xf74  lw a5 ; lw a6 ; a1 = .str.51 "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d\n" ; dsl_note (ra +0xf98)
     au9_s10  +0xf98  snez s4,s5 ; li s8,1 ; falls into +0xfa0
     au9_xn   +0xf9c  li s8,1 (want_def gave NULL; s4 = 2) ; falls into +0xfa0
     au9_x    +0xfa0  li a0,-8 ; sb a0,22(s7) ; sb a0,24(s7) ; j +0x3434 ; ld s5,368(s1) ; mv s6,s9 ; j +0x35e4 (the tail)
   Format string by name: auipc at target_run+0xf7c, add -1592 = AddrAU.d___str__51 (                             ).
   EDITION 2 (                 , supersedes             , placed by l0bu): the slot area's bound is S1 + 536 (amem_rng S1 536,
   S1 + 536 <= 2^47, and FB + 1568 <= S1 \/ S1 + 536 <= FB) where edition 1 said 640: ArmStmtA.arm_stmtA gives the arm the real
   frame's slot area [s1, s1 + 536) only, and every access here lies inside it. No other change. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** r2 ASan+UBSan code points of arm 9 (symbol + offset)               *)
(* ===================================================================== *)
Definition AU9_ENTRY     : Z := (addr! (AddrAU.f_target_run + 0xe6c)).   (** = ArmStmtA.A_ARM_ENTRY 9 *)
Definition AU9_RET_WD    : Z := (addr! (AddrAU.f_target_run + 0xe80)).   (** ra of jal want_def *)
Definition AU9_RET_U1    : Z := (addr! (AddrAU.f_target_run + 0xe8c)).   (** ra of the first jal dsl_u8 *)
Definition AU9_RET_U2    : Z := (addr! (AddrAU.f_target_run + 0xe98)).
Definition AU9_RET_U3    : Z := (addr! (AddrAU.f_target_run + 0xea4)).
Definition AU9_RET_PEND  : Z := (addr! (AddrAU.f_target_run + 0xed8)).   (** ra of the first jal deflatePending *)
Definition AU9_RET_RESET : Z := (addr! (AddrAU.f_target_run + 0xef4)).   (** ra of jal deflateReset *)
Definition AU9_RET_HSET  : Z := (addr! (AddrAU.f_target_run + 0xf18)).   (** ra of jal dsl_hset *)
Definition AU9_JOIN      : Z := (addr! (AddrAU.f_target_run + 0xf1c)).   (** the join (bits, value, the prime call) *)
Definition AU9_RET_PRIME : Z := (addr! (AddrAU.f_target_run + 0xf60)).   (** ra of jal deflatePrime *)
Definition AU9_RET_PEND2 : Z := (addr! (AddrAU.f_target_run + 0xf74)).   (** ra of the second jal deflatePending *)
Definition AU9_RET_NOTE  : Z := (addr! (AddrAU.f_target_run + 0xf98)).   (** ra of jal dsl_note *)
Definition AU9_XNULL     : Z := (addr! (AddrAU.f_target_run + 0xf9c)).   (** li s8,1 (want_def gave NULL) *)
Definition AU9_XPOIS     : Z := (addr! (AddrAU.f_target_run + 0xfa0)).   (** re-poison pend / pbits ; then the tail *)
Definition AU9_ACCT      : Z := (addr! (AddrAU.f_target_run + 0x35e4)).  (** = acct_tailK_r2.A_TAIL_CLAMP *)
Definition AU9_FMT       : Z := AddrAU.d___str__51.                       (** "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d\n" *)

(** diagnostic only (fails): the register file and pc of an evtF goal *)
Ltac au9_probe tag :=
  idtac "AU9-PROBE"; idtac tag;
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end;
  fail 1.

(* ===================================================================== *)
(** ** small facts (     restated here under the names of their sources)  *)
(* ===================================================================== *)
(** a byte store's list (          AU_A11_walk.le1_Z) *)
Lemma le1_Z : forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

(** the shadow byte k of the 8-aligned fake frame F lies apart from any client range (          AU_A11_walk.sh_apartA) *)
Lemma sh_apartA : forall FB A n k, amem_rng FB 1568 -> FB mod 8 = 0 -> amem_rng A n -> 0 <= k < 196 ->
  Z.shiftr FB 3 + SHB + k + 1 <= A \/ A + n <= Z.shiftr FB 3 + SHB + k.
Proof.
  intros FB A n k HF H8 HA Hk.
  assert (E : shadow_of (FB + 8 * k) = Z.shiftr FB 3 + SHB + k).
  { unfold shadow_of. rewrite shr3_add by (unfold amem_rng, HIGHMEM_LO, SHB in HF; lia). lia. }
  rewrite <- E. apply (shadow_apart_or FB 1568 A n); [exact HF| exact HA| lia].
Qed.

(** [lbu 505(s1) ; andi 1] of the u64 hn: bit 8 (DEF_USED) (my U_A09_proof.bit8_byte1P / lbu1_le8U / bit8_byte1U) *)
Lemma bit8_byte1P : forall h, 0 <= h ->
  Z.land (bv_unsigned (Z_to_bv 8 (Z.shiftr h 8))) 1 = (if Z.land h 256 =? 0 then 0 else 1).
Proof.
  intros h Hh. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. change (2^1) with 2.
  rewrite (Z.mod_mod_divide (Z.shiftr h 8) 256 2) by (exists 128; reflexivity).
  rewrite Z.shiftr_div_pow2 by lia. rewrite <- (Z.testbit_spec' h 8) by lia.
  destruct (Z.testbit h 8) eqn:T; cbn [Z.b2z].
  - replace (Z.land h 256 =? 0) with false; [reflexivity|]. symmetry. apply Z.eqb_neq. intros E.
    assert (X : Z.testbit (Z.land h 256) 8 = true) by (rewrite Z.land_spec, T; reflexivity). rewrite E in X. discriminate X.
  - replace (Z.land h 256 =? 0) with true; [reflexivity|]. symmetry. apply Z.eqb_eq. apply Z.bits_inj'. intros n Hn.
    rewrite Z.land_spec, Z.bits_0. change 256 with (2^8). rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 8 n) as [<-|NE]; [rewrite T; reflexivity| apply andb_false_r].
Qed.
Lemma lbu1_le8A : forall h, 0 <= h < 2^64 ->
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (Z_to_bv 64 h)))))))
  = bv_unsigned (Z_to_bv 8 (Z.shiftr h 8)).
Proof.
  intros h Hh. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8, word_to_le_bytes. rewrite (unsigned_lit h) by lia.
  cbn [Z_to_le_bytes skipn firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  apply Z.mod_small. pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 (Z.shiftr h 8))) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.
Lemma bit8_byte1A : forall h, 0 <= h < 2^64 ->
  Z.land (bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (Z_to_bv 64 h)))))))) 1
  = (if Z.land h 256 =? 0 then 0 else 1).
Proof. intros h Hh. rewrite (lbu1_le8A h Hh). apply bit8_byte1P. lia. Qed.

(** [lw ; beqz] of a u32 cell: zero exactly when the value is (my U_A09_proof.sx32_eqb0P) *)
Lemma sx32_eqb0A : forall p, 0 <= p < 2^32 ->
  bv_eqb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0) = bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0).
Proof.
  intros p Hp. destruct (Z.eq_dec p 0) as [->|NZ]; [rewrite (sx32_small 0) by lia; reflexivity|].
  assert (F1 : bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0) = false).
  { destruct (bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
    rewrite !unsigned_lit in E by lia. lia. }
  rewrite F1. clear F1. destruct (bv_eqb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0)) eqn:E; [|reflexivity].
  apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 in E. rewrite (unsigned_lit 0) in E by lia. rewrite !Z_to_bv_unsigned in E.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in E. change (2 ^ Z.of_N 32) with 4294967296 in E.
  change (2 ^ Z.of_N 64) with 18446744073709551616 in E. change (Z.div 4294967296 2) with 2147483648 in E.
  Z.div_mod_to_equations. lia.
Qed.

(** dsl.c's [hn & ~(size_t)DEF_USED] as the stepper leaves it ([and a4,a0,-257];           AU_A08_walkA.land_not256A) *)
Lemma land_not256A : forall h, 0 <= h < 2^64 -> Z.land h 18446744073709551359 = Z.land h (Z.lnot 256).
Proof.
  intros h Hh. assert (E : 18446744073709551359 = Z.land (Z.ones 64) (Z.lnot 256)) by reflexivity.
  rewrite E, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

(** the join's [bits = byte mod 18] (clang's reciprocal 57 >> 10, subw, zext.b): by the 256 cases (my U_A09_proof.mod18_u) *)
Lemma mod18_A : forall b0, 0 <= b0 < 256 ->
  Z.land (bv_swrap 32 (b0 - (Z.shiftr ((Z.land b0 255 * 57) mod 18446744073709551616) 10 * 18) mod 18446744073709551616)
            mod 18446744073709551616) 255 = b0 mod 18.
Proof.
  intros b0 H.
  pose proof (byte_cases (fun b => Z.land (bv_swrap 32 (b - (Z.shiftr ((Z.land b 255 * 57) mod 18446744073709551616) 10 * 18)
                                                         mod 18446744073709551616) mod 18446744073709551616) 255 =? b mod 18)
                ltac:(vm_compute; reflexivity) b0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

(* ===================================================================== *)
(** ** the pieces                                                        *)
(* ===================================================================== *)
Section Seg9.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables (SP S1 vA FB : Z).
  Let SB : Z := Z.shiftr FB 3 + SHB.

  (** [au9_s0] entry +0xe6c: mv s9,s6 ; sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def *)
  Lemma au9_s0 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (j8 : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> rw_cells psegs m (S1 + 504) [CB 8 j8] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 504) 8 ->
    (forall m', munch [(S1 + 504, S1 + 512)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 504) [C8 (wz 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR (wz AU9_RET_WD) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 504)) x12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x22 (wz vA) x27 x28 x29 x30 x31)
             FR (wz AddrAU.f_want_def) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH MI CL RF K. unfold AU9_ENTRY, AU9_RET_WD in *.
    pose proof (munch_refl [(S1 + 504, S1 + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv s9,s6 ; sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep. zstep.
    first [ eapply K; eassumption | au9_probe 0 ].
  Qed.

  (** [au9_s1] back from want_def (a0 = the stream word pv): mv s2,a0 ; mv a0,s10 ; jal dsl_u8 *)
  Lemma au9_s1 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR (wz AU9_RET_U1) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x11 x12 x13 x14 x15 x16 x17
               (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_RET_WD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU9_RET_WD, AU9_RET_U1 in *.
    zstep. zstep. zstep. first [ exact K | au9_probe 1 ].
  Qed.

  (** [au9_s2] back from the first dsl_u8 (a0 = the bits byte): mv s3,a0 ; mv a0,s10 ; jal dsl_u8 *)
  Lemma au9_s2 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR (wz AU9_RET_U2) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x11 x12 x13 x14 x15 x16 x17
               x18 x10 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_RET_U1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU9_RET_U1, AU9_RET_U2 in *.
    zstep. zstep. zstep. first [ exact K | au9_probe 2 ].
  Qed.

  (** [au9_s3] back from the second dsl_u8 (a0 = the value's low byte): mv s6,a0 ; mv a0,s10 ; jal dsl_u8 *)
  Lemma au9_s3 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR (wz AU9_RET_U3) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x10 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_RET_U2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU9_RET_U2, AU9_RET_U3 in *.
    zstep. zstep. zstep. first [ exact K | au9_probe 3 ].
  Qed.

  (** [au9_s4] back from the third dsl_u8 (a0 = the value's high byte): mv s5,a0 ; li a0,4 ; sb a0,22(s7) ; ld s8,184(s1) ;
      sw zero,0(s8) ; sb a0,24(s7) ; ld a2,192(s1) ; sw zero,0(a2) ; li s4,2 ; beqz s2 -> +0xf9c | mv a0,s2 ; mv a1,s8 ;
      jal deflatePending *)
  Lemma au9_s4 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv : Z)
      (b2w : word) (b22 b24 : byte) (j1 j2 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 1568 -> FB mod 8 = 0 -> amem_rng S1 536 -> (FB + 1568 <= S1 \/ S1 + 536 <= FB) ->
    0 <= pv < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    rw_cells psegs m (S1 + 184) [C8 (wz (FB + 176)); C8 (wz (FB + 192))] ->
    rw_cells psegs m (SB + 22) [C1 b22] -> rw_cells psegs m (SB + 24) [C1 b24] ->
    rw_cells psegs m (FB + 176) [CB 4 j1] -> rw_cells psegs m (FB + 192) [CB 4 j2] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 184) 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SB + 22) 3 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 176) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 192) 4 ->
    (forall m', pv = 0 ->
       munch [(SB + 22, SB + 23); (FB + 176, FB + 180); (SB + 24, SB + 25); (FB + 192, FB + 196)] m m' ->
       wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       rw_cells psegs m' (SB + 22) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (SB + 24) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' (FB + 176) [C4 (wz 0)] -> rw_cells psegs m' (FB + 192) [C4 (wz 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz 4) x11 (wz (FB + 192)) x13 x14 x15 x16 x17
                  (wz pv) x19 (wz 2) b2w x22 (wz SB) (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
             FR (wz AU9_XNULL) fc None m' (seg_rom psegs))) ->
    (forall m', pv <> 0 ->
       munch [(SB + 22, SB + 23); (FB + 176, FB + 180); (SB + 24, SB + 25); (FB + 192, FB + 196)] m m' ->
       wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       rw_cells psegs m' (SB + 22) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (SB + 24) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' (FB + 176) [C4 (wz 0)] -> rw_cells psegs m' (FB + 192) [C4 (wz 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR (wz AU9_RET_PEND) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz (FB + 176)) (wz (FB + 192)) x13 x14 x15 x16 x17
                  (wz pv) x19 (wz 2) b2w x22 (wz SB) (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
             FR (wz AddrAU.f_deflatePending) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) b2w x11 x12 x13 x14 x15 x16 x17
               (wz pv) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_RET_U3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AF F8 AS1 FS PVR MI CS C22 C24 CP CB R184 R22 RP RB KS KC.
    unfold AU9_RET_U3, AU9_XNULL, AU9_RET_PEND in *.
    (* the shadow bytes 22 .. 24 of F lie apart from the slots and from F's two words *)
    pose proof (sh_apartA FB S1 536 22 AF F8 AS1 ltac:(lia)) as P22. pose proof (sh_apartA FB S1 536 24 AF F8 AS1 ltac:(lia)) as P24.
    pose proof (sh_apartA FB FB 1568 22 AF F8 AF ltac:(lia)) as Q22. pose proof (sh_apartA FB FB 1568 24 AF F8 AF ltac:(lia)) as Q24.
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    assert (AS1' := AS1). assert (AF' := AF). unfold amem_rng in AS1', AF'.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 22, Z.shiftr FB 3 + SHB + 23); (FB + 176, FB + 180);
                            (Z.shiftr FB 3 + SHB + 24, Z.shiftr FB 3 + SHB + 25); (FB + 192, FB + 196)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* mv s5,a0 ; li a0,4 ; sb a0,22(s7) *)
    zstep. zstep. zstep. rewrite ?le1_Z. try mem_after_store.
    (* ld s8,184(s1) ; sw zero,0(s8) ; sb a0,24(s7) *)
    zstep. zstep. zstep. rewrite ?le1_Z. try mem_after_store.
    (* ld a2,192(s1) ; sw zero,0(a2) ; li s4,2 ; beqz s2 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_t B2. try clear B2.
      first [ eapply KS; [reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption]
            | au9_probe 40 ].
    - brF_f B2. try clear B2.
      (* mv a0,s2 ; mv a1,s8 ; jal deflatePending *)
      zstep. zstep. zstep.
      first [ eapply KC; [exact P1| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption]
            | au9_probe 41 ].
  Qed.

  (** [au9_s5] back from deflatePending (a0 = rc, unused): lbu a0,505(s1) ; and a0,a0,1 ; bnez a0 -> +0xeec ; lw a0,0(s8) ;
      beqz a0 -> the join +0xf1c ; +0xeec: mv a0,s2 ; jal deflateReset. (hn & DEF_USED) != 0 || pend != 0 -> the reset *)
  Lemma au9_s5 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv hnv pend : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 -> 0 <= FB -> FB + 1568 <= 2 ^ 47 -> 0 <= hnv < 2 ^ 64 -> 0 <= pend < 2 ^ 32 ->
    rw_cells psegs m (S1 + 504) [CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (wz hnv))] ->
    rw_cells psegs m (FB + 176) [C4 (wz pend)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 504) 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 176) 4 ->
    ((negb (Z.land hnv 256 =? 0) || negb (pend =? 0))%bool = true ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR (wz AU9_RET_RESET) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                  (wz pv) x19 x20 x21 x22 (wz SB) (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
             FR (wz AddrAU.f_deflateReset) fc None m (seg_rom psegs))) ->
    ((negb (Z.land hnv 256 =? 0) || negb (pend =? 0))%bool = false -> forall y10 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                  (wz pv) x19 x20 x21 x22 (wz SB) (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
             FR (wz AU9_JOIN) fc None m (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               (wz pv) x19 x20 x21 x22 (wz SB) (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_RET_PEND) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH F0 FH HNR PDR C504 CP R504 RP KR KJ.
    unfold AU9_RET_PEND, AU9_RET_RESET, AU9_JOIN in *.
    (* lbu a0,505(s1) ; and a0,a0,1 ; bnez a0 *)
    zstep. zstep. zstep.
    rewrite ?(bit8_byte1A hnv) by lia.
    destruct (Z.eqb_spec (Z.land hnv 256) 0) as [U0|U1].
    - (* DEF_USED clear: lw a0,0(s8) ; beqz a0 *)
      brF_f B0. try clear B0.
      zstep. zstep. rewrite ?(sx32_eqb0A pend) by lia.
      destruct (Z.eq_dec pend 0) as [P0|P1].
      + (* pend = 0: the join, no reset *)
        subst pend. brF_t B1. try clear B1.
        first [ eapply KJ; rewrite ?U0; reflexivity | au9_probe 50 ].
      + (* pend != 0: +0xeec mv a0,s2 ; jal deflateReset *)
        brF_f B1. try clear B1. zstep. zstep.
        first [ eapply KR; rewrite (proj2 (Z.eqb_neq _ _) P1), orb_true_r; reflexivity | au9_probe 51 ].
    - (* DEF_USED set: +0xeec mv a0,s2 ; jal deflateReset *)
      brF_t B0. try clear B0.
      zstep. zstep.
      (* destruct (Z.eqb_spec ..) has already put [false] for the test into KR's premise *)
      first [ eapply KR; rewrite ?(proj2 (Z.eqb_neq _ _) U1); reflexivity | au9_probe 52 ].
  Qed.

  (** [au9_s6] back from deflateReset (a0 = rc, as a u64): li s8,1 ; bnez a0 -> +0xfa0 (the exit, s4 still 2) ;
      ld a0,504(s1) ; and a4,a0,-257 ; li a1,3 ; mv a0,s10 ; mv a2,s2 ; mv a3,s2 ; jal dsl_hset (ra +0xf18) *)
  Lemma au9_s6 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv rcv hnv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 -> 0 <= rcv < 2 ^ 64 -> 0 <= hnv < 2 ^ 64 ->
    rw_cells psegs m (S1 + 504) [C8 (wz hnv)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 504) 8 ->
    (rcv <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                  (wz pv) x19 x20 x21 x22 (wz SB) (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
             FR (wz AU9_XPOIS) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR (wz AU9_RET_HSET) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 3) (wz pv) (wz pv)
                  (wz (Z.land hnv (Z.lnot 256))) x15 x16 x17
                  (wz pv) x19 x20 x21 x22 (wz SB) (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
             FR (wz AddrAU.f_dsl_hset) fc None m (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
               (wz pv) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_RET_RESET) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH RR HR C504 R504 K1 K0.
    unfold AU9_RET_RESET, AU9_XPOIS, AU9_RET_HSET in *.
    (* li s8,1 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_f B. try clear B.
      (* ld a0,504(s1) ; and a4,a0,-257 ; li a1,3 ; mv a0,s10 ; mv a2,s2 ; mv a3,s2 ; jal dsl_hset *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite ?(land_not256A hnv HR).
      first [ exact (K0 eq_refl) | au9_probe 60 ].
    - brF_t B. try clear B.
      first [ exact (K1 R1) | au9_probe 61 ].
  Qed.

  (** [au9_s7h] back from dsl_hset: ld s8,184(s1) ; falls into the join +0xf1c *)
  Lemma au9_s7h : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 184) [C8 (wz (FB + 176))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 184) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_JOIN) fc None m (seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_RET_HSET) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C184 R184 K. unfold AU9_RET_HSET, AU9_JOIN in *.
    zstep. first [ exact K | au9_probe 70 ].
  Qed.

  (** [au9_s7] the join +0xf1c: zext.b a0,s3 ; li a1,57 ; mul a0,a0,a1 ; li a1,18 ; sllw a2,s5,8 ; sw zero,0(s8) ;
      or s4,a2,s6 ; srl a0,a0,10 ; mul a0,a0,a1 ; subw a0,s3,a0 ; zext.b s3,a0 ; ld s6,192(s1) ; sw zero,0(s6) ; mv a0,s2 ;
      mv a1,s3 ; mv a2,s4 ; jal deflatePrime (ra +0xf60): bits := b0 mod 18 ; value := b1 + 256 * b2 ; pend := 0 ; pbits := 0 *)
  Lemma au9_s7 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv b0 b1 b2 : Z)
      (w1 w2 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 1568 -> amem_rng S1 536 -> (FB + 1568 <= S1 \/ S1 + 536 <= FB) ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    rw_cells psegs m (FB + 176) [C4 w1] -> rw_cells psegs m (FB + 192) [C4 w2] ->
    rw_cells psegs m (S1 + 192) [C8 (wz (FB + 192))] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 176) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 192) 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 192) 8 ->
    (forall m', munch [(FB + 176, FB + 180); (FB + 192, FB + 196)] m m' -> wmono psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       rw_cells psegs m' (FB + 176) [C4 (wz 0)] -> rw_cells psegs m' (FB + 192) [C4 (wz 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR (wz AU9_RET_PRIME) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz (b0 mod 18)) (wz (b1 + 256 * b2)) x13 x14 x15 x16 x17
                  (wz pv) (wz (b0 mod 18)) (wz (b1 + 256 * b2)) (wz b2) (wz (FB + 192)) (wz SB) (wz (FB + 176)) x25 (wz vA)
                  x27 x28 x29 x30 x31)
             FR (wz AddrAU.f_deflatePrime) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               (wz pv) (wz b0) x20 (wz b2) (wz b1) (wz SB) (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_JOIN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AF AS1 FS B0R B1R B2R MI C176 C192 S192 R176 R192 RS K.
    unfold AU9_JOIN, AU9_RET_PRIME in *.
    assert (AS1' := AS1). assert (AF' := AF). unfold amem_rng in AS1', AF'.
    pose proof (munch_refl [(FB + 176, FB + 180); (FB + 192, FB + 196)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* zext.b ; li 57 ; mul ; li 18 ; sllw ; sw zero,0(s8) ; or ; srl ; mul ; subw ; zext.b ; ld s6,192(s1) ; sw zero,0(s6) ;
       mv ; mv ; mv ; jal *)
    do 17 zstep.
    rewrite ?(mod18_A b0 B0R). rewrite ?(u16_of_bytes b1 b2 B1R B2R).
    first [ eapply K; eassumption | au9_probe 71 ].
  Qed.

  (** [au9_s8] back from deflatePrime (a0 = rc): mv s5,a0 ; mv a0,s2 ; mv a1,s8 ; mv a2,s6 ; jal deflatePending *)
  Lemma au9_s8 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv : Z) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR (wz AU9_RET_PEND2) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz (FB + 176)) (wz (FB + 192)) x13 x14 x15 x16 x17
               (wz pv) x19 x20 rcw (wz (FB + 192)) x23 (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrAU.f_deflatePending) fc None m (seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
               (wz pv) x19 x20 x21 (wz (FB + 192)) x23 (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_RET_PRIME) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU9_RET_PRIME, AU9_RET_PEND2 in *.
    zstep. zstep. zstep. zstep. zstep. first [ exact K | au9_probe 80 ].
  Qed.

  (** [au9_s9] back from deflatePending: lw a5,0(s8) ; lw a6,0(s6) ; auipc a0 ; add a1,a0,-1592 (.str.51) ; mv a0,s10 ;
      mv a2,s3 ; mv a3,s4 ; mv a4,s5 ; jal dsl_note (ra +0xf98) *)
  Lemma au9_s9 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pend pbits : Z)
      (bw vw rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x23 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 1568 -> 0 <= pend < 2 ^ 32 -> -2 ^ 31 <= pbits < 2 ^ 31 ->
    rw_cells psegs m (FB + 176) [C4 (wz pend)] -> rw_cells psegs m (FB + 192) [C4 (wz pbits)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 176) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 192) 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR (wz AU9_RET_NOTE) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz AU9_FMT) bw vw rcw
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz pend)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz pbits)) x17
               x18 bw vw rcw (wz (FB + 192)) x23 (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 bw vw rcw (wz (FB + 192)) x23 (wz (FB + 176)) x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_RET_PEND2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AF PR BR CP CB RP RB K. unfold AU9_RET_PEND2, AU9_RET_NOTE, AU9_FMT in *.
    assert (AF' := AF). unfold amem_rng in AF'.
    (* lw a5 ; lw a6 ; auipc a0 ; add a1 ; mv a0,s10 ; mv a2,s3 ; mv a3,s4 ; mv a4,s5 ; jal dsl_note *)
    do 9 zstep.
    first [ exact K | au9_probe 90 ].
  Qed.

  (** [au9_s10] back from dsl_note: snez s4,s5 ; li s8,1 ; falls into +0xfa0 (the arm's rc != 0 in s4) *)
  Lemma au9_s10 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (rcw : word)
      (y1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (wz (Z.b2z (0 <? bv_unsigned rcw))) rcw x22 x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
          FR (wz AU9_XPOIS) fc None m (seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 rcw x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AU9_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU9_RET_NOTE, AU9_XPOIS in *.
    zstep. zstep. first [ exact K | au9_probe 100 ].
  Qed.

  (** [au9_xn] +0xf9c (want_def gave NULL; s4 = 2): li s8,1 ; falls into +0xfa0 *)
  Lemma au9_xn : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem)
      (y1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
          FR (wz AU9_XPOIS) fc None m (seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AU9_XNULL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU9_XNULL, AU9_XPOIS in *.
    zstep. first [ exact K | au9_probe 110 ].
  Qed.

  (** [au9_x] +0xfa0: li a0,-8 ; sb a0,22(s7) ; sb a0,24(s7) ; j +0x3434 ; ld s5,368(s1) ; mv s6,s9 ; j +0x35e4 (pend and
      pbits poisoned again; s5 = F + 160 and s6 = op for the accounting tail) *)
  Lemma au9_x : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (b22 b24 : byte)
      (f160 : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 1568 -> FB mod 8 = 0 -> amem_rng S1 536 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    rw_cells psegs m (SB + 22) [C1 b22] -> rw_cells psegs m (SB + 24) [C1 b24] -> rw_cells psegs m (S1 + 368) [C8 (wz f160)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SB + 22) 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 368) 8 ->
    (forall m', munch [(SB + 22, SB + 23); (SB + 24, SB + 25)] m m' -> wmono psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       rw_cells psegs m' (SB + 22) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (SB + 24) [C1 (Z_to_bv 8 (-8))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                  x18 x19 x20 (wz f160) x25 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
             FR (wz AU9_ACCT) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AU9_XPOIS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AF F8 AS1 MI C22 C24 C368 R22 R368 K. unfold AU9_XPOIS, AU9_ACCT in *.
    pose proof (sh_apartA FB S1 536 22 AF F8 AS1 ltac:(lia)) as P22. pose proof (sh_apartA FB S1 536 24 AF F8 AS1 ltac:(lia)) as P24.
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    assert (AS1' := AS1). assert (AF' := AF). unfold amem_rng in AS1', AF'.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 22, Z.shiftr FB 3 + SHB + 23);
                            (Z.shiftr FB 3 + SHB + 24, Z.shiftr FB 3 + SHB + 25)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,22(s7) ; sb a0,24(s7) *)
    zstep. zstep. rewrite ?le1_Z. try mem_after_store.
    zstep. rewrite ?le1_Z. try mem_after_store.
    (* j +0x3434 ; ld s5,368(s1) ; mv s6,s9 ; j +0x35e4 *)
    zstep. zstep. zstep. zstep.
    first [ eapply K; eassumption | au9_probe 120 ].
  Qed.
End Seg9.
