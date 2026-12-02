(*                      (             ,     ): the machine pieces of ARM 5 (OP_DEF_TUNE) inlined in target_run on the r2
   ASAN+UBSAN pin (            api-driver.asan-ubsan, lps         ), in the footprint model (LibA.ExecF.evtF, DUA/Sp/FpKitA;
   as          's AU_A17_walk and          's AU_A26_walk), between the calls.                r2 UBSan walk (         
   D17b/DU/Tr2/Seg/U_A05_walk         ; the 11-15 plain A5PO_head shape) by symbol plus offset. WALK FIRST: the proof of AU_A05
   waits on the AU proof library (    ). Statement:                  (ArmStmtA.arm_stmtAxB 5; ub 0, asan 0, no shadow store).
   The r2 AU listing (          dis/target_run.au.dis; symbol + offset only):
     +0x18cc  sd s6,360(s1) ; mv a0,s10 ; li a1,0 ; jal want_def                                              (au5_s0)
     +0x18dc  mv s2,a0 ; then 7 x [mv a0,s10 ; jal dsl_u8 ; mv rX,a0] into s3 s4 s5 s6 s8 s9, the 7th in a0       (au5_r0 .. au5_r6)
     +0x1930  beqz s2 -> +0x265c                                                                               (au5_test)
     +0x1934  ld t2,88(s1) (0xff80) ; the chain 1 + c mod 128 ; the three u16 mod 259 by the reciprocal ;
              a0..a4 = s2, good, lazy, nice, chain ; jal deflateTune                                           (au5_args)
     +0x19d4  mv s2,a0 ; auipc+add a1 = fmt ; mv a0,s10 ; a2..a6 = good lazy nice chain rc ; jal dsl_note        (au5_note)
     +0x19fc  snez s4,s2 ; j +0x28d8                                                                          (au5_post)
     +0x265c  li s4,2 ; j +0x28d8                                                                             (au5_skip)
     +0x28d8  ld s5,368(s1) ; li s8,1 ; ld s6,360(s1) ; j +0x35f0 (the accounting fold, sites/au/acct_tailK_r2
              tail_generic_r2_stmt, row AU_H1_ACCT)                                                           (au5_t28d8)
   Registers (D17b/DUAU/Tr2/ArmStmtA.arm_regsA,         ): s1 = sp = the slot base SB, s10 = V, s6 = op at the entry; the
   tail takes rc in s4 and op in s6 (reloaded from slot 360), s5 = slot 368 (F + 160), s8 = 1. Slot 88 = 0xff80 (ASpFrame).
   Strings by content (    ): "def_tune g=%d l=%d n=%d c=%d rc=%d\n" = AddrAU.d___str__46 (            tree PenvA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** r2 ASan+UBSan code points of arm 5 (symbol + offset)               *)
(* ===================================================================== *)
Definition P_AU5_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x18cc)).      (** = ArmStmtA.A_ARM_ENTRY 5 *)
Definition P_AU5_RET_WD : Z := (addr! (AddrAU.f_target_run + 0x18dc)).     (** ra of the jal want_def *)
Definition P_AU5_R1 : Z := (addr! (AddrAU.f_target_run + 0x18e8)).         (** ra of the 1st jal dsl_u8 *)
Definition P_AU5_R2 : Z := (addr! (AddrAU.f_target_run + 0x18f4)).
Definition P_AU5_R3 : Z := (addr! (AddrAU.f_target_run + 0x1900)).
Definition P_AU5_R4 : Z := (addr! (AddrAU.f_target_run + 0x190c)).
Definition P_AU5_R5 : Z := (addr! (AddrAU.f_target_run + 0x1918)).
Definition P_AU5_R6 : Z := (addr! (AddrAU.f_target_run + 0x1924)).
Definition P_AU5_TEST : Z := (addr! (AddrAU.f_target_run + 0x1930)).       (** ra of the 7th jal dsl_u8: the NULL test *)
Definition P_AU5_ARGS : Z := (addr! (AddrAU.f_target_run + 0x1934)).
Definition P_AU5_RET_TUNE : Z := (addr! (AddrAU.f_target_run + 0x19d4)).   (** ra of the jal deflateTune *)
Definition P_AU5_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x19fc)).   (** ra of the jal dsl_note *)
Definition P_AU5_SKIP : Z := (addr! (AddrAU.f_target_run + 0x265c)).
Definition P_AU5_T28D8 : Z := (addr! (AddrAU.f_target_run + 0x28d8)).
Definition P_AU5_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35f0)).       (** = acct_tailK_r2.A_TAIL_GENERIC *)
Definition P_AU5_FMT : Z := AddrAU.d___str__46.                           (** "def_tune g=%d l=%d n=%d c=%d rc=%d\n" *)

(* ===================================================================== *)
(** ** the u16 mod 259 by the reciprocal and the chain, symbolically (as U_A05_walk;    )                              *)
(* ===================================================================== *)
Definition au5_good (lo hi : Z) : Z := (lo + 256 * hi) mod 259.
Definition au5_chain (c : Z) : Z := 1 + c mod 128.

Lemma au5_l64 : forall y, 0 <= y < 2^64 -> Z.land y 18446744073709551615 = y.
Proof. intros y H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.
Lemma au5_l16 : forall y, 0 <= y < 2^16 -> Z.land y (2^16 - 1) = y.
Proof. intros y H. change (2^16 - 1) with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.
Lemma au5_w32 : forall y, 0 <= y < 2^32 -> bv_wrap 32 y = y.
Proof. intros y H. unfold bv_wrap. assert (E : bv_modulus 32 = 2^32) by reflexivity. rewrite E. apply Z.mod_small. exact H. Qed.
Lemma au5_sw32 : forall y, -2^31 <= y < 2^31 -> bv_swrap 32 y = y.
Proof.
  intros y H. unfold bv_swrap, bv_wrap.
  assert (E1 : bv_modulus 32 = 2^32) by reflexivity. assert (E2 : bv_half_modulus 32 = 2^31) by reflexivity.
  rewrite E1, E2. rewrite Z.mod_small by lia. lia.
Qed.
Lemma au5_lor : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (bv_swrap 32 (Z.shiftl hi 8)) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite au5_sw32 by lia. rewrite au5_l64 by lia. apply lor_bytes; lia.
Qed.
(** the AU stepper's forms (LibA/StepF: [mod 2^64] for the 64-bit wrap, the literal mask 65535) *)
Lemma au5_lorA : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (bv_swrap 32 (Z.shiftl hi 8) mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite au5_sw32 by lia. rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.
Lemma au5_l16A : forall y, 0 <= y < 2^16 -> Z.land y 65535 = y.
Proof. intros y H. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.
Lemma au5_recip : forall x, 0 <= x < 2^16 -> Z.shiftr (x * 64777) 24 = x / 259.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 24) with 16777216.
  pose proof (Z.div_mod x 259 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 259 ltac:(lia)) as R.
  set (q := x / 259) in *. set (r := x mod 259) in *. clearbody q r.
  symmetry. apply (Z.div_unique (x * 64777) 16777216 q (27 * q + 64777 * r)); [left; lia| lia].
Qed.

(** diagnostic only (fails): the register file and pc of an evtF goal *)
Ltac au5_probe tag :=
  idtac "AU5-PROBE"; idtac tag;
  lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

Ltac au5_good_solve lo hi :=
  unfold au5_good;
  rewrite !(au5_lorA lo hi) by lia;
  let x := fresh "x" in
  set (x := lo + 256 * hi);
  let HX := fresh "HX" in
  assert (HX : 0 <= x < 2^16) by (unfold x; lia);
  clearbody x;
  rewrite (Z.mod_small (x * 64777) 18446744073709551616) by lia;
  rewrite (au5_w32 (x * 64777)) by lia;
  rewrite (au5_recip x HX);
  let E := fresh "E" in let R := fresh "R" in
  pose proof (Z.div_mod x 259 ltac:(lia)) as E; pose proof (Z.mod_pos_bound x 259 ltac:(lia)) as R;
  rewrite (au5_sw32 (x / 259)) by lia;
  rewrite ?(Z.mod_small (x / 259) 18446744073709551616) by lia;
  rewrite ?(Z.mod_small (x / 259 * 259) 18446744073709551616) by lia;
  rewrite ?(Z.mod_small (x - x / 259 * 259) 18446744073709551616) by lia;
  rewrite (au5_l16A (x - x / 259 * 259)) by lia;
  lia.
Ltac au5_good_fix lo hi :=
  lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with Z.land _ 65535 => idtac end;
      lazymatch e with context [Z.shiftl hi 8] => idtac end;
      let H := fresh "H5" in
      assert (H : e = au5_good lo hi) by (au5_good_solve lo hi);
      rewrite H; clear H
    end
  end.
Ltac au5_find1 x :=
  lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with x => fail | _ => idtac end;
      lazymatch e with context [x] => idtac end;
      lazymatch e with au5_chain _ => fail | _ => idtac end;
      let f := eval pattern x in e in
      lazymatch f with ?g _ =>
        let H := fresh "H5" in
        pose proof (byte_cases (fun a => Z.eqb (g a) (au5_chain a)) ltac:(vm_compute; reflexivity) x ltac:(lia)) as H;
        cbv beta in H; apply Z.eqb_eq in H; rewrite H; clear H
      end
    end
  end.

(* ===================================================================== *)
(** ** the pieces                                                        *)
(* ===================================================================== *)
Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [au5_s0] +0x18cc: slot 360 := op (s6) ; want_def(V, NULL) *)
  Lemma au5_s0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V : Z) (w0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 376 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 360) [C8 w0] -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    (forall m', munch [(SB + 360, SB + 368)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SB + 360) [C8 x22] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz 0) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_want_def) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C360 R360 K. unfold P_AU5_ENTRY, P_AU5_RET_WD in *.
    pose proof (munch_refl [(SB + 360, SB + 368)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd s6,360(s1) ; mv a0,s10 ; li a1,0 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [au5_r0] +0x18dc: s2 := pv ; dsl_u8(V) *)
  Lemma au5_r0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_R1) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              a x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_RET_WD) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P_AU5_RET_WD, P_AU5_R1 in *. zstep. zstep. zstep. exact K. Qed.

  (** [au5_r1] +0x18e8: s3 := byte 0 ; dsl_u8(V) *)
  Lemma au5_r1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_R2) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 a x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_R1) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P_AU5_R1, P_AU5_R2 in *. zstep. zstep. zstep. exact K. Qed.

  (** [au5_r2] +0x18f4: s4 := byte 1 ; dsl_u8(V) *)
  Lemma au5_r2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_R3) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 a x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_R2) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P_AU5_R2, P_AU5_R3 in *. zstep. zstep. zstep. exact K. Qed.

  (** [au5_r3] +0x1900: s5 := byte 2 ; dsl_u8(V) *)
  Lemma au5_r3 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_R4) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 a x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_R3) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P_AU5_R3, P_AU5_R4 in *. zstep. zstep. zstep. exact K. Qed.

  (** [au5_r4] +0x190c: s6 := byte 3 ; dsl_u8(V) *)
  Lemma au5_r4 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_R5) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 a x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_R4) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P_AU5_R4, P_AU5_R5 in *. zstep. zstep. zstep. exact K. Qed.

  (** [au5_r5] +0x1918: s8 := byte 4 ; dsl_u8(V) *)
  Lemma au5_r5 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_R6) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 a x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_R5) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P_AU5_R5, P_AU5_R6 in *. zstep. zstep. zstep. exact K. Qed.

  (** [au5_r6] +0x1924: s9 := byte 5 ; dsl_u8(V) (its byte comes back in a0 at +0x1930) *)
  Lemma au5_r6 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_TEST) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 a (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_R6) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P_AU5_R6, P_AU5_TEST in *. zstep. zstep. zstep. exact K. Qed.

  (** [au5_test] +0x1930: beqz s2 -> +0x265c *)
  Lemma au5_test : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                         (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                    F (wz P_AU5_SKIP) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                          (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                     F (wz P_AU5_ARGS) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P_AU5_TEST) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR KS KL. unfold P_AU5_TEST, P_AU5_SKIP, P_AU5_ARGS in *.
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_t B. try clear B. exact (KS eq_refl).
    - brF_f B. try clear B. exact (KL PNZ).
  Qed.

  (** [au5_args] +0x1934: t2 := slot 88 (0xff80) ; the chain ; the three u16 mod 259 ; s3..s6 and a0..a4 ;
      jal deflateTune(s, good, lazy, nice, chain) *)
  Lemma au5_args : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V pv b0 b1 b2 b3 b4 b5 b6 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 376 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 88) [C8 (wz 0xff80)] -> LibA.ExecF.rng RNG (SB + 88) 8 ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= b4 < 256 -> 0 <= b5 < 256 -> 0 <= b6 < 256 ->
    (forall (z5 z6 z15 z16 z17 : word),
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_RET_TUNE) x2 x3 x4 z5 z6 (wz 0xff80) x8 (wz SB)
                                 (wz pv) (wz (au5_good b0 b1)) (wz (au5_good b2 b3)) (wz (au5_good b4 b5)) (wz (au5_chain b6)) z15 z16 z17
                                 (wz pv) (wz (au5_chain b6)) (wz (au5_good b0 b1)) (wz (au5_good b2 b3)) (wz (au5_good b4 b5)) x23
                                 (wz b4) (wz b5) (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_deflateTune) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz b6) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz b0) (wz b1) (wz b2) (wz b3) x23 (wz b4) (wz b5) (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_ARGS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C88 R88 RB0 RB1 RB2 RB3 RB4 RB5 RB6 K. unfold P_AU5_ARGS, P_AU5_RET_TUNE in *.
    (* +0x1934 .. +0x19d0: 40 instructions, the last the jal (in 10s:     , each sentence under 2 s) *)
    do 10 zstep.
    do 10 zstep.
    do 10 zstep.
    do 10 zstep.
    first [ au5_good_fix b0 b1 | au5_probe 1 ].
    first [ au5_good_fix b2 b3 | au5_probe 2 ].
    first [ au5_good_fix b4 b5 | au5_probe 3 ].
    first [ au5_find1 b6 | au5_probe 4 ].
    first [ apply K | au5_probe 5 ].
  Qed.

  (** [au5_note] +0x19d4: back from deflateTune (rc in a0): s2 := rc ; dsl_note(V, fmt, good, lazy, nice, chain, rc) *)
  Lemma au5_note : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (g l n c r : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P_AU5_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz P_AU5_FMT) g l n c r x17
                              r c g l n x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                              x18 c g l n x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P_AU5_RET_TUNE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold P_AU5_RET_TUNE, P_AU5_RET_NOTE, P_AU5_FMT in *.
    (* mv s2,a0 ; auipc a0 ; add a1 = fmt ; mv a0,s10 ; mv a2,s4 ; mv a3,s5 ; mv a4,s6 ; mv a5,s3 ; mv a6,s2 ; jal dsl_note *)
    do 10 zstep.
    first [ exact K | au5_probe 6 ].
  Qed.

  (** [au5_post] +0x19fc: back from the note: snez s4,s2 ; j +0x28d8 *)
  Lemma au5_post : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcz : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcz) x19 (wz (if rcz =? 0 then 0 else 1)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P_AU5_T28D8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P_AU5_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC K. unfold P_AU5_RET_NOTE, P_AU5_T28D8 in *.
    (* snez s4,s2 *)
    zstep.
    replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
    - (* j +0x28d8 *) zstep. first [ exact K | au5_probe 7 ].
    - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
      assert (P : 0 < rcz mod 18446744073709551616).
      { change 18446744073709551616 with (2^64).
        destruct (Z.lt_ge_cases rcz 0).
        - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
        - rewrite Z.mod_small by lia. lia. }
      destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia].
  Qed.

  (** [au5_skip] +0x265c: li s4,2 ; j +0x28d8 *)
  Lemma au5_skip : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P_AU5_T28D8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P_AU5_SKIP) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P_AU5_SKIP, P_AU5_T28D8 in *. zstep. zstep. exact K. Qed.

  (** [au5_t28d8] +0x28d8: s5 := slot 368 ; s8 := 1 ; s6 := slot 360 (op) ; j +0x35f0 (the accounting fold) *)
  Lemma au5_t28d8 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB : Z) (w368 wop : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 376 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 360) [C8 wop] -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    rw_cells psegs m (SB + 368) [C8 w368] -> LibA.ExecF.rng RNG (SB + 368) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 w368 wop x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P_AU5_ACCT) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P_AU5_T28D8) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C360 R360 C368 R368 K. unfold P_AU5_T28D8, P_AU5_ACCT in *.
    (* ld s5,368(s1) ; li s8,1 ; ld s6,360(s1) ; j +0x35f0 *)
    zstep. zstep. zstep. zstep. exact K.
  Qed.
End Seg.
