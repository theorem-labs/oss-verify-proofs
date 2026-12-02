(*                       module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_walkP = my walk text au/AU10_p1.v (md5                                 ) with only its AU10Base import re-pointed to Pf.AU_A10_base. *)
(*                      (              reclaim,      /     ): machine pieces of ARM 10 (OP_DEF_PUSH) inlined in target_run on the
   r2 ASAN+UBSAN pin (            api-driver.asan-ubsan 82286177, lps         ), in the footprint model (LibA.ExecF.evtF,
   DUA/Sp/FpKitA; the form of          's AU_A05_walk / AU_A27_walk), between the calls. Route: my r2 UBSan walk (                 
                                        part 1, u10_s0 .. u10_s10; the 11-15 plain head P_dpushO_head shape) carried to the r2 AU
   code by symbol plus offset. WALK FIRST: the proof waits on the AU proof library (    ). Statement:                  
   This file: the pieces with only loads, moves, branches and calls. The r2 AU code (dis/au_a10_own.dis):
     +0x1c38 sd zero,504(s1) ; a1 = s1 + 504 (hn) ; a0 = V ; jal want_def                                     (au10_s0)
     +0x1c48 s4 := 2 ; s == NULL -> +0x35e4 ; s2 := s ; a1 := sc_in ; sc_in == NULL -> +0x35e4                 (au10_s1a)
     +0x1c68 sc_out == NULL -> +0x35e4 ; op into s1 + 360 ; stage_bytes(V, sc_in, 8192, K_RAW)               (au10_s1b)
     +0x1c8c s6 := n_in ; dsl_u8 x3 (s3 := b0 ; s8 := b1 ; a0 := b2)                                         (au10_r0 .. r2)
     +0x1de8 s9 := flushes[fl] ; deflate(s, s9)                                                               (au10_c4)
     +0x1df8 s8 := rc ; dsl_hset(V, K_DEF, s, s, hn | DEF_USED)                                               (au10_s4)
     +0x1e80 s3 := sc_out's base ; dsl_report(V, "def_push", rc, sc_out, produced)                            (au10_s6)
     +0x1ea0 note_counters(V, s) ; +0x1eac note_msg(V, s) ; +0x1eb8 keep(V, K_ZBUF, sc_out, produced)        (au10_s7 .. s9)
   Registers at the entry (D17b/DUAU/Tr2/ArmStmtA.arm_regsA): s1 = sp = the slot base SB, s10 = V, s6 = op; the clamp
   +0x35e4 (sites/au/acct_tailK_r2 tail_clamp_r2_stmt) takes rc in s4 and op in s6, the rest as arm_regsA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require Import AU_A10_base.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [au10_s0] +0x1c38: hn := 0 (s1 + 504) ; want_def(V, &hn) *)
  Lemma au10_s0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V : Z) (w0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 w0] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
    (forall m', munch [(SB + 504, SB + 512)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SB + 504) [C8 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz (SB + 504)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_want_def) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C504 R504 K. unfold P10_ENTRY, P10_RET_WD in *.
    pose proof (munch_refl [(SB + 504, SB + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    first [ eapply K; eassumption | au10_probe 1 ].
  Qed.

  (** [au10_s1a] +0x1c48: back from want_def (s in a0): s4 := 2 ; s = NULL -> +0x35e4 ; s2 := s ; a1 := sc_in ;
      sc_in = NULL -> +0x35e4 | +0x1c68 *)
  Lemma au10_s1a : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv sci : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sci < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 440) [C8 (wz P10_SCI_BASE)] -> LibA.ExecF.rng RNG (SB + 440) 8 ->
    rw_cells psegs m AddrAU.d_sc_in [C8 (wz sci)] -> LibA.ExecF.rng RNG AddrAU.d_sc_in 8 ->
    (pv = 0 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_CLAMP) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sci = 0 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz P10_SCI_BASE) (wz sci) x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_CLAMP) fc None m (seg_rom psegs))) ->
    (pv <> 0 -> sci <> 0 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz P10_SCI_BASE) (wz sci) x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_SCO) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_RET_WD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB PVR SIR MI C440 R440 CSI RSI K0 K1 K2.
    unfold P10_RET_WD, P10_CLAMP, P10_SCO, P10_SCI_BASE in *.
    (* li s4,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B. try clear B. (* j +0x35e4 *) zstep. first [ exact (K0 eq_refl) | au10_probe 2 ].
    - brF_t B. try clear B.
      (* mv s2,a0 ; ld a0,440(s1) ; ld a1,1192(a0) ; bnez a1 *)
      zstep. zstep. first [ zstep | au10_probe 3 ]. zstep.
      destruct (Z.eq_dec sci 0) as [SZ|SNZ].
      + subst sci. brF_f B. try clear B. (* j +0x35e4 *) zstep. first [ exact (K1 PNZ eq_refl) | au10_probe 4 ].
      + brF_t B. try clear B. first [ exact (K2 PNZ SNZ) | au10_probe 5 ].
  Qed.

  (** [au10_s1b] +0x1c68: a0 := sc_out ; sc_out = NULL -> +0x35e4 ; op into s1 + 360 ; stage_bytes(V, sc_in, 8192, K_RAW) *)
  Lemma au10_s1b : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V sco : Z) (a1 w360 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= sco < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 424) [C8 (wz P10_SCO_BASE)] -> LibA.ExecF.rng RNG (SB + 424) 8 ->
    rw_cells psegs m AddrAU.d_sc_out [C8 (wz sco)] -> LibA.ExecF.rng RNG AddrAU.d_sc_out 8 ->
    rw_cells psegs m (SB + 360) [C8 w360] -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    (sco = 0 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz sco) a1 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz P10_CLAMP) fc None m (seg_rom psegs))) ->
    (sco <> 0 -> forall m', munch [(SB + 360, SB + 368)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 360) [C8 x22] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) a1 (wz 8192) (wz 1) x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_stage_bytes) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 a1 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_SCO) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB SOR MI C424 R424 CSO RSO C360 R360 K0 K1.
    unfold P10_SCO, P10_CLAMP, P10_RET_STAGE, P10_SCO_BASE in *.
    pose proof (munch_refl [(SB + 360, SB + 368)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a0,424(s1) ; ld a0,1216(a0) ; bnez a0 *)
    zstep. first [ zstep | au10_probe 6 ]. zstep.
    destruct (Z.eq_dec sco 0) as [SZ|SNZ].
    - subst sco. brF_f B. try clear B. (* j +0x35e4 *) zstep. first [ exact (K0 eq_refl) | au10_probe 7 ].
    - brF_t B. try clear B.
      (* sd s6,360(s1) ; lui a2,0x2 ; li a3,1 ; mv a0,s10 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. zstep.
      first [ eapply K1; eassumption | au10_probe 8 ].
  Qed.

  (** [au10_r0] +0x1c8c: s6 := n_in ; dsl_u8(V) *)
  Lemma au10_r0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_U8A) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 a x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_RET_STAGE) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P10_RET_STAGE, P10_RET_U8A in *. zstep. zstep. zstep. exact K. Qed.

  (** [au10_r1] +0x1c98: s3 := b0 ; dsl_u8(V) *)
  Lemma au10_r1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_U8B) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 a x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_RET_U8A) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P10_RET_U8A, P10_RET_U8B in *. zstep. zstep. zstep. exact K. Qed.

  (** [au10_r2] +0x1ca4: s8 := b1 ; dsl_u8(V) (b2 comes back in a0 at +0x1cb0) *)
  Lemma au10_r2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_U8C) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 a x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_RET_U8B) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P10_RET_U8B, P10_RET_U8C in *. zstep. zstep. zstep. exact K. Qed.

  (** [au10_c4] +0x1de8: s9 := flushes[fl] (= fl; rodata) ; deflate(s, s9) *)
  Lemma au10_c4 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv fl : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= fl < 7 -> mem_inv psegs m -> LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_DEFLATE) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz fl) x12 x13 x14 x15 x16 x17
                              (wz pv) x19 (wz (P10_FLUSHES + 4 * fl)) x21 x22 x23 x24 (wz fl) x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_deflate) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 (wz (P10_FLUSHES + 4 * fl)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros FLR MI RIMG K. unfold P10_J3, P10_RET_DEFLATE, P10_FLUSHES in *.
    assert (FLC : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4 \/ fl = 5 \/ fl = 6) by lia.
    (* lw s9,0(s4) (flushes[fl], rodata: the one case split) ; mv a0,s2 ; mv a1,s9 ; jal deflate *)
    destruct FLC as [->|[->|[->|[->|[->|[->| ->]]]]]];
    (lazymatch goal with |- context [Z_to_bv 64 (?a + 4 * ?k)] =>
       let v := eval vm_compute in (a + 4 * k) in change (a + 4 * k) with v in * end);
    (first [ zstep | au10_probe 40 ]); zstep; zstep; zstep;
    (first [ exact K | au10_probe 41 ]).
  Qed.

  (** [au10_s4] +0x1df8: back from deflate (rc in a0): s8 := rc ; dsl_hset(V, K_DEF, s, s, hn | DEF_USED) *)
  Lemma au10_s4 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V pv hn : Z) (rcw : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= hn < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 (wz hn)] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_HSET) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz 3) (wz pv) (wz pv) (wz (Z.lor hn 256))
                              x15 x16 x17 (wz pv) x19 x20 x21 x22 x23 rcw x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_hset) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) rcw x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_RET_DEFLATE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB HR MI C504 R504 K. unfold P10_RET_DEFLATE, P10_RET_HSET in *.
    (* mv s8,a0 ; ld a0,504(s1) ; or a4,a0,256 ; li a1,3 ; mv a0,s10 ; mv a2,s2 ; mv a3,s2 ; jal dsl_hset *)
    do 8 zstep. first [ exact K | au10_probe 42 ].
  Qed.

  (** [au10_s6] +0x1e80: back from the note: s3 := sc_out's base ; dsl_report(V, "def_push", rc, sc_out, produced) *)
  Lemma au10_s6 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V sco : Z) (rcw pw : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= sco < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 424) [C8 (wz P10_SCO_BASE)] -> LibA.ExecF.rng RNG (SB + 424) 8 ->
    rw_cells psegs m AddrAU.d_sc_out [C8 (wz sco)] -> LibA.ExecF.rng RNG AddrAU.d_sc_out 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_REPORT) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz P10_STR_PUSH) rcw (wz sco) pw
                              x15 x16 x17 x18 (wz P10_SCO_BASE) pw x21 x22 x23 rcw x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 pw x21 x22 x23 rcw x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB SOR MI C424 R424 CSO RSO K. unfold P10_RET_NOTE, P10_RET_REPORT, P10_SCO_BASE, P10_STR_PUSH in *.
    (* ld s3,424(s1) ; ld a3,1216(s3) ; auipc a0 ; add a1,a0,988 ; mv a0,s10 ; mv a2,s8 ; mv a4,s4 ; jal dsl_report *)
    zstep. first [ zstep | au10_probe 43 ]. do 6 zstep. first [ exact K | au10_probe 44 ].
  Qed.

  (** [au10_s7] +0x1ea0: note_counters(V, s) *)
  Lemma au10_s7 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V pv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_NC) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz pv) x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_note_counters) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_RET_REPORT) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P10_RET_REPORT, P10_RET_NC in *. zstep. zstep. zstep. exact K. Qed.

  (** [au10_s8] +0x1eac: note_msg(V, s) *)
  Lemma au10_s8 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V pv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_MSG) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz pv) x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_note_msg) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_RET_NC) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P10_RET_NC, P10_RET_MSG in *. zstep. zstep. zstep. exact K. Qed.

  (** [au10_s9] +0x1eb8: keep(V, K_ZBUF, sc_out, produced) *)
  Lemma au10_s9 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V sco : Z) (pw : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= sco < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m AddrAU.d_sc_out [C8 (wz sco)] -> LibA.ExecF.rng RNG AddrAU.d_sc_out 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_KEEP) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz 2) (wz sco) pw x14 x15 x16 x17
                              x18 (wz P10_SCO_BASE) pw x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_keep) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz P10_SCO_BASE) pw x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_RET_MSG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SOR MI CSO RSO K. unfold P10_RET_MSG, P10_RET_KEEP, P10_SCO_BASE in *.
    (* ld a2,1216(s3) ; li a1,2 ; mv a0,s10 ; mv a3,s4 ; jal keep *)
    first [ zstep | au10_probe 45 ]. do 4 zstep. first [ exact K | au10_probe 46 ].
  Qed.
End Seg.
