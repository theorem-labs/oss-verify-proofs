(*                      (api r2         , ASan pin         , lps         ): ARM 27 [op_mutate] of the r2 ASan target_run:
   THE MACHINE SEGMENTS AFTER THE COPY's __asan_memcpy (but the fill, which is A27_fillA's), contract-free, over       's
   ASegKitA (     ). Port of the 11-15         D17b/DUA/Sp/A27_tailA (      ) to the r2 ASan code (my
   dis/asan_target_run.dis). r2 changes: the mode is the frame word 248, off 152, the mask 168, len 144, kind 176 (into
   s2), the shadow base 456; the copy is s6, newn s4, n s5, the flag s3; EACH MODE PICKS THE KIND STRING ITSELF
   (bnez/beqz s3 -> + 0x3a84 "zbuf" / + 0x4cb0 "raw") and the modes join at + 0x4cb8 (A27_J) with a2 = the string;
   every way out jumps to the SHARED way out + 0x5658 (rc in s8); a27o_x walks its two loads (s6 = SHB, s4 = the op
   index) to the shared clamp + 0x5660, where      's A_tr_tailA / A_tr_closeA take over.
     a27o_s7   back from __asan_memcpy: a3 = mode ; mode 2 -> the fill + 0x4c14 | s2 = kind, a5 = off ; mode 1 ->
               + 0x4d14 | mode 0: THE FLIP copy[off] ^= mask behind the byte's shadow check (a7 = the mask, t2 = len) ;
               the kind string ; + 0x4cb8
     a27o_j1   + 0x4d14: a7 = the mask, t2 = len ; the kind string ; + 0x4cb8
     a27o_j    + 0x4cb8 (a2 = the kind string, a3 = mode, t2 = len): a6 = mode == 2 ? t2 : 0 ;
               dsl_note(V, fmt, kindstr, mode, n, off, a6, mask)
     a27o_n    back from the note: dsl_report(V, "  out", 0, copy, newn)
     a27o_r    back from the report: dsl_hput(V, kind, copy, newn)
     a27o_h    back from dsl_hput: s8 = 0 (rc) ; the way out + 0x5658
     a27o_x    + 0x5658: s6 = SHB (456), s4 = the op index (424) ; the clamp + 0x5660
   Every proof here ends in Qed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA A27_pcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_tailA.   (* A_T_CLAMP (the shared clamp) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte). Local Notation wz z := (Z_to_bv 64 z).

(** the kind string's address the arm passes for the flag f (0: "raw", 1: "zbuf") *)
Definition kstr27 (f : Z) : Z := if f =? 0 then A_STR_raw27 else A_STR_zbuf27.

Section Tail27.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 ; r2 ASan: s6 (22) = the copy here, s10 (26) = V *)

  (** [a27o_s7]: back from __asan_memcpy (s6 = D = the copy, s3 = the flag f): a3 = mode (the frame word 248) ;
      mode 2 -> the fill ; s2 = kind (176), a5 = off (152) ; mode 1 -> + 0x4d14 ; mode 0 -> the flip: the byte at D + off
      behind its shadow check (the shadow base from the frame word 456 ; a7 = the mask (168), t2 = len (144) on the way),
      xor, sb ; the kind string ; + 0x4cb8 *)
  Lemma a27o_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (mode mask D off k f : Z) (bx : byte)
      (w144 w176 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= mode <= 2 -> 0 <= mask < 256 -> 0 <= D -> 0 <= off ->
    D + off < 2 ^ 47 -> (f = 0 \/ f = 1) -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 144) [C8 w144; C8 (wz off)] -> rw_cells psegs m (S1 + 168) [C8 (wz mask); C8 w176] ->
    rw_cells psegs m (S1 + 248) [C8 (wz mode)] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG (S1 + 144) 16 -> rng RNG (S1 + 168) 16 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 + 456) 8 ->
    (mode = 0 -> rw_cells psegs m (D + off) [C1 bx] /\ rng RNG (D + off) 1
                 /\ u8ro psegs m (Z.shiftr (D + off) 3 + SHB) [Z_to_bv 8 k]
                 /\ rng RNG (Z.shiftr (D + off) 3 + SHB) 1
                 /\ (k = 0 \/ (1 <= k <= 7 /\ (D + off) mod 8 < k))) ->
    (mode = 2 -> forall y10 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 (wz mode) x14 x15 x16 x17
                                 x18 (wz f) x20 x21 (wz D) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_FILL) fc None m (seg_rom psegs))) ->
    (mode = 1 -> forall y10 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 (wz mode) x14 (wz off) x16 x17
                                 w176 (wz f) x20 x21 (wz D) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_J1) fc None m (seg_rom psegs))) ->
    (mode = 0 -> forall m', munch [(D + off, D + off + 1)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (D + off) [C1 (Z_to_bv 8 (Z.lxor (bv_unsigned bx) mask))] ->
       forall y10 y11 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 w144 x8 (wz S1) y10 y11 (wz (kstr27 f)) (wz mode) x14 (wz off) x16
                                 (wz mask) w176 (wz f) x20 x21 (wz D) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_J) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz f) x20 x21 (wz D) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A27_RET_MC)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MR KR D0 O0 PO FR MI C144 C168 C248 C456 R144 R168 R248 R456 FL KF K1 K0.
    unfold A27_RET_MC, A27_FILL, A27_J1, A27_J, kstr27, A_STR_raw27, A_STR_zbuf27 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3a2c))) by (cbn; lia).
    (* li a0,2 ; ld a3,248(s1) ; bne a3,a0 *)
    zstep. zstep. zstep.
    destruct (Z.eq_dec mode 2) as [M2|M2].
    - subst mode. brF_f G0. try clear G0.
      (* j + 0x4c14 *)
      zstep. apply KF. reflexivity.
    - brF_t G0. try clear G0.
      (* ld s2,176(s1) ; ld a5,152(s1) ; beqz a3 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec mode 0) as [M0|M0].
      + subst mode. brF_t0 G1.
        destruct (FL eq_refl) as (CB1 & RB1 & SHK & RSH & KK).
        pose proof (munch_refl [(D + off, D + off + 1)] m) as MU. pose proof (wmono_refl psegs m) as WM.
        (* add a0,s6,a5 ; srl a1,a0,3 ; ld a2,456(s1) ; add a1,a1,a2 *)
        zstep. zstep. zstep. zstep.
        (* the byte's address as one name (the stepper reads a sum as base + offset) *)
        assert (EA : exists A, A = D + off) by (eexists; reflexivity). destruct EA as (A & EA). rewrite <- EA in *.
        assert (AR : 0 <= A < 2 ^ 47) by lia.
        pose proof (u8ro_read psegs m (Z.shiftr A 3 + SHB) [Z_to_bv 8 k] 0 (Z_to_bv 8 k)
                      (wa (Z.shiftr A 3 + SHB + 0)) SHK eq_refl ltac:(cbn [length]; lia) eq_refl) as RDK.
        rewrite Z.add_0_r in RDK.
        assert (K7 : 0 <= k <= 7) by lia.
        (* lb a1,0(a1) ; ld a7,168(s1) ; ld t2,144(s1) ; beqz a1 *)
        zstep. rewrite (sxb_small k) by lia. zstep. zstep. zstep.
        assert (UB : u8ro psegs m A [bx]) by (destruct CB1 as [[_ X] _]; exact X).
        pose proof (u8ro_read psegs m A [bx] 0 bx (wa (A + 0)) UB eq_refl ltac:(cbn [length]; lia) eq_refl) as RDB.
        rewrite Z.add_0_r in RDB.
        destruct KK as [-> | (KR7 & KM)].
        * brF_t0 G2.
          (* lbu a1,0(a0) ; xor a1,a1,a7 ; sb a1,0(a0) ; bnez s3 *)
          zstep. zstep. zstep. rewrite le1_Z. mem_after_store. zstep.
          destruct FR as [-> | ->].
          -- brF_f G3. try clear G3.
             (* j + 0x4cb0 ; auipc ; add a2 (.str.78 "raw") *)
             zstep. zstep. zstep. eapply K0; try eassumption; try reflexivity.
          -- brF_t G3. try clear G3.
             (* auipc ; add a2 (.str.77 "zbuf") ; j + 0x4cb8 *)
             zstep. zstep. zstep. eapply K0; try eassumption; try reflexivity.
        * brF_f G2. try clear G2.
          (* j + 0x5f98 ; and a2,a0,7 ; bge a2,a1 (not taken) ; j + 0x3a70 *)
          zstep. zstep. zstep. rewrite (lts_land7 A k) by lia. cbn [negb]. zstep.
          zstep. zstep. zstep. rewrite le1_Z. mem_after_store. zstep.
          destruct FR as [-> | ->].
          -- brF_f G3. try clear G3.
             zstep. zstep. zstep. eapply K0; try eassumption; try reflexivity.
          -- brF_t G3. try clear G3.
             zstep. zstep. zstep. eapply K0; try eassumption; try reflexivity.
      + brF_f G1. try clear G1.
        (* j + 0x4d14 *)
        zstep. apply K1. lia.
  Qed.

  (** [a27o_j1]: + 0x4d14 (mode 1): a7 = the mask (168), t2 = len (144) ; the kind string by s3 ; + 0x4cb8 *)
  Lemma a27o_j1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (f mask : Z) (w144 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (f = 0 \/ f = 1) ->
    rw_cells psegs m (S1 + 144) [C8 w144] -> rw_cells psegs m (S1 + 168) [C8 (wz mask)] ->
    rng RNG (S1 + 144) 8 -> rng RNG (S1 + 168) 8 ->
    (forall y10 : word,
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 w144 x8 (wz S1) y10 x11 (wz (kstr27 f)) x13 x14 x15 x16 (wz mask)
                                 x18 (wz f) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_J) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz f) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_J1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H FR C144 C168 R144 R168 K.
    unfold A27_J1, A27_J, kstr27, A_STR_raw27, A_STR_zbuf27 in *.
    (* ld a7,168(s1) ; ld t2,144(s1) ; beqz s3 *)
    zstep. zstep. zstep.
    destruct FR as [-> | ->].
    - brF_t0 G0.
      (* auipc ; add a2 (.str.78 "raw") *)
      zstep. zstep. apply K.
    - brF_f G0. try clear G0.
      (* j + 0x3a84 ; auipc ; add a2 (.str.77 "zbuf") ; j + 0x4cb8 *)
      zstep. zstep. zstep. zstep. apply K.
  Qed.

  (** [a27o_j]: + 0x4cb8 (a2 = the kind string, a3 = mode, t2 = len, a5 = off, a7 = the mask, s5 = n):
      a6 = mode == 2 ? t2 : 0 ; a1 = the format ; a0 = V ; a4 = n ; jal dsl_note *)
  Lemma a27o_j : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (mode s5v : Z) (strw : word)
      (y1 x3 x4 x5 x6 x8 x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= mode <= 2 -> 0 <= s5v < 2 ^ 64 ->
    evtF psegs RNG Q (MS (mkR (wz A27_RET_NOTE) (wz S1) x3 x4 x5 x6 (wz s5v) x8 (wz S1) (wz vA) (wz A_FMT_mutate27)
                              strw (wz mode) x21 x15 (wz (if mode =? 2 then s5v else 0)) x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 (wz s5v) x8 (wz S1) x10 x11 strw (wz mode) x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_J) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MR SR K.
    unfold A27_J, A27_RET_NOTE, A_FMT_mutate27 in *.
    (* add a0,a3,-2 ; snez a0,a0 ; add a0,a0,-1 ; and a6,a0,t2 *)
    zstep. zstep. zstep. zstep. rewrite (a6_eqS mode s5v) by lia.
    (* auipc ; add a1 (.str.76) ; mv a0,s10 ; mv a4,s5 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a27o_n]: back from the note: a1 = "  out" ; a0 = V ; a2 = 0 ; a3 = s6 (the copy) ; a4 = s4 (newn) ;
      jal dsl_report *)
  Lemma a27o_n : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A27_RET_REP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_STR_out27) (wz 0) x22
                              x20 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A27_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A27_RET_NOTE, A27_RET_REP, A_STR_out27 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4cdc))) by (cbn; lia).
    (* auipc ; add a1 (.str.39) ; mv a0,s10 ; li a2,0 ; mv a3,s6 ; mv a4,s4 ; jal dsl_report *)
    do 7 zstep. exact K.
  Qed.

  (** [a27o_r]: back from the report: dsl_hput(V, kind = s2, the copy = s6, newn = s4) *)
  Lemma a27o_r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A27_RET_HPUT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x18 x22 x20 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_hput) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A27_RET_REP)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A27_RET_REP, A27_RET_HPUT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4cf8))) by (cbn; lia).
    (* mv a0,s10 ; mv a1,s2 ; mv a2,s6 ; mv a3,s4 ; jal dsl_hput *)
    do 5 zstep. exact K.
  Qed.

  (** [a27o_h]: back from dsl_hput: s8 = 0 (rc) ; j the shared way out + 0x5658 *)
  Lemma a27o_h : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz 0) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_X) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A27_RET_HPUT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A27_RET_HPUT, A27_X in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4d0c))) by (cbn; lia).
    (* li s8,0 ; j + 0x5658 *)
    zstep. zstep. exact K.
  Qed.

  (** [a27o_x]: + 0x5658, the shared way out of the arms that use s4 / s6 (s8 = the raw result): s6 = SHB (the frame
      word 456), s4 = the op index (424) ; the clamp + 0x5660 (      A_tr_tailA.A_T_CLAMP) *)
  Lemma a27o_x : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (op : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 424) [C8 (wz op)] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG (S1 + 424) 8 -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz op) x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_tr_tailA.A_T_CLAMP) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_X) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C424 C456 R424 R456 K. unfold A27_X, A_tr_tailA.A_T_CLAMP in *.
    (* ld s6,456(s1) ; ld s4,424(s1) *)
    zstep. zstep. exact K.
  Qed.
End Tail27.
