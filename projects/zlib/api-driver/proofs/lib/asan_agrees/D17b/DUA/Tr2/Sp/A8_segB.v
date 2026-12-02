(*                      (          , row A_A08): A8_segB, part 2 (stage 2: flag 1, the time, the os and xflags bytes) of the r2 port of D17b/DUA/Tr2/Sp/A8_segA.v (THE SEGMENTS OF
   ARM 8 on the r2 ASan pin; the route, the register / slot / code-point changes and the address table are in
   A8_segA's header). 11-15's one text is cut in four (A8_segA .. A8_segD) for the build gates; the lemma names and
   their order are the 11-15 ones. Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* the model's byte read: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_segA.   (* the address table, shl8_8, rd_slowB_8, time_lor_8 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (* ---- STAGE 2: flag 1 (text), the time, the os byte, the xflags byte ---- *)
  (* AN INLINED BYTE READ ON r2: the six address steps of ASegKitA.rd_hitS (the shadow base is s6; 11-15 loaded it
     from the frame's slot 512, one more step); no frame word is read *)

  (** [a8A_f1] + 0x49b0 (the reservoir is empty): flag 1's refill: an inlined byte read (it loads the position and
      frame_end) ; V.bits = the byte (or 0) ; V.nbits = 8 ; + 0x4d64. The record is       's flag_fill_vmc v P at
      mv_nbits v = 0 *)
  Lemma a8A_f1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y12 : word),
       VAT psegs m' vA (set_bits (set_pc v (u8_pc v)) (u8_val v P) 8) -> u8ro psegs m' (mv_prog v) P ->
       mem_inv psegs m' -> shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_val v P)) (wz 8) y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_T1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_F1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A8_F1, A8_T1 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; ld a1,32(s10) frame_end ; bgeu a0,a1 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f BB. try clear BB.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; j + 0x4d58 ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
        do 5 zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        do 5 zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a0,0 ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
      brF_t BB. try clear BB. do 4 zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a8A_tm0] + 0x4d98: the time's first byte (the read loads the position and frame_end): a3 = the byte, or 0 ;
      + 0x4dd4 *)
  Lemma a8A_tm0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) x12 (wz (u8_val v P))
                                 y14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_TM1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_TM0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A8_TM0, A8_TM1 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; ld a1,32(s10) frame_end ; bgeu a0,a1 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f BB. try clear BB.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a3,0(a0) ; j + 0x4dd4 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a3,0 *)
      brF_t BB. try clear BB. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a8A_tm1] + 0x4dd4 (a1 = frame_end): the time's second byte: a4 = the byte << 8, or 0 ; + 0x4e10 *)
  Lemma a8A_tm1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) x12 x13
                                 (wz (u8_val v P * 256)) y15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A8_TM2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_TM1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A8_TM1, A8_TM2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f BB. try clear BB.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a4,0(a0) ; sll a4,a4,8 ; j + 0x4e10 *)
        zstep. zstep. zstep. shl8_8 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. shl8_8 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a4,0 *)
      brF_t BB. try clear BB. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a8A_tm2] + 0x4e10: the time's third byte: a5 = the byte, or 0 ; + 0x4e48 *)
  Lemma a8A_tm2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y16 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) x12 x13 x14
                                 (wz (u8_val v P)) y16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A8_TM3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_TM2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A8_TM2, A8_TM3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f BB. try clear BB.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a5,0(a0) ; j + 0x4e48 *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a5,0 *)
      brF_t BB. try clear BB. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a8A_tm3] + 0x4e48: the time's fourth byte: a6 = the byte << 8, or 0 ; + 0x4e84 *)
  Lemma a8A_tm3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y17 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) x12 x13 x14 x15
                                 (wz (u8_val v P * 256)) y17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A8_TMS) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_TM3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A8_TM3, A8_TMS in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f BB. try clear BB.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a6,0(a0) ; sll a6,a6,8 ; j + 0x4e84 *)
        zstep. zstep. zstep. shl8_8 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. shl8_8 b.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a6,0 *)
      brF_t BB. try clear BB. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a8A_rb] the os byte's read (+ 0x4eb0 -> + 0x4ee8) and the xflags byte's (+ 0x4f00 -> + 0x4f38): the same
      instructions at two places (a1 = frame_end): a3 = the byte, or 0. One statement over the start and the end *)
  Lemma a8A_rb : forall (ST EN : Z), (ST = A8_ROS /\ EN = A8_OS) \/ (ST = A8_RXF /\ EN = A8_XF) ->
    forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) x12 (wz (u8_val v P))
                                 y14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz EN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz ST) fc None m (seg_rom psegs)).
  Proof.
    intros ST EN SE. intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (*      /       the two places walked one step per sentence (11-15's one `all:` block took 2.29 s user here, round
       aw2); the same steps in each bullet *)
    destruct SE as [(-> & ->)|(-> & ->)]; unfold A8_ROS, A8_OS, A8_RXF, A8_XF in *.
    - (* the os byte: ld a0,16(s10) pc ; bgeu a0,a1 *)
      zstep. zstep.
      destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
      + brF_f BB. try clear BB.
        rd_hitS v P. rd_rwS v P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * subst ks. zstep. brF_t0 G4.
          (* lbu a3,0(a0) ; j *)
          zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowS v ks.
          zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + (* the frame is exhausted: bgeu taken ; li a3,0 *)
        brF_t BB. try clear BB. zstep.
        rd_missS v P. rd_rwS v P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the xflags byte: the same steps *)
      zstep. zstep.
      destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
      + brF_f BB. try clear BB.
        rd_hitS v P. rd_rwS v P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * subst ks. zstep. brF_t0 G4.
          zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowS v ks.
          zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + brF_t BB. try clear BB. zstep.
        rd_missS v P. rd_rwS v P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a8A_t1] + 0x4d64: flag 1's take and h->text's store: a2 = V.nbits - 1 ; V.bits >>= 1 ; s8 = node + 16 ; its
      shadow check (a 4-byte store: lb ; bnez) ; h->text = the bit ; + 0x4d98. a2 = nbits - 1 STAYS LIVE to flag 2's
      test. The record is       's flag_take_vmc w *)
  Lemma a8A_t1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w : vmc) (w16 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng p 96 -> (vA + VSIZE <= p \/ p + 96 <= vA) ->
    (Z.shiftr (p + 16) 3 + SHB + 1 <= vA \/ vA + VSIZE <= Z.shiftr (p + 16) 3 + SHB) ->
    u8ro psegs m (Z.shiftr (p + 16) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 16) [C4 w16] ->
    rng RNG (Z.shiftr (p + 16) 3 + SHB) 1 -> rng RNG (p + 16) 4 ->
    (forall (m' : mem) (y11 y13 : word),
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584); (p + 16, p + 20)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (p + 16) [C4 (wz (Z.land (mv_bits w) 1))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.land (mv_bits w) 1)) y11
                                 (wz (mv_nbits w - 1)) y13 x14 x15 x16 x17
                                 x18 x19 x20 (wz p) (wz SHB) x23 (wz (p + 16)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_TM0) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_T1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV BR NR AMP VP VSH SH CW RS RW K.
    unfold A8_T1, A8_TM0, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 16) ltac:(lia)) as (SA & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits w)) 1) = Z.shiftr (mv_bits w) 1).
    { unfold bv_wrap. change (bv_modulus 32) with 4294967296. rewrite (Z.mod_small (mv_bits w)) by lia.
      apply bv_swrap_small. change (bv_half_modulus 32) with 2147483648.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
    assert (EN : bv_swrap 32 (mv_nbits w + -1) = mv_nbits w - 1)
      by (apply bv_swrap_small; change (bv_half_modulus 32) with 2147483648; lia).
    pose proof (munch_refl [(vA + 576, vA + 584); (p + 16, p + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* lw a2,580(s10) ; lw a0,576(s10) *)
    zstep. rewrite ?(sx32_small (mv_nbits w)) by lia. zstep. rewrite ?(sx32_small (mv_bits w)) by lia.
    (* add s8,s5,16 ; srl a1,s8,3 ; addw a2,a2,-1 ; srlw a3,a0,1 ; sw a3,576(s10) ; sw a2,580(s10) ; add a1,a1,s6 *)
    do 7 zstep.
    (* lb a1,0(a1) ; bnez a1 ; and a0,a0,1 ; sw a0,0(s8) *)
    sh1 SH. zstep. zstep. shk. zstep. zstep.
    rewrite ?EB, ?EN in V. rewrite ?EN.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM| eassumption].
  Qed.

  (** [a8A_tms] + 0x4e84 (a3 = b0, a4 = b1 << 8, a5 = b2, a6 = b3 << 8: the four bytes of the inlined 32-bit read):
      a0 = node + 24 ; its shadow check (s6) ; h->time = the four bytes put together ; + 0x4eb0 *)
  Lemma a8A_tms : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p b0 b1 b2 b3 : Z) (w24 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> mem_inv psegs m ->
    u8ro psegs m (Z.shiftr (p + 24) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 24) [C8 w24] ->
    rng RNG (Z.shiftr (p + 24) 3 + SHB) 1 -> rng RNG (p + 24) 8 ->
    (forall (m' : mem), munch [(p + 24, p + 32)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (p + 24) [C8 (wz (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216))] ->
       forall y13 y14 y17 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 24)) x11 x12 y13 y14 (wz b2)
                                 (wz (b3 * 256)) y17
                                 x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_ROS) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 (wz b0) (wz (b1 * 256)) (wz b2)
                              (wz (b3 * 256)) x17
                              x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_TMS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP B0 B1 B2 B3 MI SH CW RS RW K.
    unfold A8_TMS, A8_ROS in *.
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 24) ltac:(lia)) as (SA & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (munch_refl [(p + 24, p + 32)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add a0,s5,24 ; srl a7,a0,3 ; add a7,a7,s6 ; lbu a7,0(a7) ; beqz a7 *)
    zstep. zstep. zstep. sh1 SH. zstep. zstep. brF_t0 B.
    (* or a3,a4,a3 ; or a4,a6,a5 ; sll a4,a4,16 ; or a3,a3,a4 ; sd a3,0(a0) *)
    do 5 zstep.
    lazymatch goal with H : rw_cells _ _ (p + 24) _ |- _ => rewrite (time_lor_8 b0 b1 b2 b3) in H by lia end.
    eapply K; eassumption.
  Qed.

  (** [a8A_w4] h->os's store (+ 0x4ee8 -> + 0x4f00, the field at node + 36) and h->xflags's (+ 0x4f38 -> + 0x4f50,
      node + 32): a0 = the field's address ; its shadow check (s6 ; a 4-byte store: lb ; bnez) ; the field := a3.
      One statement over the start, the end and the offset *)
  Lemma a8A_w4 : forall (ST EN off : Z),
      (ST = A8_OS /\ EN = A8_RXF /\ off = 36) \/ (ST = A8_XF /\ EN = A8_N2 /\ off = 32) ->
    forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p bz : Z) (w0 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 0 <= bz < 256 -> mem_inv psegs m ->
    u8ro psegs m (Z.shiftr (p + off) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + off) [C4 w0] ->
    rng RNG (Z.shiftr (p + off) 3 + SHB) 1 -> rng RNG (p + off) 4 ->
    (forall (m' : mem), munch [(p + off, p + off + 4)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (p + off) [C4 (wz bz)] ->
       forall y14 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + off)) x11 x12 (wz bz) y14 x15 x16 x17
                                 x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz EN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 (wz bz) x14 x15 x16 x17
                              x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz ST) fc None m (seg_rom psegs)).
  Proof.
    intros ST EN off SE. intros until x31. intros AMP BZ MI SH CW RS RW K.
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    destruct SE as [(-> & -> & ->)|(-> & -> & ->)]; unfold A8_OS, A8_RXF, A8_XF, A8_N2 in *.
    - pose proof (PSH (p + 36) ltac:(lia)) as (SA & SEP).
      pose proof (munch_refl [(p + 36, p + 36 + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
      (* add a0,s5,36 ; srl a4,a0,3 ; add a4,a4,s6 ; lb a4,0(a4) ; bnez a4 ; sw a3,0(a0) *)
      zstep. zstep. zstep. sh1 SH. zstep. zstep. shk. zstep.
      eapply K; eassumption.
    - pose proof (PSH (p + 32) ltac:(lia)) as (SA & SEP).
      pose proof (munch_refl [(p + 32, p + 32 + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
      (* add a0,s5,32 ; srl a4,a0,3 ; add a4,a4,s6 ; lb a4,0(a4) ; bnez a4 ; sw a3,0(a0) *)
      zstep. zstep. zstep. sh1 SH. zstep. zstep. shk. zstep.
      eapply K; eassumption.
  Qed.

  (* ---- THE TAKES OF FLAGS 1 TO 3 WITH THEIR INTERMEDIATE MEMORIES (the same instructions as a8A_t1 / a8A_t2 /
     a8A_t3; one memory step per kind of store: V's reservoir | target_run's frame | the header node) ---- *)

  (** [a8A_t1s] + 0x4d64 = a8A_t1, in two memory steps: [mi] after V's reservoir stores, [m'] after h->text's *)
  Lemma a8A_t1s : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w : vmc) (w16 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng p 96 -> (vA + VSIZE <= p \/ p + 96 <= vA) ->
    (Z.shiftr (p + 16) 3 + SHB + 1 <= vA \/ vA + VSIZE <= Z.shiftr (p + 16) 3 + SHB) ->
    u8ro psegs m (Z.shiftr (p + 16) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 16) [C4 w16] ->
    rng RNG (Z.shiftr (p + 16) 3 + SHB) 1 -> rng RNG (p + 16) 4 ->
    (forall (mi m' : mem) (y11 y13 : word),
       VAT psegs mi vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs mi ->
       munch [(vA + 576, vA + 584)] m mi -> wmono psegs m mi ->
       mem_inv psegs m' -> munch [(p + 16, p + 20)] mi m' -> wmono psegs mi m' ->
       rw_cells psegs m' (p + 16) [C4 (wz (Z.land (mv_bits w) 1))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.land (mv_bits w) 1)) y11
                                 (wz (mv_nbits w - 1)) y13 x14 x15 x16 x17
                                 x18 x19 x20 (wz p) (wz SHB) x23 (wz (p + 16)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_TM0) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_T1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV BR NR AMP VP VSH SH CW RS RW K.
    unfold A8_T1, A8_TM0, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 16) ltac:(lia)) as (SA & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits w)) 1) = Z.shiftr (mv_bits w) 1).
    { unfold bv_wrap. change (bv_modulus 32) with 4294967296. rewrite (Z.mod_small (mv_bits w)) by lia.
      apply bv_swrap_small. change (bv_half_modulus 32) with 2147483648.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
    assert (EN : bv_swrap 32 (mv_nbits w + -1) = mv_nbits w - 1)
      by (apply bv_swrap_small; change (bv_half_modulus 32) with 2147483648; lia).
    pose proof (munch_refl [(vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* lw a2,580(s10) ; lw a0,576(s10) *)
    zstep. rewrite ?(sx32_small (mv_nbits w)) by lia. zstep. rewrite ?(sx32_small (mv_bits w)) by lia.
    (* add s8,s5,16 ; srl a1,s8,3 ; addw a2,a2,-1 ; srlw a3,a0,1 ; sw a3,576(s10) ; sw a2,580(s10) *)
    do 6 zstep.
    rewrite ?EB, ?EN in V. rewrite ?EN.
    (* THE MIDPOINT: V's record at the memory after its two stores ; the write set starts again from there *)
    lazymatch type of MU with
    | munch _ _ ?mi =>
        assert (V1 : VAT psegs mi vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1))) by (vat_close; exact V);
        pose proof (conj V1 (conj MI (conj MU WM))) as MID; clear V1 MU WM;
        pose proof (munch_refl [(p + 16, p + 20)] mi) as MU; pose proof (wmono_refl psegs mi) as WM
    end.
    (* add a1,a1,s6 *)
    zstep.
    (* lb a1,0(a1) ; bnez a1 ; and a0,a0,1 ; sw a0,0(s8) *)
    sh1 SH. zstep. zstep. shk. zstep. zstep.
    rewrite ?EN.
    destruct MID as (V1 & MI1 & MU1 & WM1).
    eapply K; [exact V1| exact MI1| exact MU1| exact WM1| exact MI| exact MU| exact WM| eassumption].
  Qed.

End Seg.
