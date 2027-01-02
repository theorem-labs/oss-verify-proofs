(*                      (          , row A_A08): A8_segD, part 4 (flags 4 and 5, the name, the comment, deflateSetHeader, the note) of the r2 port of D17b/DUA/Tr2/Sp/A8_segA.v (THE SEGMENTS OF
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

  (* ---- STAGE 3, THE REST: flags 4 and 5, the name, the comment ---- *)

  (** [a8A_f4] + 0x5150: flag 4's refill: a0 = V.nbits ; not 0 -> the take + 0x519c | an inlined byte read (the
      shadow base s6 ; the `bnez -> and ; blt` slow path) ; V.bits = the byte (or 0) ; V.nbits = 8. The record is
            's flag_fill_vmc w P, written out *)
  Lemma a8A_f4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre vA w P -> 0 < mv_prog_len w ->
    shz psegs m (mv_prog w) (mv_prog_len w) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog w) (mv_prog_len w) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog w) (mv_prog_len w) -> rng RNG (shadow_of (mv_prog w)) (Z.of_nat (nshz (mv_prog w) (mv_prog_len w))) ->
    0 <= mv_nbits w < 2 ^ 31 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (if mv_nbits w =? 0 then set_bits (set_pc w (u8_pc w)) (u8_val w P) 8 else w) ->
       u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' -> shz psegs m' (mv_prog w) (mv_prog_len w) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_T4) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_S4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS NBR K. unfold A8_S4, A8_T4 in *.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* THE FIRST STEP READS V (lw a0,580(s10)) BEFORE rd_preS RUNS: V's bounds and its footprint with the literal size *)
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in RV; lia).
    pose proof FV as FV0. unfold VSIZE in FV0.
    vat_open V.
    (* lw a0,580(s10) ; bnez a0 *)
    zstep. rewrite ?(sx32_small (mv_nbits w)) by lia. zstep.
    destruct (Z.eq_dec (mv_nbits w) 0) as [N0|N1].
    - rewrite (proj2 (Z.eqb_eq (mv_nbits w) 0) N0) in K.
      brF_f B0. try clear B0.
      rd_preS vA w.
      (* ld a0,16(s10) pc ; ld a1,32(s10) frame_end ; bgeu a0,a1 *)
      zstep. zstep. zstep.
      destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
      + brF_f BB. try clear BB.
        rd_hitS w P. rd_rwS w P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * (* bnez a1 (not taken) ; lbu a0,0(a0) ; j ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
          subst ks. zstep. shk.
          do 5 zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowB_8 w ks.
          do 5 zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + (* the frame is exhausted: bgeu taken ; li a0,0 ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
        brF_t BB. try clear BB. do 4 zstep.
        rd_missS w P. rd_rwS w P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - rewrite (proj2 (Z.eqb_neq (mv_nbits w) 0) N1) in K.
      brF_t B0. try clear B0.
      eapply K; [vat_close; exact V| exact PB| exact MI| exact SZP| exact MU| exact WM].
  Qed.

  (** [a8A_f5] + 0x51e4: flag 5's refill, as flag 4's but the read takes the shadow base from the frame's slot 456
      (s6 holds &h->name here): seven address steps *)
  Lemma a8A_f5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre vA w P -> 0 < mv_prog_len w ->
    shz psegs m (mv_prog w) (mv_prog_len w) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog w) (mv_prog_len w) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog w) (mv_prog_len w) -> rng RNG (shadow_of (mv_prog w)) (Z.of_nat (nshz (mv_prog w) (mv_prog_len w))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rng RNG (S1 + 456) 8 ->
    0 <= mv_nbits w < 2 ^ 31 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (if mv_nbits w =? 0 then set_bits (set_pc w (u8_pc w)) (u8_val w P) 8 else w) ->
       u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' -> shz psegs m' (mv_prog w) (mv_prog_len w) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_T5) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_S5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 S1H VFR C456 R456 NBR K. unfold A8_S5, A8_T5 in *.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in RV; lia).
    pose proof FV as FV0. unfold VSIZE in FV0.
    vat_open V.
    (* lw a0,580(s10) ; bnez a0 *)
    zstep. rewrite ?(sx32_small (mv_nbits w)) by lia. zstep.
    destruct (Z.eq_dec (mv_nbits w) 0) as [N0|N1].
    - rewrite (proj2 (Z.eqb_eq (mv_nbits w) 0) N0) in K.
      brF_f B0. try clear B0.
      rd_preS vA w.
      (* ld a0,16(s10) pc ; ld a1,32(s10) frame_end ; bgeu a0,a1 *)
      zstep. zstep. zstep.
      destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
      + brF_f BB. try clear BB.
        (* ld a1,0(s10) ; add a2,a0,1 ; sd a2,16(s10) ; add a0,a1,a0 ; srl a1,a0,3 ; ld a2,456(s1) ; add a1,a1,a2 *)
        rd_hit0S w P; do 7 zstep; rd_hit1S w P. rd_rwS w P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * (* bnez a1 (not taken) ; lbu a0,0(a0) ; j ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
          subst ks. zstep. shk.
          do 5 zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowB_8 w ks.
          do 5 zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + (* the frame is exhausted: bgeu taken ; li a0,0 ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
        brF_t BB. try clear BB. do 4 zstep.
        rd_missS w P. rd_rwS w P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - rewrite (proj2 (Z.eqb_neq (mv_nbits w) 0) N1) in K.
      brF_t B0. try clear B0.
      eapply K; [vat_close; exact V| exact PB| exact MI| exact SZP| exact MU| exact WM].
  Qed.

  (** [a8A_t4] + 0x519c: flag 4's take (a2 = the bit) ; s6 = node + 56 (&h->name) ; the bit clear -> flag 5's test
      + 0x51e4 | the name + 0x51c0 *)
  Lemma a8A_t4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w : vmc)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    (Z.land (mv_bits w) 1 = 0 -> forall (m' : mem) (y10 y11 : word),
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz p) (wz (p + 56)) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_S5) fc None m' (seg_rom psegs))) ->
    (Z.land (mv_bits w) 1 = 1 -> forall (m' : mem) (y10 y11 : word),
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz p) (wz (p + 56)) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_NM) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_T4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV BR NR K0 K1.
    unfold A8_T4, A8_S5, A8_NM, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits w)) 1) = Z.shiftr (mv_bits w) 1).
    { unfold bv_wrap. change (bv_modulus 32) with 4294967296. rewrite (Z.mod_small (mv_bits w)) by lia.
      apply bv_swrap_small. change (bv_half_modulus 32) with 2147483648.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
    assert (FLR : Z.land (mv_bits w) 1 = 0 \/ Z.land (mv_bits w) 1 = 1)
      by (replace (Z.land (mv_bits w) 1) with (mv_bits w mod 2) by (symmetry; apply (Z.land_ones (mv_bits w) 1); lia);
          Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* lw a0,580(s10) ; lw a1,576(s10) *)
    zstep. rewrite ?(sx32_small (mv_nbits w)) by lia. zstep. rewrite ?(sx32_small (mv_bits w)) by lia.
    (* add a0,a0,-1 ; and a2,a1,1 ; srlw a1,a1,1 ; sw a1,576(s10) ; sw a0,580(s10) ; add s6,s5,56 ; beqz a2 *)
    do 7 zstep.
    rewrite ?EB in V.
    set (fl := Z.land (mv_bits w) 1) in *. clearbody fl.
    destruct FLR as [F0|F1].
    - subst fl. brF_t B0. try clear B0.
      eapply K0; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM].
    - subst fl. brF_f B0. try clear B0.
      eapply K1; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.

  (** [a8A_t5] + 0x5234: [S1 + 424] := s4 (the op index, for the join) ; flag 5's take (a2 = the bit) ; s4 = node + 72
      (&h->comment) ; the bit clear -> deflateSetHeader's call + 0x5280 | the comment + 0x525c *)
  Lemma a8A_t5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w : vmc) (w424 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 424) [C8 w424] -> rng RNG (S1 + 424) 8 ->
    (Z.land (mv_bits w) 1 = 0 -> forall (m' : mem) (y10 y11 : word),
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584); (S1 + 424, S1 + 432)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 424) [C8 x20] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 (wz (p + 72)) (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_SH) fc None m' (seg_rom psegs))) ->
    (Z.land (mv_bits w) 1 = 1 -> forall (m' : mem) (y10 y11 : word),
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584); (S1 + 424, S1 + 432)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 424) [C8 x20] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 (wz (p + 72)) (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_CM) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_T5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV BR NR S0 S1H VFR C424 R424 K0 K1.
    unfold A8_T5, A8_SH, A8_CM, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits w)) 1) = Z.shiftr (mv_bits w) 1).
    { unfold bv_wrap. change (bv_modulus 32) with 4294967296. rewrite (Z.mod_small (mv_bits w)) by lia.
      apply bv_swrap_small. change (bv_half_modulus 32) with 2147483648.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
    assert (FLR : Z.land (mv_bits w) 1 = 0 \/ Z.land (mv_bits w) 1 = 1)
      by (replace (Z.land (mv_bits w) 1) with (mv_bits w mod 2) by (symmetry; apply (Z.land_ones (mv_bits w) 1); lia);
          Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(vA + 576, vA + 584); (S1 + 424, S1 + 432)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* sd s4,424(s1) ; lw a0,580(s10) ; lw a1,576(s10) *)
    zstep. zstep. rewrite ?(sx32_small (mv_nbits w)) by lia. zstep. rewrite ?(sx32_small (mv_bits w)) by lia.
    (* add a0,a0,-1 ; and a2,a1,1 ; srlw a1,a1,1 ; sw a1,576(s10) ; sw a0,580(s10) ; add s4,s5,72 ; beqz a2 *)
    do 7 zstep.
    rewrite ?EB in V.
    set (fl := Z.land (mv_bits w) 1) in *. clearbody fl.
    destruct FLR as [F0|F1].
    - subst fl. brF_t B0. try clear B0.
      eapply K0; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM| eassumption].
    - subst fl. brF_f B0. try clear B0.
      eapply K1; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM| eassumption].
  Qed.

  (** [a8A_cs] the name's dsl_cstr call (+ 0x51c0, ra + 0x51c8) and the comment's (+ 0x525c, ra + 0x5264): a0 = V ;
      jal dsl_cstr. One statement over the start and the return address *)
  Lemma a8A_cs : forall (ST RA : Z), (ST = A8_NM /\ RA = A8_RET_NM) \/ (ST = A8_CM /\ RA = A8_RET_CM) ->
    forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz RA) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_cstr) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz ST) fc None m (seg_rom psegs)).
  Proof.
    intros ST RA SE. intros until x31. intros K.
    destruct SE as [(-> & ->)|(-> & ->)]; unfold A8_NM, A8_RET_NM, A8_CM, A8_RET_CM in *.
    all: (* mv a0,s10 ; jal dsl_cstr *) zstep; zstep; exact K.
  Qed.

  (** [a8A_nms] back from the name's dsl_cstr (a0 = the string, s6 = &h->name): its shadow check (the shadow base
      from S1 + 456) ; h->name = a0 ; + 0x51e4 *)
  Lemma a8A_nms : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p q : Z) (w56 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 0 <= q < 2 ^ 64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> p + 96 <= S1 ->
    mem_inv psegs m ->
    u8ro psegs m (Z.shiftr (p + 56) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 56) [C8 w56] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG (Z.shiftr (p + 56) 3 + SHB) 1 -> rng RNG (p + 56) 8 -> rng RNG (S1 + 456) 8 ->
    (forall m' : mem, munch [(p + 56, p + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (p + 56) [C8 (wz q)] ->
       forall y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz q) y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz p) (wz (p + 56)) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_S5) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz q) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) (wz (p + 56)) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_NM)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP QR S0 S1H PS MI SH CW C456 RS RW R456 K. unfold A8_RET_NM, A8_S5 in *.
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 56) ltac:(lia)) as (SA & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x51c8))) by (cbn; lia).
    pose proof (munch_refl [(p + 56, p + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* srl a1,s6,3 ; ld a2,456(s1) ; add a1,a1,a2 ; lbu a1,0(a1) ; beqz a1 ; sd a0,0(s6) *)
    zstep. zstep. zstep. sh1 SH. zstep. zstep. brF_t0 B. zstep.
    eapply K; eassumption.
  Qed.

  (** [a8A_cms] back from the comment's dsl_cstr (a0 = the string, s4 = &h->comment): its shadow check (the shadow
      base from S1 + 456) ; h->comment = a0 ; + 0x5280 *)
  Lemma a8A_cms : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p q : Z) (w72 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 0 <= q < 2 ^ 64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> p + 96 <= S1 ->
    mem_inv psegs m ->
    u8ro psegs m (Z.shiftr (p + 72) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 72) [C8 w72] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rng RNG (Z.shiftr (p + 72) 3 + SHB) 1 -> rng RNG (p + 72) 8 -> rng RNG (S1 + 456) 8 ->
    (forall m' : mem, munch [(p + 72, p + 80)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (p + 72) [C8 (wz q)] ->
       forall y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz q) y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz (p + 72)) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_SH) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz q) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz (p + 72)) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_CM)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP QR S0 S1H PS MI SH CW C456 RS RW R456 K. unfold A8_RET_CM, A8_SH in *.
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 72) ltac:(lia)) as (SA & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x5264))) by (cbn; lia).
    pose proof (munch_refl [(p + 72, p + 80)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* srl a1,s4,3 ; ld a2,456(s1) ; add a1,a1,a2 ; lbu a1,0(a1) ; beqz a1 ; sd a0,0(s4) *)
    zstep. zstep. zstep. sh1 SH. zstep. zstep. brF_t0 B. zstep.
    eapply K; eassumption.
  Qed.

  (* ---- STAGE 4: deflateSetHeader, the note, the end ---- *)

  (** [a8A_sh] + 0x5280: a0 = s (s3) ; a1 = the gz_header (s8) ; jal deflateSetHeader *)
  Lemma a8A_sh : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pvw hw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A8_RET_SH) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) pvw hw x12 x13 x14 x15 x16 x17
                              x18 pvw x20 x21 x22 x23 hw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_deflateSetHeader) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 pvw x20 x21 x22 x23 hw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_SH) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A8_SH, A8_RET_SH in *.
    (* mv a0,s3 ; mv a1,s8 ; jal deflateSetHeader *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a8A_nt] back from deflateSetHeader (a0 = rc; s2 = &h->hcrc, s4 = &h->comment, s5 = the node, s6 = &h->name):
      s8 = rc ; the shadow checks of extra_len (its address from S1 + 176), name, comment (the shadow base from
      S1 + 456 into a3), s6 = the shadow base ; hcrc's (its shadow address from S1 + 168) ; a1 = hn's low byte ;
      sp -= 16 ; [sp] = rc ; dsl_note(V, fmt, wb = hn's low byte - 64, extra_len, name != 0, comment != 0, hcrc,
      reset = [S1 + 248], rc on the stack) *)
  Lemma a8A_nt : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p hn el nm cm hc : Z)
      (rcw rsw : word) (j16 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> p + 96 <= S1 - 16 -> 0 <= hn < 2^64 ->
    0 <= el < 2^31 -> 0 <= nm < 2^64 -> 0 <= cm < 2^64 -> 0 <= hc < 2^31 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 168) [C8 (wz (Z.shiftr (p + 84) 3 + SHB))] ->
    rw_cells psegs m (S1 + 176) [C8 (wz (p + 48))] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 568) [CB 8 (le8 (wz hn))] -> rw_cells psegs m (S1 + 248) [C8 rsw] ->
    rw_cells psegs m (p + 48) [C4 (wz el)] -> rw_cells psegs m (p + 56) [C8 (wz nm)] ->
    rw_cells psegs m (p + 72) [C8 (wz cm)] -> rw_cells psegs m (p + 84) [C4 (wz hc)] ->
    u8ro psegs m (Z.shiftr (p + 48) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (p + 56) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 72) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (p + 84) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 - 16) [CB 8 j16] ->
    rng RNG (S1 + 168) 8 -> rng RNG (S1 + 176) 8 -> rng RNG (S1 + 456) 8 -> rng RNG (S1 + 568) 8 ->
    rng RNG (S1 + 248) 8 ->
    rng RNG (p + 48) 40 -> rng RNG (Z.shiftr (p + 48) 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 56) 3 + SHB) 1 ->
    rng RNG (Z.shiftr (p + 72) 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 84) 3 + SHB) 1 -> rng RNG (S1 - 16) 8 ->
    (forall m', munch [(S1 - 16, S1 - 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 - 16) [C8 rcw] ->
       evtF psegs RNG Q (MS (mkR (wz A8_RET_NOTE) (wz (S1 - 16)) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA)
                                 (wz A_FMT_def_headerA) (wz (hn mod 256 - 64)) (wz el) (wz (Z.b2z (0 <? nm)))
                                 (wz (Z.b2z (0 <? cm))) (wz hc) rsw
                                 (wz (p + 84)) x19 (wz (p + 72)) (wz p) (wz SHB) x23 rcw x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              (wz (p + 84)) x19 (wz (p + 72)) (wz p) (wz (p + 56)) x23 x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_SH)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros AMP S0 S1H PS HR ELR NMR CMR HCR MI C168 C176 C456 C568 C248 C48 C56 C72 C84 SH48 SH56 SH72 SH84 C16
           R168 R176 R456 R568 R248 RB RS48 RS56 RS72 RS84 R16 K.
    unfold A8_RET_SH, A8_RET_NOTE, A_FMT_def_headerA in *.
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 48) ltac:(lia)) as (SA48 & SEP48). pose proof (PSH (p + 56) ltac:(lia)) as (SA56 & SEP56).
    pose proof (PSH (p + 72) ltac:(lia)) as (SA72 & SEP72). pose proof (PSH (p + 84) ltac:(lia)) as (SA84 & SEP84).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x528c))) by (cbn; lia).
    sh1 SH48. sh1 SH56. sh1 SH72. sh1 SH84.
    pose proof (munch_refl [(S1 - 16, S1 - 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a4,176(s1) ; srl a1,a4,3 ; ld a3,456(s1) ; add a1,a1,a3 ; lb a2,0(a1) ; lbu a1,568(s1) ; mv s8,a0 ;
       bnez a2 *)
    do 8 zstep. shk.
    (* srl a0,s6,3 ; add a0,a0,a3 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. zstep. zstep. brF_t0 B1.
    (* srl a0,s4,3 ; add a0,a0,a3 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. zstep. zstep. brF_t0 B2.
    (* mv s6,a3 ; lw a3,48(s5) ; ld a0,56(s5) ; ld a2,168(s1) ; lb a2,0(a2) ; ld a5,0(s4) ; bnez a2 *)
    do 7 zstep. shk.
    (* lw a6,0(s2) ; add a2,a1,-64 ; snez a4,a0 ; snez a5,a5 ; add sp,sp,-16 ; auipc ; add a1 ; sd s8,0(sp) ;
       mv a0,s10 ; ld a7,248(s1) ; jal dsl_note *)
    replace (S1 - 16) with (S1 + -16) in C16, MU by lia.
    do 11 zstep.
    rewrite lbu_le8_0A.
    rewrite ?(sx32_small el) by lia. rewrite ?(sx32_small hc) by lia.
    replace (hn mod 256 + -64) with (hn mod 256 - 64) by lia.
    replace (S1 + -16) with (S1 - 16) in * by lia.
    eapply K; eassumption.
  Qed.

  (** [a8A_nr] back from the note (sp = S1 - 16, s8 = rc): sp += 16 ; s8 = (rc != 0) ; j the join + 0x565c *)
  Lemma a8A_nr : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz (Z.b2z (0 <? bv_unsigned rcw))) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz A8_JN) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz (S1 - 16)) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 rcw x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A8_RET_NOTE, A8_JN in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x531c))) by (cbn; lia).
    (* add sp,sp,16 *)
    zstep.
    replace (S1 - 16 + 16) with S1 by lia.
    (* snez s8,s8 ; j + 0x565c *)
    zstep. zstep.
    exact K.
  Qed.

End Seg.
