(*                      (          , row A_A08): A8_segC, part 3 (stage 3: flags 2 and 3, the extra field) of the r2 port of D17b/DUA/Tr2/Sp/A8_segA.v (THE SEGMENTS OF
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

  (* ---- STAGE 3: flags 2 and 3 (hcrc, extra) ---- *)

  (** [a8A_f2] + 0x4f50 (a2 = V.nbits, a1 = frame_end): flag 2's refill when the reservoir is empty: an inlined
      byte read ; V.bits = the byte (or 0) ; V.nbits = 8 ; else nothing ; + 0x4f98. The record is       's
      flag_fill_vmc w P, written out *)
  Lemma a8A_f2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre vA w P -> 0 < mv_prog_len w ->
    shz psegs m (mv_prog w) (mv_prog_len w) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog w) (mv_prog_len w) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog w) (mv_prog_len w) -> rng RNG (shadow_of (mv_prog w)) (Z.of_nat (nshz (mv_prog w) (mv_prog_len w))) ->
    0 <= mv_nbits w < 2 ^ 31 ->
    (forall (m' : mem) (y10 y12 y13 : word),
       VAT psegs m' vA (if mv_nbits w =? 0 then set_bits (set_pc w (u8_pc w)) (u8_val w P) 8 else w) ->
       u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' -> shz psegs m' (mv_prog w) (mv_prog_len w) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end w)) y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_T2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end w)) (wz (mv_nbits w)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_N2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS NBR K. unfold A8_N2, A8_T2 in *.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bnez a2 *)
    zstep.
    destruct (Z.eq_dec (mv_nbits w) 0) as [N0|N1].
    - rewrite (proj2 (Z.eqb_eq (mv_nbits w) 0) N0) in K.
      brF_f B0. try clear B0.
      rd_preS vA w. vat_open V.
      (* ld a0,16(s10) pc ; bgeu a0,a1 *)
      zstep. zstep.
      destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
      + brF_f BB. try clear BB.
        rd_hitS w P. rd_rwS w P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * subst ks. zstep. brF_t0 G4.
          (* lbu a0,0(a0) ; j + 0x4f8c ; li a2,8 ; sw a0,576(s10) ; sw a2,580(s10) *)
          do 5 zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowS w ks.
          do 5 zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + (* the frame is exhausted: bgeu taken ; li a0,0 ; li a2,8 ; sw a0,576(s10) ; sw a2,580(s10) *)
        brF_t BB. try clear BB. do 4 zstep.
        rd_missS w P. rd_rwS w P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - rewrite (proj2 (Z.eqb_neq (mv_nbits w) 0) N1) in K.
      brF_t B0. try clear B0.
      eapply K; [exact V| exact PB| exact MI| exact SZP| exact MU| exact WM].
  Qed.

  (** [a8A_t2] + 0x4f98: flag 2's take ; s2 = node + 84 ; its shadow address parked at S1 + 168 ; its shadow check ;
      h->hcrc = the bit ; + 0x4fd0. a2 = nbits - 1 stays live *)
  Lemma a8A_t2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w : vmc) (w84 w168 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng p 96 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> p + 96 <= S1 ->
    (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> (vA + VSIZE <= p \/ p + 96 <= vA) ->
    (Z.shiftr (p + 84) 3 + SHB + 1 <= vA \/ vA + VSIZE <= Z.shiftr (p + 84) 3 + SHB) ->
    (Z.shiftr (p + 84) 3 + SHB + 1 <= S1 \/ S1 + 704 <= Z.shiftr (p + 84) 3 + SHB) ->
    u8ro psegs m (Z.shiftr (p + 84) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 84) [C4 w84] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rng RNG (Z.shiftr (p + 84) 3 + SHB) 1 -> rng RNG (p + 84) 4 -> rng RNG (S1 + 168) 8 ->
    (forall (m' : mem) (y13 y14 : word),
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584); (p + 84, p + 88); (S1 + 168, S1 + 176)] m m' ->
       wmono psegs m m' ->
       rw_cells psegs m' (p + 84) [C4 (wz (Z.land (mv_bits w) 1))] ->
       rw_cells psegs m' (S1 + 168) [C8 (wz (Z.shiftr (p + 84) 3 + SHB))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.land (mv_bits w) 1)) x11
                                 (wz (mv_nbits w - 1)) y13 y14 x15 x16 x17
                                 (wz (p + 84)) x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_N3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_T2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros V MI RV FV BR NR AMP S0 S1H PS VFR VP VSH FSH SH CW C168 RS RW R168 K.
    unfold A8_T2, A8_N3, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 84) ltac:(lia)) as (SA & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits w)) 1) = Z.shiftr (mv_bits w) 1).
    { unfold bv_wrap. change (bv_modulus 32) with 4294967296. rewrite (Z.mod_small (mv_bits w)) by lia.
      apply bv_swrap_small. change (bv_half_modulus 32) with 2147483648.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
    assert (EN : bv_swrap 32 (mv_nbits w + -1) = mv_nbits w - 1)
      by (apply bv_swrap_small; change (bv_half_modulus 32) with 2147483648; lia).
    pose proof (munch_refl [(vA + 576, vA + 584); (p + 84, p + 88); (S1 + 168, S1 + 176)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* lw a2,580(s10) ; lw a0,576(s10) *)
    zstep. rewrite ?(sx32_small (mv_nbits w)) by lia. zstep. rewrite ?(sx32_small (mv_bits w)) by lia.
    (* add s2,s5,84 ; srl a3,s2,3 ; addw a2,a2,-1 ; srlw a4,a0,1 ; sw a4,576(s10) ; sw a2,580(s10) ; add a3,a3,s6 ;
       sd a3,168(s1) *)
    do 8 zstep.
    (* lb a3,0(a3) ; bnez a3 ; and a0,a0,1 ; sw a0,0(s2) *)
    sh1 SH. zstep. zstep. shk. zstep. zstep.
    rewrite ?EB, ?EN in V. rewrite ?EN.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM| eassumption..].
  Qed.

  (** [a8A_f3] + 0x4fd0 (a2 = V.nbits, a1 = frame_end): flag 3's refill when the reservoir is empty (the read's
      base goes into a1) ; + 0x5018 *)
  Lemma a8A_f3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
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
                            F (wz A8_T3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end w)) (wz (mv_nbits w)) x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_N3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS NBR K. unfold A8_N3, A8_T3 in *.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bnez a2 *)
    zstep.
    destruct (Z.eq_dec (mv_nbits w) 0) as [N0|N1].
    - rewrite (proj2 (Z.eqb_eq (mv_nbits w) 0) N0) in K.
      brF_f B0. try clear B0.
      rd_preS vA w. vat_open V.
      (* ld a0,16(s10) pc ; bgeu a0,a1 *)
      zstep. zstep.
      destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
      + brF_f BB. try clear BB.
        rd_hitS w P. rd_rwS w P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * subst ks. zstep. brF_t0 G4.
          (* lbu a0,0(a0) ; j + 0x500c ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
          do 5 zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowS w ks.
          do 5 zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + (* the frame is exhausted: bgeu taken ; li a0,0 ; li a1,8 ; sw a0,576(s10) ; sw a1,580(s10) *)
        brF_t BB. try clear BB. do 4 zstep.
        rd_missS w P. rd_rwS w P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - rewrite (proj2 (Z.eqb_neq (mv_nbits w) 0) N1) in K.
      brF_t B0. try clear B0.
      eapply K; [exact V| exact PB| exact MI| exact SZP| exact MU| exact WM].
  Qed.

  (** [a8A_t3] + 0x5018: flag 3's take (a2 = the bit) ; a0 = node + 48 (&h->extra_len), parked at S1 + 176 ; the
      bit clear -> flag 4's test + 0x5150 | the extra field + 0x5040 *)
  Lemma a8A_t3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w : vmc) (w176 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rng RNG (S1 + 176) 8 ->
    (Z.land (mv_bits w) 1 = 0 -> forall (m' : mem) (y11 : word),
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584); (S1 + 176, S1 + 184)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 176) [C8 (wz (p + 48))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 48)) y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_S4) fc None m' (seg_rom psegs))) ->
    (Z.land (mv_bits w) 1 = 1 -> forall (m' : mem) (y11 : word),
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584); (S1 + 176, S1 + 184)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 176) [C8 (wz (p + 48))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 48)) y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_EX) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_T3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV BR NR S0 S1H VFR C176 R176 K0 K1.
    unfold A8_T3, A8_S4, A8_EX, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits w)) 1) = Z.shiftr (mv_bits w) 1).
    { unfold bv_wrap. change (bv_modulus 32) with 4294967296. rewrite (Z.mod_small (mv_bits w)) by lia.
      apply bv_swrap_small. change (bv_half_modulus 32) with 2147483648.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
    assert (FLR : Z.land (mv_bits w) 1 = 0 \/ Z.land (mv_bits w) 1 = 1)
      by (replace (Z.land (mv_bits w) 1) with (mv_bits w mod 2) by (symmetry; apply (Z.land_ones (mv_bits w) 1); lia);
          Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(vA + 576, vA + 584); (S1 + 176, S1 + 184)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* lw a0,580(s10) ; lw a1,576(s10) *)
    zstep. rewrite ?(sx32_small (mv_nbits w)) by lia. zstep. rewrite ?(sx32_small (mv_bits w)) by lia.
    (* add a0,a0,-1 ; and a2,a1,1 ; srlw a1,a1,1 ; sw a1,576(s10) ; sw a0,580(s10) ; add a0,s5,48 ; sd a0,176(s1) ;
       beqz a2 *)
    do 8 zstep.
    rewrite ?EB in V.
    set (fl := Z.land (mv_bits w) 1) in *. clearbody fl.
    destruct FLR as [F0|F1].
    - subst fl. brF_t B0. try clear B0.
      eapply K0; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM| eassumption].
    - subst fl. brF_f B0. try clear B0.
      eapply K1; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM| eassumption].
  Qed.

  (* ---- STAGE 3, THE REST: the extra field ---- *)

  (** [a8A_ex1] + 0x5040: [S1 + 152] := s2 (&h->hcrc, parked) ; [S1 + 160] := s8 (the gz_header, parked) ; s8 = s4
      (the op index, kept) ; dsl_take(V, 256, &len) with len's slot S1 + 592 *)
  Lemma a8A_ex1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w152 w160 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (S1 + 152) [C8 w152] -> rw_cells psegs m (S1 + 160) [C8 w160] ->
    rng RNG (S1 + 152) 8 -> rng RNG (S1 + 160) 8 ->
    (forall m', munch [(S1 + 152, S1 + 160); (S1 + 160, S1 + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 152) [C8 x18] -> rw_cells psegs m' (S1 + 160) [C8 x24] ->
       evtF psegs RNG Q (MS (mkR (wz A8_RET_TAKE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 256) (wz (S1 + 592))
                                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x20 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_take) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_EX) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MI C152 C160 R152 R160 K. unfold A8_EX, A8_RET_TAKE in *.
    pose proof (munch_refl [(S1 + 152, S1 + 160); (S1 + 160, S1 + 168)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd s2,152(s1) ; sd s8,160(s1) ; mv s8,s4 ; li a1,256 ; add a2,s1,592 ; mv a0,s10 ; jal dsl_take *)
    do 7 zstep.
    eapply K; eassumption.
  Qed.

  (** [a8A_ex2] back from dsl_take (a0 = the bytes): s4 = len (the slot S1 + 592) ; len > 65536 -> + 0x5140 |
      a2 = the bytes ; s2 = len + 16 ; the inlined dsl_zalloc's live cap (V.live + len + 16 over 4 MiB -> + 0x5140) |
      the bytes parked at S1 + 144 ; tramp_alloc_raw_malloc(len + 16) *)
  Lemma a8A_ex2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (srcp len used : Z) (w144 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= srcp < 2 ^ 64 -> 0 <= len < 2 ^ 64 -> 0 <= used < 2 ^ 62 ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> (vA + 648 <= S1 \/ S1 + 704 <= vA) ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 592) [C8 (wz len)] -> rw_cells psegs m (S1 + 144) [C8 w144] ->
    rw_cells psegs m (vA + 184) [C8 (wz used)] ->
    rng RNG (S1 + 592) 8 -> rng RNG (S1 + 144) 8 -> rng RNG (vA + 184) 8 ->
    ((65536 < len \/ 4194304 < used + (len + 16)) -> forall y10 y11 y12 y18 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 y18 x19 (wz len) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_XE) fc None m (seg_rom psegs))) ->
    (len <= 65536 -> used + (len + 16) <= 4194304 -> forall m' : mem,
       munch [(S1 + 144, S1 + 152)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 144) [C8 (wz srcp)] ->
       forall y11 : word,
       evtF psegs RNG Q (MS (mkR (wz A8_RET_MAL2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (len + 16)) y11 (wz srcp)
                                 x13 x14 x15 x16 x17
                                 (wz (len + 16)) x19 (wz len) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz srcp) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_TAKE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SR LR UR S0 S1H V0 VH VFR MI C592 C144 CV8 R592 R144 RV8 KS KM.
    unfold A8_RET_TAKE, A8_XE, A8_RET_MAL2 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x505c))) by (cbn; lia).
    pose proof (munch_refl [(S1 + 144, S1 + 152)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld s4,592(s1) ; lui a1,0x10 ; bltu a1,s4 *)
    zstep. zstep. zstep.
    destruct (Z_le_dec len 65536) as [LE|GT].
    - brF_f B0. try clear B0.
      (* mv a2,a0 ; ld a0,184(s10) ; add s2,s4,16 ; add a0,a0,s2 ; lui a1,0x400 ; bltu a1,a0 *)
      do 6 zstep.
      destruct (Z_le_dec (used + (len + 16)) 4194304) as [LE2|GT2].
      + brF_f B1. try clear B1.
        (* mv a0,s2 ; sd a2,144(s1) ; jal tramp_alloc_raw_malloc *)
        zstep. zstep. zstep.
        eapply KM; [exact LE| exact LE2| eassumption..].
      + brF_t B1. try clear B1. eapply KS. right. lia.
    - brF_t B0. try clear B0. eapply KS. left. lia.
  Qed.

  (** [a8A_ex3] back from the malloc (a0 = p2): p2 == NULL -> + 0x5140 | s6 = p2 ; __asan_memset(p2, 0, len + 16) *)
  Lemma a8A_ex3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p2 : Z) (szw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p2 < 2 ^ 64 ->
    (p2 = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p2) x11 x12 x13 x14 x15 x16 x17
                                 szw x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_XE) fc None m (seg_rom psegs))) ->
    (p2 <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A8_RET_MSET2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p2) (wz 0) szw
                                 x13 x14 x15 x16 x17 szw x19 x20 x21 (wz p2) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p2) x11 x12 x13 x14 x15 x16 x17
                              szw x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_MAL2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR K0 K1. unfold A8_RET_MAL2, A8_RET_MSET2, A8_XE in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x508c))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec p2 0) as [P0|P1].
    - subst p2. brF_t B0. try clear B0. exact (K0 eq_refl).
    - brF_f B0. try clear B0.
      (* mv s6,a0 ; li a1,0 ; mv a2,s2 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [a8A_ex4] back from the memset (s6 = p2, s2 = len + 16, s4 = len): the node's header behind its two shadow
      checks (the shadow base from S1 + 456 into a2), [p2] = V.arena, [p2 + 8] = len + 16, V.arena = p2, V.live +=
      len + 16 ; s6 = p2 + 16 (the copy) ; a1 = the bytes (parked at S1 + 144) ; len == 0 -> h->extra's store
      + 0x5108 | __asan_memcpy(copy, bytes, len) *)
  Lemma a8A_ex4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p2 len used srcp : Z) (hd n0 n1 : word)
      (y1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p2 (len + 16) -> 0 <= len <= 65536 -> 0 <= used < 2 ^ 62 -> 0 <= srcp < 2 ^ 64 ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> (vA + 648 <= S1 \/ S1 + 704 <= vA) ->
    mem_inv psegs m ->
    p2 + (len + 16) <= S1 ->
    u8ro psegs m (Z.shiftr p2 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p2 + 8) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 144) [C8 (wz srcp)] ->
    rw_cells psegs m (vA + 176) [C8 hd] -> rw_cells psegs m (vA + 184) [C8 (wz used)] ->
    rw_cells psegs m p2 [C8 n0] -> rw_cells psegs m (p2 + 8) [C8 n1] ->
    (p2 + 16 <= vA + 176 \/ vA + 192 <= p2) ->
    rng RNG (Z.shiftr p2 3 + SHB) 1 -> rng RNG (Z.shiftr (p2 + 8) 3 + SHB) 1 ->
    rng RNG (S1 + 496) 8 -> rng RNG (S1 + 456) 8 -> rng RNG (S1 + 144) 8 ->
    rng RNG (vA + 176) 8 -> rng RNG (vA + 184) 8 -> rng RNG p2 8 -> rng RNG (p2 + 8) 8 ->
    (len = 0 -> forall m' : mem, munch [(p2, p2 + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' p2 [C8 hd] -> rw_cells psegs m' (p2 + 8) [C8 (wz (len + 16))] ->
       rw_cells psegs m' (vA + 176) [C8 (wz p2)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + (len + 16)))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (used + (len + 16))) (wz srcp) (wz SHB)
                                 x13 x14 x15 x16 x17
                                 (wz (len + 16)) x19 (wz len) x21 (wz (p2 + 16)) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A8_XS) fc None m' (seg_rom psegs))) ->
    (len <> 0 -> forall m' : mem, munch [(p2, p2 + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' p2 [C8 hd] -> rw_cells psegs m' (p2 + 8) [C8 (wz (len + 16))] ->
       rw_cells psegs m' (vA + 176) [C8 (wz p2)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + (len + 16)))] ->
       evtF psegs RNG Q (MS (mkR (wz A8_XS) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p2 + 16)) (wz srcp) (wz len)
                                 x13 x14 x15 x16 x17
                                 (wz (len + 16)) x19 (wz len) x21 (wz (p2 + 16)) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memcpy) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                              (wz (len + 16)) x19 (wz len) x21 (wz p2) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_RET_MSET2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros AMP LR UR SR S0 S1H V0 VH VFR MI PS SH0 SH8 C496 C456 C144 CV0 CV8 CP0 CP8 SEPV
           R0 R8 R496 R456 R144 RV0 RV8 RP0 RP8 KZ KC.
    unfold A8_RET_MSET2, A8_XS in *.
    pose proof (blk_factsS p2 (len + 16) ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p2 ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p2 + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x50a0))) by (cbn; lia).
    pose proof (munch_refl [(p2, p2 + 16); (vA + 176, vA + 192)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* srl a0,s6,3 ; ld a2,456(s1) ; add a0,a0,a2 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. zstep. sh1 SH0. zstep. zstep. brF_t0 B0.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s6,8 ; sd a1,0(s6) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,a2 ; lbu a1,0(a1) ; beqz a1 *)
    zstep. zstep. sh1 SH8. zstep. zstep. brF_t0 B1.
    (* sd s2,8(s6) ; ld a0,184(s10) ; add a0,a0,s2 ; sd s6,176(s10) ; sd a0,184(s10) ; add s6,s6,16 ;
       ld a1,144(s1) ; beqz s4 *)
    do 8 zstep.
    destruct (Z.eq_dec len 0) as [L0|L1].
    - brF_t B2. try clear B2. eapply KZ; [exact L0| eassumption..].
    - brF_f B2. try clear B2.
      (* mv a0,s6 ; mv a2,s4 ; jal __asan_memcpy *)
      zstep. zstep. zstep.
      eapply KC; [exact L1| eassumption..].
  Qed.

  (** [a8A_xs] + 0x5108 (s6 = the copy, s4 = len): h->extra (node + 40) behind its shadow check (the shadow base from
      S1 + 456) ; h->extra_len (its address from S1 + 176) behind its shadow check ; + 0x5140 *)
  Lemma a8A_xs : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p q2 len : Z) (w40 w48 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 0 <= q2 < 2 ^ 64 -> 0 <= len <= 65536 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> p + 96 <= S1 ->
    mem_inv psegs m ->
    u8ro psegs m (Z.shiftr (p + 40) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (p + 48) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 40) [C8 w40] -> rw_cells psegs m (p + 48) [C4 w48] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rw_cells psegs m (S1 + 176) [C8 (wz (p + 48))] ->
    rng RNG (Z.shiftr (p + 40) 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 48) 3 + SHB) 1 -> rng RNG (p + 40) 12 ->
    rng RNG (S1 + 456) 8 -> rng RNG (S1 + 176) 8 ->
    (forall m' : mem, munch [(p + 40, p + 48); (p + 48, p + 52)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (p + 40) [C8 (wz q2)] -> rw_cells psegs m' (p + 48) [C4 (wz len)] ->
       forall y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 48)) y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz len) (wz p) (wz q2) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_XE) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz len) (wz p) (wz q2) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_XS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP QR LR S0 S1H PS MI SH40 SH48 C40 C48 C456 C176 R40 R48 RB R456 R176 K.
    unfold A8_XS, A8_XE in *.
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 40) ltac:(lia)) as (SA40 & SEP40). pose proof (PSH (p + 48) ltac:(lia)) as (SA48 & SEP48).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (munch_refl [(p + 40, p + 48); (p + 48, p + 52)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add a0,s5,40 ; srl a1,a0,3 ; ld a2,456(s1) ; add a1,a1,a2 ; lbu a1,0(a1) ; beqz a1 *)
    zstep. zstep. zstep. zstep. sh1 SH40. zstep. zstep. brF_t0 B0.
    (* sd s6,40(s5) ; ld a0,176(s1) ; srl a1,a0,3 ; add a1,a1,a2 *)
    zstep. zstep. zstep. zstep.
    (* lb a2,0(a1) ; bnez a2 ; sw s4,0(a0) *)
    sh1 SH48. zstep. zstep. shk. zstep.
    eapply K; eassumption.
  Qed.

  (** [a8A_xsr]: the same at the memcpy's return *)
  Lemma a8A_xsr : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p q2 len : Z) (w40 w48 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p 96 -> 0 <= q2 < 2 ^ 64 -> 0 <= len <= 65536 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> p + 96 <= S1 ->
    mem_inv psegs m ->
    u8ro psegs m (Z.shiftr (p + 40) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (p + 48) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 40) [C8 w40] -> rw_cells psegs m (p + 48) [C4 w48] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rw_cells psegs m (S1 + 176) [C8 (wz (p + 48))] ->
    rng RNG (Z.shiftr (p + 40) 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 48) 3 + SHB) 1 -> rng RNG (p + 40) 12 ->
    rng RNG (S1 + 456) 8 -> rng RNG (S1 + 176) 8 ->
    (forall m' : mem, munch [(p + 40, p + 48); (p + 48, p + 52)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (p + 40) [C8 (wz q2)] -> rw_cells psegs m' (p + 48) [C4 (wz len)] ->
       forall y11 y12 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 48)) y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz len) (wz p) (wz q2) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_XE) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz len) (wz p) (wz q2) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A8_XS)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMP QR LR S0 S1H PS MI SH40 SH48 C40 C48 C456 C176 R40 R48 RB R456 R176 K.
    rewrite (ret_pc_even A8_XS) by (unfold A8_XS; cbn; lia).
    exact (a8A_xs Q RNG m p q2 len w40 w48 y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27
             x28 x29 x30 x31 AMP QR LR S0 S1H PS MI SH40 SH48 C40 C48 C456 C176 R40 R48 RB R456 R176 K).
  Qed.

  (** [a8A_xe] + 0x5140: s6 = [S1 + 456] (the shadow base back) ; s4 = s8 (the op index back) ; s8 = [S1 + 160]
      (the gz_header back) ; s2 = [S1 + 152] (&h->hcrc back) ; + 0x5150 *)
  Lemma a8A_xe : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w160 w152 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rw_cells psegs m (S1 + 160) [C8 w160] ->
    rw_cells psegs m (S1 + 152) [C8 w152] ->
    rng RNG (S1 + 456) 8 -> rng RNG (S1 + 160) 8 -> rng RNG (S1 + 152) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              w152 x19 x24 x21 (wz SHB) x23 w160 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_S4) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_XE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H C456 C160 C152 R456 R160 R152 K. unfold A8_XE, A8_S4 in *.
    (* ld s6,456(s1) ; mv s4,s8 ; ld s8,160(s1) ; ld s2,152(s1) *)
    do 4 zstep. exact K.
  Qed.

  (** [a8A_t2s] + 0x4f98 = a8A_t2, in two memory steps: [m2] after V's reservoir stores, [m'] after the frame's
      word 168 and h->hcrc (r2 parks no word before the take; 11-15's first step, the frame's word 224, is gone) *)
  Lemma a8A_t2s : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w : vmc) (w84 w168 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng p 96 -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> p + 96 <= S1 ->
    (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> (vA + VSIZE <= p \/ p + 96 <= vA) ->
    (Z.shiftr (p + 84) 3 + SHB + 1 <= vA \/ vA + VSIZE <= Z.shiftr (p + 84) 3 + SHB) ->
    (Z.shiftr (p + 84) 3 + SHB + 1 <= S1 \/ S1 + 704 <= Z.shiftr (p + 84) 3 + SHB) ->
    u8ro psegs m (Z.shiftr (p + 84) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (p + 84) [C4 w84] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rng RNG (Z.shiftr (p + 84) 3 + SHB) 1 -> rng RNG (p + 84) 4 -> rng RNG (S1 + 168) 8 ->
    (forall (m2 m' : mem) (y13 y14 : word),
       VAT psegs m2 vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m2 ->
       munch [(vA + 576, vA + 584)] m m2 -> wmono psegs m m2 ->
       mem_inv psegs m' -> munch [(p + 84, p + 88); (S1 + 168, S1 + 176)] m2 m' -> wmono psegs m2 m' ->
       rw_cells psegs m' (p + 84) [C4 (wz (Z.land (mv_bits w) 1))] ->
       rw_cells psegs m' (S1 + 168) [C8 (wz (Z.shiftr (p + 84) 3 + SHB))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.land (mv_bits w) 1)) x11
                                 (wz (mv_nbits w - 1)) y13 y14 x15 x16 x17
                                 (wz (p + 84)) x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_N3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_T2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros V MI RV FV BR NR AMP S0 S1H PS VFR VP VSH FSH SH CW C168 RS RW R168 K.
    unfold A8_T2, A8_N3, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    pose proof (blk_factsS p 96 ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH (p + 84) ltac:(lia)) as (SA & SEP).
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
    (* add s2,s5,84 ; srl a3,s2,3 ; addw a2,a2,-1 ; srlw a4,a0,1 ; sw a4,576(s10) ; sw a2,580(s10) *)
    do 6 zstep.
    rewrite ?EB, ?EN in V. rewrite ?EN.
    (* THE MIDPOINT: V's record at the memory after its two stores *)
    lazymatch type of MU with
    | munch _ _ ?mi =>
        assert (V2 : VAT psegs mi vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1))) by (vat_close; exact V);
        pose proof (conj V2 (conj MI (conj MU WM))) as MID2; clear V2 MU WM;
        pose proof (munch_refl [(p + 84, p + 88); (S1 + 168, S1 + 176)] mi) as MU; pose proof (wmono_refl psegs mi) as WM
    end.
    (* add a3,a3,s6 ; sd a3,168(s1) *)
    do 2 zstep.
    (* lb a3,0(a3) ; bnez a3 ; and a0,a0,1 ; sw a0,0(s2) *)
    sh1 SH. zstep. zstep. shk. zstep. zstep.
    rewrite ?EN.
    destruct MID2 as (V2 & MI2 & MU2 & WM2).
    eapply K; [exact V2| exact MI2| exact MU2| exact WM2| exact MI| exact MU| exact WM| eassumption..].
  Qed.

  (** [a8A_t3s] + 0x5018 = a8A_t3, in two memory steps: [mi] after V's reservoir stores, [m'] after the frame's
      word 176 *)
  Lemma a8A_t3s : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w : vmc) (w176 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rng RNG (S1 + 176) 8 ->
    (Z.land (mv_bits w) 1 = 0 -> forall (mi m' : mem) (y11 : word),
       VAT psegs mi vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs mi ->
       munch [(vA + 576, vA + 584)] m mi -> wmono psegs m mi ->
       mem_inv psegs m' -> munch [(S1 + 176, S1 + 184)] mi m' -> wmono psegs mi m' ->
       rw_cells psegs m' (S1 + 176) [C8 (wz (p + 48))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 48)) y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_S4) fc None m' (seg_rom psegs))) ->
    (Z.land (mv_bits w) 1 = 1 -> forall (mi m' : mem) (y11 : word),
       VAT psegs mi vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs mi ->
       munch [(vA + 576, vA + 584)] m mi -> wmono psegs m mi ->
       mem_inv psegs m' -> munch [(S1 + 176, S1 + 184)] mi m' -> wmono psegs mi m' ->
       rw_cells psegs m' (S1 + 176) [C8 (wz (p + 48))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 48)) y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_EX) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_T3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV BR NR S0 S1H VFR C176 R176 K0 K1.
    unfold A8_T3, A8_S4, A8_EX, VSIZE in *.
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
    (* add a0,a0,-1 ; and a2,a1,1 ; srlw a1,a1,1 ; sw a1,576(s10) ; sw a0,580(s10) *)
    do 5 zstep.
    rewrite ?EB in V.
    (* THE MIDPOINT: V's record at the memory after its two stores *)
    lazymatch type of MU with
    | munch _ _ ?mi =>
        assert (V1 : VAT psegs mi vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1))) by (vat_close; exact V);
        pose proof (conj V1 (conj MI (conj MU WM))) as MID; clear V1 MU WM;
        pose proof (munch_refl [(S1 + 176, S1 + 184)] mi) as MU; pose proof (wmono_refl psegs mi) as WM
    end.
    (* add a0,s5,48 ; sd a0,176(s1) ; beqz a2 *)
    do 3 zstep.
    destruct MID as (V1 & MI1 & MU1 & WM1).
    set (fl := Z.land (mv_bits w) 1) in *. clearbody fl.
    destruct FLR as [F0|F1].
    - subst fl. brF_t B0. try clear B0.
      eapply K0; [reflexivity| exact V1| exact MI1| exact MU1| exact WM1| exact MI| exact MU| exact WM| eassumption].
    - subst fl. brF_f B0. try clear B0.
      eapply K1; [reflexivity| exact V1| exact MI1| exact MU1| exact WM1| exact MI| exact MU| exact WM| eassumption].
  Qed.

End Seg.
