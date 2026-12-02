(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                            (8 patches). type_arm_last composed over the both type_last_regs: left's cell 392 -> 376 (the statement's one change, a number); the both IBARM / IBVARS / IBHEAD; the arm's memory is one store (the mode: no spill of left), so IBMEM comes from ibmem_gen3 alone, with put's exact cell and left's cell carried across the store. The header's words are the template's. *)
(* ZIB_A, arm group Type (g-residue,           ): the TYPE arm on the dsl ASan image over the J6BA relation, the ASan
   twin of                 last <> 0 (type_arm_last). The memory relation after the arm's stores comes from
   IbMem6a.ibmem_gen3: the new model state's state block / window (ib_sfields) restated cell by cell, the rest by
   agree_out from the old IBMEM. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type3a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* one of the frame's CONST slots *)
Ltac fs_in := unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right]).

Section ArmTypeLast.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  Lemma type_arm_last : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 376) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = TYPE -> 0 < is_last (w_s (b_w b)) < 2 ^ 31 ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ 64 -> 0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TYPE)) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M HM HA HV CL Hm Hl Hh Hb Hlf.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 12 <= FA \/ FA + 504 <= S + 8).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(unfold IB_SAVE in *; lia) P).
      unfold IB_SAVE in *. lia. }
    (* BOTH (b3): IBARM = IBFIX (six conjuncts), x27, x19, x12, x10 = x18 = -2, x17 = NF + 32, x28 = 2; IBVARS =
       hold x25, bits x21, have x24 *)
    destruct HA as ((F2 & F8 & F9 & F23 & F3 & F4) & A27 & A19 & A12 & A10 & A18 & A17 & A28).
    destruct HV as (V25 & V21 & V24).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    assert (Sh12 : cell s6a_segs M (shadow_of (S + 12)) 1 0) by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0) by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    destruct (type_last_regs RNG M R FA S (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                (is_last (w_s (b_w b))) F9 V25 V21
                ltac:(unfold IB_SAVE in *; lia) Fa2 ltac:(lia) CS3 Hh Hb Hl DS
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) Sh12
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) (bm_last _ _ _ _ HM)
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) Sh8
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in])
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in])
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia) Am_S
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R' & MS & R25 & R21 & FR).
    exists R', (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 DONE)).
    split; [exact MS|].
    rewrite (back_step_type_last b Hm ltac:(lia)).
    set (M' := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 DONE)).
    assert (HAg : agree_out [(S + 8, 4)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
    assert (HG : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    assert (L7 : Z.land (ir_bits (w_r (b_w b))) 7 = ir_bits (w_r (b_w b)) mod 2 ^ 3)
      by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
    assert (L7r : 0 <= Z.land (ir_bits (w_r (b_w b))) 7 <= ir_bits (w_r (b_w b)))
      by (rewrite L7; pose proof (Z.mod_pos_bound (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia));
          pose proof (Z.mod_le (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia) ltac:(lia)); lia).
    (* the separations of the S + 8 store from the other ranges IBMEM keeps *)
    pose proof (bm_inrng _ _ _ _ HM) as Hrng.
    assert (DjS : forall a n, ib_rd_sw v a n -> disj_franges [(S + 8, 4)] a n)
      by (intros a n H; exact (ib_rd_sw_S v C 8 4 a n ltac:(lia) ltac:(lia) H)).
    unfold ib_arm_post. cbn [b_w bset_w].
    split.
    { split; [intros x Hx; apply HG, Hx|]. intros x X1 X2 X3 X4 X5 X6 X7 X8. subst M'.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
        try reflexivity; unfold IB_SAVE in *; lia. }
    split; [reflexivity|].
    split.
    { (* BOTH (b3): IBMEM after the mode store (M'): the arm's only store *)
      exists I0. change (bset_w b ?w) with (mkB w (b_i b) (b_o b)).
      apply (ibmem_gen3 v b _ (b_i b) I0 I0 M M' _ C HM HAg HG); [| exact DjS | ..].
      - subst M'. apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_S _ _ _ _ HM). cbn in Hy. lia.
      - eapply stk_shz0_agree; [exact HAg | | exact Stk].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        apply (no_shadow_in S 7176 (bc_CSP v - IB_CSTK) IB_CSTK y Am_S Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
      - (* the state block and the window, for iset_mode s DONE *)
        cbn [w_s wset_s wset_r]. pose proof (ibmem_sf v b I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
        pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_d_SW v C) as DSW.
        unfold ib_sfields. cbn [iset_mode is_mode is_last is_wsize is_whave is_window].
        split; [subst M'; apply cell_write_same; lia|].
        split; [subst M'; apply cell_write_other; [exact Slast | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
        split; [subst M'; apply cell_write_other; [exact Sws | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
        split; [subst M'; apply cell_write_other; [exact Swh | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
        split; [subst M'; apply cell_write_other; [exact Swp | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
        split; [subst M'; apply cells_write_other; [exact Swin | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
        split; [intros Hd; unfold DONE, LEN in Hd; lia|].
        apply (ibarrs_same v (w_s (b_w b))); [reflexivity .. |].
        subst M'. apply ibarrs_wbytes; [lia | lia | lia | rewrite length_Z_to_le_bytes; cbn; lia
                                       | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia
                                       | exact Sarrs].
      - (* BOTH (b3): put's exact frame cell FA + 328, across the store *)
        subst M'. apply cell_write_other; [exact (bm_put _ _ _ _ HM) | ..]; rewrite ?length_Z_to_le_bytes; cbn;
          unfold IB_SAVE in *; lia.
      - cbn [w_r wset_s wset_r irset_bits irset_hold ir_next].
        pose proof (proj2 (proj2 (bx_d_sS v C (S + 8) ltac:(lia)))) as N1.
        pose proof (proj2 (proj2 (bx_d_sS v C (S + 11) ltac:(lia)))) as N2.
        pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). unfold IB_NFR in *.
        subst M'. apply cell_write_other; [exact (bm_next _ _ _ _ HM) | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - cbn [w_r w_c wset_s wset_r irset_bits irset_hold ir_next ir_have].
        pose proof (bm_in _ _ _ _ HM) as Cin. pose proof (bx_d_IS v C). pose proof (bx_d_NS v C).
        pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
        destruct Hrng as (Hh0 & [Hr | [Hr | Hr]]).
        + intros i Hi. rewrite Hr in Hi. lia.
        + subst M'. apply cells_write_other; [exact Cin | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia.
        + subst M'. apply cells_write_other; [exact Cin | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - cbn [w_r wset_s wset_r irset_bits irset_hold ir_next ir_have]. exact Hrng.
      - destruct (bm_ctx _ _ _ _ HM) as (_ & C8 & _). pose proof (bx_d_SC v C).
        subst M'. apply cell_write_other; [exact C8 | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - destruct (bm_ctx _ _ _ _ HM) as (_ & _ & C12 & _). pose proof (bx_d_SC v C).
        subst M'. apply cell_write_other; [exact C12 | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
        pose proof (bx_d_IS v C). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
        subst M'. apply cells_write_other; [exact Hc | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma. pose proof (bx_d_ZS v C).
        pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
        subst M'. apply cell_write_other; [exact Cm | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia. }
    cbn [w_r wset_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_left].
    split.
    { unfold IBHEAD, IBFIX. rewrite !FR by reflexivity. repeat split; try assumption. }
    split.
    { unfold IBVARS. cbv zeta. cbn [w_r wset_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_put].
      split; [exact R25|]. split; [rewrite R21, wrap32_id by lia; reflexivity|].
      rewrite FR by reflexivity; exact V24. }
    (* BOTH (b3): left's cell FA + 376 is the premise's, across the mode store *)
    subst M'. apply cell_write_other; [exact CL | ..]; rewrite ?length_Z_to_le_bytes; cbn;
      unfold IB_SAVE in *; lia.
  Qed.
End ArmTypeLast.
End FXG.
