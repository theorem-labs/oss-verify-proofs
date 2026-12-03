(* ZIB_A, arm group Type (g-residue,           ): the TYPE arm on the dsl ASan image over the J6BA relation, the ASan
   twin of                 last <> 0 (type_arm_last). The memory relation after the arm's stores comes from
   IbMem6a.ibmem_gen3: the new model state's state block / window (ib_sfields) restated cell by cell, the rest by
   agree_out from the old IBMEM. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbRt6a IbMem6a IbIn6a IbA_Type1a IbA_Type2a IbA_Type3a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.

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
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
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
    assert (DS : S + 12 <= FA \/ FA + 472 <= S + 8).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(unfold IB_SAVE in *; lia) P).
      unfold IB_SAVE in *. lia. }
    (* zlib 1.4 (unit-d           ): IBARM = IBFIX, s4 = (S + 108) >> 3, s10 = in(), s3 = s8 = -2; IBVARS has put in a2 *)
    destruct HA as ((F2 & F8 & F9 & F23 & F25 & F3 & F4 & F22) & A20 & A26 & A19 & A24).
    destruct HV as (V27 & V18 & V21 & V12).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    assert (Sh12 : cell s6a_segs M (shadow_of (S + 12)) 1 0) by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0) by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    destruct (type_last_regs RNG M R FA S (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                (is_last (w_s (b_w b))) (ir_left (w_r (b_w b))) F9 V27 V18
                ltac:(unfold IB_SAVE in *; lia) Fa2 ltac:(lia) CS3 Hh Hb Hl Hlf DS
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) Sh12
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) (bm_last _ _ _ _ HM) CL
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) Sh8
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in])
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in])
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); unfold IB_SAVE in *; lia) Am_S
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R' & MS & R27 & R18 & R19 & FR).
    exists R', (wbytes (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 DONE)) (zw (FA + 392))
                       (Z_to_le_bytes 8 (ir_left (w_r (b_w b))))).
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
    { split; [intros x Hx; apply wbytes_grows, HG, Hx|]. intros x X1 X2 X3 X4 X5 X6 X7 X8. subst M'.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
        try reflexivity; unfold IB_SAVE in *; lia. }
    split; [reflexivity|].
    split.
    { (* IBMEM after the mode store (M'), then after the head's spill of left to FA + 392 (ibmem_f400) *)
      exists I0. apply (ibmem_f400 v _ I0 M' _ C). change (bset_w b ?w) with (mkB w (b_i b) (b_o b)).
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
      - destruct (bm_put _ _ _ _ HM) as (p0 & Cp0). exists p0.
        subst M'. apply cell_write_other; [exact Cp0 | ..]; rewrite ?length_Z_to_le_bytes; cbn;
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
      split; [exact R27|]. split; [rewrite R18, wrap32_id by lia; reflexivity|].
      split; [rewrite FR by reflexivity; exact V21 | rewrite FR by reflexivity; exact V12]. }
    (* the head's spill: left in the frame at FA + 392 *)
    apply cell_write_same; unfold IB_SAVE in *; lia.
  Qed.
End ArmTypeLast.
End FXG.
