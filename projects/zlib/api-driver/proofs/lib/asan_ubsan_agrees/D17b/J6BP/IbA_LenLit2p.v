(*         (ZIB_P,           ): the P twin of           's                 (          , then P's registers at ls_E:
   s0 = val, a1 = op, IBFIXL until the walks set s8 = 24; BAD / TYPE at FR + 96 / 64). E24b: LEN's len_k for a literal with room left, the end of a block and an invalid code,
   over        's relation: from the symbol's end (ls_E, IbA_LenSym5's post) to the dispatch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbA_LenSym0p IbA_LenSym2p
  IbA_LenLit1p.
From stdpp Require Import bitvector.definitions.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** ** len_k, case by case *)
Lemma len_k_lit_room : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) here,
  code_op here = 0 -> ir_left (w_r (b_w b)) <> 0 ->
  len_k here b = BOk unit tt (bset_w b (put_byte (b_w b) (is_length (w_s (b_w b))))).
Proof.
  intros b here Hop Hl. unfold len_k. cbv zeta. rewrite Hop. cbn [Z.eqb].
  unfold bseq, bbind at 1. rewrite (room_left b Hl). reflexivity.
Qed.

Lemma len_k_eob : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) here,
  code_op here <> 0 -> Z.land (code_op here) 32 <> 0 ->
  len_k here b = BOk unit tt (bset_w b (wset_s (b_w b) (iset_mode (w_s (b_w b)) TYPE))).
Proof.
  intros b here H0 H32. unfold len_k. cbv zeta.
  rewrite (proj2 (Z.eqb_neq _ _) H0), (proj2 (Z.eqb_neq _ _) H32). reflexivity.
Qed.

Definition ll_badw (w : iw) : iw :=
  wset_s (wset_c w (icset_msg (w_c w) MSG_invalid_literal_length_code)) (iset_mode (w_s w) BAD).

Lemma len_k_bad : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) here,
  code_op here <> 0 -> Z.land (code_op here) 32 = 0 -> Z.land (code_op here) 64 <> 0 ->
  len_k here b = BOk unit tt (bset_w b (ll_badw (b_w b))).
Proof.
  intros b here H0 H32 H64. unfold len_k. cbv zeta.
  rewrite (proj2 (Z.eqb_neq _ _) H0), H32, (proj2 (Z.eqb_neq _ _) H64). cbn [Z.eqb negb].
  apply lift_run. reflexivity.
Qed.

(* a one-byte window store as a blit *)
Lemma byte1_fact : forall val, 0 <= val < 256 ->
  forall k, 0 <= k < Z.of_nat (length (Z_to_le_bytes 1 val)) ->
  bv_unsigned (nth (Z.to_nat k) (Z_to_le_bytes 1 val) (Z_to_bv 8 0)) = arr_get (arr_make 1 (Z.land val 255)) (0 + k).
Proof.
  intros val Hv k Hk. rewrite length_Z_to_le_bytes in Hk. assert (k = 0) by (cbn in Hk; lia). subst k.
  change (Z.to_nat 0) with 0%nat. cbn [Z_to_le_bytes nth]. rewrite Z_to_bv_unsigned. change (bv_wrap 8 val) with (val mod 2 ^ 8).
  unfold arr_make, arr_init, arr_get. cbn. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Lit.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac agr :=
    unfold ib_updF;
    repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; lia
                                      | rewrite ?length_Z_to_le_bytes; intros ?x ?Hx; cbn [in_franges]; lia]);
    apply agree_out_refl.
  Local Ltac cwo H :=
    repeat lazymatch goal with
    | |- cell _ (wbytes _ (zw ?a) _) ?a _ _ => apply cell_write_same; lia
    | |- cell _ (wbytes _ (zw _) _) _ _ _ => apply cell_write_other; [| rewrite ?length_Z_to_le_bytes; lia ..]
    | |- _ => exact H
    end.

  (** a literal with room left: the byte at put; IBMEM over the window store and the (same) mode store *)
  Lemma ll_arm_lit_room : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS v (b_w b) R -> getr R 8 = zw (code_val here) -> getr R 11 = zw (code_op here) ->
    is_mode (w_s (b_w b)) = LEN -> is_length (w_s (b_w b)) = code_val here -> code_op here = 0 -> code_val here < 256 ->
    0 <= ir_put (w_r (b_w b)) -> 0 < ir_left (w_r (b_w b)) < 2 ^ 31 ->
    ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) <= bc_WN v ->
    ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) <= arr_len (is_window (w_s (b_w b))) ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw ls_E) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (match len_k here b with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end)
                     M R' M' pc'.
  Proof.
    intros b I0 R M here HM HF HV G8 G11 Hm Hlen Hop Hval Hp Hl HpN HpL.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CW as (CW1 & CW2 & CW3).
    destruct CZ as (CZ1 & CZ2 & CZ3).
    pose proof HM as HM'.
    destruct HM' as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Minr Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mfr as (_ & _ & _ & _ & F96 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    pose proof (code_val_range here) as Rv.
    (* lia splits every disjunction in context: keep only the three separations used below *)
    clear Cret CC DfZ DfC DZC DZW DSC DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb Minr Minp.
    rewrite (len_k_lit_room b here Hop ltac:(lia)). rewrite Hlen.
    rewrite Hop in G11.
    destruct (ll_lit M R (bc_sp v - 240) (bc_S v) (bc_W v) (ir_put (w_r (b_w b))) (ir_left (w_r (b_w b)))
                (code_val here) F2 F26 G11 V19 V27 G8 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                CS1 CS2 CS3 CW1 Hp ltac:(lia) Hl ltac:(lia) ltac:(clear - DfW HpN Hp Hl; lia)
                ltac:(clear - DSW HpN Hp Hl; lia) ltac:(clear - DfS; lia) F96
                ltac:(intros x Hx; apply MmW; lia) ltac:(intros x Hx; apply MmS; lia))
      as (R2 & MS & R2_27 & R2_19 & R2_10 & FR2).
    clear DfW DSW DfS.
    set (Mw := wbytes M (zw (bc_W v + ir_put (w_r (b_w b)))) (Z_to_le_bytes 1 (code_val here))) in *.
    pose proof (ibmem_win v C b I0 M (ir_put (w_r (b_w b))) (Z_to_le_bytes 1 (code_val here))
                  (arr_make 1 (Z.land (code_val here) 255)) 0 HM Hp
                  ltac:(rewrite length_Z_to_le_bytes; cbn; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                  (byte1_fact (code_val here) ltac:(lia))) as HMw.
    fold Mw in HMw.
    exists R2, (wbytes Mw (zw (bc_S v + 8)) (Z_to_le_bytes 4 LEN)), pcb_disp.
    split; [exact MS|].
    split.
    { apply (ib_mframe_trans v M Mw); subst Mw; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
        lia. }
    split; [reflexivity|].
    split.
    { exists I0. pose proof HMw as HMw'.
      destruct HMw' as [_ Mmode' Mlast' _ _ _ _ _ _ _ _ _ Mzs' Mtab' _ _ _ _ _ _ _].
      cbn [b_w bset_w wset_s w_s w_c w_r iset_window is_mode] in Mtab', Mlast', Mzs', Mmode'.
      destruct (Mtab' Hm) as (T104 & T112 & T120 & T124 & Tc).
      destruct Mzs' as (Zm & Zs).
      eapply (ibmem_upd v C _ I0 Mw _ _ HMw); [agr | intros x Hx; apply wbytes_grows; exact Hx
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | | | | repeat split].
      - cbn [b_w bset_w put_byte w_s iset_window is_window]. unfold arr_blit. reflexivity.
      - cbn [put_byte w_s iset_window is_mode]. rewrite Hm. cwo Mmode'.
      - cbn [put_byte w_s iset_window is_last]. cwo Mlast'.
      - cbn [put_byte w_c]. cwo Zm.
      - cbn [put_byte w_s iset_window is_mode is_lencode is_distcode is_lenbits is_distbits is_codes]. intros _.
        split; [cwo T104|]. split; [cwo T112|]. split; [cwo T120|]. split; [cwo T124|].
        intros o Ho.
        apply (cells_agree_out DPImg.psegs [(bc_S v + 8, 4)] Mw (wbytes Mw (zw (bc_S v + 8)) (Z_to_le_bytes 4 LEN)));
          [| | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia | lia | exact (Tc o Ho)].
        + apply agree_out_wbytes; [apply agree_out_refl | lia
                                  | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |].
          rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. intros ?x ?Hx. cbn [in_franges]. lia.
        + intros ?x ?Hx ?Hin. cbn [in_franges] in Hin. lia. }
    split; [apply (IBFIXL_8 v R2); [unfold IBFIXL; rewrite !FR2 by reflexivity; exact HF]|].
    split.
    { unfold IBVARS. cbv zeta. cbn [b_w bset_w put_byte w_r irset_left irset_put ir_hold ir_bits ir_have ir_put ir_left].
      rewrite !FR2 by reflexivity. split; [exact V18|]. split; [exact V21|]. split; [exact V20|].
      split; [rewrite R2_27; f_equal; lia | rewrite R2_19, wrap32_id by lia; reflexivity]. }
    rewrite R2_10. cbn [b_w bset_w put_byte w_s iset_window is_mode]. rewrite Hm. reflexivity.
  Qed.

  (** the end of the block: mode = TYPE *)
  Lemma ll_arm_eob : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS v (b_w b) R -> getr R 11 = zw (code_op here) ->
    code_op here <> 0 -> Z.land (code_op here) 32 <> 0 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw ls_E) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (match len_k here b with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end)
                     M R' M' pc'.
  Proof.
    intros b I0 R M here HM HF HV G11 H0 H32.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'.
    destruct HM' as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Minr Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mfr as (_ & _ & _ & _ & _ & F64 & _). destruct Mzs as (Zm & Zs).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    pose proof (code_op_range here) as Rop.
    clear Cret CC CW DfZ DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb
      Minr Minp.
    destruct CZ as (CZ1 & CZ2 & CZ3).
    rewrite (len_k_eob b here H0 H32).
    destruct (ll_eob M R (bc_sp v - 240) (bc_S v) (code_op here) F2 F26 G11 ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3 ltac:(lia) H32 ltac:(clear - DfS; lia) F64
                ltac:(intros x Hx; apply MmS; lia))
      as (R2 & MS & R2_10 & FR2).
    clear DfS.
    exists R2, (wbytes M (zw (bc_S v + 8)) (Z_to_le_bytes 4 TYPE)), pcb_disp.
    split; [exact MS|].
    split; [apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
    split; [reflexivity|].
    split.
    { exists I0. eapply (ibmem_upd v C _ I0 M _ _ HM); [agr | intros x Hx; apply wbytes_grows; exact Hx
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | | | repeat split].
      - cbn [wset_s w_s iset_mode is_mode]. cwo Mmode.
      - cbn [wset_s w_s iset_mode is_last]. cwo Mlast.
      - cbn [wset_s w_c]. cwo Zm.
      - cbn [wset_s w_s iset_mode is_mode]. intros H. unfold TYPE, LEN in H. discriminate H. }
    split; [apply (IBFIXL_8 v R2); [unfold IBFIXL; rewrite !FR2 by reflexivity; exact HF]|].
    split; [unfold IBVARS; cbv zeta; cbn [b_w bset_w wset_s w_r]; rewrite !FR2 by reflexivity; exact HV|].
    rewrite R2_10. reflexivity.
  Qed.

  (** an invalid code: strm->msg, mode = BAD *)
  Lemma ll_arm_bad : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS v (b_w b) R -> getr R 11 = zw (code_op here) ->
    code_op here <> 0 -> Z.land (code_op here) 32 = 0 -> Z.land (code_op here) 64 <> 0 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw ls_E) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (match len_k here b with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end)
                     M R' M' pc'.
  Proof.
    intros b I0 R M here HM HF HV G11 H0 H32 H64.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    pose proof HM as HM'.
    destruct HM' as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Minr Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mfr as (_ & _ & _ & _ & F96 & _). destruct Mzs as (Zm & Zs).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    pose proof (code_op_range here) as Rop.
    clear Cret CC CW DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb Minr Minp.
    rewrite (len_k_bad b here H0 H32 H64).
    destruct (ll_bad M R (bc_sp v - 240) (bc_S v) (bc_ZP v) (code_op here) F2 F26 G11 F9 ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3 ltac:(lia) CZ3 ltac:(lia) H32 H64
                ltac:(clear - DfZ; lia) ltac:(clear - DZS; lia) ltac:(clear - DfS; lia) F96
                ltac:(intros x Hx; apply MmS; lia) ltac:(intros x Hx; apply MmZ; lia))
      as (R2 & MS & R2_10 & FR2).
    clear DfZ DfS.
    exists R2, (wbytes (wbytes M (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_10)) (zw (bc_S v + 8))
                       (Z_to_le_bytes 4 BAD)), pcb_disp.
    split; [exact MS|].
    split; [apply (ib_mframe_trans v M (wbytes M (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_10)));
            apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
    split; [reflexivity|].
    split.
    { exists I0. eapply (ibmem_upd v C _ I0 M _ _ HM); [agr | intros x Hx; apply wbytes_grows, wbytes_grows; exact Hx
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | | | repeat split].
      - cbn [ll_badw wset_s wset_c w_s iset_mode is_mode]. cwo Mmode.
      - cbn [ll_badw wset_s wset_c w_s iset_mode is_last]. cwo Mlast.
      - cbn [ll_badw wset_s wset_c w_c icset_msg ic_msg].
        change (ib_msg_addr MSG_invalid_literal_length_code) with AddrP.a_inflateBack_10. cwo Zm.
      - cbn [ll_badw wset_s wset_c w_s iset_mode is_mode]. intros H. unfold BAD, LEN in H. discriminate H. }
    split; [apply (IBFIXL_8 v R2); [unfold IBFIXL; rewrite !FR2 by reflexivity; exact HF]|].
    split; [unfold IBVARS; cbv zeta; cbn [b_w bset_w ll_badw wset_s wset_c w_r]; rewrite !FR2 by reflexivity; exact HV|].
    rewrite R2_10. reflexivity.
  Qed.
End Lit.
End FXG.
