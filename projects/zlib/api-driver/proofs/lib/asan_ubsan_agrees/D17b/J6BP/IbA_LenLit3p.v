(*         (ZIB_P,           ): the P twin of           's                 (          , then P's registers and
   frame: s0 = val, a1 = op, IBFIXL at ls_E; out()'s descriptor / pointer at FR + 72 / 80, BAD at FR + 96; have
   stays in s4). E24b: a literal when the window is full (left = 0): ROOM's flush (whave = wsize, out()
   of the whole window,        's ib_out_run / ibmem_room), then out() says stop (inf_leave, Z_BUF_ERROR) or the byte
   goes to the window's start. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p IbMem6p IbA_LenSym0p
  IbA_LenSym2p IbA_LenLit1p IbA_LenLit2p.
From stdpp Require Import bitvector.definitions.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma len_k_lit_flush : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) here,
  code_op here = 0 -> ir_left (w_r (b_w b)) = 0 ->
  len_k here b =
  let r := ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b)))) in
  if snd r then BOut unit (mkB (set_ret (room_w (b_w b)) Z_BUF_ERROR) (b_i b) (fst r))
  else BOk unit tt (mkB (put_byte (room_w (b_w b)) (is_length (w_s (b_w b)))) (b_i b) (fst r)).
Proof.
  intros b here Hop Hl. unfold len_k. cbv zeta. rewrite Hop. cbn [Z.eqb].
  unfold bseq, bbind at 1. rewrite (room_flush b Hl). cbv zeta.
  destruct (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b))))) as [o' stop].
  cbn [fst snd]. destruct stop; reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Flush.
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

  Lemma ll_arm_lit_flush : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS v (b_w b) R -> getr R 8 = zw (code_val here) -> getr R 11 = zw (code_op here) ->
    is_mode (w_s (b_w b)) = LEN -> is_length (w_s (b_w b)) = code_val here -> code_op here = 0 -> code_val here < 256 ->
    cell DPImg.psegs M (bc_S v + 108) 4 (code_val here) ->
    ir_left (w_r (b_w b)) = 0 -> 0 < is_wsize (w_s (b_w b)) < 2 ^ 31 -> is_wsize (w_s (b_w b)) <= bc_WN v ->
    is_wsize (w_s (b_w b)) <= arr_len (is_window (w_s (b_w b))) ->
    (forall j, 0 <= j < is_wsize (w_s (b_w b)) -> 0 <= arr_get (is_window (w_s (b_w b))) j < 256) ->
    0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX -> 0 <= ZArmsGen.ibo_calls (b_o b) < 2 ^ 62 ->
    0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw ls_E) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (match len_k here b with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end)
                     M R' M' pc'.
  Proof.
    intros b I0 R M here HM HF HV G8 G11 Hm Hlen Hop Hval Clen Hl0 Hws HwN Hwl Hwb Hto Hca Hhh.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CZ as (CZ1 & CZ2 & CZ3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'.
    destruct HM' as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx (Hv0 & Hv1) Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC
                     Marr].
    destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    destruct Mfr as (_ & _ & F72 & F80 & F96 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    assert (Hh31 : 0 <= ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Hv0 Hv1 CI3 NI3; lia).
    pose proof (code_val_range here) as Rv.
    clear Cret DfZ DZC DZW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW Sb Hv1 Minp CI1 CI2 NI1 NI2 NI4.
    rewrite Hl0 in V19. rewrite Hop in G11.
    (* ROOM: whave = wsize, out(window, wsize) *)
    destruct (ll_flush M R (bc_sp v - 240) (bc_S v) (bc_CP v) (bc_W v) (is_wsize (w_s (b_w b)))
                F2 F26 V19 G11 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia)
                ltac:(lia) Hws ltac:(clear - DfS CS1 CS2; lia) Mws Mwin F72 (proj2 F23) MmS)
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_19 & R1_27 & FR1).
    set (M1 := wbytes M (zw (bc_S v + 76)) (Z_to_le_bytes 4 (is_wsize (w_s (b_w b))))) in *.
    assert (CwS : forall a n vv, cell DPImg.psegs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                  (a + Z.of_nat n <= bc_S v + 76 \/ bc_S v + 80 <= a) -> cell DPImg.psegs M1 a n vv).
    { intros a n vv Hc H1 H2 H3. subst M1. apply cell_write_other; [exact Hc | ..]; rewrite ?length_Z_to_le_bytes; lia. }
    destruct (ib_out_run M1 R1 (bc_CP v) (bc_W v) (is_wsize (w_s (b_w b))) (is_window (w_s (b_w b))) (b_o b) (zw ll_OR)
                R1_10 R1_11 R1_12 R1_1 ll_OR_ret ltac:(lia) CC3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hto Hca Hhh Hwb
                ltac:(apply CwS; [exact Ctot | lia | lia | clear - DSC; lia])
                ltac:(apply CwS; [exact Ccal | lia | lia | clear - DSC; lia])
                ltac:(apply CwS; [exact Cstp | lia | lia | clear - DSC; lia])
                ltac:(apply CwS; [exact Chh | lia | lia | clear - DSC; lia])
                ltac:(intros j Hj; apply CwS; [apply Mwc; lia | lia | lia | clear - DSW CW1 Hj HwN; lia])
                ltac:(intros x Hx; subst M1; apply wbytes_grows, MmC; lia)
                ltac:(clear - DCW HwN; lia))
      as (R2 & M2 & MS2 & R2_10 & FR2 & Ct2 & Cc2 & Cs2 & Ch2 & G2 & E2).
    cbv zeta in R2_10, Ct2, Cc2, Cs2, Ch2.
    pose proof (ibmem_room v C b I0 M M2 (fst (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0
                                                                               (is_wsize (w_s (b_w b))))))
                  HM G2 E2 Ct2 Cc2 Cs2 Ch2) as HM2.
    assert (MF2 : ib_mframe v M M2).
    { apply (ib_mframe_trans v M M1 M2); [subst M1; apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
      split; [exact G2|]. intros x X1 X2 X3 X4 X5. apply E2; lia. }
    assert (A2 : agree_out [(bc_CP v + 16, 20); (bc_CP v + 40, 8)] M1 M2).
    { intros x Hx. cbn [in_franges] in Hx. apply E2; lia. }
    assert (Clen2 : cell DPImg.psegs M2 (bc_S v + 108) 4 (code_val here)).
    { eapply cell_agree_out; [exact A2 | intros x Hx; cbn [in_franges]; clear - Hx DSC; lia | lia | lia |].
      apply CwS; [exact Clen | lia | lia | lia]. }
    assert (C96 : cell DPImg.psegs M2 (bc_sp v - 240 + 96) 8 BAD).
    { eapply cell_agree_out; [exact A2 | intros x Hx; cbn [in_franges]; clear - Hx DfC; lia | lia | lia |].
      apply CwS; [exact F96 | lia | lia | clear - DfS CS1 CS2; lia]. }
    rewrite (len_k_lit_flush b here Hop Hl0). cbv zeta. rewrite Hlen.
    destruct (snd (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b))))))
      eqn:Est; cbn [Z.eqb] in R2_10.
    - (* out() said stop *)
      destruct (ll_or_stop M2 R2 1 R2_10 ltac:(lia)) as (R3 & MS3 & R3_8 & R3_25 & FR3).
      exists R3, M2, pcb_leave.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      split; [exact MF2|].
      split; [reflexivity|]. split; [exists I0; apply ibmem_ret; exact HM2|].
      split; [unfold IBFIXL; rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity;
              exact HF|].
      split.
      { unfold IBVARSL, room_w. cbv zeta.
        cbn [b_w set_ret w_r wset_r irset_ret irset_left irset_put ir_have ir_put ir_left].
        split; [rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact V20|]. rewrite !FR3 by reflexivity. rewrite !FR2 by reflexivity.
        exact R1_19. }
      split; [rewrite R3_25; reflexivity| rewrite R3_8; reflexivity].
    - (* out() went on: the byte at the window's start *)
      destruct (ll_or_go M2 R2 (bc_sp v - 240) (bc_S v) (bc_W v) (is_wsize (w_s (b_w b)))
                  (code_val here) R2_10
                  ltac:(rewrite FR2, FR1 by reflexivity; exact F2) ltac:(rewrite FR2, FR1 by reflexivity; exact F26)
                  ltac:(rewrite FR2 by reflexivity; exact R1_27) ltac:(rewrite FR2 by reflexivity; exact R1_19)
                  ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3 CW1 ltac:(lia) Hws ltac:(lia)
                  ltac:(clear - DfW HwN Hws; lia) ltac:(clear - DSW HwN Hws; lia) ltac:(clear - DfS; lia) Clen2 C96
                  ltac:(intros x Hx; apply G2; subst M1; apply wbytes_grows, MmW; lia)
                  ltac:(intros x Hx; apply G2; subst M1; apply wbytes_grows, MmS; lia))
        as (R3 & MS3 & R3_8 & R3_27 & R3_19 & R3_10 & FR3).
      set (bR := mkB (room_w (b_w b)) (b_i b)
                     (fst (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b))))))).
      change (IBMEM v bR I0 M2) in HM2.
      pose proof (ibmem_win v C bR I0 M2 0 (Z_to_le_bytes 1 (code_val here))
                    (arr_make 1 (Z.land (code_val here) 255)) 0 HM2 ltac:(lia)
                    ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                    ltac:(subst bR; cbn [b_w room_w w_s iset_whave is_window]; rewrite length_Z_to_le_bytes; cbn; lia)
                    (byte1_fact (code_val here) ltac:(lia))) as HMw.
      rewrite Z.add_0_r in HMw.
      set (Mw := wbytes M2 (zw (bc_W v)) (Z_to_le_bytes 1 (code_val here))) in *.
      clear DfS DSW DfW DfC DCW DSC.
      exists R3, (wbytes Mw (zw (bc_S v + 8)) (Z_to_le_bytes 4 LEN)), pcb_disp.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      split.
      { apply (ib_mframe_trans v M M2); [exact MF2|].
        apply (ib_mframe_trans v M2 Mw); subst Mw; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes;
          cbn [Z.of_nat Pos.of_succ_nat]; lia. }
      split; [reflexivity|].
      split.
      { exists I0. pose proof HMw as HMw'.
        destruct HMw' as [_ Mmode' Mlast' _ _ _ _ _ _ _ _ _ Mzs' Mtab' _ _ _ _ _ _ _].
        destruct Mzs' as (Zm & Zs).
        eapply (ibmem_upd v C _ I0 Mw _ _ HMw); [agr | intros x Hx; apply wbytes_grows; exact Hx
          | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | | | | repeat split].
        - subst bR. cbn [b_w bset_w put_byte room_w w_s w_r iset_window iset_whave is_window irset_left irset_put ir_put].
          unfold arr_blit. reflexivity.
        - cbn [put_byte room_w w_s iset_window iset_whave is_mode]. rewrite Hm. cwo Mmode'.
        - cbn [put_byte room_w w_s iset_window iset_whave is_last]. cwo Mlast'.
        - cbn [put_byte room_w w_c]. cwo Zm.
        - cbn [put_byte room_w w_s iset_window iset_whave is_mode]. intros _.
          destruct (Mtab' ltac:(subst bR; cbn [b_w bset_w wset_s room_w w_s iset_window iset_whave is_mode]; exact Hm))
            as (T104 & T112 & T120 & T124 & Tc).
          split; [cwo T104|]. split; [cwo T112|]. split; [cwo T120|]. split; [cwo T124|].
          intros o Ho.
          apply (cells_agree_out DPImg.psegs [(bc_S v + 8, 4)] Mw (wbytes Mw (zw (bc_S v + 8)) (Z_to_le_bytes 4 LEN)));
            [| | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia | lia | exact (Tc o Ho)].
          + apply agree_out_wbytes; [apply agree_out_refl | lia
                                    | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |].
            rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. intros ?x ?Hx. cbn [in_franges]. lia.
          + intros ?x ?Hx ?Hin. cbn [in_franges] in Hin. lia. }
      split; [apply (IBFIXL_8 v R3); [unfold IBFIXL; rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact HF]|].
      split.
      { unfold IBVARS. cbv zeta.
        cbn [b_w bset_w put_byte room_w w_r irset_left irset_put ir_hold ir_bits ir_have ir_put ir_left].
        split; [rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact V18|].
        split; [rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact V21|].
        split; [rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact V20|]. split; [rewrite R3_27; f_equal; lia | rewrite R3_19, wrap32_id by lia; reflexivity]. }
      rewrite R3_10. cbn [b_w bset_w put_byte room_w w_s iset_window iset_whave is_mode]. rewrite Hm. reflexivity.
  Qed.
End Flush.
End FXG.
