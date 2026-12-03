(* E24b, IbA_Dist10 (          ): a distance symbol's tail, over        's relation: from dd_T (IbA_Dist9), an
   invalid distance code (op & 64) to the dispatch; else offset = val and extra = op & 15, the offset's extra bits
   (IbA_Dist6's loop), and the state at the "too far back" check (dt_C, a2 = offset). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbIn6 IbA_LenSym0 IbA_LenSym3
  IbA_LenSym5 IbA_Dist0 IbA_Dist3 IbA_Dist4 IbA_Dist6 IbA_Dist9.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Off.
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

  (* the state with offset = val and extra = op & 15 *)
  Definition ds_wx (h : Z) (w : iw) : iw :=
    wset_s w (iset_extra (iset_offset (w_s w) (code_val h)) (Z.land (code_op h) 15)).

  (* at the check: the state, its registers, and the length / offset cells *)
  Definition ds_chk_pre (b : ibst) (I0 : Z) (w5 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ IBMEM v (bset_w b w5) I0 M1 /\ IBFIX v R1 /\ IBVARS v w5 R1
    /\ getr R1 12 = zw (is_offset (w_s w5))
    /\ cell s6u_segs M1 (bc_S v + 108) 4 (is_length (w_s w5)) /\ cell s6u_segs M1 (bc_S v + 112) 4 (is_offset (w_s w5))
    /\ w_c w5 = w_c (b_w b) /\ ir_put (w_r w5) = ir_put (w_r (b_w b)) /\ ir_left (w_r w5) = ir_left (w_r (b_w b))
    /\ is_mode (w_s w5) = is_mode (w_s (b_w b)) /\ is_wsize (w_s w5) = is_wsize (w_s (b_w b))
    /\ is_whave (w_s w5) = is_whave (w_s (b_w b)) /\ is_window (w_s w5) = is_window (w_s (b_w b))
    /\ is_length (w_s w5) = is_length (w_s (b_w b))
    /\ 1 <= is_offset (w_s w5) <= 32768
    /\ 0 <= ir_hold (w_r w5) < 2 ^ ir_bits (w_r w5) /\ 0 <= ir_bits (w_r w5) < 64
    /\ (forall j, 0 <= j < ir_have (w_r w5) -> 0 <= arr_get (ic_input (w_c w5)) (ir_next (w_r w5) + j) < 256).

  Lemma ds_off : forall (b : ibst) (I0 : Z) (h : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    getr R 14 = zw (code_op h) -> getr R 11 = zw 0 -> getr R 12 = zw h ->
    0 <= h < 2 ^ 32 -> 16 <= code_op h <= 29 -> 1 <= code_val h ->
    code_val h + Z.shiftl 1 (code_op h - 16) - 1 <= 32768 ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    cell s6u_segs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    (exists w5 R1 M1, back_extra_am addO (ds_wx h (b_w b)) = ARun tt w5
       /\ msteps s6u_segs (mkst R (zw dd_T) M s6u_rom) (mkst R1 (zw dt_C) M1 s6u_rom)
       /\ ds_chk_pre b I0 w5 M R1 M1)
    \/ (exists w5 R1 M1, back_extra_am addO (ds_wx h (b_w b)) = ALeave w5
       /\ msteps s6u_segs (mkst R (zw dd_T) M s6u_rom) (mkst R1 (zw pcb_leave) M1 s6u_rom)
       /\ ds_leave_post v b w5 M R1 M1).
  Proof.
    intros b I0 h R M HM HF HV G14 G11 G12 Hc Hop Hv1 Hvx Hh Hb Hin Hn Hz Clen.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3).
    clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CZ CW Sb.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ _ MmS _ _ _].
    destruct Mfr as (_ & F136 & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    unfold IB_FRAME in *.
    pose proof (code_val_range h) as Rv. pose proof (code_op_range h) as Rop.
    assert (E15 : Z.land (code_op h) 15 = code_op h - 16).
    { change 15 with (Z.ones 4). rewrite Z.land_ones by lia.
      replace (code_op h) with ((code_op h - 16) + 1 * 2 ^ 4) at 1 by (cbn; lia).
      rewrite Z.mod_add by lia. apply Z.mod_small. cbn. lia. }
    rewrite Z.shiftl_1_l in Hvx. rewrite <- E15 in Hvx.
    assert (Hwx_e : is_extra (w_s (ds_wx h (b_w b))) = Z.land (code_op h) 15) by reflexivity.
    remember (Z.land (code_op h) 15) as ex eqn:Eex.
    assert (Hex : 0 <= ex <= 13) by lia.
    assert (Px : 1 <= 2 ^ ex) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    (* the stores: offset = val (state + 96), extra (state + 100) *)
    set (Ms := wbytes (wbytes M (zw (bc_S v + 112)) (Z_to_le_bytes 4 (code_val h))) (zw (bc_S v + 116))
                      (Z_to_le_bytes 4 ex)).
    assert (HMs : IBMEM v (bset_w b (ds_wx h (b_w b))) I0 Ms).
    { apply (ibmem_same v (bset_w b (b_w b)) I0 Ms); [| reflexivity .. | repeat split; reflexivity].
      subst Ms. apply ibmem_sfree; [exact C | | right; left; rewrite length_Z_to_le_bytes; cbn; lia].
      apply ibmem_sfree; [exact C | destruct b; exact HM | right; left; rewrite length_Z_to_le_bytes; cbn; lia]. }
    assert (MFs : ib_mframe v M Ms).
    { subst Ms. apply (ib_mframe_trans v M (wbytes M (zw (bc_S v + 112)) (Z_to_le_bytes 4 (code_val h))));
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    assert (Cl_s : cell s6u_segs Ms (bc_S v + 108) 4 (is_length (w_s (b_w b)))) by (subst Ms; cwo Clen).
    assert (Co_s : cell s6u_segs Ms (bc_S v + 112) 4 (code_val h)) by (subst Ms; cwo Clen).
    assert (Cx_s : cell s6u_segs Ms (bc_S v + 116) 4 ex) by (subst Ms; cwo Clen).
    assert (WS : forall x : word, bc_S v + 112 <= bv_unsigned x < bc_S v + 120 -> M x <> None)
      by (intros x Hx; apply MmS; lia).
    destruct (Z.eq_dec ex 0) as [X0|XN].
    - (* extra = 0: to the check *)
      left.
      destruct (do_x0 M R (bc_S v) h (ir_bits (w_r (b_w b))) F26 G11 G14 G12 V24 CS1 CS2 CS3 Hc ltac:(lia) Hb WS)
        as (R1 & MS & R1_12 & FR1).
      replace (Z_to_le_bytes 4 0) with (Z_to_le_bytes 4 ex) in MS by (rewrite X0; reflexivity).
      fold Ms in MS. exists (ds_wx h (b_w b)), R1, Ms.
      split; [apply bx_zero; rewrite Hwx_e; lia|]. split; [exact MS|].
      split; [exact MFs|]. split; [exact HMs|].
      split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS; cbv zeta; cbn [ds_wx wset_s w_r]; rewrite !FR1 by reflexivity; exact HV|].
      split; [exact R1_12|]. split; [exact Cl_s|]. split; [exact Co_s|].
      do 8 (split; [reflexivity|]).
      split; [cbn [ds_wx wset_s w_s iset_extra iset_offset is_offset]; lia|].
      split; [exact Hh|]. split; [exact Hb | exact Hin].
    - destruct (Z_le_gt_dec ex (ir_bits (w_r (b_w b)))) as [XB|XL].
      + (* enough bits: offset += BITS(extra) *)
        left.
        destruct (do_xb M R (bc_S v) h (ir_bits (w_r (b_w b))) F26 G11 G14 G12 V24 CS1 CS2 CS3 Hc ltac:(lia)
                    ltac:(lia) WS)
          as (R1 & MS1 & R1_11 & FR1).
        rewrite <- Eex in MS1, R1_11. fold Ms in MS1.
        assert (H64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        destruct (do_add Ms R1 (bc_S v) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) ex (code_val h)
                    ltac:(rewrite FR1 by reflexivity; exact F26) ltac:(rewrite FR1 by reflexivity; exact V8)
                    ltac:(rewrite FR1 by reflexivity; exact V24) R1_11 CS1 CS2 CS3 H64
                    ltac:(lia) ltac:(lia) ltac:(lia) Co_s ltac:(intros x Hx; destruct MFs as (G & _); apply G, MmS; lia))
          as (R2 & MS2 & R2_8 & R2_24 & R2_12 & FR2).
        assert (NB : NEEDBITS ex (ds_wx h (b_w b)) = ARun tt (ds_wx h (b_w b))) by (apply needbits_k_done; exact XB).
        pose proof (BITSv_bound (ir_hold (w_r (b_w b))) ex ltac:(lia)) as Bi.
        exists (bx_post addO ex (ds_wx h (b_w b))), R2,
          (wbytes Ms (zw (bc_S v + 112)) (Z_to_le_bytes 4 (code_val h + BITSv (ir_hold (w_r (b_w b))) ex))).
        split; [rewrite (bx_run addO (ds_wx h (b_w b)) (ds_wx h (b_w b)) ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
        split; [apply (ib_mframe_trans v M Ms); [exact MFs|]; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes;
                cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        split.
        { apply (ibmem_same v (bset_w b (ds_wx h (b_w b))) I0); [| reflexivity .. | repeat split; reflexivity].
          apply ibmem_sfree; [exact C | exact HMs | right; left; rewrite length_Z_to_le_bytes; cbn; lia]. }
        split; [unfold IBFIX; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact HF|].
        split.
        { unfold IBVARS. cbv zeta. cbn [bx_post lsym_drop ds_wx wset_r wset_s w_r irset_bits irset_hold
            ir_hold ir_bits ir_have ir_put ir_left].
          rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
          split; [exact R2_8|]. split; [exact R2_24|]. rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity.
          split; [exact V10|]. split; [exact V27 | exact V19]. }
        split; [rewrite R2_12; reflexivity|].
        split; [cwo Cl_s|]. split; [apply cell_write_same; lia|].
        do 8 (split; [reflexivity|]).
        split; [cbn [bx_post lsym_drop addO ds_wx wset_r wset_s w_s w_r iset_extra iset_offset is_offset]; lia|].
        cbn [bx_post lsym_drop ds_wx wset_r wset_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (drop_lt _ _ _ Hh (conj (proj1 Hex) XB))|]. split; [lia | exact Hin].
      + (* bits < extra: the loop *)
        destruct (do_xl M R (bc_S v) h (ir_bits (w_r (b_w b))) F26 G11 G14 G12 V24 CS1 CS2 CS3 Hc ltac:(lia) WS)
          as (R1 & MS1 & R1_18 & FR1).
        rewrite <- Eex in MS1. fold Ms in MS1.
        assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
        pose proof (do_loop v C 8 (bset_w b (ds_wx h (b_w b))) I0 R1 Ms ex HMs HF1
                      ltac:(rewrite FR1 by reflexivity; exact V8) R1_18 ltac:(rewrite FR1 by reflexivity; exact V24)
                      ltac:(rewrite FR1 by reflexivity; exact V10) ltac:(rewrite FR1 by reflexivity; exact V27)
                      ltac:(rewrite FR1 by reflexivity; exact V19) Cx_s ltac:(lia)
                      ltac:(cbn [b_w bset_w ds_wx wset_s w_r]; lia) Hh Hin
                      ltac:(cbn [b_w bset_w ds_wx wset_s w_r Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as L.
        change (b_w (bset_w b (ds_wx h (b_w b)))) with (ds_wx h (b_w b)) in L.
        destruct (NEEDBITS_k 8 ex (ds_wx h (b_w b))) as [[] w1 | w1 | rc w1] eqn:NB; [| | contradiction].
        2:{ (* in() at the loop *)
          right. destruct L as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Q27 & Q19 & Q10 & Q11 & Q1).
          destruct (ib_in_null_at v C do_R b w1 I0 R2 M2 do_R_ret do_ret_fail HM2 HF2 Hz2 Q27 Q19 Q10 Q11 Q1 Hn Hz)
            as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & HL3 & Q23 & Q18).
          exists w1, R3, M3.
          split; [apply bx_leave; [rewrite Hwx_e; lia | rewrite Hwx_e; exact NB]|].
          split; [exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2 MS3))|].
          split; [eapply ib_mframe_trans; [exact MFs | eapply ib_mframe_trans; [exact MF2 | exact MF3]]|].
          split; [exact HM3|]. split; [exact HF3|]. split; [exact HL3|]. split; [exact Q23 | exact Q18]. }
        left.
        destruct L as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Q8 & Q24 & Q10 & Q27 & Q19 & Q11 & Qx & Es & Ec & Ep & El
                       & Hh2 & Hb2 & Hin2 & Ag2).
        assert (Co2 : cell s6u_segs M2 (bc_S v + 112) 4 (code_val h)).
        { eapply cell_agree_out; [exact Ag2 | intros y Hy Hf; cbn [in_franges] in Hf; unfold IB_FRAME in Hf; lia
                                 | lia | lia | exact Co_s]. }
        assert (Cl2 : cell s6u_segs M2 (bc_S v + 108) 4 (is_length (w_s (b_w b)))).
        { eapply cell_agree_out; [exact Ag2 | intros y Hy Hf; cbn [in_franges] in Hf; unfold IB_FRAME in Hf; lia
                                 | lia | lia | exact Cl_s]. }
        assert (H64 : 0 <= ir_hold (w_r w1) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        destruct (do_add M2 R2 (bc_S v) (ir_hold (w_r w1)) (ir_bits (w_r w1)) ex (code_val h)
                    ltac:(destruct HF2 as (_ & X & _); exact X) Q8 Q24 Q11 CS1 CS2 CS3 H64
                    ltac:(lia) ltac:(lia) ltac:(lia) Co2 ltac:(intros x Hx; destruct MF2 as (G & _); apply G;
                                                         destruct MFs as (G' & _); apply G', MmS; lia))
          as (R3 & MS3 & R3_8 & R3_24 & R3_12 & FR3).
        pose proof (BITSv_bound (ir_hold (w_r w1)) ex ltac:(lia)) as Bi.
        assert (Ew1s : w_s w1 = w_s (ds_wx h (b_w b))) by exact Es.
        exists (bx_post addO ex w1), R3,
          (wbytes M2 (zw (bc_S v + 112)) (Z_to_le_bytes 4 (code_val h + BITSv (ir_hold (w_r w1)) ex))).
        split; [rewrite (bx_run addO (ds_wx h (b_w b)) w1 ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2 MS3))|].
        split; [apply (ib_mframe_trans v M Ms); [exact MFs|]; apply (ib_mframe_trans v Ms M2); [exact MF2|];
                apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        split.
        { apply (ibmem_same v (bset_w b w1) I0); [| reflexivity .. | repeat split; reflexivity].
          apply ibmem_sfree; [exact C | exact HM2 | right; left; rewrite length_Z_to_le_bytes; cbn; lia]. }
        split; [unfold IBFIX; rewrite !FR3 by reflexivity; exact HF2|].
        split.
        { unfold IBVARS. cbv zeta. cbn [bx_post lsym_drop wset_r wset_s w_r irset_bits irset_hold
            ir_hold ir_bits ir_have ir_put ir_left].
          rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
          split; [exact R3_8|]. split; [exact R3_24|]. rewrite !FR3 by reflexivity.
          split; [exact Q10|]. split; [exact Q27 | exact Q19]. }
        cbn [bx_post lsym_drop addO wset_r wset_s w_s w_c w_r irset_bits irset_hold ir_put ir_left
             iset_offset is_offset is_length is_mode is_wsize is_whave is_window].
        rewrite Ew1s. cbn [ds_wx wset_s w_s iset_extra iset_offset is_offset is_length is_mode is_wsize is_whave
                           is_window].
        split; [rewrite R3_12; reflexivity|].
        split; [cwo Cl2|]. split; [apply cell_write_same; lia|].
        split; [exact Ec|]. split; [exact Ep|]. split; [exact El|].
        do 5 (split; [reflexivity|]).
        split; [lia|].
        cbn [ir_hold ir_bits ir_have ir_next irset_bits irset_hold].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (drop_lt _ _ _ Hh2 (conj (proj1 Hex) (proj1 Hb2)))|].
        split; [lia | exact Hin2].
  Qed.
End Off.
End FXG.
