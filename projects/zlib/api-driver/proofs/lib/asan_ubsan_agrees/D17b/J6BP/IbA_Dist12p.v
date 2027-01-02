(* unit-d (ZIB_P DIST,           ): the P twin of           's                on the plain dsl build: a length symbol's
   extra bits over g-residue's J6BP relation, from IbA_DistSp.dist_E (+0xae8: op in a1, the length in s0 and in
   state + 92) through extra = op & 15 (state + 100), NEEDBITS(extra) (IbA_Dist5p's loop) and length += BITS(extra), to
   the distance code's setup (IbA_Dist1p.dd_S, +0xbe0, a2 = -1, s9 = in()'s descriptor); or a dry input at in(), which
   answers 0 (in() has nothing left) and goes on to inf_leave (IbIn6p.ib_in_null_at). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbIn6p IbA_LenSym0p
  IbA_LenSym5p IbA_DistSp IbA_Dist0p IbA_Dist1p IbA_Dist5p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Lx.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac cwo H :=
    repeat lazymatch goal with
    | |- cell _ (wbytes _ (zw ?a) _) ?a _ _ => apply cell_write_same; lia
    | |- cell _ (wbytes _ (zw _) _) _ _ _ => apply cell_write_other; [| rewrite ?length_Z_to_le_bytes; lia ..]
    | |- _ => exact H
    end.

  Definition lx_wx (op : Z) (w : iw) : iw := wset_s w (iset_extra (w_s w) (Z.land op 15)).

  (* at the distance code's setup *)
  Definition lx_post (b : ibst) (I0 : Z) (w2 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    (* zlib 1.4 (                 , STATEMENT EDIT): the 1.3.1 parts `a2 = -1` and `s9 = in()'s descriptor` are
       gone: 1.4 sets a2 = -1 in the distance code's setup itself (inflateBack + 0xb80) and keeps the descriptor in
       the frame cell FR + 120 *)
    ib_mframe v M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIX v R1 /\ IBVARS v w2 R1
    /\ cell DPImg.psegs M1 (bc_S v + 108) 4 (is_length (w_s w2))
    /\ w_c w2 = w_c (b_w b) /\ ir_put (w_r w2) = ir_put (w_r (b_w b)) /\ ir_left (w_r w2) = ir_left (w_r (b_w b))
    /\ is_mode (w_s w2) = is_mode (w_s (b_w b)) /\ is_wsize (w_s w2) = is_wsize (w_s (b_w b))
    /\ is_whave (w_s w2) = is_whave (w_s (b_w b)) /\ is_window (w_s w2) = is_window (w_s (b_w b))
    /\ is_distcode (w_s w2) = is_distcode (w_s (b_w b)) /\ is_distbits (w_s w2) = is_distbits (w_s (b_w b))
    /\ is_codes (w_s w2) = is_codes (w_s (b_w b))
    /\ 3 <= is_length (w_s w2) <= 258
    /\ 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) /\ 0 <= ir_bits (w_r w2) < 64
    /\ (forall j, 0 <= j < ir_have (w_r w2) -> 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + j) < 256).

  (* at inf_leave, in() having nothing left: what ib_arm_post's BOut asks *)
  Definition lx_leave_post (b : ibst) (w1 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ IBMEM v (mkB (set_ret (null_in w1) Z_BUF_ERROR) (b_i b) (b_o b)) 0 M1 /\ IBFIXL v R1
    /\ IBVARSL v (set_ret (null_in w1) Z_BUF_ERROR) R1
    /\ getr R1 25 = zw (ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)))
    /\ getr R1 8 = zw (if ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)) =? Z_STREAM_END then 1 else 0).

  Lemma ds_lx : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (op : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> getr R 11 = zw op ->
    getr R 8 = zw (is_length (w_s (b_w b))) ->
    16 <= op <= 21 -> Z.land op 64 = 0 ->
    3 <= is_length (w_s (b_w b)) -> is_length (w_s (b_w b)) + 2 ^ (op - 16) - 1 <= 258 ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    cell DPImg.psegs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    (exists w2 R1 M1, back_extra_am addL (lx_wx op (b_w b)) = ARun tt w2
       /\ msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom) (mkst R1 (zw dd_S) M1 s6p_rom)
       /\ lx_post b I0 w2 M R1 M1)
    \/ (exists w2 R1 M1, back_extra_am addL (lx_wx op (b_w b)) = ALeave w2
       /\ msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom) (mkst R1 (zw pcb_leave) M1 s6p_rom)
       /\ lx_leave_post b w2 M R1 M1).
  Proof.
    intros b I0 R M op HM HF HV G11 G8 Hop H64 Hl3 Hl258 Hh Hb Hin Hn Hz Clen.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3).
    clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CZ CW Sb.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmS _ _ _].
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    assert (E15 : Z.land op 15 = op - 16).
    { change 15 with (Z.ones 4). rewrite Z.land_ones by lia.
      replace op with ((op - 16) + 1 * 2 ^ 4) at 1 by (cbn; lia).
      rewrite Z.mod_add by lia. apply Z.mod_small. cbn. lia. }
    rewrite <- E15 in Hl258.
    assert (Hwx_e : is_extra (w_s (lx_wx op (b_w b))) = Z.land op 15) by reflexivity.
    remember (Z.land op 15) as ex eqn:Eex.
    assert (Hex : 0 <= ex <= 5) by lia.
    assert (Px : 1 <= 2 ^ ex) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    set (Ms := wbytes M (zw (bc_S v + 116)) (Z_to_le_bytes 4 ex)).
    assert (HMs : IBMEM v (bset_w b (lx_wx op (b_w b))) I0 Ms).
    { apply (ibmem_same v (bset_w b (b_w b)) I0 Ms); [| reflexivity .. | repeat split; reflexivity].
      subst Ms. apply ibmem_sfree; [exact C | destruct b; exact HM | right; left; rewrite length_Z_to_le_bytes; cbn; lia]. }
    assert (MFs : ib_mframe v M Ms)
      by (subst Ms; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
    assert (Cl_s : cell DPImg.psegs Ms (bc_S v + 108) 4 (is_length (w_s (b_w b)))) by (subst Ms; cwo Clen).
    assert (WS : forall x : word, bc_S v + 116 <= bv_unsigned x < bc_S v + 120 -> M x <> None)
      by (intros x Hx; apply MmS; lia).
    assert (WSl : forall x : word, bc_S v + 108 <= bv_unsigned x < bc_S v + 112 -> Ms x <> None)
      by (intros x Hx; destruct MFs as (G & _); apply G, MmS; lia).
    assert (HL16 : 0 <= is_length (w_s (b_w b)) < 2 ^ 16) by lia.
    destruct (Z.eq_dec ex 0) as [X0|XN].
    - (* extra = 0 *)
      left.
      destruct (de_x0 M R (bc_S v) op F26 G11 CS1 CS2 CS3 ltac:(lia) H64 ltac:(lia) WS) as (R1 & MS & R1_12 & FR1).
      replace (Z_to_le_bytes 4 0) with (Z_to_le_bytes 4 ex) in MS by (rewrite X0; reflexivity).
      fold Ms in MS. exists (lx_wx op (b_w b)), R1, Ms.
      split; [apply bx_zero; rewrite Hwx_e; lia|]. split; [exact MS|].
      split; [exact MFs|]. split; [exact HMs|].
      split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS; cbv zeta; cbn [lx_wx wset_s w_r]; rewrite !FR1 by reflexivity; exact HV|].
      split; [exact Cl_s|].
      do 10 (split; [reflexivity|]).
      split; [cbn [lx_wx wset_s w_s iset_extra is_length]; lia|].
      split; [exact Hh|]. split; [exact Hb | exact Hin].
    - destruct (Z_le_gt_dec ex (ir_bits (w_r (b_w b)))) as [XB|XL].
      + (* enough bits *)
        left.
        destruct (de_xb M R (bc_S v) op (ir_bits (w_r (b_w b))) F26 G11 V21 CS1 CS2 CS3 ltac:(lia) H64
                    ltac:(lia) ltac:(lia) WS) as (R1 & MS1 & R1_10 & R1_11 & FR1).
        rewrite <- Eex in MS1, R1_10. fold Ms in MS1.
        assert (H64h : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        destruct (dx_add Ms R1 (bc_S v) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) ex (is_length (w_s (b_w b)))
                    ltac:(rewrite FR1 by reflexivity; exact F26) ltac:(rewrite FR1 by reflexivity; exact V18)
                    ltac:(rewrite FR1 by reflexivity; exact V21) R1_10 ltac:(rewrite FR1 by reflexivity; exact G8)
                    R1_11 CS1 CS2 CS3 H64h ltac:(lia) ltac:(lia) HL16 WSl)
          as (R2 & MS2 & R2_18 & R2_21 & FR2).
        assert (NB : NEEDBITS ex (lx_wx op (b_w b)) = ARun tt (lx_wx op (b_w b))) by (apply needbits_k_done; exact XB).
        pose proof (BITSv_bound (ir_hold (w_r (b_w b))) ex ltac:(lia)) as Bi.
        exists (bx_post addL ex (lx_wx op (b_w b))), R2,
          (wbytes Ms (zw (bc_S v + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) + BITSv (ir_hold (w_r (b_w b))) ex))).
        split; [rewrite (bx_run addL (lx_wx op (b_w b)) (lx_wx op (b_w b)) ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [apply (ib_mframe_trans v M Ms); [exact MFs|]; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes;
                cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        split.
        { apply (ibmem_same v (bset_w b (lx_wx op (b_w b))) I0); [| reflexivity .. | repeat split; reflexivity].
          apply ibmem_sfree; [exact C | exact HMs | right; left; rewrite length_Z_to_le_bytes; cbn; lia]. }
        split; [unfold IBFIX; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact HF|].
        split.
        { unfold IBVARS. cbv zeta. cbn [bx_post lsym_drop lx_wx wset_r wset_s w_r irset_bits irset_hold
            ir_hold ir_bits ir_have ir_put ir_left].
          rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
          split; [exact R2_18|]. split; [exact R2_21|]. rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity.
          split; [exact V20|]. split; [exact V27 | exact V19]. }
        split; [apply cell_write_same; lia|].
        do 10 (split; [reflexivity|]).
        split; [cbn [bx_post lsym_drop addL lx_wx wset_r wset_s w_s w_r iset_extra iset_length is_length]; lia|].
        cbn [bx_post lsym_drop lx_wx wset_r wset_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (drop_lt _ _ _ Hh (conj (proj1 Hex) XB))|]. split; [lia | exact Hin].
      + (* bits < extra: the loop *)
        destruct (de_xl M R (bc_S v) op (ir_bits (w_r (b_w b))) F26 G11 V21 CS1 CS2 CS3 ltac:(lia) H64
                    ltac:(lia) WS) as (R1 & MS1 & R1_10 & FR1).
        rewrite <- Eex in MS1, R1_10. fold Ms in MS1.
        assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
        assert (HV1 : IBVARS v (lx_wx op (b_w b)) R1)
          by (unfold IBVARS; cbv zeta; cbn [lx_wx wset_s w_r]; rewrite !FR1 by reflexivity; exact HV).
        pose proof (dx_loop v C 8 (bset_w b (lx_wx op (b_w b))) I0 R1 Ms ex (is_length (w_s (b_w b))) HMs HF1 HV1
                      R1_10 Cl_s ltac:(lia) HL16
                      ltac:(cbn [b_w bset_w lx_wx wset_s w_r]; lia) Hh Hin
                      ltac:(cbn [b_w bset_w lx_wx wset_s w_r Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as L.
        change (b_w (bset_w b (lx_wx op (b_w b)))) with (lx_wx op (b_w b)) in L.
        destruct (NEEDBITS_k 8 ex (lx_wx op (b_w b))) as [[] w1 | w1 | rc w1] eqn:NB; [| | contradiction].
        2:{ (* in() at the loop *)
          right. destruct L as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Q27 & Q19 & Q10 & Q11 & Q1).
          destruct (ib_in_null_at v C dx_R b w1 I0 R2 M2 dx_R_ret
                      ltac:(intros M0 R0 H0; destruct (dx_ret_fail M0 R0 H0) as (R0' & MS0 & FR0);
                            exists R0'; split; [exact MS0 | intros q _; apply FR0])
                      HM2 (IBFIX_L v R2 HF2) Hz2 Q27 Q19 Q10 Q11 Q1 Hn Hz)
            as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & HL3 & Q25 & Q8).
          exists w1, R3, M3.
          split; [apply bx_leave; [rewrite Hwx_e; lia | rewrite Hwx_e; exact NB]|].
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
          split; [eapply ib_mframe_trans; [exact MFs | eapply ib_mframe_trans; [exact MF2 | exact MF3]]|].
          split; [exact HM3|]. split; [exact HF3|]. split; [exact HL3|]. split; [exact Q25 | exact Q8]. }
        left.
        destruct L as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Q10 & Q8 & Q25 & Cl2 & Es & Ec & Ep & El
                       & Hh2 & Hb2 & Hin2 & Ag2).
        pose proof HV2 as (W18 & W21 & W20 & W27 & W19).
        assert (H64h : 0 <= ir_hold (w_r w1) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        destruct (dx_add M2 R2 (bc_S v) (ir_hold (w_r w1)) (ir_bits (w_r w1)) ex (is_length (w_s (b_w b)))
                    ltac:(destruct HF2 as (_ & X & _); exact X) W18 W21 Q10 Q8 Q25 CS1 CS2 CS3 H64h
                    ltac:(lia) ltac:(lia) HL16 ltac:(intros x Hx; destruct MF2 as (G & _); apply G; apply WSl; lia))
          as (R3 & MS3 & R3_18 & R3_21 & FR3).
        pose proof (BITSv_bound (ir_hold (w_r w1)) ex ltac:(lia)) as Bi.
        assert (Ew1s : w_s w1 = w_s (lx_wx op (b_w b))) by exact Es.
        exists (bx_post addL ex w1), R3,
          (wbytes M2 (zw (bc_S v + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) + BITSv (ir_hold (w_r w1)) ex))).
        split; [rewrite (bx_run addL (lx_wx op (b_w b)) w1 ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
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
          split; [exact R3_18|]. split; [exact R3_21|]. rewrite !FR3 by reflexivity.
          split; [exact W20|]. split; [exact W27 | exact W19]. }
        cbn [bx_post lsym_drop addL wset_r wset_s w_s w_c w_r irset_bits irset_hold ir_put ir_left
             iset_length is_length is_mode is_wsize is_whave is_window is_distcode is_distbits is_codes].
        rewrite Ew1s. cbn [lx_wx wset_s w_s iset_extra is_length is_mode is_wsize is_whave is_window is_distcode
                           is_distbits is_codes].
        split; [apply cell_write_same; lia|].
        split; [exact Ec|]. split; [exact Ep|]. split; [exact El|].
        do 7 (split; [reflexivity|]).
        split; [lia|].
        cbn [ir_hold ir_bits ir_have ir_next irset_bits irset_hold].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (drop_lt _ _ _ Hh2 (conj (proj1 Hex) (proj1 Hb2)))|]. split; [lia | exact Hin2].
  Qed.
End Lx.
End FXG.
