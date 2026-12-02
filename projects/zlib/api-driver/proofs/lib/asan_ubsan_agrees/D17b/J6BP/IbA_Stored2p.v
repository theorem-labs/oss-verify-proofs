(* ZIB_P, arm group Stored + Type + Done (g-residue): STORED's copy loop over the walk's relation on the plain image,
   the P twin of                 (       ): one trip (PULL, ROOM, memcpy) and the loop against the model's bwhile.
   In P's loop s0 = length, s4 = have, s11 = window + put, s3 = left, s2 / s5 = out / out_desc, s9 = in_desc; at
   memcpy's call s0 = s8 = copy (so IBFIX holds only without s8 there: IbCtx6p's IBFIXL), and memcpy's return sets
   s8 back to 24 (          ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p IbMem6p IbA_Stored1p
  IbA_Stored1bp.
From stdpp Require Import bitvector.definitions.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* a register a callee kept: walk getr R' r back through the walks' keep facts (each side goal reg_in r l = false by
   computation; a clobbered r stops there) *)
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Copy.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis MEMCPY : memcpy_run6p.

  (** memcpy(window + put, next, copy) and its return: next / have / put / left / length move by copy; on round to
      the loop head, or (length = 0) the end (mode = TYPE, hold = bits = 0). At memcpy's call s8 = copy: IBFIXL. *)
  Lemma sto_copy_step : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIXL v R ->
    getr R 10 = zw (bc_W v + ir_put (w_r (b_w b))) -> getr R 11 = zw (I0 + ir_next (w_r (b_w b))) ->
    getr R 12 = zw (Z.min (Z.min (is_length (w_s (b_w b))) (ir_have (w_r (b_w b)))) (ir_left (w_r (b_w b)))) ->
    getr R 1 = zw sto_MR ->
    getr R 8 = zw (Z.min (Z.min (is_length (w_s (b_w b))) (ir_have (w_r (b_w b)))) (ir_left (w_r (b_w b)))) ->
    (* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x354 .. + 0x3e4; see
       IbA_Stored1bp): copy is s9 (x25; 1.3.1: s8), put s10 (x26), left s4 (x20); s2 (x18) is out's descriptor
       (1.3.1: the out function, with the two descriptors in s6 / s9); in()'s descriptor is loaded from 120(sp)
       and the out function is s1 (IBFIX): the parts `x22 = CP`, `x25 = CP` are gone *)
    getr R 25 = zw (Z.min (Z.min (is_length (w_s (b_w b))) (ir_have (w_r (b_w b)))) (ir_left (w_r (b_w b)))) ->
    getr R 21 = zw (ir_have (w_r (b_w b))) ->
    getr R 20 = zw (ir_left (w_r (b_w b))) -> getr R 26 = zw (bc_W v + ir_put (w_r (b_w b))) ->
    getr R 18 = zw (bc_CP v) ->
    cell DPImg.psegs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    0 < is_length (w_s (b_w b)) <= 65535 -> 0 < ir_have (w_r (b_w b)) -> 0 < ir_left (w_r (b_w b)) ->
    0 <= ir_put (w_r (b_w b)) -> ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) <= bc_WN v ->
    ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) <= arr_len (is_window (w_s (b_w b))) ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw AddrP.f_memcpy) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_mframe v M M'
      /\ ((is_length (w_s (stored_copy (b_w b)))) <> 0 /\ pc' = sto_C
          /\ IBMEM v (bset_w b (stored_copy (b_w b))) I0 M' /\ IBFIX v R'
          /\ getr R' 8 = zw (is_length (w_s (stored_copy (b_w b))))
          /\ getr R' 21 = zw (ir_have (w_r (stored_copy (b_w b))))
          /\ getr R' 26 = zw (bc_W v + ir_put (w_r (stored_copy (b_w b))))
          /\ getr R' 20 = zw (ir_left (w_r (stored_copy (b_w b))))
          /\ getr R' 18 = zw (bc_CP v)
          /\ cell DPImg.psegs M' (bc_S v + 108) 4 (is_length (w_s (stored_copy (b_w b))))
        \/ is_length (w_s (stored_copy (b_w b))) = 0 /\ pc' = pcb_disp
          /\ IBMEM v (bset_w b (wset_s (stored_copy (b_w b)) (iset_mode (w_s (stored_copy (b_w b))) TYPE))) I0 M'
          /\ IBFIX v R' /\ getr R' 18 = zw 0 /\ getr R' 22 = zw 0
          /\ getr R' 21 = zw (ir_have (w_r (stored_copy (b_w b))))
          /\ getr R' 26 = zw (bc_W v + ir_put (w_r (stored_copy (b_w b))))
          /\ getr R' 20 = zw (ir_left (w_r (stored_copy (b_w b)))) /\ getr R' 10 = zw TYPE).
  Proof.
    intros b I0 R M HM HF G10 G11 G12 G1 G8 G24 G20 G19 G27 G18 Clen HL Hh Hl Hp Hpl Hpa Hin.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sbl].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    (* lia splits every disjunction in the context: keep only the window's separations *)
    clear Cret DfZ DfC DZC DZW DSC DCW DIf DIZ DIS DIC OZ OC OS OW DNf DNZ DNS DNC CC.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ Min Mnx Mrng _ _ _ _ Mfr MmF _ MmS MmW _].
    destruct Mrng as (Mrng0 & Mrng1). destruct Mrng1 as [H0|Mr]; [lia|].
    destruct Mfr as (_ & _ & _ & _ & _ & F64 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & (F23 & F24) & F3 & F4).
    set (cp := Z.min (Z.min (is_length (w_s (b_w b))) (ir_have (w_r (b_w b)))) (ir_left (w_r (b_w b)))) in *.
    assert (Hcp : 0 < cp /\ cp <= is_length (w_s (b_w b)) /\ cp <= ir_have (w_r (b_w b)) /\ cp <= ir_left (w_r (b_w b))) by (subst cp; lia).
    unfold IB_FRAME in *.
    (* the source bytes, and memcpy *)
    assert (Hn : Z.of_nat (Z.to_nat cp) = cp) by (apply Z2Nat.id; lia).
    pose proof (cells_rdn_bytes DPImg.psegs M (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b))) (fun j => arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j))
                  0 (Z.to_nat cp) Min ltac:(lia) ltac:(rewrite Hn; lia) ltac:(clear - Mr NI1 CI1; lia)
                  ltac:(clear - Mr NI2 CI2; lia)) as Hsrc.
    rewrite Z.add_0_r in Hsrc.
    set (bs := cbytes (fun j => arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j)) 0 (Z.to_nat cp)) in *.
    assert (Lbs : Z.of_nat (length bs) = cp) by (subst bs; rewrite cbytes_length; exact Hn).
    assert (RET : ret_ok (zw sto_MR)) by (unfold sto_MR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (MEMCPY M R (bc_W v + ir_put (w_r (b_w b))) (I0 + ir_next (w_r (b_w b))) (Z.to_nat cp) bs (zw sto_MR) Hsrc
                ltac:(lia) ltac:(rewrite Hn; lia) ltac:(clear - Mr NI1 CI1; lia) ltac:(rewrite Hn; clear - Mr NI2 CI2 Hcp; lia))
      as (R2 & MS1 & _ & FR1).
    - rewrite Hn. clear - Mr Hcp Hp Hpl CW1 CW2 DIW DNW. lia.
    - rewrite Hn. intros x Hx. apply MmW. lia.
    - exact RET.
    - exact G1.
    - exact G10.
    - exact G11.
    - change (reg_get R 12) with (getr R 12). rewrite G12. f_equal. lia.
    - (* the window bytes *)
      pose proof (ibmem_win v C b I0 M (ir_put (w_r (b_w b))) bs (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))) HM ltac:(lia) ltac:(lia)
                    ltac:(lia)) as HMa.
      specialize (HMa ltac:(intros k Hk; subst bs; rewrite (cbytes_nth _ (Z.to_nat cp) (Z.to_nat k) 0) by lia;
                            rewrite Z2Nat.id by lia; rewrite Z_to_bv_small; [f_equal; lia|];
                            unfold bv_modulus; cbn; pose proof (Hin (0 + k) ltac:(lia)); lia)).
      rewrite Lbs in HMa.
      set (M2 := wbytes M (zw (bc_W v + ir_put (w_r (b_w b)))) bs) in *.
      set (wa := wset_s (b_w b) (iset_window (w_s (b_w b))
                   (arr_blit (is_window (w_s (b_w b))) (ir_put (w_r (b_w b))) (ic_input (w_c (b_w b)))
                             (ir_next (w_r (b_w b))) cp))) in *.
      pose proof HMa as HMa'. destruct HMa' as [_ _ _ _ _ _ _ MinA MnxA _ _ _ _ _ _ _ _ _ _ _].
      cbn [b_w bset_w wa w_r w_c wset_s] in MinA, MnxA. unfold IB_FRAME in MnxA.
      assert (ClenA : cell DPImg.psegs M2 (bc_S v + 108) 4 (is_length (w_s (b_w b)))).
      { subst M2. apply cell_write_other; [exact Clen | lia | lia | lia | lia | rewrite Lbs; clear - CS1 CS2 CW1 Hp Hpl Hcp DSW; lia]. }
      (* next and have move by cp *)
      set (wb := wset_r wa (irset_have (irset_next (w_r wa) (ir_next (w_r (b_w b)) + cp)) (ir_have (w_r (b_w b)) - cp))).
      pose proof (ibmem_nx v C (bset_w b wa) I0 I0 M2 wb HMa eq_refl eq_refl) as HMb.
      specialize (HMb ltac:(cbn [wb wa w_r w_c wset_r wset_s irset_have irset_next ir_next ir_have];
                            intros j Hj; cbv beta;
                            replace (I0 + (ir_next (w_r (b_w b)) + cp) + 1 * j)
                              with (I0 + ir_next (w_r (b_w b)) + 1 * (cp + j)) by lia;
                            replace (ir_next (w_r (b_w b)) + cp + j) with (ir_next (w_r (b_w b)) + (cp + j)) by lia;
                            apply MinA; lia)
                      ltac:(cbn [wb w_r wset_r irset_have ir_have]; lia)
                      ltac:(cbn [wb w_r wset_r irset_have irset_next ir_have ir_next];
                            destruct (Z.eq_dec (ir_have (w_r (b_w b)) - cp) 0) as [Z0|Z0]; [left; exact Z0|];
                            right; clear - Mr Hcp Z0; lia)).
      cbn [wb w_r wset_r irset_have irset_next ir_next] in HMb. unfold IB_FRAME in HMb.
      replace (I0 + (ir_next (w_r (b_w b)) + cp)) with (I0 + ir_next (w_r (b_w b)) + cp) in HMb by lia.
      assert (R2_2 : getr R2 2 = zw (bc_sp v - 240)) by (rewrite FR1 by reflexivity; exact F2).
      assert (Hh31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Mr CI3 NI3; lia).
      assert (Hnx0 : 0 < I0 + ir_next (w_r (b_w b))) by (clear - Mr Hh NI1 NI4 CI1; lia).
      assert (Hnx1 : I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63) by (clear - Mr NI2 CI2; lia).
      destruct (Z.eq_dec cp (is_length (w_s (b_w b)))) as [Eq|Ne].
      + (* length reaches 0: the end *)
        assert (C64 : cell DPImg.psegs M2 (bc_sp v - 240 + 64) 8 TYPE).
        { subst M2. apply cell_write_other; [exact F64 | lia | lia | lia | lia | rewrite Lbs; clear - DfW CW1 Hp Hpl Hcp Csp1; lia]. }
        destruct (sto_m_end M2 R2 (bc_sp v - 240) (bc_S v) cp (ir_have (w_r (b_w b))) (ir_left (w_r (b_w b)))
                    (bc_W v + ir_put (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                    R2_2 ltac:(keepr; exact F26) ltac:(keepr; exact G8) ltac:(keepr; exact G24)
                    ltac:(keepr; exact G20) ltac:(keepr; exact G19) ltac:(keepr; exact G27)
                    ltac:(lia) ltac:(lia) CS3
                    ltac:(lia) ltac:(lia) ltac:(clear - Hcp Hpl CW3 CW1 Hp; lia) ltac:(lia)
                    ltac:(clear - CW1 CW2 Hp Hpl; lia) Hnx0 Hnx1 ltac:(clear - DfS CS1 CS2; lia)
                    MnxA ltac:(rewrite Eq; exact ClenA) C64 ltac:(intros x Hx; apply wbytes_grows, MmF; lia)
                    ltac:(intros x Hx; apply wbytes_grows, MmS; lia))
          as (R3 & MS2 & R3_18 & R3_21 & R3_10 & R3_27 & R3_20 & R3_19 & FR3).
        set (M3 := wbytes (wbytes M2 (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + cp)))
                          (zw (bc_S v + 108)) (Z_to_le_bytes 4 0)) in *.
        pose proof (ibmem_sfree v C _ I0 _ (bc_S v + 108) (Z_to_le_bytes 4 0) HMb
                      ltac:(rewrite length_Z_to_le_bytes; right; left; lia)) as HMc.
        fold M3 in HMc.
        assert (Ew : wrap32 (ir_have (w_r (b_w b)) - cp) = ir_have (w_r (b_w b)) - cp) by (apply wrap32_id; lia).
        assert (El : wrap32 (ir_left (w_r (b_w b)) - cp) = ir_left (w_r (b_w b)) - cp) by (apply wrap32_id; clear - Hcp Hl Hpl CW3 Hp; lia).
        set (Wf := wset_s (stored_copy (b_w b)) (iset_mode (w_s (stored_copy (b_w b))) TYPE)).
        pose proof HMc as HMc'. destruct HMc' as [_ _ McL _ _ _ _ _ _ _ _ _ McZ _ _ _ _ _ _ _].
        destruct McZ as (McZm & _).
        assert (HMd : IBMEM v (bset_w (bset_w (bset_w b wa) wb) Wf) I0
                        (wbytes M3 (zw (bc_S v + 8)) (Z_to_le_bytes 4 TYPE))).
        { apply (ibmem_upd v C (bset_w (bset_w b wa) wb) I0 M3); [exact HMc | | intros x Hx; apply wbytes_grows, Hx | | | | | | | | | | | repeat split].
          - unfold ib_updF. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
            rewrite length_Z_to_le_bytes. intros x Hx. cbn [in_franges]. lia.
          - unfold Wf, stored_copy. cbn [wb w_r wset_s wset_r irset_left irset_put irset_have irset_next ir_next]. fold cp.
            reflexivity.
          - unfold Wf, stored_copy. cbn [wb w_r wset_s wset_r irset_left irset_put irset_have irset_next ir_have]. fold cp.
            exact Ew.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - unfold Wf, stored_copy. cbn [wb wa w_s wset_s wset_r iset_mode iset_length iset_window is_window]. fold cp.
            reflexivity.
          - unfold Wf. cbn [w_s wset_s iset_mode is_mode]. apply cell_write_same; lia.
          - unfold Wf, stored_copy. cbn [w_s wset_s iset_mode iset_length iset_window is_last].
            cbn [b_w bset_w wb wa w_s wset_r wset_s iset_window is_last] in McL.
            apply cell_write_other; [exact McL | ..]; rewrite ?length_Z_to_le_bytes; lia.
          - unfold Wf, stored_copy. cbn [w_c wset_s].
            cbn [b_w bset_w wb wa w_c wset_r wset_s] in McZm.
            apply cell_write_other; [exact McZm | ..]; rewrite ?length_Z_to_le_bytes; clear - CZ CS1 CS2 DZS; lia.
          - unfold Wf. cbn [w_s wset_s iset_mode is_mode]. intros H. unfold TYPE, LEN in H. discriminate H. }
        exists R3, (wbytes M3 (zw (bc_S v + 8)) (Z_to_le_bytes 4 TYPE)), pcb_disp.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split.
        { subst M3 M2. eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
          eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
          eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
          apply ib_mframe_w; rewrite ?Lbs; unfold IB_FRAME; clear - CW1 CW2 Hp Hpl Hcp; lia. }
        right. unfold stored_copy at 1. cbn [w_s iset_length is_length]. fold cp. rewrite <- Eq, Z.sub_diag.
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact HMd|].
        split.
        { unfold IBFIX. split; [keepr; exact F2|]. split; [keepr; exact F26|]. split; [keepr; exact F22|].
          split; [keepr; exact F9|]. split; [keepr; exact F23|]. split; [keepr; exact F24|].
          split; [keepr; exact F3 | keepr; exact F4]. }
        unfold stored_copy. cbn [w_s w_r iset_length is_length irset_left irset_put irset_have irset_next ir_have ir_put
                                ir_left]. fold cp. rewrite Ew, El.
        split; [exact R3_18|]. split; [exact R3_21|]. split; [exact R3_20|].
        split; [rewrite R3_27; f_equal; lia|]. split; [exact R3_19| exact R3_10].
      + destruct (sto_m_back M2 R2 (bc_sp v - 240) (bc_S v) cp (is_length (w_s (b_w b))) (ir_have (w_r (b_w b)))
                    (ir_left (w_r (b_w b))) (bc_W v + ir_put (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                    R2_2 ltac:(keepr; exact F26) ltac:(keepr; exact G8) ltac:(keepr; exact G24)
                    ltac:(keepr; exact G20) ltac:(keepr; exact G19) ltac:(keepr; exact G27)
                    ltac:(lia) ltac:(lia) CS3
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(clear - Hcp Hpl CW3 CW1 Hp; lia) ltac:(lia)
                    ltac:(clear - CW1 CW2 Hp Hpl; lia) Hnx0 Hnx1 ltac:(lia) ltac:(clear - DfS CS1 CS2; lia)
                    MnxA ClenA ltac:(intros x Hx; apply wbytes_grows, MmF; lia)
                    ltac:(intros x Hx; apply wbytes_grows, MmS; lia))
          as (R3 & MS2 & R3_20 & R3_19 & R3_8 & R3_27 & FR3).
        set (M3 := wbytes (wbytes M2 (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + cp)))
                          (zw (bc_S v + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp))) in *.
        pose proof (ibmem_sfree v C _ I0 _ (bc_S v + 108) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp)) HMb
                      ltac:(rewrite length_Z_to_le_bytes; right; left; lia)) as HMc.
        fold M3 in HMc.
        assert (Ew : wrap32 (ir_have (w_r (b_w b)) - cp) = ir_have (w_r (b_w b)) - cp) by (apply wrap32_id; lia).
        assert (El : wrap32 (ir_left (w_r (b_w b)) - cp) = ir_left (w_r (b_w b)) - cp) by (apply wrap32_id; clear - Hcp Hl Hpl CW3 Hp; lia).
        assert (EL : wrap32 (is_length (w_s (b_w b)) - cp) = is_length (w_s (b_w b)) - cp) by (apply wrap32_id; lia).
        exists R3, M3, sto_C. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split.
        { subst M3 M2. eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
          eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
          apply ib_mframe_w; rewrite ?Lbs; unfold IB_FRAME; clear - CW1 CW2 Hp Hpl Hcp; lia. }
        left. unfold stored_copy at 1. cbn [w_s iset_length is_length]. fold cp. rewrite EL.
        split; [lia|]. split; [reflexivity|].
        split.
        { pose proof (ibmem_same v (bset_w (bset_w b wa) wb) I0 M3 (stored_copy (b_w b)) HMc) as P.
          cbn [b_w bset_w] in P. apply P; unfold stored_copy; cbn [wb wa w_s w_c w_r wset_s wset_r iset_length iset_window
            is_mode is_last is_wsize is_whave is_window is_lencode is_distcode is_lenbits is_distbits irset_left irset_put
            irset_have irset_next ir_next ir_have]; fold cp; rewrite ?Ew; first [reflexivity | repeat split]. }
        split.
        { unfold IBFIX. split; [keepr; exact F2|]. split; [keepr; exact F26|]. split; [keepr; exact F22|].
          split; [keepr; exact F9|]. split; [keepr; exact F23|]. split; [keepr; exact F24|].
          split; [keepr; exact F3 | keepr; exact F4]. }
        unfold stored_copy. cbn [w_s w_r iset_length is_length irset_left irset_put irset_have irset_next ir_have ir_put
                                ir_left]. fold cp. rewrite EL, Ew, El.
        split; [exact R3_8|]. split; [exact R3_20|].
        split; [rewrite R3_27; f_equal; lia|]. split; [exact R3_19|].
        split; [keepr; exact G18|].
        subst M3. apply cell_write_same; lia.
  Qed.

  (** the loop head's PULL: input left; in() serves its bytes; in() answers nothing (inf_leave) *)
  Lemma sto_pull_step : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R ->
    getr R 8 = zw (is_length (w_s (b_w b))) -> getr R 21 = zw (ir_have (w_r (b_w b))) ->
    getr R 26 = zw (bc_W v + ir_put (w_r (b_w b))) -> getr R 20 = zw (ir_left (w_r (b_w b))) ->
    getr R 18 = zw (bc_CP v) ->
    cell DPImg.psegs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    zlength (snd (b_i b)) < 2 ^ 31 ->
    exists R1 M1 pc1, msteps DPImg.psegs (mkst R (zw sto_C) M s6p_rom) (mkst R1 (zw pc1) M1 s6p_rom) /\ ib_mframe v M M1 /\
      match PULL ZArmsGen.ib_in b with
      | BOk _ _ b1 => pc1 = sto_P /\ (exists I1, IBMEM v b1 I1 M1) /\ IBFIX v R1
          /\ getr R1 8 = zw (is_length (w_s (b_w b1))) /\ getr R1 21 = zw (ir_have (w_r (b_w b1)))
          /\ getr R1 26 = zw (bc_W v + ir_put (w_r (b_w b1))) /\ getr R1 20 = zw (ir_left (w_r (b_w b1)))
          /\ getr R1 18 = zw (bc_CP v)
          /\ cell DPImg.psegs M1 (bc_S v + 108) 4 (is_length (w_s (b_w b1))) /\ 0 < ir_have (w_r (b_w b1))
          /\ (b1 = b \/ exists bs, b_i b = (false, bs) /\ bs <> [] /\ ir_have (w_r (b_w b)) = 0
                                   /\ b1 = mkB (refill (b_w b) bs) (true, bs) (b_o b))
      | BOut _ b1 => pc1 = pcb_leave /\ (exists I1, IBMEM v b1 I1 M1) /\ IBFIX v R1 /\ IBVARSL v (b_w b1) R1
          /\ getr R1 25 = zw (ir_ret (w_r (b_w b1)))
          /\ getr R1 8 = zw (if ir_ret (w_r (b_w b1)) =? Z_STREAM_END then 1 else 0)
      end.
  Proof.
    intros b I0 R M HM HF G8 G20 G27 G19 G18 Clen Hz.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sbl].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    clear Cret DfZ DfW DZS DZC DZW DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW CZ CW.
    destruct NI as (NI1 & NI2 & NI3 & _).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ (Hv0 & Hv1) Mctx _ _ _ Mfr MmF _ _ _ MmC].
    destruct Mfr as (_ & F120 & _).
    destruct Mctx as (Cinp & Cinn & Csrv & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
    unfold IB_FRAME in *.
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    2:{ (* input left *)
        destruct (sto_c_go M R (ir_have (w_r (b_w b))) G20 ltac:(lia)) as (R1 & MS & FR1).
        rewrite (pull_have b H1).
        exists R1, M, sto_P. split; [exact MS|]. split; [apply ib_mframe_refl|].
        split; [reflexivity|]. split; [exists I0; exact HM|].
        split; [unfold IBFIX; rewrite !FR1; exact HF|].
        rewrite !FR1. split; [exact G8|]. split; [exact G20|]. split; [exact G27|]. split; [exact G19|].
        split; [exact G18|].
        split; [exact Clen|]. split; [lia | left; reflexivity]. }
    rewrite H0 in G20.
    destruct (sto_c_call M R (bc_sp v - 240) (bc_CP v) F2 G20 F120 F22 ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia))
      as (R1 & MS1 & R1_10 & R1_11 & R1_1 & FR1).
    assert (RET : ret_ok (zw sto_IR)) by (unfold sto_IR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    assert (Hnpa : (bc_sp v - 240 + 128) mod 8 = 0).
    { apply (proj2 (Z.mod_divide _ 8 ltac:(lia))).
      destruct (proj1 (Z.mod_divide _ 16 ltac:(lia)) Csp3) as [k Hk]. exists (2 * k - 14). lia. }
    destruct (ib_in_run M R1 (bc_CP v) (bc_sp v - 240 + 128) (bc_INP v) (fst (b_i b)) (snd (b_i b)) _
                R1_10 R1_11 R1_1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) Hnpa ltac:(lia) ltac:(lia) Hz
                Cinp Cinn Csrv ltac:(intros x Hx; apply MmC; lia) ltac:(intros x Hx; apply MmF; lia))
      as (R2 & MS2 & R2_10 & FR2).
    destruct (b_i b) as [served bs] eqn:Ebi. cbn [fst snd] in *.
    destruct (list_eq_dec Z.eq_dec (snd (ZArmsGen.ib_in (served, bs))) []) as [Hn|Hn].
    - (* in() answered nothing *)
      assert (EM : ibin_mem M (bc_CP v) (bc_sp v - 240 + 128) (bc_INP v) served bs = M).
      { revert Hn. destruct served; [reflexivity|]. destruct bs as [|x bs']; [reflexivity|]. cbn. discriminate. }
      rewrite EM in MS2. rewrite Hn in R2_10.
      destruct (sto_ir_fail M R2 R2_10) as (R3 & MS3 & FR3).
      destruct (in_fail_run M R3 (bc_sp v - 240) ltac:(keepr; exact F2) ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(intros x Hx; apply MmF; lia))
        as (R4 & MS4 & R4_20 & R4_8 & R4_25 & FR4).
      assert (Hn' : snd (ZArmsGen.ib_in (b_i b)) = []) by (rewrite Ebi; exact Hn).
      rewrite (pull_null b H0 Hn'), (ib_in_fst_nil (b_i b) Hn').
      exists R4, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 0)), pcb_leave.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2
                       (msteps_trans DPImg.psegs _ _ _ MS3 MS4)))|].
      split; [apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
      split; [reflexivity|].
      split; [exists 0; pose proof (ibmem_null v C b I0 M Z_BUF_ERROR HM) as P; unfold IB_FRAME in P; exact P|].
      split; [unfold IBFIX; keepr; exact HF|].
      split.
      { unfold IBVARSL. cbv zeta.
        cbn [b_w set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have ir_put ir_left].
        split; [rewrite R4_20; reflexivity|].
        keepr. exact G19. }
      split; [rewrite R4_25; reflexivity| rewrite R4_8; reflexivity].
    - (* in() served bs *)
      destruct served; [cbn in Hn; contradiction|].
      destruct bs as [|x bs']; [cbn in Hn; contradiction|].
      cbn [ibin_mem ZArmsGen.ib_in snd] in MS2, R2_10.
      assert (L1 : 1 <= zlength (x :: bs')) by (unfold zlength; cbn [length]; lia).
      destruct (sto_ir_go (wbytes (wbytes M (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1)) (zw (bc_sp v - 240 + 128))
                             (Z_to_le_bytes 8 (bc_INP v))) R2 (zlength (x :: bs')) R2_10 ltac:(lia))
        as (R3 & MS3 & R3_20 & FR3).
      rewrite (pull_refill b (x :: bs') H0 Ebi ltac:(discriminate)).
      pose proof (ibmem_pull v C b I0 M (x :: bs') HM H0 Ebi ltac:(discriminate)) as HM2. unfold IB_FRAME in HM2.
      exists R3, (wbytes (wbytes M (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1)) (zw (bc_sp v - 240 + 128))
                         (Z_to_le_bytes 8 (bc_INP v))), sto_P.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      split.
      { eapply ib_mframe_trans; [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia].
        apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia. }
      assert (Hhv : ir_have (w_r (refill (b_w b) (x :: bs'))) = zlength (x :: bs'))
        by (rewrite refill_have by lia; rewrite H0; lia).
      split; [reflexivity|]. split; [exists (bc_INP v); exact HM2|].
      split; [unfold IBFIX; keepr; exact HF|].
      cbn [b_w].
      split; [keepr; exact G8|].
      split; [rewrite Hhv; exact R3_20|].
      split; [keepr; exact G27|].
      split; [keepr; exact G19|].
      split; [keepr; exact G18|].
      split; [apply cell_write_other; [apply cell_write_other; [exact Clen | ..] | ..];
              rewrite ?length_Z_to_le_bytes; lia|].
      split; [rewrite Hhv; lia|].
      right. exists (x :: bs'). split; [reflexivity|]. split; [discriminate|]. split; [exact H0 | reflexivity].
  Qed.

  (** the left check's ROOM: room left; the window flushed through out() (it goes on, or says stop) *)
  Lemma sto_room_step : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R ->
    getr R 8 = zw (is_length (w_s (b_w b))) -> getr R 21 = zw (ir_have (w_r (b_w b))) ->
    getr R 26 = zw (bc_W v + ir_put (w_r (b_w b))) -> getr R 20 = zw (ir_left (w_r (b_w b))) ->
    getr R 18 = zw (bc_CP v) ->
    cell DPImg.psegs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    0 < is_length (w_s (b_w b)) <= 65535 -> 0 < ir_have (w_r (b_w b)) -> 0 <= ir_left (w_r (b_w b)) ->
    0 <= ir_put (w_r (b_w b)) -> ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b)) ->
    0 < is_wsize (w_s (b_w b)) <= 32768 -> is_wsize (w_s (b_w b)) <= bc_WN v ->
    (forall j, 0 <= j < is_wsize (w_s (b_w b)) -> 0 <= arr_get (is_window (w_s (b_w b))) j < 256) ->
    0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX -> 0 <= ZArmsGen.ibo_calls (b_o b) < 2 ^ 62 ->
    0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64 ->
    exists R2 M2 pc2, msteps DPImg.psegs (mkst R (zw sto_P) M s6p_rom) (mkst R2 (zw pc2) M2 s6p_rom) /\ ib_mframe v M M2 /\
      match ROOM ZArmsGen.ib_out b with
      | BOk _ _ b2 => pc2 = AddrP.f_memcpy /\ exists I2, IBMEM v b2 I2 M2 /\ IBFIXL v R2
          /\ getr R2 10 = zw (bc_W v + ir_put (w_r (b_w b2))) /\ getr R2 11 = zw (I2 + ir_next (w_r (b_w b2)))
          /\ getr R2 12 = zw (Z.min (Z.min (is_length (w_s (b_w b2))) (ir_have (w_r (b_w b2)))) (ir_left (w_r (b_w b2))))
          /\ getr R2 1 = zw sto_MR
          /\ getr R2 8 = zw (Z.min (Z.min (is_length (w_s (b_w b2))) (ir_have (w_r (b_w b2)))) (ir_left (w_r (b_w b2))))
          /\ getr R2 25 = zw (Z.min (Z.min (is_length (w_s (b_w b2))) (ir_have (w_r (b_w b2)))) (ir_left (w_r (b_w b2))))
          /\ getr R2 21 = zw (ir_have (w_r (b_w b2)))
          /\ getr R2 20 = zw (ir_left (w_r (b_w b2))) /\ getr R2 26 = zw (bc_W v + ir_put (w_r (b_w b2)))
          /\ getr R2 18 = zw (bc_CP v)
          /\ cell DPImg.psegs M2 (bc_S v + 108) 4 (is_length (w_s (b_w b2))) /\ 0 < ir_left (w_r (b_w b2))
      | BOut _ b2 => pc2 = pcb_leave /\ (exists I2, IBMEM v b2 I2 M2) /\ IBFIX v R2 /\ IBVARSL v (b_w b2) R2
          /\ getr R2 25 = zw (ir_ret (w_r (b_w b2)))
          /\ getr R2 8 = zw (if ir_ret (w_r (b_w b2)) =? Z_STREAM_END then 1 else 0)
      end.
  Proof.
    intros b I0 R M HM HF G8 G20 G27 G19 G18 Clen HL Hh Hl Hp Hpl Hws HwN Hwb Hto Hca Hhh.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sbl].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & NI4).
    clear Cret DfZ DfW DZS DZC DZW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW CZ.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ Mws _ Mwin Mwc _ Mnx (Hv0 & Hv1) Mctx _ _ _ _ MmF _ MmS _ MmC].
    destruct Hv1 as [Hv1|Hv1]; [lia|].
    destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
    unfold IB_FRAME in *.
    assert (Hh31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
    assert (Hnx0 : 0 < I0 + ir_next (w_r (b_w b))) by (clear - Hv1 Hh NI1 NI4 CI1; lia).
    assert (Hnx1 : I0 + ir_next (w_r (b_w b)) < 2 ^ 63) by (clear - Hv1 NI2 CI2 Hh; lia).
    destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L1].
    2:{ (* room left *)
        destruct (sto_p_copy M R (bc_sp v - 240) (is_length (w_s (b_w b))) (ir_have (w_r (b_w b))) (ir_left (w_r (b_w b)))
                    (bc_W v + ir_put (w_r (b_w b))) (I0 + ir_next (w_r (b_w b))) F2 G8 G20 G19 G27 ltac:(lia)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Mnx)
          as (R2 & MS & R2_10 & R2_11 & R2_12 & R2_1 & R2_8 & R2_24 & FR2).
        rewrite (room_left b L1).
        exists R2, M, AddrP.f_memcpy. split; [exact MS|]. split; [apply ib_mframe_refl|].
        split; [reflexivity|]. exists I0. split; [exact HM|].
        split; [apply IBFIX_L in HF; unfold IBFIXL in HF |- *; keepr; exact HF|].
        split; [exact R2_10|]. split; [exact R2_11|]. split; [exact R2_12|]. split; [exact R2_1|].
        split; [exact R2_8|]. split; [exact R2_24|].
        split; [keepr; exact G20|]. split; [keepr; exact G19|]. split; [keepr; exact G27|].
        split; [keepr; exact G18|].
        split; [exact Clen | lia]. }
    (* the window is full: whave = wsize, out(window, wsize) *)
    rewrite L0 in G19.
    destruct (sto_p_out M R (bc_sp v - 240) (bc_S v) (bc_CP v) (bc_W v) (is_wsize (w_s (b_w b))) (ir_have (w_r (b_w b)))
                F2 F26 G19 G18 F24 ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(clear - Sbl CS1; lia) Mws Mwin MmS)
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_19 & R1_27 & FR1).
    set (M1 := wbytes M (zw (bc_S v + 76)) (Z_to_le_bytes 4 (is_wsize (w_s (b_w b))))) in *.
    assert (RET : ret_ok (zw sto_OR)) by (unfold sto_OR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    assert (CwS : forall a n vv, cell DPImg.psegs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                  (a + Z.of_nat n <= bc_S v + 76 \/ bc_S v + 80 <= a) -> cell DPImg.psegs M1 a n vv).
    { intros a n vv Hc H1 H2 H3. subst M1. apply cell_write_other; [exact Hc | ..]; rewrite ?length_Z_to_le_bytes; lia. }
    destruct (ib_out_run M1 R1 (bc_CP v) (bc_W v) (is_wsize (w_s (b_w b))) (is_window (w_s (b_w b))) (b_o b) (zw sto_OR)
                R1_10 R1_11 R1_12 R1_1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hto Hca Hhh Hwb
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
    assert (Clen2 : cell DPImg.psegs M2 (bc_S v + 108) 4 (is_length (w_s (b_w b)))).
    { eapply cell_agree_out; [exact A2 | intros x Hx; cbn [in_franges]; clear - Hx DSC; lia | lia | lia |].
      apply CwS; [exact Clen | lia | lia | lia]. }
    assert (Cnx2 : cell DPImg.psegs M2 (bc_sp v - 240 + 128) 8 (I0 + ir_next (w_r (b_w b)))).
    { eapply cell_agree_out; [exact A2 | intros x Hx; cbn [in_franges]; clear - Hx DfC; lia | lia | lia |].
      apply CwS; [exact Mnx | lia | lia | clear - DfS CS1 CS2; lia]. }
    rewrite (room_flush b L0). cbv zeta.
    destruct (snd (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b))))))
      eqn:Est; try rewrite Est in R2_10; cbn [Z.eqb] in R2_10.
    - (* out() said stop *)
      destruct (sto_or_stop M2 R2 R2_10) as (R3 & MS3 & R3_8 & R3_25 & FR3).
      exists R3, M2, pcb_leave.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      split; [exact MF2|].
      split; [reflexivity|]. split; [exists I0; apply ibmem_ret; exact HM2|].
      split; [unfold IBFIX; keepr; exact HF|].
      split.
      { unfold IBVARSL, room_w. cbv zeta.
        cbn [b_w set_ret w_r wset_r irset_ret irset_left irset_put ir_have ir_put ir_left].
        split; [keepr; exact G20|]. keepr. exact R1_19. }
      split; [rewrite R3_25; reflexivity| rewrite R3_8; reflexivity].
    - (* out() went on *)
      destruct (sto_or_copy M2 R2 (bc_sp v - 240) (is_length (w_s (b_w b))) (ir_have (w_r (b_w b)))
                  (is_wsize (w_s (b_w b))) (bc_W v) (I0 + ir_next (w_r (b_w b)))
                  ltac:(keepr; exact F2) ltac:(keepr; exact G8) R2_10 ltac:(keepr; exact G20)
                  ltac:(keepr; exact R1_19) ltac:(keepr; exact R1_27) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Cnx2)
        as (R3 & MS3 & R3_10 & R3_11 & R3_12 & R3_1 & R3_8 & R3_24 & FR3).
      exists R3, M2, AddrP.f_memcpy.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      split; [exact MF2|].
      split; [reflexivity|]. exists I0. split; [exact HM2|].
      split; [apply IBFIX_L in HF; unfold IBFIXL in HF |- *; keepr; exact HF|].
      unfold room_w. cbn [b_w w_s w_r iset_whave is_length irset_left irset_put ir_have ir_put ir_left ir_next].
      rewrite Z.add_0_r.
      split; [exact R3_10|]. split; [exact R3_11|]. split; [exact R3_12|]. split; [exact R3_1|].
      split; [exact R3_8|]. split; [exact R3_24|].
      split; [keepr; exact G20|]. split; [keepr; exact R1_19|]. split; [keepr; exact R1_27|].
      split; [keepr; exact G18|].
      split; [exact Clen2 | lia].
  Qed.

  (** ** The loop: its model facts (SI), their preservation by PULL / ROOM / the copy, and the induction *)
  Definition SI (b : ibst) : Prop :=
    0 < is_length (w_s (b_w b)) <= 65535 /\ is_mode (w_s (b_w b)) = STORED
    /\ ir_hold (w_r (b_w b)) = 0 /\ ir_bits (w_r (b_w b)) = 0
    /\ 0 <= ir_have (w_r (b_w b)) < 2 ^ 31 /\ 0 <= ir_put (w_r (b_w b)) /\ 0 <= ir_left (w_r (b_w b))
    /\ ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b))
    /\ 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v
    /\ is_wsize (w_s (b_w b)) <= arr_len (is_window (w_s (b_w b)))
    /\ (forall j, 0 <= j < is_wsize (w_s (b_w b)) -> 0 <= arr_get (is_window (w_s (b_w b))) j < 256)
    /\ (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                  0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
    /\ (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) /\ zlength (snd (b_i b)) < 2 ^ 31
    /\ 0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX
    /\ 0 <= ZArmsGen.ibo_calls (b_o b) <= ZArmsGen.ibo_total (b_o b)
    /\ 0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64.

  Lemma fnv_fold_rng : forall l h, 0 <= h < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_fold h l < 2 ^ 64.
  Proof.
    induction l as [|x l IH]; intros h H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_fold in *;
      cbn [fold_left]; [exact H|].
    apply IH. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_step_spec.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.two64. apply Z.mod_pos_bound. lia.
  Qed.

  Lemma si_pull : forall b b1, SI b -> PULL ZArmsGen.ib_in b = BOk unit tt b1 -> SI b1.
  Proof.
    intros b b1 HS HP.
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    2:{ rewrite (pull_have b H1) in HP. injection HP as <-. exact HS. }
    destruct (b_i b) as [[|] bs] eqn:Ebi.
    - rewrite (pull_null b H0 ltac:(rewrite Ebi; reflexivity)) in HP. discriminate HP.
    - destruct bs as [|y bs'].
      + rewrite (pull_null b H0 ltac:(rewrite Ebi; reflexivity)) in HP. discriminate HP.
      + rewrite (pull_refill b (y :: bs') H0 Ebi ltac:(discriminate)) in HP. injection HP as <-.
        destruct HS as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18).
        rewrite Ebi in S14, S15. cbn [snd] in S14, S15.
        unfold SI. cbn [b_w b_i b_o snd].
        assert (Hhv : ir_have (w_r (refill (b_w b) (y :: bs'))) = zlength (y :: bs'))
          by (rewrite refill_have by lia; rewrite H0; lia).
        assert (Es : w_s (refill (b_w b) (y :: bs')) = w_s (b_w b)) by reflexivity.
        assert (E1 : ir_hold (w_r (refill (b_w b) (y :: bs'))) = ir_hold (w_r (b_w b))) by reflexivity.
        assert (E2 : ir_bits (w_r (refill (b_w b) (y :: bs'))) = ir_bits (w_r (b_w b))) by reflexivity.
        assert (E3 : ir_put (w_r (refill (b_w b) (y :: bs'))) = ir_put (w_r (b_w b))) by reflexivity.
        assert (E4 : ir_left (w_r (refill (b_w b) (y :: bs'))) = ir_left (w_r (b_w b))) by reflexivity.
        rewrite Es, E1, E2, E3, E4.
        split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
        split; [rewrite Hhv; split; [unfold zlength; lia | exact S15]|]. split; [exact S6|]. split; [exact S7|]. split; [exact S8|].
        split; [exact S9|]. split; [exact S10|]. split; [exact S11|]. split; [exact S12|].
        split.
        { intros j Hj. rewrite Hhv in Hj. rewrite refill_next, Z.add_0_l.
          pose proof (refill_new (b_w b) (y :: bs') j ltac:(lia) ltac:(lia)) as Hn. rewrite H0, Z.add_0_l in Hn.
          rewrite Hn. apply S14. }
        split; [exact S14|]. split; [exact S15|]. split; [exact S16|]. split; [exact S17| exact S18].
  Qed.

  Lemma si_room : forall b b2, SI b -> ROOM ZArmsGen.ib_out b = BOk unit tt b2 -> SI b2.
  Proof.
    intros b b2 HS HR.
    destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L1].
    2:{ rewrite (room_left b L1) in HR. injection HR as <-. exact HS. }
    rewrite (room_flush b L0) in HR. cbv zeta in HR.
    destruct HS as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18).
    revert HR. unfold ZArmsGen.ib_out. cbv zeta.
    set (buf := arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b)))).
    assert (Lb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength buf = is_wsize (w_s (b_w b))).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength buf) with (zlength buf). subst buf.
      rewrite arr_slice_length. lia. }
    destruct (Z.ltb_spec DslZlib.IB_OUT_MAX (ZArmsGen.ibo_total (b_o b) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength buf))
      as [St|St]; cbn [fst snd]; intros HR; [discriminate HR|]. injection HR as <-.
    unfold SI, room_w. cbn [b_w b_i b_o w_s w_c w_r iset_whave irset_left irset_put is_length is_mode ir_hold ir_bits
                           ir_have ir_put ir_left is_wsize is_window ir_next ZArmsGen.ibo_total ZArmsGen.ibo_calls
                           ZArmsGen.ibo_h].
    rewrite Lb in *.
    split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact S9|]. split; [exact S10|]. split; [exact S11|].
    split; [exact S12|]. split; [exact S13|]. split; [exact S14|]. split; [exact S15|].
    split; [lia|]. split; [lia|]. apply fnv_fold_rng. lia.
  Qed.

  Lemma si_copy : forall b, SI b -> 0 < ir_have (w_r (b_w b)) -> 0 < ir_left (w_r (b_w b)) ->
    is_length (w_s (stored_copy (b_w b))) <> 0 -> SI (bset_w b (stored_copy (b_w b))).
  Proof.
    intros b HS Hh Hl Hne.
    destruct HS as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18).
    set (cp := Z.min (Z.min (is_length (w_s (b_w b))) (ir_have (w_r (b_w b)))) (ir_left (w_r (b_w b)))) in *.
    assert (Hcp : 0 < cp /\ cp <= is_length (w_s (b_w b)) /\ cp <= ir_have (w_r (b_w b)) /\ cp <= ir_left (w_r (b_w b)))
      by (subst cp; lia).
    assert (Ew : wrap32 (ir_have (w_r (b_w b)) - cp) = ir_have (w_r (b_w b)) - cp).
    { apply wrap32_id. lia. }
    assert (El : wrap32 (ir_left (w_r (b_w b)) - cp) = ir_left (w_r (b_w b)) - cp) by (apply wrap32_id; lia).
    assert (EL : wrap32 (is_length (w_s (b_w b)) - cp) = is_length (w_s (b_w b)) - cp) by (apply wrap32_id; lia).
    unfold stored_copy in Hne |- *. cbn [w_s iset_length is_length] in Hne. fold cp in Hne. rewrite EL in Hne.
    unfold SI. cbn [b_w bset_w b_i b_o w_s w_c w_r iset_length iset_window is_length is_mode ir_hold ir_bits ir_have
                    ir_put ir_left is_wsize is_window ir_next irset_left irset_put irset_have irset_next].
    fold cp. rewrite EL, Ew, El, arr_len_blit.
    split; [lia|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact S9|]. split; [exact S10|]. split; [exact S11|].
    split.
    { intros j Hj. rewrite arr_get_blit.
      destruct ((ir_put (w_r (b_w b)) <=? j) && (j <? ir_put (w_r (b_w b)) + Z.max 0 cp)
                && arr_inb (is_window (w_s (b_w b))) j) eqn:Eb.
      - apply andb_true_iff in Eb as [Eb _]. apply andb_true_iff in Eb as [E1 E2].
        apply Z.leb_le in E1. apply Z.ltb_lt in E2.
        apply S13. lia.
      - apply S12. lia. }
    split.
    { intros j Hj. replace (ir_next (w_r (b_w b)) + cp + j) with (ir_next (w_r (b_w b)) + (cp + j)) by lia.
      apply S13. lia. }
    split; [exact S14|]. split; [exact S15|]. split; [exact S16|]. split; [exact S17| exact S18].
  Qed.

  (* what PULL / ROOM keep *)
  Lemma pull_keeps : forall (b b1 : ibst), PULL ZArmsGen.ib_in b = BOk unit tt b1 ->
    w_s (b_w b1) = w_s (b_w b) /\ ir_put (w_r (b_w b1)) = ir_put (w_r (b_w b))
    /\ ir_left (w_r (b_w b1)) = ir_left (w_r (b_w b)).
  Proof.
    intros b b1 HP.
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    2:{ rewrite (pull_have b H1) in HP. injection HP as <-. auto. }
    destruct (b_i b) as [[|] bs] eqn:Ebi.
    - rewrite (pull_null b H0 ltac:(rewrite Ebi; reflexivity)) in HP. discriminate HP.
    - destruct bs as [|y bs'].
      + rewrite (pull_null b H0 ltac:(rewrite Ebi; reflexivity)) in HP. discriminate HP.
      + rewrite (pull_refill b (y :: bs') H0 Ebi ltac:(discriminate)) in HP. injection HP as <-. auto.
  Qed.
  Lemma room_keeps : forall (b b2 : ibst), ROOM ZArmsGen.ib_out b = BOk unit tt b2 ->
    is_length (w_s (b_w b2)) = is_length (w_s (b_w b)) /\ ir_have (w_r (b_w b2)) = ir_have (w_r (b_w b)).
  Proof.
    intros b b2 HR.
    destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L1].
    2:{ rewrite (room_left b L1) in HR. injection HR as <-. auto. }
    rewrite (room_flush b L0) in HR. cbv zeta in HR.
    destruct (snd _); [discriminate HR|]. injection HR as <-. auto.
  Qed.

  Definition sto_cond (w : iw) : bool := negb (is_length (w_s w) =? 0).
  Definition sto_body := bseq (PULL ZArmsGen.ib_in) (bseq (ROOM ZArmsGen.ib_out) (bmod stored_copy)).
  Definition sto_fin (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst unit) : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst bool :=
    match r with
    | BOk _ _ b' => BOk bool true (bset_w b' (wset_s (b_w b') (iset_mode (w_s (b_w b')) TYPE)))
    | BOut _ b' => BOut bool b'
    end.
  Lemma sto_body_eq : forall (b : ibst), sto_body b =
    match PULL ZArmsGen.ib_in b with
    | BOk _ _ b1 => match ROOM ZArmsGen.ib_out b1 with
                    | BOk _ _ b2 => BOk unit tt (bset_w b2 (stored_copy (b_w b2)))
                    | BOut _ b2 => BOut unit b2
                    end
    | BOut _ b1 => BOut unit b1
    end.
  Proof.
    intros b. unfold sto_body, bseq, bbind, bmod.
    destruct (PULL ZArmsGen.ib_in b); [| reflexivity]. destruct (ROOM ZArmsGen.ib_out b0); reflexivity.
  Qed.
  Lemma bwhile_trip : forall F (b : ibst), 0 < F -> 0 < is_length (w_s (b_w b)) ->
    bwhile F sto_cond sto_body b =
    match sto_body b with BOk _ _ b' => bwhile (F - 1) sto_cond sto_body b' | BOut _ b' => BOut unit b' end.
  Proof.
    intros F b HF Hl. unfold bwhile at 1. rewrite iterZ_step by exact HF. unfold sto_cond at 1. cbv beta.
    replace (negb (is_length (w_s (b_w b)) =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (sto_body b); reflexivity.
  Qed.
  Lemma bwhile_done : forall F (b : ibst), is_length (w_s (b_w b)) = 0 -> bwhile F sto_cond sto_body b = BOk unit tt b.
  Proof.
    intros F b Hl. unfold bwhile. destruct (Z_lt_le_dec 0 F) as [HF|HF].
    - rewrite iterZ_step by exact HF. unfold sto_cond. rewrite Hl. reflexivity.
    - rewrite iterZ_le0 by exact HF. reflexivity.
  Qed.


  Lemma sto_loop : forall (n : nat) (F : Z) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R ->
    getr R 8 = zw (is_length (w_s (b_w b))) -> getr R 21 = zw (ir_have (w_r (b_w b))) ->
    getr R 26 = zw (bc_W v + ir_put (w_r (b_w b))) -> getr R 20 = zw (ir_left (w_r (b_w b))) ->
    getr R 18 = zw (bc_CP v) ->
    cell DPImg.psegs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) -> SI b ->
    is_length (w_s (b_w b)) <= Z.of_nat n -> Z.of_nat n < F ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw sto_C) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (sto_fin (bwhile F sto_cond sto_body b)) M R' M' pc'.
  Proof.
    induction n as [|n IH]; intros F b I0 R M HM HF G8 G20 G27 G19 G18 Clen HS Hn HFn.
    { exfalso. destruct HS as (S1 & _). lia. }
    pose proof HS as HS'.
    destruct HS' as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18).
    rewrite (bwhile_trip F b ltac:(lia) ltac:(lia)), sto_body_eq.
    destruct (sto_pull_step b I0 R M HM HF G8 G20 G27 G19 G18 Clen S15) as (R1 & M1 & pc1 & MS1 & MF1 & P1).
    destruct (PULL ZArmsGen.ib_in b) as [[] b1 | b1] eqn:EP.
    2:{ destruct P1 as (-> & HM1 & HF1 & HV1 & R1_25 & R1_8). apply IBFIX_L in HF1.
        exists R1, M1, pcb_leave. split; [exact MS1|].
        unfold ib_arm_post, sto_fin. split; [exact MF1|]. split; [reflexivity|]. auto. }
    destruct P1 as (-> & (I1 & HM1) & HF1 & R1_8 & R1_20 & R1_27 & R1_19 & R1_18 & Clen1 & Hh1 & _).
    pose proof (si_pull b b1 HS EP) as HS1. destruct (pull_keeps b b1 EP) as (Ks1 & Kp1 & Kl1).
    pose proof HS1 as HS1'.
    destruct HS1' as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15 & T16 & T17 & T18).
    destruct (sto_room_step b1 I1 R1 M1 HM1 HF1 R1_8 R1_20 R1_27 R1_19 R1_18 Clen1 T1 Hh1 T7 T6 T8 T9 T10
                T12 T16 ltac:(unfold DslZlib.IB_OUT_MAX in *; lia) T18)
      as (R2 & M2 & pc2 & MS2 & MF2 & P2).
    destruct (ROOM ZArmsGen.ib_out b1) as [[] b2 | b2] eqn:ER.
    2:{ destruct P2 as (-> & HM2 & HF2 & HV2 & R2_25 & R2_8). apply IBFIX_L in HF2.
        exists R2, M2, pcb_leave. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        unfold ib_arm_post, sto_fin. split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|]. split; [reflexivity|]. auto. }
    destruct P2 as (-> & I2 & HM2 & HF2 & R2_10 & R2_11 & R2_12 & R2_1 & R2_8 & R2_24 & R2_20 & R2_19 & R2_27 & R2_18
                    & Clen2 & Hl2).
    pose proof (si_room b1 b2 HS1 ER) as HS2. destruct (room_keeps b1 b2 ER) as (Kl2 & Kh2).
    pose proof HS2 as HS2'.
    destruct HS2' as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11 & U12 & U13 & U14 & U15 & U16 & U17 & U18).
    destruct (sto_copy_step b2 I2 R2 M2 HM2 HF2 R2_10 R2_11 R2_12 R2_1 R2_8 R2_24 R2_20 R2_19 R2_27 R2_18
                Clen2 U1 ltac:(rewrite Kh2; exact Hh1) Hl2 U6 ltac:(lia) ltac:(lia) U13)
      as (R3 & M3 & pc3 & MS3 & MF3 & [Cont | End]).
    - destruct Cont as (Hne & -> & HM3 & HF3 & R3_8 & R3_20 & R3_27 & R3_19 & R3_18 & Clen3).
      pose proof (si_copy b2 HS2 ltac:(rewrite Kh2; exact Hh1) Hl2 Hne) as HS3.
      assert (Hlt : is_length (w_s (stored_copy (b_w b2))) < is_length (w_s (b_w b2))).
      { unfold stored_copy. cbn [w_s iset_length is_length]. rewrite wrap32_id by lia. lia. }
      destruct (IH (F - 1) (bset_w b2 (stored_copy (b_w b2))) I2 R3 M3 HM3 HF3 R3_8 R3_20 R3_27 R3_19 R3_18
                  Clen3 HS3 ltac:(cbn [b_w bset_w]; rewrite Kl2, Ks1 in *; lia) ltac:(lia))
        as (R' & M' & pc' & MS' & POST).
      exists R', M', pc'. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2
                                           (msteps_trans DPImg.psegs _ _ _ MS3 MS')))|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
      exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 (ib_mframe_trans v _ _ _ MF3 MF'))).
    - destruct End as (Hz & -> & HM3 & HF3 & R3_18 & R3_21 & R3_20 & R3_27 & R3_19 & R3_10).
      rewrite (bwhile_done (F - 1) (bset_w b2 (stored_copy (b_w b2))) Hz).
      exists R3, M3, pcb_disp. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      unfold ib_arm_post, sto_fin. cbn [b_w bset_w].
      split; [exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 MF3))|].
      split; [reflexivity|]. split; [exists I2; exact HM3|]. split; [exact HF3|].
      split.
      { unfold IBVARS. cbv zeta. unfold stored_copy.
        cbn [w_s w_r wset_s irset_left irset_put irset_have irset_next ir_hold ir_bits ir_have ir_put ir_left].
        rewrite U3, U4. unfold stored_copy in R3_20, R3_27, R3_19.
        cbn [w_r irset_left irset_put irset_have irset_next ir_have ir_put ir_left] in R3_20, R3_27, R3_19.
        split; [exact R3_18|]. split; [exact R3_21|]. split; [exact R3_20|]. split; [exact R3_27| exact R3_19]. }
      cbn [w_s wset_s iset_mode is_mode]. exact R3_10.
  Qed.
End Copy.
End FXG.
