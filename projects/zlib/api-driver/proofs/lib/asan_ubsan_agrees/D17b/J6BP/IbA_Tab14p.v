(* ZIB_P, IbA_Tab14p (mmap-port): the P twin of               (       ): in() serves inside TABLE's order loop
   (tab_res_O). The C takes the bytes and goes on with the trip that asked; the model reruns back_table_am from its
   start (IbA_TabM2p.ll1_replay brings the rerun to the same trip with in()'s bytes unread: the state wl' here). From
   in()'s entry to the same three ends as tab_t14 (BAD with a0 = mode). P's in() keeps all but a0 / a2 .. a4, so its
   return is IbA_Tab13p.olre (a0 = the count, s0 = 2, s9 = in()'s descriptor). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p IbMono6p IbMem6p IbMem7p
  IbMem8p IbA_Tab0p IbA_Tab1p IbA_Tab2p IbA_Tab3p IbA_Tab4p IbA_TabMp IbA_TabM2p IbA_TabM3p IbA_Tab6p
  IbA_Tab7p IbA_Tab8p IbA_Tab9p IbA_Tab10p IbA_Tab11p IbA_Tab12p IbA_Tab13p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

(* the unread input as a list *)
Lemma rest_in_nth : forall w j, 0 <= j < ir_have (w_r w) ->
  arr_get (ic_input (w_c w)) (ir_next (w_r w) + j) = nth (Z.to_nat j) (rest_in w) 0.
Proof.
  intros w j Hj. unfold rest_in, arr_slice. rewrite arr_slice_nat_nth by lia. f_equal. lia.
Qed.

Section ResO.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6p.

  Lemma tab_res_O : forall (b : ibst) (wl wl' : iw) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                           (bs : list Z) (k : nat),
    oll v (bset_w b wl) I0 R M -> b_i b = (false, bs) -> bs <> [] -> xrel bs wl wl' ->
    is_ncode (w_s wl) - is_have (w_s wl) <= Z.of_nat (S k) ->
    is_mode (w_s wl) = TABLE -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 -> lens7 (w_s wl) ->
    arr_len (is_lens (w_s wl)) = 320 ->
    (forall j, 0 <= j < zlength bs -> 0 <= nth (Z.to_nat j) bs 0 < 256) ->
    match abind (lenlens_while1 (S k)) (fun _ => tab_z) wl' with
    | ARun true w1 => exists R1 M1 I1, msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R1 (zw pcb_cl) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ clr v (mkB w1 (true, bs) (b_o b)) I1 R1 M1
    | ARun false w1 => exists R1 M1 I1, msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (mkB w1 (true, bs) (b_o b)) I1 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
        /\ getr R1 10 = zw (is_mode (w_s w1))
    | ALeave w1 => exists R1 M1 I1, msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ oll v (mkB w1 (true, bs) (b_o b)) I1 R1 M1
    | ARet _ _ => False
    end.
  Proof.
    intros b wl wl' I0 R M bs k HL Hbi Hne X Hk Hmode Hcs L7 Ll Hbytes.
    destruct HL as (HM & HF & HT & Hh & Hnc & H0 & Hb & Hho & G18 & G21 & G27 & G19 & G10 & G11 & G1 & G8 & G25).
    cbn [b_w bset_w] in HT, Hh, Hnc, H0, Hb, Hho, G18, G21, G27, G19.
    pose proof C as C'.
    destruct C' as [_ Csp _ CS CC _ _ DfS DfC _ _ _ _ DSC _ _ CI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ Mctx Minp _ _ _ MmF _ _ _ MmC _].
    destruct Mctx as (Cinp & Cinn & Csrv & _). cbn [bset_w b_i b_o] in Cinn, Csrv, Minp.
    rewrite Hbi in Cinn, Csrv, Minp. cbn [fst snd] in Cinn, Csrv, Minp.
    destruct (Minp eq_refl) as [Hlen _].
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4).
    unfold IB_FRAME in *.
    (* the rerun's state against the C's *)
    destruct X as (Ew & Er & Hh0 & Hh2).
    assert (Rl : rest_in wl = []) by (unfold rest_in; rewrite H0; reflexivity).
    rewrite Rl in Er. cbn [app] in Er.
    assert (Hhv' : ir_have (w_r wl') = zlength bs).
    { pose proof (rest_in_len wl' (proj1 Hh2)) as P. rewrite Er in P. lia. }
    assert (Es : w_s wl' = w_s wl) by exact (erase_s _ _ Ew).
    assert (Ehold : ir_hold (w_r wl') = ir_hold (w_r wl)) by exact (erase_hold _ _ Ew).
    assert (Ebits : ir_bits (w_r wl') = ir_bits (w_r wl)) by exact (erase_bits _ _ Ew).
    assert (Eput : ir_put (w_r wl') = ir_put (w_r wl)) by exact (erase_put _ _ Ew).
    assert (Eleft : ir_left (w_r wl') = ir_left (w_r wl)) by exact (erase_left _ _ Ew).
    (* in() serves bs *)
    destruct bs as [|x bs']; [contradiction|].
    assert (L1 : 1 <= zlength (x :: bs')) by (unfold zlength; cbn [length]; lia).
    assert (RET : ret_ok (zw tab_OR)) by (unfold tab_OR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    assert (Hnpa : (bc_sp v - 240 + 128) mod 8 = 0).
    { apply (proj2 (Z.mod_divide _ 8 ltac:(lia))).
      destruct (proj1 (Z.mod_divide _ 16 ltac:(lia)) Csp3) as [kk Hkk]. exists (2 * kk - 14). lia. }
    destruct (ib_in_run M R (bc_CP v) (bc_sp v - 240 + 128) (bc_INP v) false (x :: bs') _
                G10 G11 G1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) Hnpa ltac:(lia) ltac:(lia)
                ltac:(lia) Cinp Cinn Csrv ltac:(intros y Hy; apply MmC; lia) ltac:(intros y Hy; apply MmF; lia))
      as (R2 & MS2 & R2_10 & FR2).
    cbn [ibin_mem ZArmsGen.ib_in snd] in MS2, R2_10.
    set (M2 := wbytes (wbytes M (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1)) (zw (bc_sp v - 240 + 128))
                      (Z_to_le_bytes 8 (bc_INP v))) in *.
    pose proof (ibmem_pull v C (bset_w b wl) I0 M (x :: bs') HM H0 ltac:(cbn [bset_w b_i]; exact Hbi) ltac:(discriminate))
      as HMp.
    cbn [b_w bset_w b_i b_o] in HMp. unfold IB_FRAME in HMp. fold M2 in HMp.
    pose proof (ibmem_tr v (mkB (refill wl (x :: bs')) (true, x :: bs') (b_o b)) (bc_INP v)
                  (bc_INP v - ir_next (w_r wl')) M2 wl' HMp ltac:(cbn [b_w]; rewrite erase_refill; exact Ew)
                  ltac:(cbn [b_w]; rewrite refill_have by lia; rewrite H0, Hhv'; lia)
                  ltac:(cbn [b_w]; rewrite refill_next; lia)) as HM3.
    assert (HM3' : IBMEM v (mkB wl' (true, x :: bs') (b_o b)) (bc_INP v - ir_next (w_r wl')) M2).
    { apply HM3. intros j Hj. cbn [b_w] in Hj |- *.
      rewrite refill_have in Hj by lia. rewrite H0 in Hj.
      rewrite rest_in_nth by lia. rewrite Er.
      rewrite refill_next, Z.add_0_l.
      replace (arr_get (ic_input (w_c (refill wl (x :: bs')))) j)
        with (arr_get (ic_input (w_c (refill wl (x :: bs')))) (ir_next (w_r (refill wl (x :: bs'))) + j))
        by (rewrite refill_next; reflexivity).
      rewrite rest_in_nth by (rewrite refill_have by lia; lia).
      change (rest_in (refill wl (x :: bs'))) with
             (arr_slice (arr_of_list (rest_in wl ++ x :: bs')) 0 (zlength (rest_in wl ++ x :: bs'))).
      rewrite Rl. cbn [app]. rewrite slice_of_list. reflexivity. }
    clear HM3 HMp.
    set (bx := mkB wl' (true, x :: bs') (b_o b)).
    assert (HTc : tcells v (w_s wl') M2).
    { rewrite Es. destruct HT as (T128 & T132 & T136 & T140). unfold tcells. subst M2.
      split; [apply cell_write_other; [apply cell_write_other; [exact T128| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [apply cell_write_other; [exact T132| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [apply cell_write_other; [exact T136| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      apply cell_write_other; [apply cell_write_other; [exact T140| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia. }
    assert (HOe : olre v bx (bc_INP v - ir_next (w_r wl')) R2 M2).
    { unfold olre. subst bx. cbn [b_w]. cbv zeta.
      split; [exact HM3'|]. split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF|].
      split; [rewrite Ehold, (FR2 (18%bv : reg) eq_refl); exact G18|].
      split; [rewrite Ebits, (FR2 (22%bv : reg) eq_refl); exact G21|].
      split; [rewrite Hhv'; exact R2_10|].
      split; [rewrite Eput, (FR2 (26%bv : reg) eq_refl); exact G27|].
      split; [rewrite Eleft, (FR2 (20%bv : reg) eq_refl); exact G19|].
      split; [rewrite (FR2 (8%bv : reg) eq_refl); exact G8|].
      split; [rewrite (FR2 (25%bv : reg) eq_refl); exact G25|].
      split; [exact HTc|]. rewrite Es, Ebits, Ehold.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hho|].
      intros j Hj. rewrite rest_in_nth by lia. rewrite Er. rewrite Hhv' in Hj. apply Hbytes. lia. }
    assert (B3 : ir_bits (w_r (b_w bx)) < 3) by (subst bx; cbn [b_w]; lia).
    assert (H1 : ir_have (w_r (b_w bx)) <> 0) by (subst bx; cbn [b_w]; lia).
    destruct (ol_step_e v C bx _ R2 M2 HOe B3 H1) as (R3 & M3 & pc & MS3 & Epc & MF3 & Pr & Px).
    subst bx. cbn [b_w] in Epc, Pr, Px.
    assert (MF2 : ib_mframe v M M2).
    { subst M2. eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
      apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
    assert (Hcs3 : mapped M3 (bc_sp v - IB_FRAME - 4096) 4096).
    { intros y Hy. destruct MF3 as (G3 & _). destruct MF2 as (G2 & _). apply G3, G2, Hcs, Hy. }
    (* the model: the trip that asked, now with a byte *)
    assert (Hlt : (is_have (w_s wl') <? is_ncode (w_s wl')) = true) by (rewrite Es; apply Z.ltb_lt; lia).
    rewrite (ll1_trip k (fun _ => tab_z) wl' (pull1 wl') Hlt (tb_needbits3_pull wl' ltac:(lia) ltac:(lia))).
    assert (Ep : w_s (pull1 wl') = w_s wl) by (rewrite <- Es; reflexivity).
    destruct (lens7_ll1 (pull1 wl') ltac:(rewrite Ep; exact Ll) ltac:(rewrite Ep; lia) ltac:(rewrite Ep; exact L7))
      as (L7' & Ll').
    assert (Hm' : is_mode (w_s (ll1_w (pull1 wl'))) = TABLE)
      by (change (is_mode (w_s (ll1_w (pull1 wl')))) with (is_mode (w_s (pull1 wl'))); rewrite Ep; exact Hmode).
    assert (Hh' : is_have (w_s (ll1_w (pull1 wl'))) = is_have (w_s wl) + 1).
    { unfold ll1_w. cbn [w_s is_have iset_have]. rewrite Ep. apply wrap32_id. lia. }
    assert (Hnc' : is_ncode (w_s (ll1_w (pull1 wl'))) = is_ncode (w_s wl))
      by (change (is_ncode (w_s (ll1_w (pull1 wl')))) with (is_ncode (w_s (pull1 wl'))); rewrite Ep; reflexivity).
    rewrite Es in Epc, Pr, Px.
    destruct (Z.ltb_spec (is_have (w_s wl) + 1) (is_ncode (w_s wl))) as [Lt|Ge].
    - subst pc.
      pose proof (tab_from_O v C ITABLE k (bset_w (mkB wl' (true, x :: bs') (b_o b)) (ll1_w (pull1 wl')))
                    (bc_INP v - ir_next (w_r wl')) R3 M3 (Pr Lt)
                    ltac:(cbn [b_w bset_w]; rewrite Hh', Hnc'; lia) ltac:(cbn [b_w bset_w]; exact Hm') Hcs3
                    ltac:(cbn [b_w bset_w]; exact L7') ltac:(cbn [b_w bset_w]; exact Ll')) as FO.
      cbn [b_w bset_w] in FO.
      destruct (abind (lenlens_while1 k) (fun _ => tab_z) (ll1_w (pull1 wl'))) as [[|] w1 | w1 | rc w1];
        [| | | exact FO].
      + destruct FO as (R4 & M4 & MS4 & MF4 & CL). exists R4, M4, (bc_INP v - ir_next (w_r wl')).
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
        split; [eapply ib_mframe_trans; [exact MF2|]; eapply ib_mframe_trans; [exact MF3 | exact MF4]|].
        exact CL.
      + destruct FO as (R4 & M4 & MS4 & MF4 & HMb & HFb & HVb & G11b). exists R4, M4, (bc_INP v - ir_next (w_r wl')).
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
        split; [eapply ib_mframe_trans; [exact MF2|]; eapply ib_mframe_trans; [exact MF3 | exact MF4]|].
        split; [exact HMb|]. split; [exact HFb|]. split; [exact HVb | exact G11b].
      + destruct FO as (R4 & M4 & MS4 & MF4 & HLb). exists R4, M4, (bc_INP v - ir_next (w_r wl')).
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
        split; [eapply ib_mframe_trans; [exact MF2|]; eapply ib_mframe_trans; [exact MF3 | exact MF4]|].
        exact HLb.
    - assert (Eq : is_have (w_s wl) + 1 = is_ncode (w_s wl)) by lia.
      subst pc.
      assert (Ex : abind (lenlens_while1 k) (fun _ => tab_z) (ll1_w (pull1 wl')) = tab_z (ll1_w (pull1 wl'))).
      { destruct k as [|k]; [reflexivity|]. apply ll1_exit. apply Z.ltb_ge. rewrite Hh', Hnc'. lia. }
      rewrite Ex.
      pose proof (tab_from_X v C ITABLE (bset_w (mkB wl' (true, x :: bs') (b_o b)) (ll1_w (pull1 wl')))
                    (bc_INP v - ir_next (w_r wl')) R3 M3 (Px Eq) ltac:(cbn [b_w bset_w]; exact Hm') Hcs3
                    ltac:(cbn [b_w bset_w]; exact L7') ltac:(cbn [b_w bset_w]; exact Ll')) as FX.
      cbn [b_w bset_w] in FX.
      destruct (tab_z (ll1_w (pull1 wl'))) as [[|] w1 | w1 | rc w1]; [| | destruct FX | destruct FX].
      + destruct FX as (R4 & M4 & MS4 & MF4 & CL). exists R4, M4, (bc_INP v - ir_next (w_r wl')).
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
        split; [eapply ib_mframe_trans; [exact MF2|]; eapply ib_mframe_trans; [exact MF3 | exact MF4]|].
        exact CL.
      + destruct FX as (R4 & M4 & MS4 & MF4 & HMb & HFb & HVb & G11b). exists R4, M4, (bc_INP v - ir_next (w_r wl')).
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
        split; [eapply ib_mframe_trans; [exact MF2|]; eapply ib_mframe_trans; [exact MF3 | exact MF4]|].
        split; [exact HMb|]. split; [exact HFb|]. split; [exact HVb | exact G11b].
  Qed.
End ResO.
