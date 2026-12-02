(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompExitAU.
Module Exit := GzipDecompExitAU.
Module StateRep := GzLeafStateAU.
Module Rebuild := GzLeafRebuildAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Lemma rw_cells_split2YA : forall (m : mem) A cs1 cs2, rw_cells psegsAUS m A (cs1 ++ cs2) ->
  rw_cells psegsAUS m A cs1 /\ rw_cells psegsAUS m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [B1 B2].
  rewrite cells_bytes_length in B2 by exact W1.
  rewrite cells_size_app in Hw. destruct Hw as (A0 & A1 & H).
  split.
  - split; [split; [exact W1| exact B1]|]. split; [lia|]. split; [lia|]. intros i Hi. apply H. lia.
  - split; [split; [exact W2| exact B2]|]. split; [lia|]. split; [lia|]. intros i Hi.
    replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply H. lia.
Qed.

 
Lemma cells_eq_onYA : forall (m m' : mem) A cs, rw_cells psegsAUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegsAUS m' A cs.
Proof.
  intros m m' A cs RW H.
  apply (DrvAgree.rw_cells_magree psegsAUS (fun a => A <= a < A + Z.of_nat (cells_size cs)) m m' A cs);
    [| exact RW | intros a Ha; exact Ha].
  intros a Ha Hp. pose proof (H a Hp) as E. split; [exact E|].
  intros W. unfold wview in *. rewrite E. exact W.
Qed.

 
Lemma cells_swapYA : forall (m : mem) A cs1 cs2, rw_cells psegsAUS m A cs1 -> cells_wf cs2 ->
  cells_bytes cs2 = cells_bytes cs1 -> cells_size cs2 = cells_size cs1 -> rw_cells psegsAUS m A cs2.
Proof.
  intros m A cs1 cs2 [[W1 B1] R1] W2 EB ES.
  split; [split; [exact W2| rewrite EB; exact B1]| rewrite ES; exact R1].
Qed.

 
Lemma shadow_lowYA : forall p x, amem_rng p 248 -> 0 <= x < 2 ^ 47 -> ~ (p <= shadow_of x < p + 76).
Proof.
  intros p x Hp Hx Hs.
  assert (E1 : (2 ^ 47 : Z) = 8 * 2 ^ 44) by reflexivity.
  assert (E2 : HIGHMEM_LO = SHB + 2 ^ 44) by reflexivity.
  unfold amem_rng, shadow_of in *.
  rewrite Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
  rewrite E1 in Hx, Hp. rewrite E2 in Hp.
  set (T := 2 ^ 44) in *. clearbody T.
  Z.div_mod_to_equations. destruct Hp as [Hp|Hp]; lia.
Qed.

Lemma shadow_rangeYA : forall x, 0 <= x < 2 ^ 47 -> 0 <= shadow_of x < 2 ^ 64.
Proof.
  intros x Hx.
  assert (S0 : 0 <= SHB) by (apply Z.leb_le; reflexivity).
  assert (S47 : SHB < 2 ^ 47) by (apply Z.ltb_lt; reflexivity).
  assert (E64 : 2 * 2 ^ 47 <= 2 ^ 64) by (apply Z.leb_le; reflexivity).
  unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  set (T47 := 2 ^ 47) in *. set (T64 := 2 ^ 64) in *. clearbody T47 T64.
  Z.div_mod_to_equations. lia.
Qed.

Lemma ranges_xgA : forall v g, gz_ranges g -> gz_ranges (Exit.xgA v g).
Proof.
  intros v g H. unfold Exit.xgA. destruct (v =? 1); [|exact H].
  unfold gz_ranges, gz_bytes_ok, gz_posbound in *. cbn.
  unfold gz_u32, gz_s32, gz_s64, LOOK, GZ_OFF_MAX in *. intuition lia.
Qed.

Lemma rhinv_xgA : forall v g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (Exit.xgA v g).
Proof.
  intros v g H. unfold Exit.xgA. destruct (v =? 1); [|exact H].
  apply GzReadRunPf.rhinv_set_how_look. apply GzReadRunPf.rhinv_set_junk. exact H.
Qed.

Section Caller.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : StateRep.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : StateRep.GZA_INFREP_HEAP_FRAME gz_infrep.

   
  Definition guserA (v : Z) (acc : list Z) (g : gzst) : gzst :=
    if v =? 1 then gz_set_how LOOK (gz_set_junk 0 (gz_set_have (Z.of_nat (length acc)) g))
    else gz_set_have (Z.of_nat (length acc)) g.

  Lemma guserA_have0 : forall v acc g, gz_have g = 0 -> gz_set_have 0 (guserA v acc g) = Exit.xgA v g.
  Proof.
    intros v acc [] H. cbn in H. subst. unfold guserA, Exit.xgA. destruct (v =? 1); reflexivity.
  Qed.

  Section Return.
    Context {rc : runConstT}.
    Variable p : Z.
    Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.

     
    Definition rep_hnXA (m : mem) (L : N -> option ablk3) (g : gzst) (h nx : Z) : Prop :=
      exists m0, StateRep.gzrepA gz_defrep gz_infrep m0 L p (gz_set_have 0 g) /\ rw_cells psegsAUS m p [C4 (Z_to_bv 64 h)]
        /\ rw_cells psegsAUS m (p + 8) [C8 (Z_to_bv 64 nx)]
        /\ (forall x : word, ~ (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16) -> m x = m0 x).

     
    Definition xbitA (x : word) : bool :=
      ((p <=? bv_unsigned x) && (bv_unsigned x <? p + 4)) || ((p + 8 <=? bv_unsigned x) && (bv_unsigned x <? p + 16)).
    Definition mixmA (m m' : mem) : mem := fun x => if xbitA x then m x else m' x.

    Lemma xbitA_true : forall x, xbitA x = true <-> (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16).
    Proof.
      intros x. unfold xbitA. rewrite orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.ltb_lt. tauto.
    Qed.

    Lemma mix_wmonoA : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m (mixmA m m').
    Proof.
      intros m m' WM x H. unfold wview in *. unfold mixmA.
      destruct (xbitA x); [exact H|]. pose proof (WM x) as W. unfold wview in W. exact (W H).
    Qed.

    Lemma handle : forall (v had b0 : Z) (acc : list Z) (g : gzst) (m m' : mem) (L : N -> option ablk3)
        (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte),
      GzStateBlkA.blk_isA L (gz_self g) p 248 ->
      rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                               (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2) ->
      length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
      gz_ranges g -> StateRep.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa ->
      (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
      (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> GzStateBlkA.gz_apartA L g p ->
      (forall b k, In b (GzStateBlkA.gz_ownedA g) -> L b = Some k ->
         0 <= LibBlkMapA.ab3_addr k < 2 ^ 47 /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= 2 ^ 47) ->
      gz_blkA m p ->
      gz_have g = 0 -> GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> GzReadRun.gz_msgok g ->
      GzReadRun.gz_rdWB g -> gz_how g <> COPY ->
      (exists junk : list byte,
         rw_cells psegsAUS m b0 [CB (length acc) (GzStateP.zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk]) ->
      (forall a, b0 <= a < b0 + had -> ~ (p <= a < p + 248)) ->
      0 <= Z.of_nat (length acc) <= had -> 0 <= b0 -> b0 + had < 2^64 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> (forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x) ->
      rw_cells psegsAUS m' p (C4 (Z_to_bv 64 (Z.of_nat (length acc))) :: CB 4 pad1 :: C8 (Z_to_bv 64 b0)
                              :: skipn 3 (GzStateP.gz_cells (Exit.xgA v g) pa ma ia oa nx st' jk hw ef rs fn ni
                                            (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2)) ->
      rep_hnXA m' L (guserA v acc g) (Z.of_nat (length acc)) b0
      /\ GzReadM.gz_rhinv (gz_set_have 0 (guserA v acc g))
      /\ GzReadRun.gz_wq (guserA v acc g) /\ GzReadRun.gz_ui (guserA v acc g)
      /\ gz_have (guserA v acc g) = Z.of_nat (length acc)
      /\ rw_cells psegsAUS m' b0 [CB (length acc) (map (Z_to_bv 8) acc)]
      /\ (gz_how (guserA v acc g) = COPY -> gz_avail_in (guserA v acc g) = 0)
      /\ GzReadRun.gz_msgok (guserA v acc g) /\ GzReadRun.gz_rdWB (guserA v acc g)
      /\ (exists junk : list byte, rw_cells psegsAUS m' b0 [CB (Z.to_nat had) junk]).
    Proof using FDH FIH HPB.
      intros v had b0 acc g m m' L pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1 zr2 BI Hc L1 L2 L3 L4 RG RS BF MD AP
        BND BLK HV RH WQ UI MO RW HW (junk & OB) OAP HA HB0 HBH WM HM Hc'.
      set (h := Z.of_nat (length acc)) in *.
      set (no := b0 + h) in *. set (ao := had - h) in *.
      set (m0 := mixmA m m').
       
      change (C4 (Z_to_bv 64 h) :: CB 4 pad1 :: C8 (Z_to_bv 64 b0) :: skipn 3 (GzStateP.gz_cells (Exit.xgA v g) pa ma ia oa nx
                st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
        with ([C4 (Z_to_bv 64 h)] ++ [CB 4 pad1] ++ [C8 (Z_to_bv 64 b0)] ++ skipn 3 (GzStateP.gz_cells (Exit.xgA v g) pa ma ia
                oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) in Hc'.
      apply rw_cells_split2YA in Hc' as (C1' & R1').
      replace (p + Z.of_nat (cells_size [C4 (Z_to_bv 64 h)])) with (p + 4) in R1' by (cbn; lia).
      apply rw_cells_split2YA in R1' as (C2' & R2').
      replace (p + 4 + Z.of_nat (cells_size [CB 4 pad1])) with (p + 8) in R2' by (cbn; lia).
      apply rw_cells_split2YA in R2' as (C3' & C4').
      replace (p + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 b0)])) with (p + 16) in C4' by (cbn; lia).
       
      change (GzStateP.gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
        with ([GzStateP.c4 (gz_have g)] ++ [CB 4 pad1] ++ [GzStateP.c8 (if GzStateP.gz_next_live g then oa + gz_next g else nx)]
              ++ skipn 3 (GzStateP.gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) in Hc.
      pose proof Hc as Hc0.
      apply rw_cells_split2YA in Hc0 as (D1 & S1).
      replace (p + Z.of_nat (cells_size [GzStateP.c4 (gz_have g)])) with (p + 4) in S1 by (cbn; lia).
      apply rw_cells_split2YA in S1 as (_ & S2).
      replace (p + 4 + Z.of_nat (cells_size [CB 4 pad1])) with (p + 8) in S2 by (cbn; lia).
      apply rw_cells_split2YA in S2 as (D3 & _).
       
      assert (M0x : forall a, (p <= a < p + 4 \/ p + 8 <= a < p + 16) -> m0 (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha. unfold m0, mixmA. assert (Hx : xbitA (Mem.wa a) = true).
        { apply xbitA_true. rewrite Mem.wa_unsigned by lia. exact Ha. }
        rewrite Hx. reflexivity. }
      assert (M0o : forall x : word, ~ (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16) -> m0 x = m' x).
      { intros x Hx. unfold m0, mixmA. destruct (xbitA x) eqn:E; [| reflexivity].
        exfalso. apply Hx. apply xbitA_true. exact E. }
       
      assert (Hcx : rw_cells psegsAUS m0 p (GzStateP.gz_cells (Exit.xgA v g) pa ma ia oa nx st' jk hw ef rs fn ni no ao
                                              pad1 pad2 zr1 zr2)).
      { assert (E3 : GzStateP.gz_cells (Exit.xgA v g) pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                     = [GzStateP.c4 (gz_have g)] ++ [CB 4 pad1]
                       ++ [GzStateP.c8 (if GzStateP.gz_next_live g then oa + gz_next g else nx)]
                       ++ skipn 3 (GzStateP.gz_cells (Exit.xgA v g) pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1
                                     zr2))
          by (unfold Exit.xgA; destruct (v =? 1); reflexivity).
        rewrite E3.
        apply Exit.rw_cells_app2XA.
        - apply (cells_eq_onYA m m0 p _ D1). intros a Ha. cbn in Ha. apply M0x. lia.
        - replace (p + Z.of_nat (cells_size [GzStateP.c4 (gz_have g)])) with (p + 4) by (cbn; lia).
          apply Exit.rw_cells_app2XA.
          + apply (cells_eq_onYA m' m0 (p + 4) _ C2'). intros a Ha. cbn in Ha.
            apply M0o. rewrite Mem.wa_unsigned by lia. lia.
          + replace (p + 4 + Z.of_nat (cells_size [CB 4 pad1])) with (p + 8) by (cbn; lia).
            apply Exit.rw_cells_app2XA.
            * apply (cells_eq_onYA m m0 (p + 8) _ D3). intros a Ha. cbn in Ha. apply M0x. lia.
            * replace (p + 8 + Z.of_nat (cells_size [GzStateP.c8 (if GzStateP.gz_next_live g then oa + gz_next g else nx)]))
                with (p + 16) by (cbn; lia).
              apply (cells_eq_onYA m' m0 (p + 16) _ C4'). intros a Ha.
              assert (SZ : cells_size (skipn 3 (GzStateP.gz_cells (Exit.xgA v g) pa ma ia oa nx st' jk hw ef rs fn ni no
                                                  ao pad1 pad2 zr1 zr2)) = 232%nat)
                by (unfold Exit.xgA; destruct (v =? 1); reflexivity).
              rewrite SZ in Ha. apply M0o. rewrite Mem.wa_unsigned by lia. lia. }
       
      assert (REP0 : StateRep.gzrepA gz_defrep gz_infrep m0 L p (Exit.xgA v g)).
      { assert (Hrep : StateRep.gzrepA gz_defrep gz_infrep m L p g).
        { exists pa, ma, ia, oa, nx, st', jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
          split; [exact BI|]. split; [exact Hc|]. exact (conj L1 (conj L2 (conj L3 (conj L4 (conj RG (conj RS
            (conj BF (conj MD (conj AP BLK))))))))). }
        pose proof BLK as (AL & SZ & RV).
        apply (Rebuild.gzrepA_rebuild gz_defrep gz_infrep m m0 L p g (Exit.xgA v g) pa ma ia oa nx st' jk hw ef rs
                 fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep).
        - unfold GzStateRebuildP.gz_same_blocks, Exit.xgA. destruct (v =? 1); cbn; repeat split; left; reflexivity.
        - unfold Exit.xgA. destruct (v =? 1); exact RS.
        - exact (ranges_xgA v g RG).
        - unfold Exit.xgA. destruct (v =? 1); exact BF.
        - unfold Exit.xgA. destruct (v =? 1); exact MD.
        - exact L1.
        - exact L2.
        - exact L3.
        - exact L4.
        - exact (mix_wmonoA m m' WM).
        - split; [| split].
          +  
            intros a Ha Hw.
            assert (A64 : 0 <= a < 2^64).
            { destruct Ha as [Ha|(b & k & Hb & Hk & Ha)]; [lia|].
              destruct (BND b k Hb Hk) as (B1 & B2). lia. }
            assert (Aout : ~ (p <= a < p + 76)).
            { destruct Ha as [Ha|(b & k & Hb & Hk & Ha)].
              - unfold GzStateP.gz_state_w in Hw. lia.
              - destruct (AP b k Hb Hk) as [E|E]; lia. }
            destruct (xbitA (Mem.wa a)) eqn:E.
            * unfold m0, mixmA. rewrite E. reflexivity.
            * unfold m0, mixmA. rewrite E. apply HM. rewrite Mem.wa_unsigned by exact A64. exact Aout.
          +  
            intros a Ha.
            assert (A47 : 0 <= a < 2 ^ 47).
            { destruct Ha as [Ha|(b & k & Hb & Hk & Ha)]; [lia|].
              destruct (BND b k Hb Hk) as (B1 & B2). lia. }
            pose proof (shadow_lowYA p a RV A47) as SA.
            pose proof (shadow_rangeYA a A47) as SR.
            destruct (xbitA (Mem.wa (shadow_of a))) eqn:E.
            * unfold m0, mixmA. rewrite E. reflexivity.
            * unfold m0, mixmA. rewrite E. apply HM. rewrite Mem.wa_unsigned by exact SR. exact SA.
          +  
            intros b k Hb Hk.
            destruct (BND b k Hb Hk) as (B1 & B2).
            pose proof (shadow_lowYA p _ RV B1) as SA.
            pose proof (shadow_rangeYA _ B1) as SR.
            destruct (xbitA (Mem.wa (shadow_of (LibBlkMapA.ab3_addr k)))) eqn:E.
            * unfold m0, mixmA. rewrite E. reflexivity.
            * unfold m0, mixmA. rewrite E. apply HM. rewrite Mem.wa_unsigned by exact SR. exact SA.
        - exact Hcx. }
       
      assert (OB' : forall a, b0 <= a < b0 + had -> m' (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha. apply HM. rewrite Mem.wa_unsigned by lia. pose proof (OAP a Ha). lia. }
      pose proof OB as OB0.
      change [CB (length acc) (GzStateP.zbytes acc); CB (Z.to_nat ao) junk]
        with ([CB (length acc) (GzStateP.zbytes acc)] ++ [CB (Z.to_nat ao) junk]) in OB0.
      apply rw_cells_split2YA in OB0 as (OB1 & _).
      split.
      { exists m0. rewrite (guserA_have0 v acc g HV). split; [exact REP0|].
        split; [exact C1'|]. split; [exact C3'|].
        intros x Hx. symmetry. exact (M0o x Hx). }
      split; [rewrite (guserA_have0 v acc g HV); exact (rhinv_xgA v g RH)|].
      split; [unfold guserA; destruct (v =? 1); exact WQ|].
      split; [unfold guserA; destruct (v =? 1); exact UI|].
      split; [unfold guserA; destruct (v =? 1); reflexivity|].
      split.
      { apply (cells_eq_onYA m m' b0 _ OB1). intros a Ha. cbn [cells_size csize] in Ha. apply OB'. unfold h in HA. lia. }
      split.
      { unfold guserA. destruct (v =? 1); cbn [gz_how gz_set_how gz_set_junk gz_set_have]; intros E.
        - exfalso. unfold LOOK, COPY in E. lia.
        - exfalso. exact (HW E). }
      split; [unfold guserA; destruct (v =? 1); exact MO|].
      split; [unfold guserA; destruct (v =? 1); exact RW|].
      exists (GzStateP.zbytes acc ++ junk).
      assert (LJ : length junk = Z.to_nat ao).
      { destruct OB as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (_ & W2 & _). exact W2. }
      apply (cells_eq_onYA m m' b0 _); [| intros a Ha; cbn [cells_size csize] in Ha; apply OB'; lia].
      apply (cells_swapYA m b0 _ _ OB).
      - cbn [cells_wf cell_wf]. split; [| exact I].
        unfold GzStateP.zbytes. rewrite length_app, length_map, LJ. unfold ao, h in *. lia.
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
      - cbn [cells_size csize]. unfold ao, h in *. lia.
    Qed.
  End Return.
End Caller.
