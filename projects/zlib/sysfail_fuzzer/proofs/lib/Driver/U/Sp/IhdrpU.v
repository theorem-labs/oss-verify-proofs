(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP ArmStmtSU Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SUSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.    
Module SLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
Module PLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZtTfpSU ZtRepLawsU ZtLawsU ZtLawsPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNewTU.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option BvBase.byte).

Section IhdrpU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
   
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, SLR.fp_strm pv a \/ SLR.fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, SLR.fp_strm pv a \/ SLR.fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis srep_def_mono : forall m L HA HA' pv z ds, srep_def m L HA pv z ds -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_def m L HA' pv z ds.
  Hypothesis srep_inf_mono : forall m L HA HA' pv z st, srep_inf m L HA pv z st -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_inf m L HA' pv z st.
   
  Hypothesis srep_def_monoP : forall m L HA HA' pv z ds, srep_def m L HA pv z ds ->
      (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) -> srep_def m L HA' pv z ds.
  Hypothesis srep_inf_monoP : forall m L HA HA' pv z st, srep_inf m L HA pv z st ->
      (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) -> srep_inf m L HA' pv z st.

   
  Definition ihdrp_ok_stmt : Prop :=
    HdNewTU.IHDRP_T ZtRepU.trep ZtRepU.tfp srep_inf (PLR.librepP srep_def srep_inf ZtRepU.trep ZtRepU.tfp).

  #[local] Abbreviation LIBPX := (PLR.librepPx srep_def srep_inf ZtRepU.trep ZtRepU.tfp).

   
  Lemma slot_fp_domI : forall m (d : dstate bptr DslZlibS.zt DslZlibS.zobj) ps LA LBL HA j a,
    LIBPX m d ps LA LBL HA -> (j < 16)%nat -> SLR.slot_fp (LibBlkMap.bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b)
    \/ (exists b, In b (ArmStmtSU.lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof using.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (PLR.lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR).
    unfold SLR.slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist|g|fd]|]; [| | | | | destruct FP| destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (PLR.pay_arena_sub _ _ Hb)|].
      cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (PLR.pay_arena_sub _ _ Hb)|].
      cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (PLR.pay_arena_sub _ _ Hb)|]. unfold SLR.fp_strm in FP. lia.
      + left. exists blk0. split; [eapply LibBlkMap.bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (PLR.pay_arena_sub _ _ Hb)|]. unfold SLR.fp_strm in FP. lia.
      + left. exists blk0. split; [eapply LibBlkMap.bmap_In; exact Hblk0| exact R0].
    - destruct FP as (b0 & blk0 & Hb0 & Hblk0 & R0). left. exists blk0.
      split; [eapply LibBlkMap.bmap_In; exact Hblk0| exact R0].
  Qed.

   
  Lemma rw_cells_C8_eqI : forall m A (x y : word), rw_cells psegsUS m A [C8 x] -> rw_cells psegsUS m A [C8 y] -> x = y.
  Proof using.
    intros m A x y R1 R2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Stdio_kit.rw_cells_bytes_at' _ _ _ _ R1) as (_ & _ & H1).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Stdio_kit.rw_cells_bytes_at' _ _ _ _ R2) as (_ & _ & H2).
    cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
    assert (E : le8 x = le8 y).
    { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
      destruct (Nat.lt_ge_cases i 8) as [LT|GE].
      - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
      - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
    rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
  Qed.

   
  Lemma hdr_ptrsI : forall m LA HA id g s pe pn pc,
    ZtRepU.head_rep m LA HA (id, g) -> HA id = Some s -> hdr_cellsO m s g pe pn pc ->
    0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
    ZtRepU.obuf_ptr HA (ZtRepU.hkey id 1) (gzh_extra g) pe /\ ZtRepU.obuf_ptr HA (ZtRepU.hkey id 2) (gzh_name g) pn
    /\ ZtRepU.obuf_ptr HA (ZtRepU.hkey id 3) (gzh_comment g) pc.
  Proof using.
    intros m LA HA id g s pe pn pc (_ & (s' & HAs & _ & GC) & OE & ON & OC) HAid HC PER PNR PCR.
    rewrite HAid in HAs. injection HAs as <-.
    destruct GC as (_ & _ & _ & ex & nm & cm & PE & PN & PC & _ & _ & _ & _ & CX & _ & _ & CN & _ & CC & _).
    destruct HC as (_ & _ & _ & _ & HX & _ & _ & HN & _ & HCm & _).
    assert (EQ : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> Z_to_bv 64 x = Z_to_bv 64 y -> x = y).
    { intros x y Hx Hy E. rewrite <- (unsigned_lit x Hx), <- (unsigned_lit y Hy), E. reflexivity. }
    assert (RG : forall key o p, ZtRepU.obuf_ptr HA key o p -> ZtRepU.obuf_cells m LA HA key o -> 0 <= p < 2^64).
    { intros key [l|] p P C; cbn in P, C; [| subst p; lia].
      destruct C as (q & Hq & _ & _ & Q0 & Q1 & _). rewrite P in Hq. injection Hq as <-. pose proof (Nat2Z.is_nonneg (length l)). lia. }
    pose proof (EQ _ _ (RG _ _ _ PE OE) PER (rw_cells_C8_eqI _ _ _ _ CX HX)) as ->.
    pose proof (EQ _ _ (RG _ _ _ PN ON) PNR (rw_cells_C8_eqI _ _ _ _ CN HN)) as ->.
    pose proof (EQ _ _ (RG _ _ _ PC OC) PCR (rw_cells_C8_eqI _ _ _ _ CC HCm)) as ->.
    exact (conj PE (conj PN PC)).
  Qed.

   
  Lemma ib_update_has_keyI : forall l id b, In id (map fst (DslZlib.ib_update l id b)).
  Proof using.
    induction l as [|[i x] r IH]; intros id b; cbn; [left; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn; [left; exact E| right; apply IH].
  Qed.
  Lemma ib_lookup_update_sameI : forall l id b, DslZlib.ib_lookup (DslZlib.ib_update l id b) id = b.
  Proof using.
    induction l as [|[i x] r IH]; intros id b; cbn; [rewrite Z.eqb_refl; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn.
    - rewrite E, Z.eqb_refl. reflexivity.
    - replace (i =? id) with false by (symmetry; apply Z.eqb_neq; exact NE). apply IH.
  Qed.
  Lemma hd_lookup_inI : forall l id, In id (map fst l) -> In (id, DslZlib.hd_lookup l id) l.
  Proof using.
    induction l as [|[i x] r IH]; intros id Hin; cbn in Hin |- *; [destruct Hin|].
    destruct (Z.eqb_spec i id) as [E|NE]; [left; subst; reflexivity|].
    right. apply IH. destruct Hin as [E|H]; [contradiction| exact H].
  Qed.

  Lemma hd_update_has_keyI : forall l id h, In id (map fst (DslZlib.hd_update l id h)).
  Proof using.
    induction l as [|[i x] r IH]; intros id h; cbn; [left; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn; [left; exact E| right; apply IH].
  Qed.
  Lemma hd_lookup_update_sameI : forall l id h, DslZlib.hd_lookup (DslZlib.hd_update l id h) id = h.
  Proof using.
    induction l as [|[i x] r IH]; intros id h; cbn; [rewrite Z.eqb_refl; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn.
    - rewrite E, Z.eqb_refl. reflexivity.
    - replace (i =? id) with false by (symmetry; apply Z.eqb_neq; exact NE). apply IH.
  Qed.
  Lemma in_ib_updateI : forall l id b e, In e (DslZlib.ib_update l id b) -> In e l \/ e = (id, b).
  Proof using.
    induction l as [|[i x] r IH]; intros id b e H; cbn in H.
    - destruct H as [<-|[]]. right. reflexivity.
    - destruct (i =? id) eqn:E; cbn in H.
      + apply Z.eqb_eq in E. subst i. destruct H as [<-|H]; [right; reflexivity| left; right; exact H].
      + destruct H as [<-|H]; [left; left; reflexivity|].
        destruct (IH id b e H) as [H'|H']; [left; right; exact H'| right; exact H'].
  Qed.
  Lemma view_ranges_headsI : forall HA t t' e, DslZlibS.zt_heads t = DslZlibS.zt_heads t' ->
    ZtRepU.view_ranges HA t e = ZtRepU.view_ranges HA t' e.
  Proof using. intros HA t t' [id b] E. unfold ZtRepU.view_ranges. rewrite E. reflexivity. Qed.
   
  Lemma tfp_final_t1I : forall (t t1 : DslZlibS.zt) LA HA hid g a,
    DslZlibS.zt_heads t = DslZlibS.zt_heads t1 ->
    DslZlibS.zt_ibufs t = DslZlib.ib_update (DslZlibS.zt_ibufs t1) hid
      {| DslZlib.ib_extra := gzh_extra g; DslZlib.ib_name := gzh_name g; DslZlib.ib_comm := gzh_comment g |} ->
    DslZlib.hd_lookup (DslZlibS.zt_heads t1) hid = g ->
    ZtRepU.tfp t LA HA a -> ZtRepU.tfp t1 LA HA a.
  Proof using.
    intros t t1 LA HA hid g a EH EI EL [Ha|(r & Hr & Ra)]; [left; exact Ha| right; exists r; split; [| exact Ra]].
    unfold ZtRepU.trep_ranges in *. rewrite EH, EI in Hr.
    apply in_app_or in Hr as [Hr|Hr]; [apply in_or_app; left; exact Hr|]. apply in_or_app; right.
    apply in_app_or in Hr as [Hr|Hr]; [| apply in_or_app; right; exact Hr]. apply in_or_app; left.
    apply in_flat_map in Hr as (e & He & Hre). rewrite (view_ranges_headsI HA t t1 e EH) in Hre.
    destruct (in_ib_updateI _ _ _ _ He) as [He'| ->].
    - apply in_flat_map. exists e. split; [exact He'| exact Hre].
    - exfalso. unfold ZtRepU.view_ranges in Hre. rewrite EL in Hre. cbn [DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm] in Hre.
      destruct (gzh_extra g), (gzh_name g), (gzh_comment g); cbn in Hre; destruct Hre.
  Qed.

   
  Lemma c4zero_cb4I : forall m A (w1 w2 w3 w4 w5 w6 w7 : word),
    rw_cells psegsUS m A [C8 w1; C8 w2; C8 w3; C8 w4; C4 w5; C4 w6; C4 w7; C4 (Z_to_bv 64 0)] ->
    rw_cells psegsUS m A [C8 w1; C8 w2; C8 w3; C8 w4; C4 w5; C4 w6; C4 w7; CB 4 (repeat (Z_to_bv 8 0) 4)].
  Proof using.
    intros m A w1 w2 w3 w4 w5 w6 w7 H. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
    cbn [cells_bytes cbytes]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SUSpFrame.le4_zero. reflexivity.
  Qed.

   
  Lemma lrx_arena_appI : forall m d ps LA LBL HA pre, LIBPX m d ps LA LBL HA -> LIBPX m d ps (pre ++ LA) LBL HA.
  Proof using.
    intros m d ps LA LBL HA pre LX. induction pre as [|x pre IH]; [exact LX|].
    cbn [app]. eapply PLR.lrx_arena; [exact ZtRepLawsU.trep_arena_ok| exact IH].
  Qed.

   
  Lemma in_lib_arena_appI : forall (pre LA : list block) pv n, (3 <= length LA)%nat ->
    PLR.in_lib_arena LA pv n -> PLR.in_lib_arena (pre ++ LA) pv n.
  Proof using.
    intros pre LA pv n L3 H. induction pre as [|x pre IH]; [exact H|].
    cbn [app]. apply PLR.in_lib_arena_cons; [rewrite length_app; lia| exact IH].
  Qed.

   
  Lemma tfp_arena_appI : forall (t : DslZlibS.zt) (pre LA : list block) HA a, (4 <= length LA)%nat ->
    ZtRepU.tfp t LA HA a -> ZtRepU.tfp t (pre ++ LA) HA a.
  Proof using.
    intros t pre LA HA a L4 Ta.
    assert (EW : ZtRepU.sc_win_blk (pre ++ LA) = ZtRepU.sc_win_blk LA).
    { unfold ZtRepU.sc_win_blk. rewrite length_app.
      replace (length pre + length LA - 4)%nat with (length pre + (length LA - 4))%nat by lia.
      rewrite nth_error_app2 by lia. f_equal. lia. }
    unfold ZtRepU.tfp, ZtRepU.trep_ranges in *. rewrite EW. exact Ta.
  Qed.

   
  Theorem ihdrp_ok : ihdrp_ok_stmt.
  Proof using rc srep_def srep_inf srep_def_frame srep_inf_frame srep_def_map srep_inf_map srep_def_monoP srep_inf_monoP.
    unfold ihdrp_ok_stmt, HdNewTU.IHDRP_T.
    intros m d ps LA LBL i z st [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !KitFacts.nthN_nth in Hg. rewrite !KitFacts.nthN_nth.
    destruct (PLR.lux_slot_rep LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (PLR.lux_trep LX)|].
    intros pre m' d' LBL' z' st' F nb NL HA' NEW hs pe pn pcm g (sg & LBg & HPg) Eh Ew Eib Ei Ehd HF Eb EL Hnb ND ND' PM' ZI' MO
           TRm SR' TFX1 NWF AG XAP HIDP HAH TR1x HC PER PNR PCR MXE MXN MXC.
    set (hid := fst (DslZlibS.zt_new_head (d_t d) g)) in *.
    set (t1 := snd (DslZlibS.zt_new_head (d_t d) g)) in *.
     
    assert (EH1 : DslZlibS.zt_heads t1 = DslZlib.hd_update (DslZlibS.zt_heads (d_t d)) hid g) by reflexivity.
    assert (EI1 : DslZlibS.zt_ibufs t1 = DslZlibS.zt_ibufs (d_t d)) by reflexivity.
    assert (HIN : In hid (map fst (DslZlibS.zt_heads (d_t d')))) by (rewrite Ehd, EH1; apply hd_update_has_keyI).
    assert (HLK : DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d')) hid = g) by (rewrite Ehd, EH1; apply hd_lookup_update_sameI).
     
    assert (LXg : LIBPX m d ps (pre ++ LA) LBL HA) by exact (lrx_arena_appI m d ps LA LBL HA pre LX).
    pose proof (PLR.lux_trep LX) as TR0. destruct TR0 as (_ & (L4 & _) & _).
    assert (TFX : forall a, ZtRepU.tfp (d_t d') (pre ++ LA) HA' a -> ZtRepU.tfp (d_t d) (pre ++ LA) HA a \/ NEW a).
    { intros a Ta.
      assert (T1 : ZtRepU.tfp t1 (pre ++ LA) HA' a).
      { apply (tfp_final_t1I (d_t d') t1 (pre ++ LA) HA' hid g a Ehd); [rewrite Eib, EI1; reflexivity| | exact Ta].
        rewrite EH1. apply hd_lookup_update_sameI. }
      destruct (TFX1 a T1) as [T0|N0]; [left; exact (tfp_arena_appI _ _ _ _ _ L4 T0)| right; exact N0]. }
     
    assert (LX' : LIBPX m' d' ps (pre ++ LA) LBL' HA').
    { rewrite KitFacts.set_nthN_set_nth in Eh.
      refine (PLR.lu_refile_genP srep_def srep_inf ZtRepU.trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map
                ZtRepU.tfp srep_def_monoP srep_inf_monoP m m' d d' ps (pre ++ LA) LBL LBL' HA HA' (N.to_nat i) _ F nb NL sg LBg NEW LXg
                _ _ Eh MO TRm TFX _ _ Eb EL Hnb ND ND' PM' ZI' HPg _ _ _ _).
      - lia.
      - right. exists z, st. exact Hg.
      - intros a Na. destruct (NWF a Na) as ((blk & Hblk & Rb & NW) & NS & _). split; [| exact NS].
        exists blk. split; [exact Hblk|]. split; [exact Rb|]. intros j Hj Oj.
        specialize (NW (N.of_nat j) ltac:(lia)). rewrite !KitFacts.nthN_nth, !Nat2N.id in NW. exact (NW Oj).
      - rewrite Hg. exact HF.
      - rewrite Hg. intros a [X|[(X1 & X2 & X3 & X4)|X]]; apply AG; [left; exact X| | right; right; exact X].
        right; left. split; [exact X1| split; [exact X2| exact X4]].
      - unfold PLR.slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|].
        split; [exact (in_lib_arena_appI pre LA _ _ ltac:(lia) (proj1 R))| exact SR'].
      - right. do 2 eexists. reflexivity.
      - exact I. }
     
    exists (fun m0 d0 ps0 LA0 LBL0 => LA0 = pre ++ LA /\ LBL0 = LBL' /\ LIBPX m0 d0 ps0 LA0 LBL0 HA').
    split; [| split; [| split; [| split]]].
    - intros m0 m0' d0 ps0 LA0 LBL0 (E1 & E2 & LX0) AG0 _. split; [exact E1| split; [exact E2|]].
      exact (PLR.lrx_frame srep_def srep_inf ZtRepU.trep srep_def_frame srep_inf_frame ZtRepU.tfp ZtRepLawsU.trep_frame_ok
               ZtRepLawsU.trep_fp_ok m0 m0' d0 ps0 LA0 LBL0 HA' LX0 AG0).
    - intros m0 d0 d0' ps0 LA0 LBL0 (E1 & E2 & LX0) EH ET EB _. split; [exact E1| split; [exact E2|]].
      exact (PLR.lrx_vm srep_def srep_inf ZtRepU.trep ZtRepU.tfp m0 d0 d0' ps0 LA0 LBL0 HA' LX0 EH ET EB).
    - intros m0 d0 ps0 LA0 LBL0 (_ & _ & LX0). exists HA'. exact LX0.
    - exact (conj eq_refl (conj eq_refl LX')).
    -  
      intros st0 m1 m2 d1 ps1 LB1 LA1 LBL1 (E1 & E2 & LXp) Eh1 Et1 Eb1 Ea1 RH RW MU WM. subst LA1 LBL1.
      set (LAg := pre ++ LA) in *.    
      exists HA'.
      pose proof LXp as (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB).
      pose proof ATOP_hi as AH.
      assert (MU' : munch [(PDSL_STATICS + 40, PDSL_STATICS + 88)] m1 m2).
      { replace (PDSL_STATICS + 40) with AddrUS.d_ihdr by (unfold PDSL_STATICS; reflexivity).
        replace (PDSL_STATICS + 88) with (AddrUS.d_ihdr + 48) by (unfold PDSL_STATICS; reflexivity). exact MU. }
      assert (HEAP : forall b a, In b (LB1 ++ LAg ++ LBL') -> blk_addr b <= a < blk_addr b + blk_size b -> m2 (wa a) = m1 (wa a)).
      { intros b a Hb Ra. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH Hb) as (R1 & R2 & R3 & R4 & R5).
        pose proof (PLR.rheap_not_statics st0 _ m1 b a RH Hb Ra) as NS.
        apply MU'. rewrite wa_unsigned by (clear - Ra R1 R4 AH; lia). cbn. split; [| exact I]. clear - NS. lia. }
      assert (IAP : ZtLawsU.ihdr_apart LAg).
      { intros a (bq & Hbq & Rbq) Hia. apply PLR.lib_arena_sub in Hbq.
        apply (PLR.rheap_not_statics st0 _ m1 bq a RH ltac:(apply in_or_app; right; apply in_or_app; left; exact Hbq) Rbq).
        unfold PLR.ihdr_range, PDSL_STATICS in *. clear - Hia. lia. }
      assert (HH : In hid (map fst (DslZlibS.zt_heads (d_t d1)))) by (rewrite Et1; exact HIN).
      assert (AGT : forall a, ZtRepU.tfp (d_t d1) LAg HA' a -> ~ PLR.ihdr_range a -> m2 (wa a) = m1 (wa a)).
      { intros a Ha NI. destruct (ZtRepLawsU.trep_fp_ok _ _ _ _ _ TR Ha) as [IH|(b0 & Hb0 & R0)]; [contradiction|].
        apply (HEAP b0 a); [apply in_or_app; right; apply in_or_app; left; apply PLR.lib_arena_sub; exact Hb0| exact R0]. }
      assert (HDR : ZtRepU.head_rep m LAg HA' (hid, g)).    
      { destruct TR1x as (_ & _ & FH & _). rewrite Forall_forall in FH. apply FH.
        assert (EL1 : DslZlib.hd_lookup (DslZlibS.zt_heads t1) hid = g) by (rewrite EH1; apply hd_lookup_update_sameI).
        rewrite <- EL1. apply hd_lookup_inI. rewrite EH1. apply hd_update_has_keyI. }
      destruct (hdr_ptrsI m LAg HA' hid g hs pe pn pcm HDR HAH HC PER PNR PCR) as (OPE & OPN & OPC).
      assert (HV : ZtRepU.hview (DslZlibS.zt_set_ihdr (d_t d1) hid) hid
                   = {| DslZlib.ib_extra := gzh_extra g; DslZlib.ib_name := gzh_name g; DslZlib.ib_comm := gzh_comment g |}).
      { unfold ZtRepU.hview. change (DslZlibS.zt_ibufs (DslZlibS.zt_set_ihdr (d_t d1) hid)) with (DslZlibS.zt_ibufs (d_t d1)).
        change (DslZlibS.zt_heads (DslZlibS.zt_set_ihdr (d_t d1) hid)) with (DslZlibS.zt_heads (d_t d1)).
        rewrite Et1, Eib, ib_lookup_update_sameI, HLK. unfold DslZlib.ib_sync. cbn [DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm].
        destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity. }
      assert (IHR : ZtRepU.ihdr_rep m2 (DslZlibS.zt_set_ihdr (d_t d1) hid) HA').
      { exists hs, pe, pn, pcm, (gzh_extra_max g), (gzh_name_max g), (gzh_comm_max g), (repeat (Z_to_bv 8 0) 4).
        split.
        { replace (PDSL_STATICS + 40) with AddrUS.d_ihdr by (unfold PDSL_STATICS; reflexivity). exact (c4zero_cb4I _ _ _ _ _ _ _ _ _ RW). }
        split; [reflexivity|].
        change (DslZlibS.zt_ihdr (DslZlibS.zt_set_ihdr (d_t d1) hid)) with hid.
        replace (hid =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota zeta.
        rewrite HV. change (DslZlibS.zt_heads (DslZlibS.zt_set_ihdr (d_t d1) hid)) with (DslZlibS.zt_heads (d_t d1)).
        rewrite Et1, HLK. cbn [DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm].
        split; [exact HIN|]. split; [exact HAH|].
        split; [exact OPE|]. split; [exact OPN|]. split; [exact OPC|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact MXE|]. split; [exact MXN| exact MXC]. }
      pose proof (ZtLawsPfU.trep_set_ihdr_ok m1 m2 (d_t d1) LAg HA' hid TR IAP HH IHR AGT) as TR'.
      assert (Hib1 : In hid (map fst (DslZlibS.zt_ibufs (d_t d1)))) by (rewrite Et1, Eib; apply ib_update_has_keyI).
      pose proof (PLR.ztinv_set_ihdr d1 hid ZI (fun _ => Hib1)) as ZI1.
      unfold PLR.librepPx. cbn [d_t d_h d_blocks sd_t].
      split.
      { destruct ST as [(cs & Hsz & RW0) FA]. split.
        - exists cs. split; [exact Hsz|]. eapply rw_cells_transport; [exact RW0| exact MU'| exact WM|]. rewrite Hsz. cbn.
          unfold PDSL_STATICS. lia.
        - unfold PLR.fa_ready1 in *. eapply rw_cells_transport; [exact FA| exact MU'| exact WM|]. cbn. unfold PDSL_STATICS. lia. }
      split; [split; [exact TR'|]|].
      { intros j Hj. eapply (PLR.slot_rep_frame srep_def srep_inf srep_def_frame srep_inf_frame); [exact (SL j Hj)|].
        intros a Ha. destruct (slot_fp_domI m1 d1 ps1 LAg LBL' HA' j a LXp Hj Ha) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
        - apply (HEAP b0 a); [apply in_or_app; right; apply in_or_app; right; exact Hb0| exact R0].
        - apply (HEAP b0 a); [apply in_or_app; right; apply in_or_app; left; apply PLR.lib_arena_sub; exact Hb0| clear - R0; lia]. }
      split; [exact LR|]. split; [exact PM|]. split; [exact AP|].
      split; [exact HL| split; [exact H16| split; [exact P16| split; [exact DW| split; [exact ZI1| split; [exact BT| exact DB]]]]]].
  Qed.
End IhdrpU.
