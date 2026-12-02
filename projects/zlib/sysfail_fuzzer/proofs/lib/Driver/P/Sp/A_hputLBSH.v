(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.                                                                           
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio KLink.                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslPrimD.                         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP StdioFiles SSpFrame.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.                                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCFrame GzCloseS.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require A_hputLP A_hputLFS.                                                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS keep_capS.                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC.                                                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.                                           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.                                 
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section HputLBSH.
  Context {rc : runConstT}.
                                                                                                          
                                  
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).
                                                                                                                      
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable HA : Z -> option Z.
  #[local] Abbreviation LH := (librepPH srep_def srep_inf trep tfp HA).

                                                                                                                          
                                                                                                                  
  Definition pend_laws_keep_viewSH_stmt : Prop :=
    forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
      pend_lawsS KD KI KG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_whinvC LH hpP (keep_viewS LH bs pv)
        kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).

                                                                           
                                                                                                                     
                                                                                                                         
                                                                                                        
                                                                                                                       
                                                                                                                         
                                                          
                                                                           
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
      srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a -> m' (wa a) = m (wa a)) ->
      srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).

  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

                                                                           
  Lemma head_lib_arenaSH : forall (blk : block) LA0, (3 <= length LA0)%nat -> In blk (lib_arena (blk :: LA0)).
  Proof.
    intros blk LA0 H. unfold lib_arena. cbn [length]. replace (S (length LA0) - 3)%nat with (S (length LA0 - 3)) by lia.
    cbn. left. reflexivity.
  Qed.
  Lemma head_pay_arenaSH : forall (blk : block) LA0, (4 <= length LA0)%nat -> In blk (pay_arena (blk :: LA0)).
  Proof.
    intros blk LA0 H. unfold pay_arena. cbn [length]. replace (S (length LA0) - 4)%nat with (S (length LA0 - 4)) by lia.
    cbn. left. reflexivity.
  Qed.
  Lemma in_block_lib_arena_consSH : forall (blk : block) LA0 a, (3 <= length LA0)%nat ->
    in_block (lib_arena LA0) a -> in_block (lib_arena (blk :: LA0)) a.
  Proof.
    intros blk LA0 a H (x & Hx & Rx). exists x. split; [apply lib_arena_cons_in; [exact H| exact Hx]| exact Rx].
  Qed.
  Lemma len_to_bytesSH : forall bs, Z.of_nat (length (to_bytes bs)) = zlength bs.
  Proof. intros bs. unfold to_bytes, zlength. rewrite length_map. reflexivity. Qed.

                                                                                                 
  Lemma keepv_nowSH : forall bs pv m d ps LA LBL, keep_viewS LH bs pv m d ps LA LBL ->
    LIBX m d ps LA LBL HA.
  Proof.
    intros bs pv m d ps LA LBL ((p & A & n & LA0 & b & ELA & Ea & Eh & Et & Eb & LX) & _).
    subst LA. eapply lrx_vm; [apply (lrx_arena srep_def srep_inf trep tfp trep_arena); exact LX| exact Eh| exact Et| exact Eb].
  Qed.

  Lemma keepv_frameSH : forall bs pv m m' d ps LA LBL, keep_viewS LH bs pv m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> keep_viewS LH bs pv m' d ps LA LBL.
  Proof.
    intros bs pv m m' d ps LA LBL ((p & A & n & LA0 & b & ELA & Ea & Eh & Et & Eb & LX) & BY & FX) AG _.
    pose proof LX as (_ & _ & _ & _ & _ & HL4 & _).
    destruct FX as (p' & A' & n' & LA0' & ELA' & EPV & SZ & NE1 & II & DW).
    rewrite ELA in ELA'. injection ELA' as <- <- <- <-.
    split; [| split].
    - exists p, A, n, LA0, b. do 5 (split; [assumption|]).
      eapply (lrx_frame srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp); [exact LX|].
      intros a Ha. apply AG. destruct Ha as [Ha|[Ha|Ha]]; [left; exact Ha| right; left| right; right; exact Ha].
      subst LA. apply in_block_lib_arena_consSH; [lia| exact Ha].
    - eapply bytes_at_agree; [exact BY|]. intros x Hx. apply AG. right. left. exists (p, A, n).
      split; [subst LA; apply head_lib_arenaSH; lia|]. rewrite len_to_bytesSH in Hx. unfold blk_addr, blk_size. cbn. lia.
    - exists p, A, n, LA0. split; [exact ELA|]. split; [exact EPV|]. split; [exact SZ|]. split; [exact NE1|]. split; [exact II| exact DW].
  Qed.

  Lemma keepv_vmSH : forall bs pv m d d' ps LA LBL, keep_viewS LH bs pv m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> keep_viewS LH bs pv m d' ps LA LBL.
  Proof.
    intros bs pv m d d' ps LA LBL ((p & A & n & LA0 & b & ELA & Ea & Eh & Et & Eb & HL) & BY & FX) Eh' Et' Eb' Ea'.
    split; [| split; [exact BY|]].
    - exists p, A, n, LA0, b. rewrite Ea', Eh', Et', Eb'. exact (conj ELA (conj Ea (conj Eh (conj Et (conj Eb HL))))).
    - destruct FX as (p' & A' & n' & LA0' & ELA' & EPV & SZ & NE1 & II & DW).
      exists p', A', n', LA0'. split; [exact ELA'|]. split; [exact EPV|]. split; [exact SZ|]. split; [exact NE1|].
      split; [exact II|]. rewrite Eh'. exact DW.
  Qed.

  Lemma keepv_kindsSH : forall bs pv,
    LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC (keep_viewS LH bs pv) hpP.
  Proof.
    intros bs pv m d ps LA LBL H. pose proof (keepv_nowSH bs pv m d ps LA LBL H) as LX.
    exact (lr_kinds_ok srep_def srep_inf trep tfp m d ps LA LBL (ex_intro _ HA LX)).
  Qed.

  Lemma keepv_clearSH : forall bs pv m d ps LA LBL i, keep_viewS LH bs pv m d ps LA LBL ->
    kill_noneS (h_p (nthN i (d_h d) h_empty)) = true -> keep_viewS LH bs pv m (hclr i d) (set_nthN i ps 0) LA LBL.
  Proof.
    intros bs pv m d ps LA LBL i ((p & A & n & LA0 & b & ELA & Ea & Eh & Et & Eb & LX) & BY & FX) KN.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLP.kill_none_payload _ KN) as NP.
    split; [| split; [exact BY|]].
    - exists p, A, n, LA0, (hclr i b). split; [exact ELA|]. split; [exact Ea|].
      split; [unfold hclr; rewrite Eh; reflexivity|]. split; [exact Et|]. split; [exact Eb|].
      rewrite Eh, nthN_nth in NP.
      pose proof (lrx_clear srep_def srep_inf trep tfp m b ps LA0 LBL HA (N.to_nat i) LX NP) as X.
      rewrite N2Nat.id in X. rewrite set_nthN_set_nth. exact X.
    - destruct FX as (p' & A' & n' & LA0' & ELA' & EPV & SZ & NE1 & II & DW).
      exists p', A', n', LA0'. split; [exact ELA'|]. split; [exact EPV|]. split; [exact SZ|]. split; [exact NE1|]. split; [exact II|].
      assert (E : d_h (hclr i d) = set_nthN i (d_h d) h_empty) by (unfold hclr; reflexivity). rewrite E.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLFS.dwF_clear (d_h d) ps i pv DW).
  Qed.

                                                                                                                                 
                                           
  Lemma keepv_fileSH : forall kind bs pv m d ps LA LBL i, (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    keep_viewS LH bs pv m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
    LH m (sd_h d (set_nthN i (d_h d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.hput_eS kind (DslZlibS.obj_of_kind kind bs) (Z.of_N (lengthN bs)))))
      (set_nthN i ps pv) LA LBL.
  Proof.
    intros kind bs pv m d ps LA LBL i HK PVR ((p & A & n & LA0 & b & ELA & Ea & Eh & Et & Eb & LX) & BY & FX) Hi HE.
    destruct FX as (p' & A' & n' & LA0' & ELA' & EPV & SZ & NE1 & II & DW).
    rewrite ELA in ELA'. injection ELA' as <- <- <- <-.
    pose proof LX as (_ & _ & _ & _ & _ & HL4 & _).
    assert (LXd : librepPH srep_def srep_inf trep tfp HA m d ps LA LBL).
    { unfold librepPH. subst LA. eapply lrx_vm; [apply (lrx_arena srep_def srep_inf trep tfp trep_arena); exact LX| exact Eh| exact Et| exact Eb]. }
    assert (EH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.hput_eS kind (DslZlibS.obj_of_kind kind bs) (Z.of_N (lengthN bs))
                 = {| h_kind := kind; h_p := Some (DslZlibS.obj_of_kind kind bs); h_n := zlength bs |}).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.hput_eS. f_equal.
      clear. unfold zlength. induction bs as [|x bs IH]; [reflexivity|]. simpl. lia. }
    rewrite EH.
    refine (lrH_file srep_def srep_inf trep tfp trep_fp trep_arena HA m d ps LA LBL i kind (DslZlibS.obj_of_kind kind bs) bs pv
              LXd Hi HE _ PVR BY _ _ m b ps LA0 LBL (p, A, n) LX _ ELA II).
    - destruct HK as [-> | ->]; [left| right]; split; reflexivity.
    - exists p, A, n. split; [subst LA; apply head_pay_arenaSH; exact HL4| split; [exact EPV| exact SZ]].
    - intros j Hj _ Oj. exact (DW j Hj Oj).
    - symmetry. exact Et.
  Qed.

                                                                           
                                                                                                                         
                                                                                                                          
                                                                                                         
                                                                                                                     
                                                                                                      
                                                                           
  Hypothesis tfp_t : forall t t' LA HA a, zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.
  Hypothesis trep_arena_back : forall m m0 t t0 LA HA blk, trep m t (blk :: LA) HA -> trep m0 t0 LA HA ->
      zt_heads t = zt_heads t0 -> zt_ibufs t = zt_ibufs t0 -> trep m t LA HA.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtSx srep_def srep_inf trep tfp S_DEFLATE_END (KD z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtSx srep_def srep_inf trep tfp S_INFLATE_END (KI z st) pv F i d.
  Hypothesis AM_KILL_GZX : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtPS (librepPat srep_def srep_inf trep tfp LA HA) hpP S_GZCLOSE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S kill_frame_gz (KG g) pv F i d.

                                                                                        
  Lemma lrx_leaveSH : forall m2 d2 ps2 LA0 LBL2 HA blk m0 d0 ps0 LBL0 (i : nat),
    LIBX m2 d2 ps2 (blk :: LA0) LBL2 HA -> LIBX m0 d0 ps0 LA0 LBL0 HA ->
    zt_win (d_t d2) = zt_win (d_t d0) -> zt_ihdr (d_t d2) = zt_ihdr (d_t d0) ->
    zt_heads (d_t d2) = zt_heads (d_t d0) -> zt_ibufs (d_t d2) = zt_ibufs (d_t d0) ->
    d_h d2 = set_nth i (d_h d0) h_empty -> (forall j, j <> i -> nth j ps2 0 = nth j ps0 0) ->
    LIBX m2 d2 ps2 LA0 LBL2 HA.
  Proof.
    intros m2 d2 ps2 LA0 LBL2 HA' blk m0 d0 ps0 LBL0 i
      (ST & (TR & SL) & LR & PM & AP & HL4 & H16 & P16 & DW & ZI & BT & DB)
      (_ & (TR0 & SL0) & _ & _ & AP0 & HL40 & _ & _ & _ & _ & BT0 & _) Ew Eih Ehd Eib Eh Eps.
    assert (SLOT : forall j, j <> i -> nth j (d_h d2) h_empty = nth j (d_h d0) h_empty /\ nth j ps2 0 = nth j ps0 0).
    { intros j NE. split; [rewrite Eh, nth_set_nth_other by exact NE; reflexivity| exact (Eps j NE)]. }
    assert (EMP : h_p (nth i (d_h d2) h_empty) = None).
    { rewrite Eh. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLP.hp_nth_set_nth_empty (d_h d0) i). }
    unfold librepPx.
    split; [exact ST|].
    split.
    { split; [exact (trep_arena_back _ _ _ _ _ _ _ TR TR0 Ehd Eib)|].
      intros j Hj. specialize (SL j Hj). destruct (Nat.eq_dec j i) as [->|NE].
      - destruct SL as (K & HPp & R). split; [exact K|]. split; [exact HPp|]. rewrite EMP. exact I.
      - destruct (SLOT j NE) as [Ehj Epj]. specialize (SL0 j Hj).
        destruct SL as (K & HPp & R). split; [exact K|]. split; [exact HPp|].
        destruct SL0 as (_ & _ & R0). rewrite Ehj, Epj in R |- *.
        destruct (h_p (nth j (d_h d0) h_empty)) as [[bs|bs|z ds|z st|g|fd]|]; try exact R.
        + destruct R as (N1 & BY & _). destruct R0 as (_ & _ & IA0). exact (conj N1 (conj BY IA0)).
        + destruct R as (N1 & BY & _). destruct R0 as (_ & _ & IA0). exact (conj N1 (conj BY IA0)).
        + destruct R as [_ SR]. destruct R0 as [IA0 _]. exact (conj IA0 SR).
        + destruct R as [_ SR]. destruct R0 as [IA0 _]. exact (conj IA0 SR). }
    split; [exact LR|]. split; [exact PM|].
    split.
    { intros j a Hj HLj Hs Ht. destruct (Nat.eq_dec j i) as [->|NE].
      - rewrite EMP in HLj. destruct HLj as [(z & ds & X)|(z & st & X)]; discriminate X.
      - destruct (SLOT j NE) as [Ehj Epj]. rewrite Ehj in HLj. rewrite Epj in Hs.
        exact (AP0 j a Hj HLj Hs (tfp_t _ _ _ _ _ Ew Eih Ehd Eib Ht)). }
    split; [exact HL40|]. split; [exact H16|]. split; [exact P16|]. split; [exact DW|]. split; [exact ZI|].
    split; [| exact DB].
    intros j a bs Hj HB Hs Ht. destruct (Nat.eq_dec j i) as [->|NE].
    - rewrite EMP in HB. destruct HB as [X|X]; discriminate X.
    - destruct (SLOT j NE) as [Ehj Epj]. rewrite Ehj in HB. rewrite Epj in Hs.
      exact (BT0 j a bs Hj HB Hs (tfp_t _ _ _ _ _ Ew Eih Ehd Eib Ht)).
  Qed.

                                                                           
  Lemma gz_self_fpSH : forall (m : mem) L HA LA pv e g, slot_rep srep_def srep_inf m L HA LA pv e -> h_p e = Some (ZO_gz g) ->
    forall a, pv <= a < pv + 248 -> fp_blks L (GzStateS.gz_blks g) a.
  Proof.
    intros m L HA' LA pv e g SR He a Ha. unfold slot_rep in SR. destruct SR as (_ & _ & R). rewrite He in R. destruct R as (GH & _).
    pose proof GH as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK & _) & _).
    destruct BLK as (k & Lk & Ak & Sk). exists (GzStateS.gz_self g), k.
    split; [change (GzStateS.gz_blks g) with (GzStateS.gz_self g :: GzStateP.gz_owned g); left; reflexivity|].
    split; [exact Lk| lia].
  Qed.

                                                                                                                       
                                                                                                                       
  Lemma pendB_kill_genSH : forall (entry kst : Z) (KF : DS -> DS -> Prop) (act : DS -> Monad.M PState (unit * DS)) bs pv F d i pv',
    (forall dc dk, KF dc dk -> d_h dk = d_h dc /\ d_arena dk = d_arena dc
        /\ zt_win (d_t dk) = zt_win (d_t dc) /\ zt_ihdr (d_t dk) = zt_ihdr (d_t dc)
        /\ zt_heads (d_t dk) = zt_heads (d_t dc) /\ zt_ibufs (d_t dk) = zt_ibufs (d_t dc)) ->
    h_p (nthN i (d_h d) h_empty) <> None ->
    (forall (m : mem) L HA LA e, slot_rep srep_def srep_inf m L HA LA pv' e -> h_p e = h_p (nthN i (d_h d) h_empty) ->
       forall a, pv' <= a < pv' + 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.slot_fp L pv' e a) ->
    (forall (m : mem) b ps LA0 LBL HA s LB, LIBX m b ps LA0 LBL HA -> RHEAP s (LB ++ LA0 ++ LBL) m -> List.NoDup (map fst (d_blocks b)) ->
       d_h b = d_h d -> nth (N.to_nat i) ps 0 = pv' -> (N.to_nat i < 16)%nat ->
       forall a, pv' <= a < pv' + 112 -> tfp (d_t b) LA0 HA a -> False) ->
    (forall LA HA, kill_stmtPS (librepPat srep_def srep_inf trep tfp LA HA) hpP entry kst KF act pv' F i d) ->
    kill_stmtPS (keep_viewS LH bs pv) hpP entry kst KF act pv' F i d.
  Proof.
    intros entry kst KF act bs pv F d i pv' KFT EP0 VFP VTF KX. unfold kill_stmtPS.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM HLOC HLOC2.
    destruct MK as (V & REL & WF & CH & SCR & HP & BRK & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF & MEMI & ST & AUX).
    destruct LRP as ((p & A & n & LA0 & b & ELA & Ea & Eh & Et & Eb & LXb) & BY & FX).
    destruct FX as (p' & A' & n' & LA0' & ELA' & EPV & SZ & NE1 & II & DW).
    rewrite ELA in ELA'. injection ELA' as <- <- <- <-.
    pose proof LXb as (_ & (TRb & SLb) & _ & _ & APb & HL4 & H16 & P16 & _).
    assert (Hi : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [L|L]; [exact L|]. exfalso. apply EP0.
      rewrite nthN_nth, nth_overflow; [reflexivity| rewrite Eh, H16; exact L]. }
    assert (Wi : nth (N.to_nat i) (set_nthN i (pws c) pv') 0 = pv').
    { rewrite set_nthN_set_nth in P16 |- *. rewrite length_set_nth in P16. rewrite nth_set_nth_same by lia. reflexivity. }
    assert (HPb : RHEAP s ((ac_lb F ++ [(p, A, n)]) ++ LA0 ++ LBL) m) by (rewrite ELA in HP; rewrite <- app_assoc; exact HP).
    assert (NDb : List.NoDup (map fst (d_blocks b))) by (destruct (di_ids _ DINV) as [_ ND]; rewrite <- Eb; exact ND).
    assert (LXd : LIBX m d (set_nthN i (pws c) pv') LA LBL HA).
    { rewrite ELA. eapply lrx_vm; [apply (lrx_arena srep_def srep_inf trep tfp trep_arena); exact LXb| exact Eh| exact Et| exact Eb]. }
    assert (MKc : MemInvSKc (librepPat srep_def srep_inf trep tfp LA HA) hpP F i pv' d s m c LA LBL).
    { unfold MemInvSKc. repeat (split; [first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact BRK| exact (conj eq_refl LXd)
                                         | exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                                         | exact SYS| exact SBUF| exact MEMI| exact ST]|]). exact AUX. }
                                                                                          
    destruct (lux_fresh srep_def srep_inf trep tfp trep_fp trep_arena m b (set_nthN i (pws c) pv') LA0 LBL HA s (ac_lb F) (p, A, n) m LXb
                ltac:(rewrite ELA in HP; exact HP) ltac:(unfold blk_size; cbn; lia) ltac:(unfold blk_size; cbn; lia)) as [FRB _].
    pose proof (KX LA HA) as KSt. unfold kill_stmtPS in KSt.
    eapply implM_mono.
    { eapply (KSt s); first [exact AOK| exact MKc| exact DINV| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM| exact HLOC| exact HLOC2]. }
    cbv beta. intros [[] dk] st2 ms2 PO.
    unfold kill_postPS in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
    pose proof MIc2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & SYS2 & SBUF2 & MEMI2 & ST2 & AUX2).
    destruct LR2 as [-> LX2].
    destruct (KFT _ _ KF2) as (KH & KA & KW & KIh & KHd & KIb).
                                                                                             
    assert (BY2 : bytes_at psegsS m2 pv (to_bytes bs)).
    { eapply bytes_at_agree; [exact BY|]. intros x Hx. rewrite len_to_bytesSH in Hx.
      assert (RX : blk_addr (p, A, n) <= x < blk_addr (p, A, n) + blk_size (p, A, n)) by (unfold blk_addr, blk_size; cbn; lia).
      apply PA2; [exists (p, A, n); split; [rewrite ELA; left; reflexivity| exact RX]|].
      intros Hv. destruct (FRB x RX) as (_ & _ & _ & NSF). apply (NSF (N.to_nat i) Hi). rewrite Wi.
      apply (VFP m (bmap (d_blocks b) LBL) HA LA0 _); [rewrite <- Wi; exact (SLb (N.to_nat i) Hi)| rewrite Eh, nthN_nth; reflexivity| exact Hv]. }
                                                        
    assert (LXk0 : LIBX m2 dk (pws c) LA0 LBL2 HA).
    { apply (lrx_leaveSH m2 dk (pws c) LA0 LBL2 HA (p, A, n) m b (set_nthN i (pws c) pv') LBL (N.to_nat i)).
      - rewrite <- ELA. exact LX2.
      - exact LXb.
      - rewrite KW. change (zt_win (d_t d) = zt_win (d_t b)). rewrite Et. reflexivity.
      - rewrite KIh. change (zt_ihdr (d_t d) = zt_ihdr (d_t b)). rewrite Et. reflexivity.
      - rewrite KHd. change (zt_heads (d_t d) = zt_heads (d_t b)). rewrite Et. reflexivity.
      - rewrite KIb. change (zt_ibufs (d_t d) = zt_ibufs (d_t b)). rewrite Et. reflexivity.
      - rewrite KH. change (set_nthN i (d_h d) h_empty = set_nth (N.to_nat i) (d_h b) h_empty). rewrite set_nthN_set_nth, Eh. reflexivity.
      - intros j NE. rewrite set_nthN_set_nth, nth_set_nth_other by exact NE. reflexivity. }
    set (b' := sd_alloc_n (sd_t (sd_blocks (hclr i b) (d_blocks dk)) (d_t dk)) (d_alloc_n dk)).
    assert (LXk : LIBX m2 b' (pws c) LA0 LBL2 HA).
    { eapply lrx_vm; [exact LXk0| | reflexivity| reflexivity].
      unfold b'. cbn. rewrite KH. change (set_nthN i (d_h b) h_empty = set_nthN i (d_h d) h_empty). rewrite Eh. reflexivity. }
    assert (VIEW2 : keep_viewS LH bs pv m2 dk (pws c) LA LBL2).
    { split; [| split; [exact BY2|]].
      - exists p, A, n, LA0, b'. split; [exact ELA|].
        split; [rewrite KA; exact Ea|].
        split; [unfold b'; cbn; rewrite KH; change (set_nthN i (d_h d) h_empty = set_nthN i (d_h b) h_empty); rewrite Eh; reflexivity|].
        split; [reflexivity|]. split; [reflexivity|]. exact LXk.
      - exists p, A, n, LA0. split; [exact ELA|]. split; [exact EPV|]. split; [exact SZ|]. split; [exact NE1|]. split; [exact II|].
        intros j Hj HN E. rewrite KH in HN. change (d_h (hclr i d)) with (set_nthN i (d_h d) h_empty) in HN.
        destruct (N.eq_dec j i) as [->|NE].
        { apply HN. rewrite nthN_nth, set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLP.hp_nth_set_nth_empty. }
        assert (NE' : N.to_nat j <> N.to_nat i) by (intro X; apply NE; apply N2Nat.inj; exact X).
        rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_other in HN by exact NE'.
        apply (DW j Hj); [rewrite nthN_nth; exact HN|].
        rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_other by exact NE'. rewrite nthN_nth in E. exact E. }
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    { cbn [snd]. exists LA, LBL2.
      do 7 (split; [first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact BRK2]|]).
      split; [exact VIEW2| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact UR2
                                          | exact SYS2| exact SBUF2| exact MEMI2| exact ST2]|]); exact AUX2]. }
    split; [exact PR2|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINV2|]. split; [exact KF2|]. exact WMk.
  Qed.

  Lemma pendB_killSH : forall bs pv, KILL_S_stmt KD KI KG (keep_viewS LH bs pv) hpP.
  Proof.
    intros bs pv F d i pv'. unfold kill_stmtS.
    destruct (h_p (nthN i (d_h d) h_empty)) as [[bs'|bs'|z ds|z st|g'|fd]|] eqn:EP; try exact I.
    - apply pendB_kill_genSH.
      + intros dc dk KF0. pose proof (kf_eq _ _ KF0) as E. rewrite E. repeat split; reflexivity.
      + rewrite EP. discriminate.
      + intros m L HA' LA e _ He a Ha. rewrite EP in He.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.slot_fp. rewrite He. left.
        unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia.
      + intros m b ps LA0 LBL HA' s LB LX _ _ Ehb Wi Hi a Ha Ht. pose proof LX as (_ & _ & _ & _ & AP & _).
        apply (AP (N.to_nat i) a Hi); [left; exists z, ds; rewrite Ehb, <- nthN_nth; exact EP|
          rewrite Wi; unfold fp_strm; change (Z.of_N SIZEOF_z_stream) with 112; lia| exact Ht].
      + intros LA HA'. apply (AM_KILL_DEFX F d i z ds pv'). exact EP.
    - apply pendB_kill_genSH.
      + intros dc dk KF0. pose proof (kf_eq _ _ KF0) as E. rewrite E. repeat split; reflexivity.
      + rewrite EP. discriminate.
      + intros m L HA' LA e _ He a Ha. rewrite EP in He.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.slot_fp. rewrite He. left.
        unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia.
      + intros m b ps LA0 LBL HA' s LB LX _ _ Ehb Wi Hi a Ha Ht. pose proof LX as (_ & _ & _ & _ & AP & _).
        apply (AP (N.to_nat i) a Hi); [right; exists z, st; rewrite Ehb, <- nthN_nth; exact EP|
          rewrite Wi; unfold fp_strm; change (Z.of_N SIZEOF_z_stream) with 112; lia| exact Ht].
      + intros LA HA'. apply (AM_KILL_INFX F d i z st pv'). exact EP.
    - apply pendB_kill_genSH.
      + intros dc dk KF0. pose proof (kg_eq _ _ KF0) as E. rewrite E. cbn. repeat split; reflexivity.
      + rewrite EP. discriminate.
      + intros m L HA' LA e SR He a Ha. rewrite EP in He.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.slot_fp. rewrite He.
        exact (gz_self_fpSH m L HA' LA pv' e g' SR He a ltac:(lia)).
      + intros m b ps LA0 LBL HA' s LB LX HPb ND Ehb Wi Hi a Ha Ht.
        pose proof LX as (_ & (_ & SL) & _).
        assert (Eg : h_p (nth (N.to_nat i) (d_h b) h_empty) = Some (ZO_gz g')) by (rewrite Ehb, <- nthN_nth; exact EP).
        assert (FB : fp_blks (bmap (d_blocks b) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p (nth (N.to_nat i) (d_h b) h_empty))) a).
        { rewrite Eg. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks].
          pose proof (SL (N.to_nat i) Hi) as SRi. rewrite Wi in SRi.
          exact (gz_self_fpSH m _ HA' LA0 pv' _ g' SRi Eg a ltac:(lia)). }
        set (j := if Nat.eqb (N.to_nat i) 0 then 1%nat else 0%nat).
        assert (Hj : (j < 16)%nat) by (unfold j; destruct (Nat.eqb _ _); lia).
        assert (NEj : N.to_nat i <> j) by (unfold j; destruct (Nat.eqb_spec (N.to_nat i) 0); lia).
        exact (proj2 (proj2 (lux_apart_blks srep_def srep_inf trep tfp trep_fp m b ps LA0 LBL HA' s LB (N.to_nat i) j a LX HPb ND Hi Hj NEj FB)) Ht).
      + intros LA HA'. apply (AM_KILL_GZX F d i g' pv' EP LA HA').
  Qed.

                                                                                             
  Theorem pend_laws_keep_viewSH : pend_laws_keep_viewSH_stmt.
  Proof using rc srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp srep_def_map srep_inf_map
              trep_arena tfp_t trep_arena_back AM_KILL_DEFX AM_KILL_INFX AM_KILL_GZX.
    unfold pend_laws_keep_viewSH_stmt. intros kind bs pv HK PVR. constructor.
    - exact PVR.
    - intros m m' d ps LA LBL H AG AB. exact (keepv_frameSH bs pv m m' d ps LA LBL H AG AB).
    - intros m d d' ps LA LBL H Eh Et Eb Ea. exact (keepv_vmSH bs pv m d d' ps LA LBL H Eh Et Eb Ea).
    - exact (keepv_kindsSH bs pv).
    - intros m d ps LA LBL i H KN. exact (keepv_clearSH bs pv m d ps LA LBL i H KN).
    - exact (pendB_killSH bs pv).
    - intros m d ps LA LBL i H Hi HE. exact (keepv_fileSH kind bs pv m d ps LA LBL i HK PVR H Hi HE).
  Qed.
End HputLBSH.
