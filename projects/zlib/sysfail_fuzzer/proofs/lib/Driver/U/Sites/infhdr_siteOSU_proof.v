(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep SUSpFrame RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres PA_supd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD.    
Module SLI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
Module SLR0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
Module PLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarrier.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNewTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import infhdr_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma lrem_incl : forall b bl LBL k, LibBlkMap.lbl_rel bl LBL -> In k (LibBlkMap.lrem b bl LBL) -> In k LBL.
Proof.
  intros b bl LBL k Hr Hk. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:Hm.
  - apply (Permutation_in _ (LibBlkMap.lrem_perm b bl LBL blk Hr Hm)). right. exact Hk.
  - rewrite (LibBlkMap.lrem_none b bl LBL Hr Hm) in Hk. exact Hk.
Qed.
Lemma lrems_incl : forall F bl LBL k, LibBlkMap.lbl_rel bl LBL -> In k (LibBlkMap.lrems F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k Hr Hk; cbn in Hk; [exact Hk|].
  apply (lrem_incl b bl LBL k Hr). exact (IH (LibBlkMap.brem b bl) (LibBlkMap.lrem b bl LBL) k (LibBlkMap.lrem_brem_rel b bl LBL Hr) Hk).
Qed.
Lemma lrem_nodup : forall b bl LBL, LibBlkMap.lbl_rel bl LBL -> List.NoDup LBL -> List.NoDup (LibBlkMap.lrem b bl LBL).
Proof.
  intros b bl LBL Hr ND. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:Hm.
  - pose proof (Permutation_NoDup (Permutation_sym (LibBlkMap.lrem_perm b bl LBL blk Hr Hm)) ND) as ND'.
    inversion ND' as [|x l _ ND'']; exact ND''.
  - rewrite (LibBlkMap.lrem_none b bl LBL Hr Hm). exact ND.
Qed.
Lemma lrems_excl : forall F bl LBL b blk, List.NoDup (map fst bl) -> LibBlkMap.lbl_rel bl LBL -> List.NoDup LBL -> In b F ->
  LibBlkMap.bmap bl LBL b = Some blk -> ~ In blk (LibBlkMap.lrems F bl LBL).
Proof.
  induction F as [|b0 F IH]; intros bl LBL b blk ND Hr NL Hb Hm Hin; cbn in Hb, Hin; [contradiction|].
  assert (Hr' : LibBlkMap.lbl_rel (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL)) by (apply LibBlkMap.lrem_brem_rel; exact Hr).
  destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (lrems_incl F (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) blk Hr' Hin) as Hin1.
    pose proof (Permutation_NoDup (Permutation_sym (LibBlkMap.lrem_perm b0 bl LBL blk Hr Hm)) NL) as ND'.
    inversion ND' as [|x l NIN _]. exact (NIN Hin1).
  - destruct Hb as [E|Hb]; [exfalso; apply NE; symmetry; exact E|].
    apply (IH (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) b blk);
      [apply LibBlkMap.NoDup_brem; exact ND| exact Hr'| apply lrem_nodup; assumption| exact Hb| | exact Hin].
    rewrite LibBlkMap.brem_remove. rewrite LibBlkMap.bmap_rem; [exact Hm| exact ND| exact NE| exact Hr].
Qed.
Lemma flat_map_set_nth_same {A B} (f : A -> list B) : forall (l : list A) i x d, (i < length l)%nat -> f x = f (nth i l d) ->
  flat_map f (set_nth i l x) = flat_map f l.
Proof.
  induction l as [|y l IH]; intros [|i] x d Hi E; cbn in Hi |- *; try lia.
  - cbn in E. rewrite E. reflexivity.
  - rewrite (IH i x d ltac:(lia) E). reflexivity.
Qed.

 
Lemma hs_rel_same_pS : forall (hp : option DslZlibS.zobj -> Z -> Prop) (hs : list (handle DslZlibS.zobj)) cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> 0 <= pv < 2^64 -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *.
    destruct R1 as (R1a & R1b & R1c & R1d). rewrite EK, EN.
    split; [exact R1a|]. split; [exact (EP p R1b R1c)|]. split; [exact R1c| exact R1d].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.

Section IHdrProof.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  Variable hrepH : mem -> (Z -> option Z) -> Z -> gz_header -> Prop.
  Variable hfpH : (Z -> option Z) -> Z -> gz_header -> Z -> Prop.
  Hypothesis ZI : ZiStmt2DUE.inflateGetHeader_stmtU_e srep_inf hrepH hfpH.
  Hypothesis HDNEW : HdNewTU.HDNEW_T trep tfp hfp.
  Hypothesis HDUPD : HdNewTU.HDUPD_T trep tfp hfp hrepH hfpH.
  Hypothesis SRHAX : HdNewTU.SREP_HAX_T srep_def srep_inf.

   
  Lemma lift_preI0 : LR_ARENA_lawSU librep -> forall m (b : DS) ps LA0 LBL pre,
    librep m b ps LA0 LBL -> librep m (sd_arena b (pin_names pre ++ d_arena b)) ps (pre ++ LA0) LBL.
  Proof.
    intros AR m b ps LA0 LBL pre LB. induction pre as [|[[p A] n] pre IH].
    - cbn. replace (sd_arena b (d_arena b)) with b by (destruct b; reflexivity). exact LB.
    - cbn [app pin_names map fst snd].
      eapply (AR m (sd_arena b ((p, n) :: pin_names pre ++ d_arena b)) ps (pre ++ LA0) LBL
                 (sd_arena b (pin_names pre ++ d_arena b)) p A n); [reflexivity| reflexivity| reflexivity| reflexivity| exact IH].
  Qed.
   
  Lemma lift_preI : LR_ARENA_lawSU librep -> forall m (b d : DS) ps LA0 LBL pre,
    librep m b ps LA0 LBL -> pre <> [] -> d_arena d = pin_names pre ++ d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m d ps (pre ++ LA0) LBL.
  Proof.
    intros AR m b d ps LA0 LBL pre LB NE Ea Eh Et Eb. destruct pre as [|[[p A] n] pre']; [contradiction|].
    cbn [app]. apply (AR m d ps (pre' ++ LA0) LBL (sd_arena b (pin_names pre' ++ d_arena b)) p A n).
    - rewrite Ea. reflexivity.
    - exact Eh.
    - exact Et.
    - exact Eb.
    - exact (lift_preI0 AR m b ps LA0 LBL pre' LB).
  Qed.

   
  Lemma lib_arena_preI : forall (pre LA0 : list block) bk, (3 <= length LA0)%nat -> In bk pre -> In bk (lib_arena (pre ++ LA0)).
  Proof.
    intros pre LA0 bk HL Hb. unfold lib_arena. rewrite length_app.
    replace (length pre + length LA0 - 3)%nat with (length pre + (length LA0 - 3))%nat by lia.
    rewrite firstn_app_2. apply in_or_app. left. exact Hb.
  Qed.
  Lemma hbufO_monoI : forall m (L1 L2 : list block) o bk p, (forall x, In x L1 -> In x L2) -> hbufO m L1 o bk p -> hbufO m L2 o bk p.
  Proof. intros m L1 L2 [l|] bk p INC H; cbn in H |- *; [destruct H as (H1 & H2); split; [exact (INC _ H1)| exact H2]| exact H]. Qed.

   
  Lemma gethead_factsI : forall ist hid h ist' rcv h', InflateApi2.inflateGetHeader_m ist hid h = (ist', rcv, h') -> gzh_done h = 0 ->
    h' = h.
  Proof.
    intros ist hid h ist' rcv h' E D. unfold InflateApi2.inflateGetHeader_m in E.
    match type of E with (if ?b1 then _ else _) = _ => destruct b1 end; [injection E as <- <- <-; auto|].
    match type of E with (if ?b2 then _ else _) = _ => destruct b2 end; [injection E as <- <- <-; auto|].
    injection E as <- <- <-. destruct h; cbn in D |- *; subst; reflexivity.
  Qed.

  Lemma gethead_istI : forall ist hid h ist' rcv h', InflateApi2.inflateGetHeader_m ist hid h = (ist', rcv, h') ->
    ist' = ist \/ ist' = iset_head ist hid.
  Proof.
    intros ist hid h ist' rcv h' E. unfold InflateApi2.inflateGetHeader_m in E.
    match type of E with (if ?b1 then _ else _) = _ => destruct b1 end; [injection E as <- <- <-; auto|].
    match type of E with (if ?b2 then _ else _) = _ => destruct b2 end; [injection E as <- <- <-; auto|].
    injection E as <- <- <-. right. reflexivity.
  Qed.
  Lemma hd_update_idemI : forall l id h, DslZlib.hd_update (DslZlib.hd_update l id h) id h = DslZlib.hd_update l id h.
  Proof.
    induction l as [|[i x] r IH]; intros id h; cbn; [rewrite Z.eqb_refl; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn.
    - rewrite (proj2 (Z.eqb_eq i id) E). reflexivity.
    - rewrite (proj2 (Z.eqb_neq i id) NE). f_equal. apply IH.
  Qed.
  Lemma hd_lookup_update_otherI : forall l id h k, k <> id -> DslZlib.hd_lookup (DslZlib.hd_update l id h) k = DslZlib.hd_lookup l k.
  Proof.
    induction l as [|[i x] r IH]; intros id h k NE; cbn.
    - replace (id =? k) with false by (symmetry; apply Z.eqb_neq; congruence). reflexivity.
    - destruct (Z.eqb_spec i id) as [E|NE2]; cbn.
      + subst i. replace (id =? k) with false by (symmetry; apply Z.eqb_neq; congruence). reflexivity.
      + destruct (i =? k); [reflexivity| apply IH; exact NE].
  Qed.
  Lemma hd_update_has_keyI : forall l id h, In id (map fst (DslZlib.hd_update l id h)).
  Proof.
    induction l as [|[i x] r IH]; intros id h; cbn; [left; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn; [left; exact E| right; apply IH].
  Qed.
  Lemma hd_lookup_update_sameI : forall l id h, DslZlib.hd_lookup (DslZlib.hd_update l id h) id = h.
  Proof.
    induction l as [|[i x] r IH]; intros id h; cbn; [rewrite Z.eqb_refl; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn.
    - rewrite E, Z.eqb_refl. reflexivity.
    - replace (i =? id) with false by (symmetry; apply Z.eqb_neq; exact NE). apply IH.
  Qed.
  Lemma ib_update_has_keyI : forall l id b, In id (map fst (DslZlib.ib_update l id b)).
  Proof.
    induction l as [|[i x] r IH]; intros id b; cbn; [left; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn; [left; exact E| right; apply IH].
  Qed.
  Lemma ib_update_keeps_keyI : forall l id b k, In k (map fst l) -> In k (map fst (DslZlib.ib_update l id b)).
  Proof.
    induction l as [|[i x] r IH]; intros id b k H; cbn in H |- *; [destruct H|].
    destruct (i =? id); cbn; destruct H as [E|H]; [left; exact E| right; exact H| left; exact E| right; apply IH; exact H].
  Qed.
  Lemma zt_set_heads_idI : forall t, DslZlibS.zt_set_heads t (DslZlibS.zt_heads t) = t.
  Proof. intros []. reflexivity. Qed.
   
  Lemma hbuf_rangeI : forall st LB m pre o bk p, RHEAP st LB m -> (forall x, In x pre -> In x LB) ->
    hbufO m pre o bk p -> 0 <= p < 2^64.
  Proof.
    intros st LB m pre [l|] bk p HP INC H; cbn in H; [| subst p; lia].
    destruct H as (Hb & -> & _). pose proof ATOP_hi as AH.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INC bk Hb)) as (R1 & R2 & R3 & R4 & R5). lia.
  Qed.
  Lemma nodup_app_neI {X Y} (f : X -> Y) : forall (A B : list X) x y, List.NoDup (map f (A ++ B)) -> In x A -> In y B -> f x <> f y.
  Proof.
    induction A as [|a A IH]; cbn; intros B x y ND IA IB E; [contradiction|].
    inversion ND as [|z l NIN ND']; subst. destruct IA as [<-|IA].
    - apply NIN. rewrite map_app. apply in_or_app. right. rewrite E. apply in_map. exact IB.
    - exact (IH B x y ND' IA IB E).
  Qed.
   
  Lemma pre_apartI : forall st (LBc pre LA0 LBL : list block) m x y a, RHEAP st (LBc ++ (pre ++ LA0) ++ LBL) m ->
    In x pre -> In y (LA0 ++ LBL) -> blk_addr x <= a < blk_addr x + blk_size x -> ~ (blk_addr y <= a < blk_addr y + blk_size y).
  Proof.
    intros st LBc pre LA0 LBL m x y a HP Hx Hy Rx Ry.
    assert (EL : LBc ++ (pre ++ LA0) ++ LBL = (LBc ++ pre) ++ (LA0 ++ LBL)) by (rewrite <- !app_assoc; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite EL in ND.
    assert (HxL : In x (LBc ++ (pre ++ LA0) ++ LBL)) by (rewrite EL; apply in_or_app; left; apply in_or_app; right; exact Hx).
    assert (HyL : In y (LBc ++ (pre ++ LA0) ++ LBL)) by (rewrite EL; apply in_or_app; right; exact Hy).
    pose proof (nodup_app_neI blk_id _ _ x y ND ltac:(apply in_or_app; right; exact Hx) Hy) as NE.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HxL HyL NE) as DJ. lia.
  Qed.
  Lemma max_okI : forall o mx, infhdr_max_ok o mx -> forall l, o = Some l -> Z.of_nat (length l) = mx.
  Proof. intros [l0|] mx H l E; [injection E as <-; destruct H as [-> _]; reflexivity| discriminate E]. Qed.

  Lemma infhdr_siteOSU_proof : infhdr_siteOSU_stmt librep hp srep_inf trep tfp.
  Proof using rc librep hp srep_def srep_inf trep tfp hfp hrepH hfpH ZI HDNEW HDUPD SRHAX.
    unfold infhdr_siteOSU_stmt.
    intros F sp d b st m c LA0 pre LBL frame g hb eb nb cb pe pn pcm slot z ist hn
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           SLAW BLKS ZTI HPS HPNZ ZSTRM ARENA TFPL SLOTW IHDRP AOK
           V REL WF CH SC HP BRK EAR EH ET EB LRb LEN AEF SO PAY CFG BUF1 BUF2 BUF3 ERR UP UR SYS SB MEMI ST AUX GZ
           FRC FRB SP16 SPD DEPTH DINV SL ENT INH HB96 HC FITS DONE MXE MXN MXC HBE HBN HBC DSE DSN DSC RA FRM.
     
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTRm] | _ => idtac end.
    set (LA := pre ++ LA0) in *.
     
    assert (LRd : librep m d (pws c) LA LBL)
      by (exact (lift_preI ARENA m b d (pws c) LA0 LBL pre LRb ltac:(intros E; rewrite E in INH; destruct INH) EAR EH ET EB)).
     
    assert (EP : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite ENT; reflexivity).
    assert (EPb : h_p (nthN slot (d_h b) h_empty) = Some (ZO_inf z ist)) by (rewrite <- EH; exact EP).
    assert (HP0 : RHEAP st ((ac_lb F ++ pre) ++ LA0 ++ LBL) m).
    { subst LA. rewrite <- app_assoc. rewrite <- app_assoc in HP. exact HP. }
    destruct (IHDRP m b (pws c) LA0 LBL slot z ist LRb SL EPb (ex_intro _ st (ex_intro _ (ac_lb F ++ pre) HP0)))
      as (HA & SREP & TREP & CLOSE).
    rewrite <- EB in SREP. rewrite <- ET in TREP. rewrite <- EH, <- ET, <- EB in CLOSE.
     
    assert (PREA : forall x, In x pre -> In x (lib_arena LA)) by (intros x Hx; apply lib_arena_preI; [lia| exact Hx]).
    assert (PREIN : forall x, In x pre -> In x (ac_lb F ++ LA ++ LBL))
      by (intros x Hx; apply in_or_app; right; apply in_or_app; left; subst LA; apply in_or_app; left; exact Hx).
     
    pose proof (ZTI m d (pws c) LA LBL LRd) as ((FRH0 & NXh0) & IBI0 & _).
    assert (N1a : 0 < fst (DslZlibS.zt_new_head (d_t d) g))
      by (change (fst (DslZlibS.zt_new_head (d_t d) g)) with (DslZlibS.zt_next_hid (d_t d)); lia).
    assert (N1b : ~ In (fst (DslZlibS.zt_new_head (d_t d) g)) (map fst (DslZlibS.zt_heads (d_t d)))).
    { change (fst (DslZlibS.zt_new_head (d_t d) g)) with (DslZlibS.zt_next_hid (d_t d)).
      intros Hin. apply in_map_iff in Hin as ([k hh] & Ek & Hk). rewrite Forall_forall in FRH0.
      pose proof (FRH0 _ Hk) as R. cbn [fst] in Ek, R. rewrite Ek in R. lia. }
    assert (N1c : ~ In (fst (DslZlibS.zt_new_head (d_t d) g)) (map fst (DslZlibS.zt_ibufs (d_t d)))).
    { intros Hin. apply in_map_iff in Hin as ([k b0] & Ek & Hk). cbn [fst] in Ek. rewrite <- Ek in N1b.
      exact (N1b (IBI0 _ _ Hk)). }
     
    assert (INE : gzh_extra g <> None -> In eb pre).
    { intros NE. pose proof HBE as HB'. unfold hbufO in HB'. revert NE HB'. destruct (gzh_extra g) as [l|]; intros NE HB';
        [| exfalso; apply NE; reflexivity]. destruct HB' as (Hin & _). exact Hin. }
    assert (INN : gzh_name g <> None -> In nb pre).
    { intros NE. pose proof HBN as HB'. unfold hbufO in HB'. revert NE HB'. destruct (gzh_name g) as [l|]; intros NE HB';
        [| exfalso; apply NE; reflexivity]. destruct HB' as (Hin & _). exact Hin. }
    assert (INC : gzh_comment g <> None -> In cb pre).
    { intros NE. pose proof HBC as HB'. unfold hbufO in HB'. revert NE HB'. destruct (gzh_comment g) as [l|]; intros NE HB';
        [| exfalso; apply NE; reflexivity]. destruct HB' as (Hin & _). exact Hin. }
     
    assert (RBR : forall x, In x pre -> rblock_range (blk_addr x) (blk_size x))
      by (intros x Hx; exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (PREIN x Hx))).
    assert (GAP : forall x y, In x pre -> In y LA0 ->
                    blk_addr y + blk_size y <= blk_addr x \/ blk_addr x + blk_size x <= blk_addr y).
    { intros x y Hx Hy.
      assert (HyL : In y (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; subst LA; apply in_or_app; right; exact Hy).
      assert (NEid : blk_id x <> blk_id y).
      { assert (EL : ac_lb F ++ LA ++ LBL = (ac_lb F ++ pre) ++ (LA0 ++ LBL)) by (subst LA; rewrite <- !app_assoc; reflexivity).
        pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite EL in ND.
        exact (nodup_app_neI blk_id _ _ x y ND ltac:(apply in_or_app; right; exact Hx) ltac:(apply in_or_app; left; exact Hy)). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (PREIN x Hx) HyL NEid) as DJ.
      destruct DJ as [D|D]; [right| left]; exact D. }
    assert (GPP : forall x y, In x pre -> In y pre -> x <> y ->
                    blk_addr x + blk_size x <= blk_addr y \/ blk_addr y + blk_size y <= blk_addr x).
    { intros x y Hx Hy NE. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB0.
      assert (NEid : blk_id x <> blk_id y)
        by (intros E; apply NE; exact (PA_minv.nodup_map_inj blk_id _ x y NDB0 (PREIN x Hx) (PREIN y Hy) E)).
      exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (PREIN x Hx) (PREIN y Hy) NEid). }
    pose proof (HDNEW _ m (d_t d) LA0 pre HA g hb eb nb cb pe pn pcm TREP INH HB96 HC FITS HBE HBN HBC DSE DSN DSC
                  N1a N1b N1c
                  (RBR hb INH) (fun NE => RBR eb (INE NE)) (fun NE => RBR nb (INN NE)) (fun NE => RBR cb (INC NE))
                  (fun b0 Hb0 => GAP hb b0 INH Hb0) (fun NE b0 Hb0 => GAP eb b0 (INE NE) Hb0)
                  (fun NE b0 Hb0 => GAP nb b0 (INN NE) Hb0) (fun NE b0 Hb0 => GAP cb b0 (INC NE) Hb0)
                  (fun NE => GPP eb hb (INE NE) INH (DSE NE))
                  (fun NE => conj (GPP nb hb (INN NE) INH (proj1 (DSN NE))) (fun NE2 => GPP nb eb (INN NE) (INE NE2) (proj2 (DSN NE) NE2)))
                  (fun NE => conj (GPP cb hb (INC NE) INH (proj1 (DSC NE)))
                               (conj (fun NE2 => GPP cb eb (INC NE) (INE NE2) (proj1 (proj2 (DSC NE)) NE2))
                                     (fun NE3 => GPP cb nb (INC NE) (INN NE3) (proj2 (proj2 (DSC NE)) NE3)))))
      as NEWH.
    set (hid := fst (DslZlibS.zt_new_head (d_t d) g)) in *.
    set (t1 := snd (DslZlibS.zt_new_head (d_t d) g)) in *.
    cbv zeta in NEWH.
    destruct NEWH as (HA' & MO & HAH & TR1 & TFX1 & HFR & TFRAME).
    change (pre ++ LA0) with LA in TR1, TFX1, HFR, TFRAME.
     
    set (pv := nthN slot (pws c) 0) in *.
    set (L := LibBlkMap.bmap (d_blocks d) LBL) in *.
    pose proof (proj2 SRHAX m L HA HA' pv z ist SREP MO) as SREP'.
     
    assert (NEWIN : forall a, hfp t1 LA HA' hid a -> exists x, In x pre /\ blk_addr x + 16 <= a < blk_addr x + blk_size x).
    { intros a Ha. destruct (HFR a Ha) as [S|[(NE & S)|[(NE & S)|(NE & S)]]].
      - exists hb. split; [exact INH| rewrite HB96; exact S].
      - pose proof HBE as HB'. unfold hbufO in HB'. revert NE HB'. destruct (gzh_extra g) as [l|]; intros NE HB';
          [| exfalso; apply NE; reflexivity]. destruct HB' as (Hin & _). exists eb. split; [exact Hin| exact S].
      - pose proof HBN as HB'. unfold hbufO in HB'. revert NE HB'. destruct (gzh_name g) as [l|]; intros NE HB';
          [| exfalso; apply NE; reflexivity]. destruct HB' as (Hin & _). exists nb. split; [exact Hin| exact S].
      - pose proof HBC as HB'. unfold hbufO in HB'. revert NE HB'. destruct (gzh_comment g) as [l|]; intros NE HB';
          [| exfalso; apply NE; reflexivity]. destruct HB' as (Hin & _). exists cb. split; [exact Hin| exact S]. }
     
     
    assert (F1 : ~ In hid (map fst (DslZlibS.zt_ibufs t1)))
      by (change (DslZlibS.zt_ibufs t1) with (DslZlibS.zt_ibufs (d_t d)); exact N1c).
     
    assert (F2 : forall a, hfp t1 LA HA' hid a -> ~ PLR.ihdr_range a).
    { intros a Ha IH. destruct (NEWIN a Ha) as (x & Hx & Rx).
      unfold PLR.ihdr_range, PDSL_STATICS in IH.
      apply (PLR.rheap_not_statics st _ m x a HP (PREIN x Hx) ltac:(lia)). unfold PDSL_STATICS. lia. }
    destruct (HDUPD m (d_t d) LA HA' g TR1 F1 F2) as (HREP & HFPH & RAP & UPD).
     
     
    destruct (ZSTRM m b (pws c) LA0 LBL slot (ZO_inf z ist) LRb SL EPb (or_intror (ex_intro _ z (ex_intro _ ist eq_refl))))
      as (pz & Az & tz & INz & PVE & PVT).
    assert (INz0 : In (pz, Az, tz) (LA0 ++ LBL)) by (apply in_or_app; left; exact (P_fr_lib.in_lib_arena _ _ INz)).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    assert (STsp : stk psegsUS m (ac_lo F) sp)
      by (exact (proj1 (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(unfold INFHDR_DEPTH_SU, SU_DS_FRAME in *; lia)))).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; subst LA; apply in_or_app; right;
                        exact (P_fr_lib.in_lib_arena _ _ INz))) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in R1, R2, R3, R4, R5.
    assert (PRE : ZiStmtDU.zi_pure_pre srep_inf st (ac_lb F ++ LA ++ LBL) L HA' pv (ac_lo F) (ac_ab F) z ist m
                    (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) x1 (wz sp) (wz RATP) fc).
    { unfold ZiStmtDU.zi_pure_pre. unfold wz.
      rewrite unsigned_lit by (pose proof ATOP_lo; unfold SU_DS_FRAME, SU_TR_FRAME, INFHDR_DEPTH_SU in *; lia).
      split; [exact SREP'|]. split; [exact HP|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|].
      split; [exact STsp|]. split; [exact CE|].
      split; [unfold ZiStmtDU.ZI_STACK_U; unfold INFHDR_DEPTH_SU in DEPTH; lia|].
      split; [unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|]. split; [exact AB47|]. split; [exact SP16|]. split; [reflexivity|].
      split; [exact RA|]. split; [exact FRM|].
      split; [lia|]. split; [unfold pv; rewrite PVE; clear - R2; lia|].
      split.
      - right; right. exists (pz, Az, tz). cbn [blk_addr blk_size fst snd]. unfold ZiStmtDU.ZSTRM_SIZE'.
        split; [apply in_or_app; right; apply in_or_app; left; subst LA; apply in_or_app; right;
                exact (P_fr_lib.in_lib_arena _ _ INz)| unfold pv in *; lia].
      - intros b0 blk _ HB. apply in_or_app; right; apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ HB). }
    assert (HNX0 : hid = DslZlibS.zt_next_hid (d_t d)) by reflexivity.
    assert (HIDNZ : hid <> 0) by (pose proof (ZTI m d (pws c) LA LBL LRd) as ((_ & NXh) & _); lia).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (PREIN hb INH)) as (QB1 & QB2 & QB3 & QB4 & QB5).
    pose proof ATOP_hi as AH.
    assert (HPR : 0 < blk_addr hb + 16 < 2^64) by lia.
    assert (HAPART : forall a, hfpH HA' hid g a -> ~ SLR0.fp_strm pv a /\ ~ SLR0.fp_blks L (SLI.inf_blks ist) a).
    { intros a Ha. destruct (NEWIN a (HFPH a Ha)) as (x & Hx & Rx).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (PREIN x Hx)) as (X1 & X2 & X3 & X4 & X5).
      split.
      - intros FS. unfold SLR0.fp_strm in FS.
        apply (pre_apartI st _ pre LA0 LBL m x (pz, Az, tz) a HP Hx INz0 ltac:(lia)). cbn [blk_addr blk_size fst snd].
        unfold pv in FS. replace (Z.of_N SIZEOF_z_stream) with 112 in FS by reflexivity. clear - FS PVE PVT. lia.
      - intros (b0 & blk & Hb0 & HL & Rb). apply (pre_apartI st _ pre LA0 LBL m x blk a HP Hx
          ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ HL)) ltac:(lia)). exact Rb. }
    assert (HINB : exists b0, In b0 (ac_lb F ++ LA ++ LBL) /\ blk_addr b0 <= blk_addr hb + 16
                              /\ blk_addr hb + 16 + 80 <= blk_addr b0 + blk_size b0)
      by (exists hb; split; [exact (PREIN hb INH)| lia]).
    eapply evt_cut;
      [exact (ZI st (ac_lb F ++ LA ++ LBL) L HA' m FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) x1 (wz sp) (wz (ac_gp F)) (wz RATP)
                 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                 (ac_lo F) (ac_ab F) pv (blk_addr hb + 16) hid z ist g PRE HIDNZ HAH HPR HREP HAPART HINB RAP)|].
    intros ms' POST. apply evt_done. cbv beta in POST |- *.
    destruct (InflateApi2.inflateGetHeader_m ist hid g) as [[ist' rcv] h'] eqn:EGH.
    pose proof (gethead_factsI _ _ _ _ _ _ EGH DONE) as Eh'. subst h'.
    destruct POST as (RCR & POST). unfold ZiStmt2DUE.zi_pure_postP_e in POST.
    destruct POST as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & HP' & ERR'
                      & AUX' & MI' & ST' & RP' & SREP2 & HREP').
    unfold infhdr_postOSU.
     
    set (v := {| DslZlib.ib_extra := gzh_extra g; DslZlib.ib_name := gzh_name g; DslZlib.ib_comm := gzh_comment g |}).
    set (t2 := DslZlibS.zt_set_ibufs t1 (DslZlib.ib_update (DslZlibS.zt_ibufs t1) hid v)).
    set (e' := {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}).
    set (d' := infhdr_d d g slot z ist hn) in *.
    assert (ED' : d' = sd_h (sd_t d (DslZlibS.zt_set_heads t2 (DslZlib.hd_update (DslZlibS.zt_heads t2) hid g)))
                       (set_nthN slot (d_h d) e')).
    { subst d'. unfold infhdr_d, infhdr_call, infhdr_t2, infhdr_hid. fold hid. fold t1. rewrite EGH. reflexivity. }
    assert (EHN : h_n (nthN slot (d_h d) h_empty) = hn) by (rewrite ENT; reflexivity).
    edestruct (CLOSE pre m' d' LBL z ist' [] [] [] HA' (hfp t1 LA HA' hid) (blk_addr hb + 16) pe pn pcm g)
      as (P & LFP & LVP & PLIB & PM & IHL).
    -  
      exists st, (ac_lb F). exact HP.
    - rewrite ED'. cbn [d_h sd_h sd_t]. rewrite EHN. reflexivity.
    - rewrite ED'. reflexivity.
    - rewrite ED'. reflexivity.
    - rewrite ED'. reflexivity.
    - rewrite ED'. cbn [d_t sd_h sd_t].
      transitivity (DslZlib.hd_update (DslZlib.hd_update (DslZlibS.zt_heads (d_t d)) hid g) hid g); [reflexivity|].
      rewrite hd_update_idemI. reflexivity.
    - intros x [].
    - rewrite ED'. reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (proj2 (di_ids _ DINV)).
    - rewrite ED'. exact (proj2 (di_ids _ DINV)).
    -  
      rewrite ED'. cbn [d_h d_blocks sd_h sd_t]. rewrite KitFacts.set_nthN_set_nth. unfold SLI.slots_blks.
      destruct (BLKS m d (pws c) LA LBL LRd) as (PERM & _).
      rewrite (flat_map_set_nth_same (fun e => SLI.obj_blks (h_p e)) (d_h d) (N.to_nat slot) e' h_empty
                 ltac:(rewrite (vw_h_len _ WF); lia)); [exact PERM|].
      rewrite <- KitFacts.nthN_nth, ENT. unfold e'. cbn [h_p].
      destruct (gethead_istI _ _ _ _ _ _ EGH) as [->| ->]; reflexivity.
    -  
      pose proof (ZTI m d (pws c) LA LBL LRd) as Z0.
      assert (HNX : hid = DslZlibS.zt_next_hid (d_t d)) by reflexivity.
      pose proof Z0 as ((FRH & NX1) & IBI & _).
      assert (FRESH : forall k, In k (map fst (DslZlibS.zt_heads (d_t d))) -> k <> hid).
      { intros k Hk. apply in_map_iff in Hk as ([k' hh] & <- & Hk). rewrite Forall_forall in FRH.
        pose proof (FRH _ Hk) as R. cbn [fst] in R |- *. intros E. rewrite E, HNX in R. lia. }
      pose proof (PLR.ztinv_new_head d g Z0) as Z1. fold t1 in Z1.
      assert (HIN1 : In hid (map fst (DslZlibS.zt_heads (d_t (sd_t d t1))))) by (apply hd_update_has_keyI).
      assert (NODEF : forall e z0 ds, In e (d_h (sd_t d t1)) -> h_p e = Some (ZO_def z0 ds) -> ds_gzhead ds <> hid).
      { intros e z0 ds He Hp. cbn [d_h sd_t] in He. destruct (In_nth _ _ h_empty He) as (i & Hi & Ei).
        pose proof (PLR.ztinv_slot d i Z0 Hi) as OK. rewrite Ei in OK. unfold SLR0.zt_slot_ok in OK. rewrite Hp in OK.
        destruct OK as [[G0|(GIn & _)] _]; [rewrite G0, HNX; lia| exact (FRESH _ GIn)]. }
      pose proof (PLR.ztinv_ibuf_put (sd_t d t1) hid v Z1 HIN1 NODEF) as Z2.
      assert (Z2' : ZtInvU.ztinv (sd_t d t2)) by (eapply PLR.ztinv_ext; [| | exact Z2]; reflexivity).
      assert (SLT : (N.to_nat slot < length (d_h d))%nat) by (rewrite (vw_h_len _ WF); lia).
      pose proof (PLR.ztinv_slot d (N.to_nat slot) Z0 SLT) as OK0.
      rewrite <- KitFacts.nthN_nth, ENT in OK0. unfold SLR0.zt_slot_ok in OK0. cbn [h_p] in OK0.
      destruct OK0 as (HD0 & CAR0 & CARQ0 & CARW0).
      assert (HFIT : ZiHdKept.hfit g).
      { unfold ZiHdKept.hfit, ZiHdKept.bfit. unfold infhdr_max_ok in MXE, MXN, MXC.
        split; [| split]; [destruct (gzh_extra g) | destruct (gzh_name g) | destruct (gzh_comment g)]; try exact I; lia. }
      assert (ZOK : SLR0.zt_slot_ok t2 e').
      { unfold SLR0.zt_slot_ok, e'. cbn [h_p].
        split; [| split; [exact (InflateCarrier.car_getheader _ _ _ _ _ _ EGH CAR0)| split;
               [exact (ZtKeepQ.igetheader_carq _ _ _ _ _ _ EGH CARQ0)| exact (ZtKeepQ.igetheader_carw _ _ _ _ _ _ EGH CARW0)]]].
        destruct (gethead_istI _ _ _ _ _ _ EGH) as [->| ->].
        - destruct HD0 as [H0|(Hin & Hf)]; [left; exact H0| right].
          assert (NEk : is_head ist <> hid).
          { apply FRESH. apply in_map_iff in Hin as ([k b0] & Ek & Hk). cbn [fst] in Ek. subst k. exact (IBI _ _ Hk). }
          split; [apply ib_update_keeps_keyI; exact Hin|].
          change (DslZlibS.zt_heads t2) with (DslZlib.hd_update (DslZlibS.zt_heads (d_t d)) hid g).
          rewrite (hd_lookup_update_otherI _ _ _ _ NEk). exact Hf.
        - right. split; [apply ib_update_has_keyI|]. change (is_head (iset_head ist hid)) with hid.
          change (DslZlibS.zt_heads t2) with (DslZlib.hd_update (DslZlibS.zt_heads (d_t d)) hid g).
          rewrite hd_lookup_update_sameI. exact HFIT. }
      pose proof (PLR.ztinv_set (sd_t d t2) (N.to_nat slot) e' Z2' ZOK) as Z3.
      eapply PLR.ztinv_ext; [| | exact Z3].
      + rewrite ED'. cbn [d_h sd_h sd_t]. rewrite KitFacts.set_nthN_set_nth. reflexivity.
      + rewrite ED'. cbn [d_t sd_h sd_t]. change (DslZlibS.zt_heads t2) with (DslZlib.hd_update (DslZlibS.zt_heads (d_t d)) hid g).
        rewrite hd_update_idemI. apply zt_set_heads_idI.
    - exact MO.
    -  
      rewrite ED'. cbn [d_t sd_h sd_t].
      apply (UPD m' ist ist' rcv g EGH); [| exact HREP'].
      destruct (BLKS m d (pws c) LA LBL LRd) as (_ & LBLR).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
      intros a Ta NH. destruct (TFX1 a Ta) as [To|Hn].
      +  
        destruct (TFPL m (d_t d) LA0 HA a TREP To) as [IH|IA].
        * unfold PLR.ihdr_range in IH. unfold PDSL_STATICS in IH.
          refine (proj1 (RP' a ltac:(lia) _ _)).
          -- right; left. split; [lia|]. unfold ralloc_static.
             try unfold RLIBC; try unfold RCTX; try unfold RERRNO; try unfold RSSP_GUARD; try unfold RGOT_SSP. lia.
          -- intros [(b0 & blk & Hb0 & HL & Rb)|Xh]; [| exact (NH Xh)].
             apply (PLR.rheap_not_statics st _ m blk a HP
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ HL)) Rb).
             unfold PDSL_STATICS. lia.
        * destruct IA as (kk & Hk & Hrk).
          assert (HkA : In kk LA) by (subst LA; apply in_or_app; right; exact (P_fr_lib.in_lib_arena _ _ Hk)).
          assert (HKB : In kk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact HkA).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HKB) as RR. unfold rblock_range in RR.
          refine (proj1 (RP' a ltac:(lia) ltac:(right; right; exists kk; split; [exact HKB| exact Hrk]) _)).
          intros [(b0 & blk & Hb0 & HL & Rb)|Xh]; [| exact (NH Xh)].
          pose proof (LibBlkMap.bmap_In _ _ _ _ HL) as HbL.
          assert (HBB : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
          assert (NEid : blk_id kk <> blk_id blk).
          { pose proof NDB as NDB'. rewrite app_assoc in NDB'.
            exact (nodup_app_neI blk_id (ac_lb F ++ LA) LBL kk blk NDB' (in_or_app _ _ _ (or_intror HkA)) HbL). }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HKB HBB NEid) as DJ. lia.
      + destruct (NEWIN a Hn) as (x & Hx & Rx).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (PREIN x Hx)) as RR. unfold rblock_range in RR.
        refine (proj1 (RP' a ltac:(lia) ltac:(right; right; exists x; split; [exact (PREIN x Hx)| lia]) _)).
        intros [(b0 & blk & Hb0 & HL & Rb)|Xh]; [| exact (NH Xh)].
        apply (pre_apartI st _ pre LA0 LBL m x blk a HP Hx
                 ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ HL)) ltac:(lia)). exact Rb.
    - rewrite ED'. exact SREP2.
    - exact TFX1.
    -  
      intros a Na. destruct (NEWIN a Na) as (x & Hx & Rx).
      split; [| split].
      + exists x. split; [exact (PREA x Hx)|]. split; [lia|].
        intros j Hj Oj. destruct (in_split x pre Hx) as (p1 & p2 & Ep).
        assert (RHx : RHEAP st ((ac_lb F ++ p1 ++ p2) ++ (x :: LA0) ++ LBL) m).
        { eapply RHEAP_perm; [exact HP|]. subst LA. rewrite Ep. repeat rewrite <- app_assoc. apply Permutation_app_head.
          apply Permutation_app_head. cbn [app]. apply Permutation_middle. }
        rewrite KitFacts.nthN_nth. apply (SLOTW m b (pws c) LA0 LBL st (ac_lb F ++ p1 ++ p2) x m LRb RHx ltac:(lia) ltac:(lia)).
        * lia.
        * rewrite <- EH, <- KitFacts.nthN_nth. exact Oj.
      + intros FS. apply (pre_apartI st _ pre LA0 LBL m x (pz, Az, tz) a HP Hx INz0 ltac:(lia)). cbn [blk_addr blk_size fst snd].
        unfold pv in *. clear - FS PVE PVT. lia.
      + intros (kk & Hk & Hrk). destruct (BLKS m d (pws c) LA LBL LRd) as (_ & LBLR).
        apply (pre_apartI st _ pre LA0 LBL m x kk a HP Hx ltac:(apply in_or_app; right; exact (lrems_incl _ _ _ _ LBLR Hk)) ltac:(lia)).
        exact Hrk.
    -  
      destruct (BLKS m d (pws c) LA LBL LRd) as (_ & LBLR).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
      assert (NLBL : List.NoDup LBL).
      { pose proof NDB as NDB'. apply NoDup_map_inv in NDB'. apply NoDup_app_remove_l in NDB'. apply NoDup_app_remove_l in NDB'. exact NDB'. }
      assert (NDI : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DINV)).
       
      assert (XSB : forall a, ZiStmtDU.X_state L ist a -> exists blk, In blk LBL /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                     /\ forall kk, In kk (LibBlkMap.lrems (SLI.inf_blks ist) (d_blocks d) LBL) -> kk <> blk).
      { intros a (b0 & blk & Hb0 & HL & Rb). exists blk. split; [exact (LibBlkMap.bmap_In _ _ _ _ HL)|]. split; [exact Rb|].
        intros kk Hk ->. exact (lrems_excl _ _ _ _ _ NDI LBLR NLBL Hb0 HL Hk). }
      intros a [Hl|[(Ha & NS & NN)|Hs]].
      + destruct Hl as (kk & Hk & Hrk). pose proof (lrems_incl _ _ _ _ LBLR Hk) as HkL.
        assert (HKB : In kk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HkL).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HKB) as RR. unfold rblock_range in RR.
        refine (proj1 (RP' a ltac:(lia) ltac:(right; right; exists kk; split; [exact HKB| exact Hrk]) _)).
        intros [Xs|Xh].
        * destruct (XSB a Xs) as (blk & HbL & Rb & NE). pose proof (NE kk Hk) as NEk.
          assert (HBB : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
          assert (NEid : blk_id kk <> blk_id blk).
          { intros E. apply NEk. exact (PA_minv.nodup_map_inj blk_id (ac_lb F ++ LA ++ LBL) kk blk NDB HKB HBB E). }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HKB HBB NEid) as DJ. lia.
        * destruct (NEWIN a (HFPH a Xh)) as (x & Hx & Rx).
          apply (pre_apartI st _ pre LA0 LBL m x kk a HP Hx ltac:(apply in_or_app; right; exact HkL) ltac:(lia)). exact Hrk.
      + destruct Ha as (kk & Hk & Hrk). pose proof (P_fr_lib.in_lib_arena _ _ Hk) as HkA.
        assert (HKB : In kk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact HkA).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HKB) as RR. unfold rblock_range in RR.
        refine (proj1 (RP' a ltac:(lia) ltac:(right; right; exists kk; split; [exact HKB| exact Hrk]) _)).
        intros [Xs|Xh]; [| exact (NN (HFPH a Xh))].
        destruct (XSB a Xs) as (blk & HbL & Rb & _).
        assert (HBB : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
        assert (NEid : blk_id kk <> blk_id blk).
        { pose proof NDB as NDB'. rewrite app_assoc in NDB'.
          exact (nodup_app_neI blk_id (ac_lb F ++ LA) LBL kk blk NDB' (in_or_app _ _ _ (or_intror HkA)) HbL). }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HKB HBB NEid) as DJ. lia.
      + unfold PDSL_STATICS in Hs.
        refine (proj1 (RP' a ltac:(lia) _ _)).
        * right; left. split; [lia|]. unfold ralloc_static.
          try unfold RLIBC; try unfold RCTX; try unfold RERRNO; try unfold RSSP_GUARD; try unfold RGOT_SSP. lia.
        * intros [Xs|Xh].
          -- destruct (XSB a Xs) as (blk & HbL & Rb & _).
             apply (PLR.rheap_not_statics st _ m blk a HP ltac:(apply in_or_app; right; apply in_or_app; right; exact HbL) Rb).
             unfold PDSL_STATICS. lia.
          -- destruct (NEWIN a (HFPH a Xh)) as (x & Hx & Rx).
             apply (PLR.rheap_not_statics st _ m x a HP (PREIN x Hx) ltac:(lia)). unfold PDSL_STATICS. lia.
    -  
      intros a b0 k Hb HL Hr.
      assert (IB : SLI.inf_blks ist' = SLI.inf_blks ist) by (destruct (gethead_istI _ _ _ _ _ _ EGH) as [->| ->]; reflexivity).
      rewrite IB in Hb. rewrite ED' in HL. cbn [d_blocks sd_h sd_t] in HL.
      destruct (BLKS m d (pws c) LA LBL LRd) as (PERM & LBLR).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
      assert (NLBL : List.NoDup LBL).
      { apply NoDup_map_inv in NDB. apply NoDup_app_remove_l in NDB. apply NoDup_app_remove_l in NDB. exact NDB. }
      assert (NDI : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DINV)).
      pose proof (LibBlkMap.bmap_In _ _ _ _ HL) as HBL.
      assert (HBLB : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HBL).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBLB) as (Q1 & Q2 & Q3 & Q4 & Q5).
      split; [| split].
      + intros (kk & Hk & Hrk). pose proof (lrems_incl _ _ _ _ LBLR Hk) as HkL.
        assert (NEk : kk <> k) by (intros ->; exact (lrems_excl _ _ _ _ _ NDI LBLR NLBL Hb HL Hk)).
        assert (NEid : blk_id kk <> blk_id k).
        { intros E. apply NEk. eapply (PA_minv.nodup_map_inj blk_id (ac_lb F ++ LA ++ LBL)); [exact NDB| | exact HBLB| exact E].
          apply in_or_app; right; apply in_or_app; right; exact HkL. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact HkL) HBLB NEid) as DJ. lia.
      + intros (kk & Hk & Hrk). pose proof (P_fr_lib.in_lib_arena _ _ Hk) as HkA.
        assert (NEid : blk_id kk <> blk_id k).
        { rewrite app_assoc in NDB. exact (nodup_app_neI blk_id (ac_lb F ++ LA) LBL kk k NDB (in_or_app _ _ _ (or_intror HkA)) HBL). }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact HkA) HBLB NEid) as DJ. lia.
      + intros HS. unfold PDSL_STATICS in HS. destruct Q5 as [Q5|Q5]; lia.
    - pose proof (ZTI m d (pws c) LA LBL LRd) as ((_ & NXh) & _).
      change (fst (DslZlibS.zt_new_head (d_t d) g)) with (DslZlibS.zt_next_hid (d_t d)). lia.
    - exact HAH.
    - exact TR1.
    - exact HC.
    - exact (hbuf_rangeI st _ m pre _ _ _ HP PREIN HBE).
    - exact (hbuf_rangeI st _ m pre _ _ _ HP PREIN HBN).
    - exact (hbuf_rangeI st _ m pre _ _ _ HP PREIN HBC).
    - exact (max_okI _ _ MXE).
    - exact (max_okI _ _ MXN).
    - exact (max_okI _ _ MXC).
    -  
      unfold wz in RP', ST'.
      rewrite unsigned_lit in RP', ST' by (pose proof ATOP_lo; unfold SU_DS_FRAME, SU_TR_FRAME, INFHDR_DEPTH_SU in *; lia).
      exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m', P.
      assert (ERC : infhdr_rc d g ist = rcv) by (unfold infhdr_rc, infhdr_call, infhdr_hid; fold hid; rewrite EGH; reflexivity).
      rewrite ERC.
       
      assert (NXA : forall a, ATOP <= a -> ~ (ZiStmtDU.X_state L ist a \/ hfpH HA' hid g a)).
      { intros a Ha [(b0 & blk & Hb0 & HL & Hr)|Xh].
        - pose proof (LibBlkMap.bmap_In _ _ _ _ HL) as HBL.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact HBL)) as (Q1 & Q2 & Q3 & Q4 & Q5).
          clear - Ha Hr Q4. lia.
        - destruct (NEWIN a (HFPH a Xh)) as (x & Hx & Rx).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (PREIN x Hx)) as (Q1 & Q2 & Q3 & Q4 & Q5).
          clear - Ha Rx Q4. lia. }
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|].
      split; [exact LFP|]. split; [exact LVP|]. split; [exact PLIB|].
      split; [unfold infhdr_hid; fold hid; exact IHL|].
      split; [unfold infhdr_hid; fold hid; pose proof (ZTI m d (pws c) LA LBL LRd) as ((_ & NXh) & _); lia|].
      pose proof (vw_h_len _ WF) as HLEN.
      assert (ENTn : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |})
        by (rewrite <- KitFacts.nthN_nth; exact ENT).
      assert (WF' : vm_wf d').
      { pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) (nth (N.to_nat slot) (d_h d) h_empty) ltac:(apply nth_In; lia)) as HN.
        rewrite ENTn in HN. cbn in HN.
        assert (FH : Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) (set_nthN slot (d_h d) e'))
          by (rewrite KitFacts.set_nthN_set_nth; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.Forall_set_nth; [exact (vw_h _ WF)| unfold e'; cbn; exact HN]).
        assert (LH : length (set_nthN slot (d_h d) e') = 16%nat) by (rewrite length_set_nthN; exact HLEN).
        rewrite ED'. destruct WF; constructor; dvcbn; try assumption. }
      split; [| split; [| split]].
      +  
        set (XL := fun a => ZiStmtDU.X_state L ist a \/ hfpH HA' hid g a).
        assert (RPW : USpPres.rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (PA_supd.lupX (ac_lo F) (ac_sp F) XL) m m').
        { eapply USpPres.rpres_weaken; [exact RP'| unfold SU_DS_FRAME in *; lia| intros b1 Hb1; exact Hb1| intros a Xa; right; exact Xa]. }
        assert (LDOM : PA_supd.libdom LA LBL XL).
        { intros a [(b0 & blk & Hb0 & HL & Hr)|Xh].
          - left. exists blk. split; [exact (LibBlkMap.bmap_In _ _ _ _ HL)| exact Hr].
          - right. destruct (NEWIN a (HFPH a Xh)) as (x & Hx & Rx). exists x. split; [exact (PREA x Hx)| exact Rx]. }
        assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
        { unfold VAT in *. eapply USpPres.rpres_rw_cells; [exact RP'| exact V| left; unfold SU_V_OFF, SU_DS_FRAME in *; lia|].
          intros a Ha. apply NXA. clear - Ha CE ALO SPD DEPTH. unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, INFHDR_DEPTH_SU in *. lia. }
        assert (STF : stk psegsUS m' (ac_lo F) (ac_sp F)).
        { pose proof (proj2 (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(unfold INFHDR_DEPTH_SU, SU_DS_FRAME in *; lia))) as STU.
          assert (STU' : stk psegsUS m' sp (ac_sp F)).
          { destruct STU as (U1 & U2 & U3). split; [exact U1|]. split; [exact U2|]. intros a Ha.
            destruct (U3 a Ha) as [W (bb & Hbb)].
            destruct (RP' a ltac:(lia) ltac:(left; lia) ltac:(apply NXA; clear - Ha CE ALO SPD DEPTH;
                                                           unfold SU_DS_FRAME, ARM_STACK_SU, INFHDR_DEPTH_SU in *; lia)) as [E W'].
            split; [exact (W' W)| exists bb; unfold mrd in *; rewrite E; exact Hbb]. }
          eapply stk_merge; [exact ST'| exact STU'| unfold INFHDR_DEPTH_SU, SU_DS_FRAME in *; lia]. }
        assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c).
        { pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                             & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & EB1 & EB2).
          unfold vm_rel. rewrite ED'. dvcbn.
          repeat match goal with |- _ /\ _ => split end; try assumption.
          rewrite KitFacts.set_nthN_set_nth. eapply hs_rel_same_pS; [exact HSR| lia| exact ENTn| reflexivity| reflexivity|].
          cbn [h_p]. intros q Hq R. apply HPS. pose proof (HPNZ _ _ Hq). lia. }
        set (d0 := sd_t d (d_t d')).
        eapply (PA_supd.minvc_close_supd P hp F d0 d' st m m' XL c c LA LBL); try eassumption; try reflexivity.
        * unfold d0. destruct WF; constructor; dvcbn; assumption.
        * unfold d0. rewrite ED'. exact SC.
        * unfold d0. rewrite ED'. exact SYS.
        * unfold d0. rewrite ED'. exact ERR'.
        * unfold d0. rewrite ED'. reflexivity.
        * unfold d0. rewrite ED'. reflexivity.
        * unfold d0. rewrite ED'. reflexivity.
        * unfold d0. rewrite ED'. reflexivity.
        * unfold d0. rewrite ED'. reflexivity.
        * 

          lazymatch goal with |- _ /\ _ => split; [| exact ASTRm] | _ => idtac end.
          intros i g0 Hi Hg0. rewrite ED' in Hg0 |- *. cbn [d_h d_steps sd_h sd_t] in Hg0 |- *.
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases (d_h d) slot i e' h_empty)
            as [E|E]; rewrite E in Hg0; [unfold e' in Hg0; cbn in Hg0; discriminate Hg0 | exact (GZ i g0 Hi Hg0)].
      +  
        pose proof DINV as [DW DL DA DH0 DB DI]. rewrite ED' in WF' |- *.
        constructor; [exact WF'| | | | |]; cbn [d_h d_live d_arena d_blocks d_alloc_n sd_h sd_t].
        * exact DL.
        * exact DA.
        * rewrite KitFacts.set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.Forall_set_nth; [exact DH0|].
          unfold e'. cbn [h_kind]. intros E. cbv in E. discriminate E.
        * rewrite KitFacts.set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.Forall_set_nth; [exact DB|]. unfold e', hbytes_ok. cbn.
          intros bs [E|E]; discriminate E.
        * exact DI.
      + eapply USpPres.rpres_rw_cells; [exact RP'| exact FRC| left; lia|].
        intros a Ha Xa. apply (NXA a); [pose proof ATOP_lo; unfold INFHDR_DEPTH_SU in DEPTH; lia| exact Xa].
      + intros a Ha HCa. pose proof ATOP_lo as AL.
        apply RP'; [exact Ha| |].
        * destruct HCa as [[H1 H2]|[HC1|[HC1 NU]]].
          -- left. unfold SU_DS_FRAME in *. lia.
          -- right; right. destruct HC1 as (b1 & Hb & Hr). exists b1. split; [apply in_or_app; left; exact Hb| exact Hr].
          -- right; left. unfold plib_wSU, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
        * intros Xa.
          assert (XB : exists blk, In blk (LA ++ LBL) /\ blk_addr blk <= a < blk_addr blk + blk_size blk).
          { destruct Xa as [(b0 & blk & Hb0 & HL & Hr)|Xh].
            - exists blk. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ HL)| exact Hr].
            - destruct (NEWIN a (HFPH a Xh)) as (x & Hx & Rx). exists x.
              split; [apply in_or_app; left; subst LA; apply in_or_app; left; exact Hx| lia]. }
          destruct XB as (blk & HBL & Hr).
          assert (HBLB : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact HBL).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBLB) as (Q1 & Q2 & Q3 & Q4 & Q5).
          destruct HCa as [[H1 H2]|[HC1|[HC1 NU]]].
          -- clear - H1 Hr Q4 CE ALO. unfold SU_DS_FRAME, ARM_STACK_SU in *. lia.
          -- destruct HC1 as (b1 & Hb1 & Hr1).
             assert (NE : blk_id b1 <> blk_id blk)
               by (exact (nodup_app_neI blk_id (ac_lb F) (LA ++ LBL) b1 blk (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb1 HBL)).
             pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb1) HBLB NE) as DJ.
             lia.
          -- unfold GLOBALS_TOP, PRELRO_LO in *. clear - HC1 Hr Q5. destruct Q5 as [Q5|Q5]; lia.
  Qed.
End IHdrProof.
