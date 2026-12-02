(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocTree. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.                                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.                                                                         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.                                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.                                                                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.                                                                         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.                                                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU.                                                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.                                                                        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsCFrame.                                                                                                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.             
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation mem := (word -> option byte).

                                                                           
                                                                                                
                                                                           
                                                                                                                            
                                                                
Notation lbl_rel := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (only parsing).
Notation bmap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (only parsing).

Lemma lbl_rel_nil_inv LBL : lbl_rel [] LBL -> LBL = [].
Proof. destruct LBL; cbn; [reflexivity| intros []]. Qed.
Lemma lbl_rel_length : forall bl LBL, lbl_rel bl LBL -> length LBL = length bl.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|blk LBL] H; cbn in H |- *; try reflexivity; try contradiction.
  f_equal. apply IH. tauto.
Qed.
Lemma bmap_In : forall bl LBL b blk, bmap bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (b' =? b)%N; [injection H as ->; left; reflexivity| right; eapply IH; exact H].
Qed.
Lemma lbl_rel_app : forall a A b B, lbl_rel a A -> lbl_rel b B -> lbl_rel (a ++ b) (A ++ B).
Proof.
  induction a as [|[i [p n]] a IH]; intros [|blk A] b B Ha Hb; cbn in Ha |- *; try contradiction; [exact Hb|].
  destruct Ha as (E1 & E2 & Ha). repeat split; auto.
Qed.
                                                     
Lemma bmap_app_new : forall nb NL bl LBL b, lbl_rel nb NL -> ~ In b (map fst nb) -> bmap (nb ++ bl) (NL ++ LBL) b = bmap bl LBL b.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] bl LBL b Hr Hn; cbn in Hr |- *; try contradiction; [reflexivity|].
  destruct (N.eqb_spec i b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  apply IH; [tauto| intros Hin; apply Hn; right; exact Hin].
Qed.
                                                                         
                                                   
Notation lrem := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrem (only parsing).
Notation brem := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brem (only parsing).
Lemma blk_remove_notin : forall b (bl : list (N * (bptr * Z))), blk_lookup b bl = None -> blk_remove b bl = bl.
Proof.
  induction bl as [|[b' pq] bl IH]; cbn; intros H; [reflexivity|].
  destruct (b' =? b)%N; [discriminate H| rewrite IH; [reflexivity| exact H]].
Qed.
Lemma brem_remove : forall b (bl : list (N * (bptr * Z))), brem b bl = blk_remove b bl.
Proof. intros b bl. unfold brem. destruct (blk_lookup b bl) eqn:E; [reflexivity| symmetry; apply blk_remove_notin; exact E]. Qed.
Lemma lbl_rel_rem : forall b (bl : list (N * (bptr * Z))) LBL, lbl_rel bl LBL -> lbl_rel (blk_remove b bl) (lrem b bl LBL).
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] Hr; cbn in Hr |- *; try contradiction; [exact I|].
  destruct (i =? b)%N; [tauto| cbn; repeat split; try tauto]. apply IH. tauto.
Qed.
Lemma bmap_rem : forall b (bl : list (N * (bptr * Z))) LBL x, List.NoDup (map fst bl) -> x <> b -> lbl_rel bl LBL ->
  bmap (blk_remove b bl) (lrem b bl LBL) x = bmap bl LBL x.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] x ND NE Hr; cbn in Hr |- *; try contradiction; [reflexivity|].
  inversion ND as [|i0 l0 NI ND']; subst.
  destruct (N.eqb_spec i b) as [->|NEb].
  - cbn. destruct (N.eqb_spec b x) as [->|_]; [exfalso; exact (NE eq_refl)| reflexivity].
  - cbn. destruct (i =? x)%N; [reflexivity|]. apply IH; [exact ND'| exact NE| tauto].
Qed.
Lemma lrem_perm : forall b bl LBL blk, lbl_rel bl LBL -> bmap bl LBL b = Some blk -> Permutation (blk :: lrem b bl LBL) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] blk Hr Hm; cbn in Hr, Hm |- *; try contradiction; try discriminate Hm.
  destruct (i =? b)%N; [injection Hm as ->; apply Permutation_refl|].
  etransitivity; [apply perm_swap|]. apply perm_skip. apply IH; [tauto| exact Hm].
Qed.
Lemma lrem_none : forall b bl LBL, lbl_rel bl LBL -> bmap bl LBL b = None -> lrem b bl LBL = LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] Hr Hm; cbn in Hr, Hm |- *; try contradiction; try reflexivity.
  destruct (i =? b)%N; [discriminate Hm|]. f_equal. apply IH; [tauto| exact Hm].
Qed.
                                                                                          
                                                     
Notation lrems := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (only parsing).
Notation brems := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems (only parsing).
Notation brems_rapply := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.brems_rapply (only parsing).                                   
Lemma lrem_brem_rel : forall b bl LBL, lbl_rel bl LBL -> lbl_rel (brem b bl) (lrem b bl LBL).
Proof. intros b bl LBL Hr. rewrite brem_remove. apply lbl_rel_rem. exact Hr. Qed.
Lemma lbl_rel_rems : forall F bl LBL, lbl_rel bl LBL -> lbl_rel (brems F bl) (lrems F bl LBL).
Proof. induction F as [|b F IH]; intros bl LBL Hr; cbn; [exact Hr|]. apply IH. apply lrem_brem_rel. exact Hr. Qed.
Lemma NoDup_brem : forall b (bl : list (N * (bptr * Z))), List.NoDup (map fst bl) -> List.NoDup (map fst (brem b bl)).
Proof.
  intros b bl ND. rewrite brem_remove. revert ND. induction bl as [|[i pq] bl IH]; cbn; intros ND; [constructor|].
  inversion ND as [|i0 l0 NI ND']; subst. destruct (i =? b)%N; [exact ND'|]. cbn. constructor; [| apply IH; exact ND'].
  intros Hin. apply NI. clear -Hin. induction bl as [|[i' pq'] bl IH]; cbn in *; [exact Hin|].
  destruct (i' =? b)%N; [right; exact Hin| destruct Hin as [Hin|Hin]; [left; exact Hin| right; apply IH; exact Hin]].
Qed.
Lemma bmap_rems : forall F bl LBL x, List.NoDup (map fst bl) -> ~ In x F -> lbl_rel bl LBL ->
  bmap (brems F bl) (lrems F bl LBL) x = bmap bl LBL x.
Proof.
  induction F as [|b F IH]; intros bl LBL x ND NI Hr; cbn; [reflexivity|].
  rewrite IH; [| apply NoDup_brem; exact ND| intros Hin; apply NI; right; exact Hin| apply lrem_brem_rel; exact Hr].
  rewrite brem_remove. apply bmap_rem; [exact ND| intros ->; apply NI; left; reflexivity| exact Hr].
Qed.

                                                                           
                                               
                                                                           
                                         
Notation hpP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP (only parsing).
Lemma hpP_none pv : hpP None pv <-> pv = 0.  Proof. cbn. tauto. Qed.

                                                                                                                      
                                                                                                   
Notation kind_of := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.kind_of (only parsing).
Notation fp_blks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks (only parsing).
Notation fp_strm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm (only parsing).
Definition ihdr_range (a : Z) : Prop := PDSL_STATICS + 40 <= a < PDSL_STATICS + 88.                                                       

                                                                                                                
Lemma bytes_at_agree : forall segs (m m' : mem) a bs, bytes_at segs m a bs ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> m' (wa x) = m (wa x)) -> bytes_at segs m' a bs.
Proof.
  intros segs m m' a bs (H0 & H1 & H) AG. split; [exact H0| split; [exact H1|]]. intros i Hi.
  rewrite <- (H i Hi). unfold mrd. rewrite (AG (a + Z.of_nat i)) by lia. reflexivity.
Qed.
Lemma rw_cells_agree : forall segs (m m' : mem) A cs, rw_cells segs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) -> rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[WF BY] (W0 & W1 & W)] AG. split; [split; [exact WF|]|].
  - eapply bytes_at_agree; [exact BY|]. intros x Hx. apply AG. rewrite (cells_bytes_length cs WF) in Hx. exact Hx.
  - split; [exact W0| split; [exact W1|]]. intros i Hi. unfold wview. rewrite (AG (A + i)) by lia. apply (W i Hi).
Qed.
Lemma length_to_bytes l : length (to_bytes l) = length l.
Proof. unfold to_bytes. apply length_map. Qed.

                                                                          
Lemma nodup_app_disj {A} (l1 l2 : list A) x : List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; cbn; intros ND H1 H2; [exact H1|].
  inversion ND as [|y0 l0 NI ND']; subst. destruct H1 as [->|H1]; [apply NI; apply in_app_iff; right; exact H2| exact (IH ND' H1 H2)].
Qed.
Lemma nodup_app_l {A} (l1 l2 : list A) : List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof. induction l1 as [|y l1 IH]; cbn; intros ND; [exact ND|]. inversion ND; subst. apply IH. assumption. Qed.
Lemma slots_disjoint : forall (h : list (handle zobj)) i j b, List.NoDup (slots_blks h) -> i <> j -> (i < length h)%nat -> (j < length h)%nat ->
  In b (obj_blks (h_p (nth i h h_empty))) -> In b (obj_blks (h_p (nth j h h_empty))) -> False.
Proof.
  induction h as [|e h IH]; intros i j b ND NE Hi Hj Hbi Hbj; cbn [length] in Hi, Hj; [lia|].
  unfold slots_blks in ND. cbn [flat_map] in ND. fold (slots_blks h) in ND.
  assert (SUB : forall k, (k < length h)%nat -> forall x, In x (obj_blks (h_p (nth k h h_empty))) -> In x (slots_blks h)).
  { intros k Hk x Hx. unfold slots_blks. apply in_flat_map. exists (nth k h h_empty). split; [apply nth_In; exact Hk| exact Hx]. }
  destruct i as [|i], j as [|j]; cbn [nth] in Hbi, Hbj; [lia| | |].
  - exact (nodup_app_disj _ _ b ND Hbi (SUB j ltac:(lia) b Hbj)).
  - exact (nodup_app_disj _ _ b ND Hbj (SUB i ltac:(lia) b Hbi)).
  - exact (IH i j b (nodup_app_l _ _ ND) ltac:(lia) ltac:(lia) ltac:(lia) Hbi Hbj).
Qed.

                                                                           
                                                                                                                                
                                                                                                                       
                                                                           
Section Laws.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.
                                                                                                                                      
                                                                                    
  Record lib_lawsP : Prop := mkLibLawsP {
    ll_frame : LR_FRAME_lawSU librep;  ll_frame_s : LR_FRAME_S_lawSU librep;  ll_vm : LR_VM_lawSU librep;  ll_clear : LR_CLEAR_lawSU librep;
    ll_arena : LR_ARENA_lawSU librep;  ll_begin : LR_BEGIN_lawSU librep;  ll_empty : LR_EMPTY_lawSU librep;
    ll_statics : LR_STATICS_lawSU librep;  ll_fa_ready : LR_FA_READY_lawSU librep;  ll_bytes : LR_BYTES_lawSU librep;
    ll_kinds : LR_KINDS_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp;
    ll_hp_none : LR_HP_NONE_lawSU hp;  ll_hp_some : LR_HP_SOME_lawSU hp;  ll_hp_nz : LR_HP_NZ_lawSU hp;
    ll_zstrm : LR_ZSTRM_lawSU librep
  }.
                                                       
  Section Mk.                                                    
    Variable zstepS : N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj Z.
    Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zkill_gz : GzStateS.gzst -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
    Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
    Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
    Variable zser_fd : zt -> Z -> list Z.
                                                                                                                                           
    Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
    Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
    Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
    Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
    Variable hfp : zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
    #[local] Abbreviation AST := (@arm_stmtSUxB rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).
    #[local] Abbreviation SST := (@ser_stmtSU rc librep hp).                                  
                                                                                                                            
    Theorem arm_machSU_ofL : lib_lawsP ->
      (forall k, (k < 59)%N -> k <> 27%N -> AST k) ->
      SST K_DEF (ser_def_streamfSU zser_def) -> SST K_INF (ser_inf_streamfSU zser_inf) ->
      SST K_RAW ser_bytes_streamfSU -> SST K_ZBUF ser_bytes_streamfSU ->
      SST K_GZ (ser_gz_streamfSU zser_gz) -> SST K_FD (ser_fd_streamfSU zser_fd) ->
      LR_SER_NOWIN13_lawSU librep ->
                                                                                            
      LR_REFILE_GZ_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep ->
      LR_REFILE_DEF_lawSU librep srep_def -> LR_REFILE_INF_lawSU librep srep_inf ->
      LR_SLOT_DEF_lawSU librep srep_def -> LR_SLOT_INF_lawSU librep srep_inf trep tfp hfp ->
      LR_SLOT_DEFHDR_lawSU librep srep_def trep tfp -> LR_SLOT_INFHDR_lawSU librep srep_inf trep tfp ->
      LR_ZTINV_lawSU librep -> LR_BLKS_lawSU librep -> LR_DROP_GZ_lawSU librep ->
      @arm_machSU rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC
        librep hp srep_def srep_inf trep tfp hfp.
    Proof using . intros LL. destruct LL. intros. constructor; assumption. Qed.                                       
  End Mk.
End Laws.

                                                                                                                           
                                                  
Notation slot_words_apart := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.slot_words_apart (only parsing).                 
                                                                                                                     
Lemma words_apart_set : forall (h : list (handle zobj)) ps i e pv, slot_words_apart h ps -> length h = 16%nat -> length ps = 16%nat ->
  (h_p e <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j h h_empty) <> None -> nth j ps 0 <> pv) ->
  slot_words_apart (set_nth i h e) (set_nth i ps pv).
Proof.
  intros h ps i e pv DW Lh Lp NEW j1 j2 H1 H2 NE O1 O2 FD.                                                  
  destruct (Nat.eq_dec j1 i) as [->|N1]; destruct (Nat.eq_dec j2 i) as [->|N2].
  - exfalso. exact (NE eq_refl).
  - rewrite (nth_set_nth_same h i e) in O1 by lia. rewrite (nth_set_nth_other h i j2) in O2 by exact N2.
    rewrite (nth_set_nth_same ps i pv) by lia. rewrite (nth_set_nth_other ps i j2) by exact N2.
    intros E. exact (NEW O1 j2 H2 N2 O2 (eq_sym E)).
  - rewrite (nth_set_nth_same h i e) in O2 by lia. rewrite (nth_set_nth_other h i j1) in O1 by exact N1.
    rewrite (nth_set_nth_same ps i pv) by lia. rewrite (nth_set_nth_other ps i j1) by exact N1.
    exact (NEW O2 j1 H1 N1 O1).
  - rewrite (nth_set_nth_other h i j1) in O1 by exact N1. rewrite (nth_set_nth_other h i j2) in O2 by exact N2.
    rewrite (nth_set_nth_other h i j1) in FD by exact N1. rewrite (nth_set_nth_other h i j2) in FD by exact N2.
    rewrite (nth_set_nth_other ps i j1) by exact N1. rewrite (nth_set_nth_other ps i j2) by exact N2.
    exact (DW j1 j2 H1 H2 NE O1 O2 FD).
Qed.
Lemma words_apart_set_wk : forall (h : list (handle zobj)) ps i e pv, slot_words_apart h ps -> length h = 16%nat -> length ps = 16%nat ->
  (h_p e <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j h h_empty) <> None ->
     ~ ((exists fd, h_p e = Some (ZO_fd fd)) /\ (exists fd, h_p (nth j h h_empty) = Some (ZO_fd fd))) -> nth j ps 0 <> pv) ->
  slot_words_apart (set_nth i h e) (set_nth i ps pv).
Proof.
  intros h ps i e pv DW Lh Lp NEW j1 j2 H1 H2 NE O1 O2 FD.
  destruct (Nat.eq_dec j1 i) as [->|N1]; destruct (Nat.eq_dec j2 i) as [->|N2].
  - exfalso. exact (NE eq_refl).
  - rewrite (nth_set_nth_same h i e) in O1, FD by lia. rewrite (nth_set_nth_other h i j2) in O2, FD by exact N2.
    rewrite (nth_set_nth_same ps i pv) by lia. rewrite (nth_set_nth_other ps i j2) by exact N2.
    intros E. exact (NEW O1 j2 H2 N2 O2 FD (eq_sym E)).
  - rewrite (nth_set_nth_same h i e) in O2, FD by lia. rewrite (nth_set_nth_other h i j1) in O1, FD by exact N1.
    rewrite (nth_set_nth_same ps i pv) by lia. rewrite (nth_set_nth_other ps i j1) by exact N1.
    exact (NEW O2 j1 H1 N1 O1 (fun C => FD (conj (proj2 C) (proj1 C)))).
  - rewrite (nth_set_nth_other h i j1) in O1, FD by exact N1. rewrite (nth_set_nth_other h i j2) in O2, FD by exact N2.
    rewrite (nth_set_nth_other ps i j1) by exact N1. rewrite (nth_set_nth_other ps i j2) by exact N2.
    exact (DW j1 j2 H1 H2 NE O1 O2 FD).
Qed.
                                 
Lemma words_apart_clear : forall (h : list (handle zobj)) ps i, slot_words_apart h ps -> length h = 16%nat -> length ps = 16%nat ->
  slot_words_apart (set_nth i h h_empty) (set_nth i ps 0).
Proof. intros h ps i DW Lh Lp. apply words_apart_set; [exact DW| exact Lh| exact Lp|]. intros H. exfalso. apply H. reflexivity. Qed.

                                                                                                                                                                     
                                                                                                                         
                                                                                                                         
                                                                                                                   
            
                                                                                                                   
                                                                                                    
Notation zt_slot_ok := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.zt_slot_ok (only parsing).                 
Lemma zt_slot_ok_empty t : zt_slot_ok t h_empty.
Proof. exact I. Qed.
                                                                                                                    
                                         
Notation zt_obj_ok := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.zt_obj_ok (only parsing).                 
Lemma zt_obj_slot : forall t o e, zt_obj_ok t o (h_n e) -> h_p e = Some o -> zt_slot_ok t e.
Proof. intros t o e H E. unfold zt_obj_ok, zt_slot_ok in *. cbn [h_p h_n] in H. rewrite E. exact H. Qed.
                                                                                                                   
                                                                    
Lemma zt_slot_ok_def_keep : forall t e e' z ds z' ds', zt_slot_ok t e -> h_p e = Some (ZO_def z ds) ->
  h_p e' = Some (ZO_def z' ds') -> ds_gzhead ds' = ds_gzhead ds ->
  (ZtInvU.def_hdr_ok t (h_n e) ds -> ZtInvU.def_hdr_ok t (h_n e') ds') ->
  zt_slot_ok t e'.
Proof.
  intros t e e' z ds z' ds' OK E E' G D. unfold zt_slot_ok in *. rewrite E in OK. rewrite E'.
  destruct OK as (OK & H). split; [rewrite G; exact OK | exact (D H)].
Qed.
                                                                                                                
Lemma zt_slot_ok_def_keep0 : forall t e e' z ds z' ds', zt_slot_ok t e -> h_p e = Some (ZO_def z ds) ->
  h_p e' = Some (ZO_def z' ds') -> ds_gzhead ds' = ds_gzhead ds \/ ds_gzhead ds' = 0 ->
  (ZtInvU.def_hdr_ok t (h_n e) ds -> ZtInvU.def_hdr_ok t (h_n e') ds') ->
  zt_slot_ok t e'.
Proof.
  intros t e e' z ds z' ds' OK E E' G D. unfold zt_slot_ok in *. rewrite E in OK. rewrite E'.
  destruct OK as (OK & H). split; [destruct G as [G|G]; rewrite G; [exact OK| left; reflexivity] | exact (D H)].
Qed.
                                                           
Lemma zt_slot_ok_defhdr : forall t e z ds, zt_slot_ok t e -> h_p e = Some (ZO_def z ds) -> ZtInvU.def_hdr_ok t (h_n e) ds.
Proof. intros t e z ds OK E. unfold zt_slot_ok in OK. rewrite E in OK. exact (proj2 OK). Qed.
                                                                                                                           
Lemma zt_slot_ok_inf_keep : forall t e e' z st z' st', zt_slot_ok t e -> h_p e = Some (ZO_inf z st) ->
  h_p e' = Some (ZO_inf z' st') -> is_head st' = is_head st \/ is_head st' = 0 ->
  (InflateCarDef.CAR st -> InflateCarDef.CAR st') ->                                                                      
  (InflateCarReq.CARq st -> InflateCarReq.CARq st') ->                                                                      
  (InflateCarReq.CARw st -> InflateCarReq.CARw st') ->                                                      
  zt_slot_ok t e'.
Proof.
  intros t e e' z st z' st' OK E E' G CS QS WS. unfold zt_slot_ok in *. rewrite E in OK. rewrite E'.
  destruct OK as (OK & C & Q & W). split; [| exact (conj (CS C) (conj (QS Q) (WS W)))].
  destruct G as [G|G]; rewrite G; [exact OK| left; reflexivity].
Qed.
                                              
Lemma zt_slot_ok_car : forall t e z st, zt_slot_ok t e -> h_p e = Some (ZO_inf z st) -> InflateCarDef.CAR st.
Proof. intros t e z st OK E. unfold zt_slot_ok in OK. rewrite E in OK. exact (proj1 (proj2 OK)). Qed.
                                                                                                                       
Lemma zt_slot_ok_carq : forall t e z st, zt_slot_ok t e -> h_p e = Some (ZO_inf z st) -> InflateCarReq.CARq st.
Proof. intros t e z st OK E. unfold zt_slot_ok in OK. rewrite E in OK. exact (proj1 (proj2 (proj2 OK))). Qed.
Lemma zt_slot_ok_carw : forall t e z st, zt_slot_ok t e -> h_p e = Some (ZO_inf z st) -> InflateCarReq.CARw st.
Proof. intros t e z st OK E. unfold zt_slot_ok in OK. rewrite E in OK. exact (proj2 (proj2 (proj2 OK))). Qed.
Lemma in_set_nth_inv {A} : forall (l : list A) i v x, In x (set_nth i l v) -> x = v \/ In x l.
Proof.
  induction l as [|y l IH]; intros [|i] v x H; cbn in H; [destruct H| destruct H| |].
  - destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH i v x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
                                                        
Ltac zi_unfold := unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS,
  ZtInvU.IHDR_VIEW, ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP, ZtInvU.GZ_SLOT_MODE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE in *.
Lemma ztinv_ext : forall (d d' : DS), d_h d' = d_h d -> d_t d' = d_t d -> ZtInvU.ztinv d -> ZtInvU.ztinv d'.
Proof. intros d d' Eh Et H. zi_unfold. rewrite Eh, Et. exact H. Qed.
                                                                                  
Lemma zi_view_head : forall (t : zt), (forall id b, In (id, b) (zt_ibufs t) -> In id (map fst (zt_heads t))) ->
  forall x, In x (map fst (zt_ibufs t)) -> In x (map fst (zt_heads t)).
Proof. intros t IB x Hx. apply in_map_iff in Hx. destruct Hx as ([k v] & Ek & Hk). cbn [fst] in Ek. subst k. exact (IB x v Hk). Qed.
Lemma zi_head_pos : forall (t : zt), Forall (fun e : Z * GzHeader.gz_header => 0 < fst e < zt_next_hid t) (zt_heads t) ->
  forall x, In x (map fst (zt_heads t)) -> 0 < x.
Proof. intros t HF x Hx. apply in_map_iff in Hx. destruct Hx as (e & <- & He). exact (proj1 (proj1 (Forall_forall _ _) HF e He)). Qed.
                                                                                                              
Lemma ztinv_set : forall (d : DS) i e, ZtInvU.ztinv d -> zt_slot_ok (d_t d) e -> ZtInvU.ztinv (sd_h d (set_nth i (d_h d) e)).
Proof.
  intros d i e H OK. pose proof H as ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH & GZ & ER). zi_unfold.
  cbn [sd_h d_h d_t].
  assert (NZ : ~ In 0 (map fst (zt_ibufs (d_t d)))).
  { intros C. pose proof (zi_head_pos _ HF 0 (zi_view_head _ IB 0 C)). lia. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.zt_slot_ok_gz _ _ OK) as OKG.                                     
  unfold zt_slot_ok in OK.
  split; [split; [exact HF| exact N1]|]. split; [exact IB|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [split| split; [| split; [exact WB| split]]]]]]]].
  - intros e0 z ds Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (DG e0 z ds Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(Gin & GN & _)] & _); [left; exact G0| right; split; [exact Gin| exact GN]].
  - intros e0 z st Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (IH e0 z st Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(Gv & _)] & _); [left; exact G0| right; exact (zi_view_head _ IB _ Gv)].
  - intros e0 z st Hin Hp NZ0. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (FT e0 z st Hin' Hp NZ0)].
    rewrite Hp in OK. destruct OK as ([G0|(_ & GF)] & _); [contradiction| exact GF].
  - intros e0 z ds Hin Hp NZ0. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (XL e0 z ds Hin' Hp NZ0)].
    rewrite Hp in OK. destruct OK as ([G0|(_ & _ & GX & _)] & _); [contradiction| exact GX].
  - intros e0 z ds Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (RD e0 z ds Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(_ & _ & _ & GV)] & _); [rewrite G0; exact NZ| exact GV].
  - intros e0 z st Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (RI e0 z st Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(Gv & _)] & _); [left; exact G0| right; exact Gv].
  -                                                             
    intros e0 z st Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (IC e0 z st Hin' Hp)].
    rewrite Hp in OK. exact (proj2 OK).
  -                                                                  
    intros e0 z ds Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (DH e0 z ds Hin' Hp)].
    rewrite Hp in OK. exact (proj2 OK).
  - split; [exact (ZtInvGzU.GZ_SLOT_MODE_set d i e GZ OKG)| exact ER].
Qed.
Lemma ztinv_clear : forall (d : DS) i, ZtInvU.ztinv d -> ZtInvU.ztinv (sd_h d (set_nth i (d_h d) h_empty)).
Proof. intros d i H. apply ztinv_set; [exact H| exact I]. Qed.
                                                        
Lemma ztinv_slot : forall (d : DS) i, ZtInvU.ztinv d -> (i < length (d_h d))%nat -> zt_slot_ok (d_t d) (nth i (d_h d) h_empty).
Proof.
  intros d i H Hi. pose proof H as (_ & _ & DG & IH & _ & FT & XL & (RD & RI) & IC & WB & DH & GZ & _).
  pose proof (nth_In (d_h d) h_empty Hi) as IN. unfold zt_slot_ok.
  destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:E; try exact I.                    
  - split; [| exact (DH _ z ds IN E)].                                     
    destruct (DG _ z ds IN E) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [exact Gin|]. split; [exact GN|]. split; [| exact (RD _ z ds IN E)].
    apply (XL _ z ds IN E). intros G0. rewrite G0 in Gin. pose proof H as ((HF & _) & IB & _).
    pose proof (zi_head_pos _ HF 0 Gin). lia.
  - split; [| exact (IC _ z st IN E)].                                
    destruct (RI _ z st IN E) as [G0|Gv]; [left; exact G0| right]. split; [exact Gv|].
    apply (FT _ z st IN E). intros G0. rewrite G0 in Gv. pose proof H as ((HF & _) & IB & _).
    pose proof (zi_head_pos _ HF 0 (zi_view_head _ IB 0 Gv)). lia.
  - exact (ZtInvGzU.GZ_SLOT_MODE_in d _ GZ IN g E).           
Qed.
                                                                                                                      
                             
Lemma ztinv_begun : forall (d : DS), Forall (fun e => e = h_empty) (d_h d) -> zt_heads (d_t d) = [] -> zt_ibufs (d_t d) = [] ->
  zt_ihdr (d_t d) = 0 -> 1 <= zt_next_hid (d_t d) -> zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d -> ZtInvU.ztinv d.
Proof.
  intros d HE H0 I0 Z0 N1 HW ER. pose proof (ZtInvGzU.GZ_SLOT_MODE_begun d HE) as GZ. zi_unfold.    rewrite H0, I0, Z0. rewrite Forall_forall in HE.
  assert (NS : forall e (P : Prop), In e (d_h d) -> h_p e <> None -> P).
  { intros e P Hin Hp. rewrite (HE e Hin) in Hp. exfalso. apply Hp. reflexivity. }
  split; [split; [constructor| exact N1]|]. split; [intros id b []|].
  split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [intros C; exfalso; apply C; reflexivity|].
  split; [intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|]|].
  - intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate)).
  - split; [intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].                            
    split.
    + rewrite HW. split; [apply ZIface.arr_len_make| intros j; rewrite ZIface.arr_get_make; lia].
    + split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))| split; [exact GZ| exact ER]].
Qed.
                                                                                                                          
Lemma zi_hd_update_ids : forall l id h x, In x (map fst (hd_update l id h)) -> x = id \/ In x (map fst l).
Proof.
  induction l as [|[i g] l IH]; intros id h x H; cbn [hd_update map fst In] in *.
  - destruct H as [<-|[]]; left; reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In] in H.
    + destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
    + destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH id h x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Lemma zi_hd_update_ids_in : forall l id h x, In x (map fst l) -> In x (map fst (hd_update l id h)).
Proof.
  induction l as [|[i g] l IH]; intros id h x H; cbn [hd_update map fst In] in *; [destruct H|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In]; destruct H as [E|H]; auto.
Qed.
Lemma zi_hd_lookup_other : forall l id h x, x <> id -> hd_lookup (hd_update l id h) x = hd_lookup l x.
Proof.
  induction l as [|[i g] l IH]; intros id h x NE; cbn [hd_update hd_lookup].
  - destruct (Z.eqb_spec id x) as [E|_]; [congruence| reflexivity].
  - destruct (Z.eqb_spec i id) as [->|NE2]; cbn [hd_lookup].
    + destruct (Z.eqb_spec id x) as [E|_]; [congruence| reflexivity].
    + destruct (Z.eqb_spec i x); [reflexivity| apply IH; exact NE].
Qed.
Lemma ztinv_new_head : forall (d : DS) g, ZtInvU.ztinv d -> ZtInvU.ztinv (sd_t d (snd (zt_new_head (d_t d) g))).
Proof.
  intros d g H. pose proof H as ((HF & N1) & IB & DG & IH & IV & FT & XL & RD & RI & WB & DH & GZ & ER).
  assert (BEL : forall x, In x (map fst (zt_heads (d_t d))) -> 0 < x < zt_next_hid (d_t d)).
  { intros x Hx. apply in_map_iff in Hx. destruct Hx as (e & <- & He). exact (proj1 (Forall_forall _ _) HF e He). }
  zi_unfold.
  cbn [sd_t d_t d_h zt_new_head snd zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [split; [| lia]|].
  { apply Forall_forall. intros e He. assert (Hx : In (fst e) (map fst (hd_update (zt_heads (d_t d)) (zt_next_hid (d_t d)) g)))
      by (apply in_map; exact He).
    destruct (zi_hd_update_ids _ _ _ _ Hx) as [E|E]; [rewrite E; lia| specialize (BEL _ E); lia]. }
  split; [intros id b Hb; apply zi_hd_update_ids_in; exact (IB id b Hb)|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [exact RD| split; [exact RI| split; [exact WB| split; [| split; [exact (ZtInvGzU.GZ_SLOT_MODE_h d _ eq_refl GZ)| exact ER]]]]]]]]]].
  5: {
       intros e z ds Hin Hp. pose proof (DH e z ds Hin Hp) as D.
       assert (NE : ds_gzhead ds <> zt_next_hid (d_t d))
         by (destruct (DG e z ds Hin Hp) as [G0|[Gin _]]; [rewrite G0; lia| specialize (BEL _ Gin); lia]).
       unfold ZtInvU.def_hdr_ok in *. cbn [zt_heads]. rewrite zi_hd_lookup_other by exact NE. exact D. }
  - intros e z ds Hin Hp. destruct (DG e z ds Hin Hp) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [apply zi_hd_update_ids_in; exact Gin|].
    rewrite zi_hd_lookup_other by (specialize (BEL _ Gin); lia). exact GN.
  - intros e z st Hin Hp. destruct (IH e z st Hin Hp) as [G0|Gin]; [left; exact G0| right]. apply zi_hd_update_ids_in. exact Gin.
  - intros e z st Hin Hp NZ. destruct (IH e z st Hin Hp) as [G0|Gin]; [contradiction|].
    rewrite zi_hd_lookup_other by (specialize (BEL _ Gin); lia). exact (FT e z st Hin Hp NZ).
  - intros e z ds Hin Hp NZ. destruct (DG e z ds Hin Hp) as [G0|[Gin _]]; [contradiction|].
    rewrite zi_hd_lookup_other by (specialize (BEL _ Gin); lia). exact (XL e z ds Hin Hp NZ).
Qed.
                                                                  
Lemma zi_ib_update_in : forall l id b k v, In (k, v) (ib_update l id b) -> (k = id /\ v = b) \/ In (k, v) l.
Proof.
  induction l as [|[i x] l IH]; intros id b k v H; cbn [ib_update In] in *.
  - destruct H as [E|[]]. injection E as -> ->. left. split; reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [In] in H.
    + destruct H as [E|H]; [injection E as -> ->; left; split; reflexivity| right; right; exact H].
    + destruct H as [E|H]; [right; left; exact E|]. destruct (IH id b k v H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Lemma zi_ib_update_keys_in : forall l id b x, In x (map fst l) -> In x (map fst (ib_update l id b)).
Proof.
  induction l as [|[i y] l IH]; intros id b x H; cbn [ib_update map fst In] in *; [destruct H|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In]; destruct H as [E|H]; auto.
Qed.
Lemma zi_ib_update_key : forall l id b, In id (map fst (ib_update l id b)).
Proof.
  induction l as [|[i x] l IH]; intros id b; cbn [ib_update map fst In]; [left; reflexivity|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In]; [left; reflexivity| right; apply IH].
Qed.
Lemma zi_ib_update_keys_inv : forall l id b x, In x (map fst (ib_update l id b)) -> x = id \/ In x (map fst l).
Proof.
  intros l id b x Hx. apply in_map_iff in Hx. destruct Hx as ([k v] & Ek & Hk). cbn [fst] in Ek. subst k.
  destruct (zi_ib_update_in _ _ _ _ _ Hk) as [(-> & _)|Hk']; [left; reflexivity| right; apply in_map_iff; exists (x, v); split; [reflexivity| exact Hk']].
Qed.
                                                                                                                             
Lemma ztinv_set_ihdr : forall (d : DS) id, ZtInvU.ztinv d -> (id <> 0 -> In id (map fst (zt_ibufs (d_t d)))) ->
  ZtInvU.ztinv (sd_t d (zt_set_ihdr (d_t d) id)).
Proof.
  intros d id (HF & IB & DG & IH & IV & FT & XL & RD & RI & WB) HV. zi_unfold.
  cbn [sd_t d_t d_h zt_set_ihdr zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [exact HF|]. split; [exact IB|]. split; [exact DG|]. split; [exact IH|]. split; [exact HV|].
  split; [exact FT|]. split; [exact XL|]. split; [exact RD| split; [exact RI| exact WB]].
Qed.
                                                                                                                     
                                                                                              
Lemma ztinv_set_win : forall (d : DS) w, ZtInvU.ztinv d -> arr_len w = Z.of_N SC_WIN -> (forall j, 0 <= arr_get w j < 256) ->
  ZtInvU.ztinv (sd_t d (zt_set_win (d_t d) w)).
Proof.
  intros d w (HF & IB & DG & IH & IV & FT & XL & HR & IC & _ & DH) WL WG. zi_unfold.
  cbn [sd_t d_t d_h zt_set_win zt_heads zt_ibufs zt_ihdr zt_next_hid zt_win].
  split; [exact HF|]. split; [exact IB|]. split; [exact DG|]. split; [exact IH|]. split; [exact IV|].
  split; [exact FT|]. split; [exact XL|]. split; [exact HR|].
  split; [exact IC| split; [split; [exact WL| exact WG]| exact DH]].                                            
Qed.
                                                                                                           
Lemma ztinv_ibuf_put : forall (d : DS) id b, ZtInvU.ztinv d -> In id (map fst (zt_heads (d_t d))) ->
  (forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id) ->
  ZtInvU.ztinv (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))).
Proof.
  intros d id b (HF & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB) Hid ND. zi_unfold.
  cbn [sd_t d_t d_h zt_set_ibufs zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [exact HF|]. split.
  - intros k v Hk. destruct (zi_ib_update_in _ _ _ _ _ Hk) as [(-> & _)|Hk']; [exact Hid| exact (IB k v Hk')].
  - split; [exact DG|]. split; [exact IH|]. split; [intros Hn; apply zi_ib_update_keys_in; exact (IV Hn)|].
    split; [exact FT|]. split; [exact XL|]. split; [split| split; [| exact WB]].
    + intros e z ds Hin Hp C. destruct (zi_ib_update_keys_inv _ _ _ _ C) as [E|C']; [exact (ND e z ds Hin Hp E)| exact (RD e z ds Hin Hp C')].
    + intros e z st Hin Hp. destruct (RI e z st Hin Hp) as [G0|Gv]; [left; exact G0| right; apply zi_ib_update_keys_in; exact Gv].
    + exact IC.                                            
Qed.
Lemma zi_hd_lookup_same : forall l id g, hd_lookup (hd_update l id g) id = g.
Proof.
  induction l as [|[i x] l IH]; intros id g; cbn [hd_update hd_lookup].
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [hd_lookup]; [rewrite Z.eqb_refl; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|_]; [congruence| apply IH].
Qed.
                                                                                                                        
                                                                                         
Lemma ztinv_head_put : forall (d : DS) id g, ZtInvU.ztinv d -> In id (map fst (zt_ibufs (d_t d))) -> ZiHdKept.hfit g ->
  ZtInvU.ztinv (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id g))).
Proof.
  intros d id g ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH & GZ & ER) Hv FG.
  pose proof (zi_view_head _ IB id Hv) as Hid.
  assert (KEYS : forall x, In x (map fst (hd_update (zt_heads (d_t d)) id g)) <-> In x (map fst (zt_heads (d_t d)))).
  { intros x; split; [intros Hx; destruct (zi_hd_update_ids _ _ _ _ Hx) as [->|H]; [exact Hid| exact H]| apply zi_hd_update_ids_in]. }
  assert (NDF : forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id).
  { intros e z ds Hin Hp E. apply (RD e z ds Hin Hp). rewrite E. exact Hv. }
  zi_unfold.
  cbn [sd_t d_t d_h zt_set_heads zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [split; [| exact N1]|].
  { apply Forall_forall. intros e He. assert (Hx : In (fst e) (map fst (hd_update (zt_heads (d_t d)) id g))) by (apply in_map; exact He).
    apply KEYS in Hx. apply in_map_iff in Hx. destruct Hx as (e' & Ee & He'). rewrite <- Ee. exact (proj1 (Forall_forall _ _) HF e' He'). }
  split; [intros k v Hk; apply KEYS; exact (IB k v Hk)|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [split; [exact RD| exact RI]| split; [exact IC| split; [exact WB| split; [| split; [exact (ZtInvGzU.GZ_SLOT_MODE_h d _ eq_refl GZ)| exact ER]]]]]]]]]].
  5: {
       intros e z ds Hin Hp. pose proof (DH e z ds Hin Hp) as D.
       unfold ZtInvU.def_hdr_ok in *. cbn [zt_heads]. rewrite zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact D. }
  - intros e z ds Hin Hp. destruct (DG e z ds Hin Hp) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [apply KEYS; exact Gin|]. rewrite zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact GN.
  - intros e z st Hin Hp. destruct (IH e z st Hin Hp) as [G0|Gin]; [left; exact G0| right; apply KEYS; exact Gin].
  - intros e z st Hin Hp NZ. destruct (Z.eq_dec (is_head st) id) as [E|NE].
    + rewrite E, zi_hd_lookup_same. exact FG.
    + rewrite zi_hd_lookup_other by exact NE. exact (FT e z st Hin Hp NZ).
  - intros e z ds Hin Hp NZ. rewrite zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact (XL e z ds Hin Hp NZ).
Qed.
                                                                                                                      
Lemma head_roles_apart : forall (d : DS) e1 e2 z1 ds z2 st, ZtInvU.ztinv d -> In e1 (d_h d) -> In e2 (d_h d) ->
  h_p e1 = Some (ZO_def z1 ds) -> h_p e2 = Some (ZO_inf z2 st) -> ds_gzhead ds = 0 \/ ds_gzhead ds <> is_head st.
Proof.
  intros d e1 e2 z1 ds z2 st (_ & _ & _ & _ & _ & _ & _ & (RD & RI) & _) H1 H2 P1 P2.
  destruct (RI e2 z2 st H2 P2) as [G0|Gv]; [| right; intros E; apply (RD e1 z1 ds H1 P1); rewrite E; exact Gv].
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [E|NE]; [left; exact E| right; rewrite G0; exact NE].
Qed.

                                                                                                                                     
                                                     
Definition zs_curw (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegsUS m (pv + AddrUS.o_z_stream__next_in) [C8 ni] /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__next_out) [C8 no] /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__avail_out) [C4 ao].
                                                
Definition cur_ivl (pv a : Z) : Prop :=
  (pv + AddrUS.o_z_stream__next_in <= a < pv + AddrUS.o_z_stream__next_in + 8)
  \/ (pv + AddrUS.o_z_stream__avail_in <= a < pv + AddrUS.o_z_stream__avail_in + 4)
  \/ (pv + AddrUS.o_z_stream__next_out <= a < pv + AddrUS.o_z_stream__next_out + 8)
  \/ (pv + AddrUS.o_z_stream__avail_out <= a < pv + AddrUS.o_z_stream__avail_out + 4).

                                                                                                                            
                                                                                                                           
                                                                                          
Definition fa_ready1 (m : (word -> option byte)) : Prop := rw_cells psegsUS m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].                        
Notation strm_tfp_apart := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.strm_tfp_apart (only parsing).
Notation bytes_tfp_apart := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.bytes_tfp_apart (only parsing).
Notation bytes_tfp_new := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.bytes_tfp_new (only parsing).
                                                                                                                          
                                                                                                                            
                                                                                                                            
Definition slot_blk (e : handle zobj) : Prop := True.
Definition DEF_BLK (d : DS) : Prop := forall e, In e (d_h d) -> slot_blk e.
Notation slot_fp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.slot_fp (only parsing).

Section LibRepP.
  Context {rc : runConstT}.
                                       
                                                                                                                               
                                        
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
                                                                                                                           
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.

                       
                                                                                                                      
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
                                                    
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
                                                                                                                         
  Hypothesis srep_def_mono : forall m L HA HA' pv z ds, srep_def m L HA pv z ds -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_def m L HA' pv z ds.
  Hypothesis srep_inf_mono : forall m L HA HA' pv z st, srep_inf m L HA pv z st -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_inf m L HA' pv z st.
                                                                                                                              
                                                                                                                               
                                                                        
                                                                                                                
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegsUS m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegsUS m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegsUS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.
                                                                                                                         
                                  
  Hypothesis tfp_t : forall t t' LA HA a, zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.
                                                                                                                       
  Variable hfp : zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
                                                                                                                               
  Hypothesis hfp_tfp : forall t LA HA h a, hfp t LA HA h a -> tfp t LA HA a.

                                                                           
                               
                                                                           
                                                                                                                           
                                                             
  Definition in_lib_arena (LA : list block) (pv n : Z) : Prop :=
    exists blk, In blk (pay_arena LA) /\ pv = blk_addr blk + 16 /\ 16 + n <= blk_size blk.

  Definition slot_rep (m : mem) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (pv : Z) (e : handle zobj) : Prop :=
    h_kind e = kind_of (h_p e) /\ hpP (h_p e) pv /\
    match h_p e with
    | None => True
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) =>
        h_n e = zlength bs /\ bytes_at psegsUS m pv (to_bytes bs) /\ in_lib_arena LA pv (zlength bs)
    | Some (ZO_def z ds) => in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) /\ srep_def m L HA pv z ds
    | Some (ZO_inf z st) => in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) /\ srep_inf m L HA pv z st
    | Some (ZO_gz g) => GzStateP.gz_handle_inv psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m L pv g          
        /\ (forall a, GzStateP.gzfp L pv g a -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88))                                  
                                                                                                                                    
                                                                                                       
    | Some (ZO_fd fd) => pv = fd + 1 /\ h_n e = fd                                                 
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE <= fd < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD
                                                                                                                             
                                        
    end.

                                    
                                                            
                                 

   
                                                                 
                                                                                                                             
                                         
                                                                  
                                                                                                         
                                                                
                                                                                                                              
                                                                                                                            
                                                                                             
                                                                     
                                                                               
  Lemma slot_blk_def : forall k z ds n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds ->
      slot_blk {| h_kind := k; h_p := Some (ZO_def z ds); h_n := n |}.
  Proof using . intros k z ds n B. exact I. Qed.                             
  Lemma slot_blk_nondef : forall e, (forall z ds, h_p e <> Some (ZO_def z ds)) -> slot_blk e.
  Proof using . intros e H. exact I. Qed.                             
  Lemma in_set_nth_or {A} : forall (l : list A) i y x, In x (set_nth i l y) -> x = y \/ In x l.
  Proof using .
    induction l as [|a l IH]; intros [|i] y x H; cbn in H |- *; try tauto.
    - destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
    - destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH i y x H) as [E|E]; [left; exact E| right; right; exact E].
  Qed.
  Definition librepPx (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) (HA : Z -> option Z) : Prop :=
    ((exists cs, cells_size cs = 40%nat /\ rw_cells psegsUS m PDSL_STATICS cs) /\ fa_ready1 m)
    /\ (trep m (d_t d) LA HA
        /\ forall i, (i < 16)%nat -> slot_rep m (bmap (d_blocks d) LBL) HA LA (nth i ps 0) (nth i (d_h d) h_empty))
    /\ lbl_rel (d_blocks d) LBL
    /\ Permutation (map fst (d_blocks d)) (slots_blks (d_h d))
    /\ strm_tfp_apart (d_h d) ps (tfp (d_t d) LA HA)
    /\ (4 <= length LA)%nat /\ length (d_h d) = 16%nat /\ length ps = 16%nat                                                      
                                                                                                                    
    /\ slot_words_apart (d_h d) ps                                                                           
    /\ ZtInvU.ztinv d                                                                                                 
    /\ bytes_tfp_apart (d_h d) ps (tfp (d_t d) LA HA)                                                  
    /\ DEF_BLK d.                                       
  Definition librepP(m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop := exists HA, librepPx m d ps LA LBL HA.

                                                                                                                           
                                                                                                                  
                                                
  Section Proj.
    Variables (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) (HA : Z -> option Z).
    Hypothesis LX : librepPx m d ps LA LBL HA.
    Lemma lux_statics : (exists cs, cells_size cs = 40%nat /\ rw_cells psegsUS m PDSL_STATICS cs) /\ fa_ready1 m.
    Proof using LX. destruct LX as (X & _). exact X. Qed.
    Lemma lux_statics40 : exists cs, cells_size cs = 40%nat /\ rw_cells psegsUS m PDSL_STATICS cs.
    Proof using LX. destruct LX as ((X & _) & _). exact X. Qed.
    Lemma lux_fa_ready : fa_ready1 m.
    Proof using LX. destruct LX as ((_ & X) & _). exact X. Qed.
    Lemma lux_trep : trep m (d_t d) LA HA.
    Proof using LX. destruct LX as (_ & (X & _) & _). exact X. Qed.
    Lemma lux_slot_rep : forall i, (i < 16)%nat -> slot_rep m (bmap (d_blocks d) LBL) HA LA (nth i ps 0) (nth i (d_h d) h_empty).
    Proof using LX. destruct LX as (_ & (_ & X) & _). exact X. Qed.
    Lemma lux_lbl_rel : lbl_rel (d_blocks d) LBL.
    Proof using LX. destruct LX as (_ & _ & X & _). exact X. Qed.
    Lemma lux_perm : Permutation (map fst (d_blocks d)) (slots_blks (d_h d)).
    Proof using LX. destruct LX as (_ & _ & _ & X & _). exact X. Qed.
    Lemma lux_strm_tfp : strm_tfp_apart (d_h d) ps (tfp (d_t d) LA HA).
    Proof using LX. destruct LX as (_ & _ & _ & _ & X & _). exact X. Qed.
    Lemma lux_la4 : (4 <= length LA)%nat.
    Proof using LX. destruct LX as (_ & _ & _ & _ & _ & X & _). exact X. Qed.
                                                                     
    Lemma lux_la3 : (3 <= length LA)%nat.
    Proof using LX. pose proof lux_la4. lia. Qed.
    Lemma lux_h16 : length (d_h d) = 16%nat.
    Proof using LX. destruct LX as (_ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
    Lemma lux_ps16 : length ps = 16%nat.
    Proof using LX. destruct LX as (_ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
                                                                                                             
    Lemma lux_ztinv : ZtInvU.ztinv d.
    Proof using LX. destruct LX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
                                                                                                                     
                        
    Lemma lux_bytes_tfp : bytes_tfp_apart (d_h d) ps (tfp (d_t d) LA HA).
    Proof using LX. destruct LX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
    Lemma lux_slot_tfp : forall j a bs, (j < 16)%nat ->
        h_p (nth j (d_h d) h_empty) = Some (ZO_raw bs) \/ h_p (nth j (d_h d) h_empty) = Some (ZO_zbuf bs) ->
        nth j ps 0 <= a < nth j ps 0 + zlength bs -> tfp (d_t d) LA HA a -> False.
    Proof using LX. exact lux_bytes_tfp. Qed.
                                  
    Lemma lux_def_blk : DEF_BLK d.
    Proof using LX. destruct LX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X). exact X. Qed.
                                                                                                                                    
  End Proj.

                                                                                                       
                                                          
  Definition lib_fp (d : DS) (ps : list Z) (LA LBL : list block) (HA : Z -> option Z) (a : Z) : Prop :=
    (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
    \/ exists i, (i < 16)%nat /\ slot_fp (bmap (d_blocks d) LBL) (nth i ps 0) (nth i (d_h d) h_empty) a.

                                                                           
                        
                                                                           
  Lemma lib_arena_cons_in : forall (blk b : block) LA, (3 <= length LA)%nat -> In b (lib_arena LA) -> In b (lib_arena (blk :: LA)).
  Proof using .
    intros blk b LA HL Hin. unfold lib_arena in *. cbn [length].
    replace (S (length LA) - 3)%nat with (S (length LA - 3)) by lia. cbn [firstn]. right. exact Hin.
  Qed.
                                                                                                                      
  Lemma pay_arena_cons_in : forall (blk b : block) LA, (3 <= length LA)%nat -> In b (pay_arena LA) -> In b (pay_arena (blk :: LA)).
  Proof using .
    intros blk b LA HL Hin. unfold pay_arena in *. cbn [length].
    destruct (Nat.eq_dec (length LA) 3) as [E3|N3]; [rewrite E3 in Hin; destruct Hin|].
    replace (S (length LA) - 4)%nat with (S (length LA - 4)) by lia. cbn [firstn]. right. exact Hin.
  Qed.
  Lemma pay_arena_sub : forall LA b, In b (pay_arena LA) -> In b (lib_arena LA).
  Proof using .
    intros LA b Hin. unfold pay_arena, lib_arena in *.
    replace (firstn (length LA - 4) LA) with (firstn (length LA - 4) (firstn (length LA - 3) LA)) in Hin
      by (rewrite firstn_firstn; f_equal; lia).
    rewrite <- (firstn_skipn (length LA - 4) (firstn (length LA - 3) LA)). apply in_or_app. left. exact Hin.
  Qed.
  Lemma in_lib_arena_cons : forall blk LA pv n, (3 <= length LA)%nat -> in_lib_arena LA pv n -> in_lib_arena (blk :: LA) pv n.
  Proof using . intros blk LA pv n HL (b & Hb & E & R). exists b. split; [apply pay_arena_cons_in; assumption| auto]. Qed.

  Lemma fp_blks_in_block : forall bl LBL ids a, fp_blks (bmap bl LBL) ids a -> in_block LBL a.
  Proof using . intros bl LBL ids a (b & blk & _ & HL & R). exists blk. split; [eapply bmap_In; exact HL| exact R]. Qed.
  Lemma in_lib_arena_strm : forall LA pv a, in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) -> fp_strm pv a -> in_block (lib_arena LA) a.
  Proof using .
    intros LA pv a (blk & Hin & E & R) Ha. unfold fp_strm in Ha. exists blk. split; [apply pay_arena_sub; exact Hin|]. subst pv. lia.
  Qed.
  Lemma in_lib_arena_bytes : forall LA pv n a, in_lib_arena LA pv n -> pv <= a < pv + n -> in_block (lib_arena LA) a.
  Proof using . intros LA pv n a (blk & Hin & E & R) Ha. exists blk. split; [apply pay_arena_sub; exact Hin|]. subst pv. lia. Qed.

  Lemma kind_of_none o : kind_of o = 0 -> o = None.
  Proof using . destruct o as [[bs|bs|z ds|z st|g|fd]|]; cbv; intros H; try reflexivity; discriminate H. Qed.
  Lemma slot_rep_empty : forall m L HA LA, slot_rep m L HA LA 0 h_empty.
  Proof using . intros. unfold slot_rep. cbn. repeat split; reflexivity. Qed.
  Lemma nthN_i16 {A} (i : N) (l : list A) (d : A) : nthN i l d = nth (N.to_nat i) l d.
  Proof using . apply nthN_nth. Qed.

                                                                           
                                                                                           
                                                                           
  Theorem lrx_frame : forall m m' d ps LA LBL HA, librepPx m d ps LA LBL HA ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      librepPx m' d ps LA LBL HA.
  Proof using trep_frame trep_fp srep_def_frame srep_inf_frame.                                                          
    intros m m' d ps LA LBL HA (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) AG.
    assert (AGs : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 -> m' (wa a) = m (wa a)).
    { intros a Ha. apply AG. right. right. unfold PLIB_W_LO, PLIB_W_HI, PDSL_STATICS in *. lia. }
    split; [| split; [split| split; [exact LR| split; [exact PM| split; [exact AP| auto]]]]].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AGs; try rewrite Hsz in Ha; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_frame; [exact TR|]. intros a Ha.
      destruct (trep_fp _ _ _ _ _ TR Ha) as [Hb|Hb]; [apply AGs; unfold ihdr_range in Hb; lia| apply AG; right; left; exact Hb].
    - intros i Hi. specialize (SL i Hi). destruct SL as (K & HP & R). split; [exact K|]. split; [exact HP|].
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|]; try exact I.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AG. right. left.
        eapply in_lib_arena_bytes; [exact IA|]. rewrite length_to_bytes in Ha. exact Ha.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AG. right. left.
        eapply in_lib_arena_bytes; [exact IA|]. rewrite length_to_bytes in Ha. exact Ha.
      + destruct R as [IA SR]. split; [exact IA|]. eapply srep_def_frame; [exact SR|].
        intros a [Ha|Ha]; apply AG; [right; left; eapply in_lib_arena_strm; eassumption| left; eapply fp_blks_in_block; exact Ha].
      + destruct R as [IA SR]. split; [exact IA|]. eapply srep_inf_frame; [exact SR|].
        intros a [Ha|Ha]; apply AG; [right; left; eapply in_lib_arena_strm; eassumption| left; eapply fp_blks_in_block; exact Ha].
      + split; [| exact (proj2 R)].                                                                 
        apply (GzRepsCFrame.gz_handle_invC_frame _ _ _ _ g (proj1 R)). intros a Ha. apply AG. left. exact (fp_blks_in_block (d_blocks d) LBL (GzStateS.gz_blks g) a Ha).
      + exact R.                        
  Qed.
  Theorem lr_frame_ok : forall m m' d ps LA LBL, librepP m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librepP m' d ps LA LBL.
  Proof using srep_def_frame srep_inf_frame trep_fp trep_frame. intros m m' d ps LA LBL [HA H] AG _. exists HA. eapply lrx_frame; eassumption. Qed.

                                                                                                                           
  Theorem lrx_frame_fine : forall m m' d ps LA LBL HA, librepPx m d ps LA LBL HA ->
      (forall a, lib_fp d ps LA LBL HA a -> m' (wa a) = m (wa a)) -> librepPx m' d ps LA LBL HA.
  Proof using trep_frame srep_def_frame srep_inf_frame.                                       
    intros m m' d ps LA LBL HA (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) AG.
    split; [| split; [split| split; [exact LR| split; [exact PM| split; [exact AP| auto]]]]].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; left; try rewrite Hsz in Ha; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_frame; [exact TR|]. intros a Ha. apply AG. right. left. exact Ha.
    - intros i Hi. pose proof (SL i Hi) as (K & HP & R). split; [exact K|]. split; [exact HP|].
      assert (AGi : forall a, slot_fp (bmap (d_blocks d) LBL) (nth i ps 0) (nth i (d_h d) h_empty) a -> m' (wa a) = m (wa a))
        by (intros a Ha; apply AG; right; right; exists i; auto).
      unfold slot_fp in AGi.
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|]; try exact I.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AGi. rewrite length_to_bytes in Ha. exact Ha.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AGi. rewrite length_to_bytes in Ha. exact Ha.
      + destruct R as [IA SR]. split; [exact IA|]. eapply srep_def_frame; [exact SR| exact AGi].
      + destruct R as [IA SR]. split; [exact IA|]. eapply srep_inf_frame; [exact SR| exact AGi].
      + split; [exact (GzRepsCFrame.gz_handle_invC_frame _ _ _ _ g (proj1 R) AGi)| exact (proj2 R)].                 
      + exact R.                        
  Qed.
                                                                                                                        
  Theorem lib_fp_sub : forall m d ps LA LBL HA a, librepPx m d ps LA LBL HA -> lib_fp d ps LA LBL HA a ->
      in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88).
  Proof using trep_fp.
    intros m d ps LA LBL HA a (ST & (TR & SL) & _) [Ha|[Ha|(i & Hi & Ha)]].
    - right; right; lia.
    - destruct (trep_fp _ _ _ _ _ TR Ha) as [Hb|Hb]; [right; right; unfold ihdr_range in Hb; lia| right; left; exact Hb].
    - destruct (SL i Hi) as (K & HP & R). unfold slot_fp in Ha.
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|]; [| | | | | destruct Ha| destruct Ha].                                  
      + destruct R as (N1 & BY & IA). right; left. eapply in_lib_arena_bytes; [exact IA| exact Ha].
      + destruct R as (N1 & BY & IA). right; left. eapply in_lib_arena_bytes; [exact IA| exact Ha].
      + destruct R as [IA SR]. destruct Ha as [Ha|Ha]; [right; left; eapply in_lib_arena_strm; eassumption| left; eapply fp_blks_in_block; exact Ha].
      + destruct R as [IA SR]. destruct Ha as [Ha|Ha]; [right; left; eapply in_lib_arena_strm; eassumption| left; eapply fp_blks_in_block; exact Ha].
      + left. eapply fp_blks_in_block. exact Ha.                                                      
  Qed.

                                                                                                                              
  Theorem lr_frame_s_ok : forall m m' d ps LA LBL, librepP m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librepP m' d ps LA LBL.
  Proof using srep_def_frame srep_inf_frame trep_fp trep_frame.
    intros m m' d ps LA LBL [HA H] AG _. exists HA. eapply lrx_frame_fine; [exact H|]. intros a Ha. apply AG. eapply lib_fp_sub; [exact H| exact Ha].
  Qed.

  Theorem lrx_vm : forall m d d' ps LA LBL HA, librepPx m d ps LA LBL HA -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      librepPx m d' ps LA LBL HA.
  Proof using .
    intros m d d' ps LA LBL HA H Eh Et Eb. pose proof (ztinv_ext d d' Eh Et (lux_ztinv m d ps LA LBL HA H)) as ZI'.
    unfold librepPx, DEF_BLK in *. rewrite Eh, Et, Eb. destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & _ & H10).
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj ZI' H10)))))))))).
  Qed.
  Theorem lr_vm_ok : forall m d d' ps LA LBL, librepP m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librepP m d' ps LA LBL.
  Proof using . intros m d d' ps LA LBL [HA H] Eh Et Eb _. exists HA. eapply lrx_vm; eassumption. Qed.

  Theorem lrx_clear : forall m d ps LA LBL HA i, librepPx m d ps LA LBL HA -> lib_payload (h_p (nth i (d_h d) h_empty)) = false ->
      librepPx m (hclr (N.of_nat i) d) (set_nth i ps 0) LA LBL HA.
  Proof using .
    intros m d ps LA LBL HA i (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) NL.
    unfold librepPx, hclr. cbn [d_t d_blocks d_h d_arena sd_h]. rewrite !set_nthN_set_nth, !Nat2N.id, !length_set_nth.
    split; [exact ST|]. split; [| split; [exact LR| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16| split; [apply words_apart_clear; assumption| split; [exact (ztinv_clear d i ZI)| split]]]]]]]]].
    - split; [exact TR|]. intros j Hj.
      destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. apply slot_rep_empty.
      + rewrite !nth_set_nth_other by exact NE. apply SL. exact Hj.
    - destruct (Nat.lt_ge_cases i (length (d_h d))) as [LT|GE].
      + pose proof (slots_blks_set_nth (d_h d) i h_empty LT) as P. cbn [h_p obj_blks] in P. rewrite app_nil_r in P.
        rewrite (obj_blks_nonlib _ NL), app_nil_r in P. etransitivity; [exact PM| symmetry; exact P].
      + rewrite set_nth_oob by exact GE. exact PM.
    - intros j a Hj HLj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. destruct HLj as [(? & ? & E)|(? & ? & E)]; discriminate E.                                      
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HBj as [E|E]; discriminate E.
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
    - unfold DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He; try rewrite set_nthN_set_nth, Nat2N.id in He;
      destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact I| exact (DB e He')].                     
  Qed.
  Theorem lr_clear_ok: forall m d ps LA LBL i, librepP m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librepP m (hclr i d) (set_nthN i ps 0) LA LBL.
  Proof using .
    intros m d ps LA LBL i [HA H] NL. exists HA. rewrite nthN_nth in NL.
    pose proof (lrx_clear m d ps LA LBL HA (N.to_nat i) H NL) as R. rewrite N2Nat.id in R. rewrite set_nthN_set_nth. exact R.
  Qed.

  Theorem lrx_arena : forall m d ps LA LBL HA blk, librepPx m d ps LA LBL HA -> librepPx m d ps (blk :: LA) LBL HA.
  Proof using trep_arena.                                       
    intros m d ps LA LBL HA blk (ST & (TR & SL) & LR & PM & AP & HL4 & H16 & P16 & DW & ZI & BT & DB).
    assert (HL : (3 <= length LA)%nat) by lia.
    unfold librepPx. cbn [length].
    split; [exact ST|]. split; [| split; [exact LR| split; [exact PM| split; [| split; [lia| split; [exact H16| split; [exact P16| split; [exact DW|
      split; [exact ZI| split; [intros i a bs Hi HBi Hs Ht; exact (BT i a bs Hi HBi Hs (proj2 (trep_arena _ _ _ _ blk TR HL) a Ht))| exact DB]]]]]]]]]];
      [| intros i a Hi HLi Hs Ht; exact (AP i a Hi HLi Hs (proj2 (trep_arena _ _ _ _ blk TR HL) a Ht))].
    split; [apply (proj1 (trep_arena _ _ _ _ blk TR HL))|]. intros i Hi. specialize (SL i Hi).
    destruct SL as (K & HP & R). split; [exact K|]. split; [exact HP|].
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|]; try exact I.
    - destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arena_cons; assumption]].
    - destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arena_cons; assumption]].
    - destruct R as [IA SR]. split; [apply in_lib_arena_cons; assumption| exact SR].
    - destruct R as [IA SR]. split; [apply in_lib_arena_cons; assumption| exact SR].
    - exact R.                                                       
    - exact R.             
  Qed.
  Theorem lr_arena_ok : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b ->
      d_t d = d_t b -> d_blocks d = d_blocks b -> librepP m b ps LA LBL -> librepP m d ps ((p, A, n) :: LA) LBL.
  Proof using trep_arena.
    intros m d ps LA LBL b p A n Ea Eh Et Eb [HA H]. exists HA. eapply lrx_vm; [apply lrx_arena; exact H| auto| auto| auto].
  Qed.

  Lemma lr_begun_errno : forall (d : DS),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d \/ (exists m' d' ps' LA' LBL', librepP m' d' ps' LA' LBL' /\ zt_errno (d_t d') = zt_errno (d_t d)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d.
  Proof using .
    intros d [R|(m' & d' & ps' & LA' & LBL' & (HA' & LX') & E)]; [exact R|].
    pose proof (lux_ztinv m' d' ps' LA' LBL' HA' LX') as Z'. unfold ZtInvU.ztinv in Z'.
    destruct Z' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R').
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE in *. rewrite <- E. exact R'.
  Qed.
  Theorem lr_begin_ok : forall m d ps (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) cs40,
      begun_okSU m d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat ->
      zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 ->
      cells_size cs40 = 40%nat -> rw_cells psegsUS m PDSL_STATICS cs40 ->
      rw_cells psegsUS m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->
      rw_cells psegsUS m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegsUS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d \/ (exists m' d' ps' LA' LBL', librepP m' d' ps' LA' LBL' /\ zt_errno (d_t d') = zt_errno (d_t d)) ->
      librepP m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [].
  Proof using trep_begin.
    intros m d ps p1 p2 p3 p4 A1 A2 A3 A4 cs40 (HE & HB & HH & HI & HIH & HN) -> H16 HW Hsz ST FA IH WIN ERD.
    pose proof (lr_begun_errno d ERD) as ER.
    exists (fun _ => None). unfold librepPx. rewrite HB. cbn [lbl_rel map length].
    assert (E : forall i, nth i (d_h d) h_empty = h_empty).
    { intros i. destruct (nth_in_or_default i (d_h d) h_empty) as [Hin| ->]; [exact (proj1 (Forall_forall _ _) HE _ Hin)| reflexivity]. }
    split; [split; [exists cs40; auto| exact FA]|]. split; [| split; [exact I| split; [| split; [| split; [lia| split; [exact H16| split; [apply repeat_length| split; [intros j1 j2 _ _ _ O1 _; exfalso; apply O1; rewrite E; reflexivity|
      split; [apply ztinv_begun; assumption| split; [intros i a bs Hi HBi; rewrite E in HBi; destruct HBi as [X|X]; discriminate X| intros e He; destruct (In_nth _ _ h_empty He) as (k & Hk & <-); rewrite E; exact I]]]]]]]]]].                    
    - split; [apply (trep_begin m (d_t d) p1 p2 p3 p4 A1 A2 A3 A4); assumption|].
      intros i Hi.
      replace (nth i (repeat 0 16) 0) with 0 by (symmetry; apply nth_repeat).
      rewrite E. apply slot_rep_empty.
    - rewrite (slots_blks_nonlib (d_h d)); [apply Permutation_refl|].
      apply Forall_forall. intros e He. rewrite (proj1 (Forall_forall _ _) HE e He). reflexivity.
    - intros i a Hi HLi. rewrite E in HLi. destruct HLi as [(? & ? & E0)|(? & ? & E0)]; discriminate E0.           
  Qed.

  Theorem lr_empty_ok : forall m d ps LA LBL, librepP m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
  Proof using .
    intros m d ps LA LBL (HA & ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) HK.
    assert (HN : Forall (fun e => lib_payload (h_p e) = false) (d_h d)).
    { apply Forall_forall. intros e He.
      destruct (In_nth _ _ h_empty He) as (i & Hi & <-).
      destruct (SL i ltac:(lia)) as (K & _ & _). rewrite (proj1 (Forall_forall _ _) HK _ He) in K.
      rewrite (kind_of_none _ (eq_sym K)). reflexivity. }
    rewrite (slots_blks_nonlib _ HN) in PM. apply Permutation_sym, Permutation_nil in PM. apply map_eq_nil in PM.
    split; [| exact PM]. rewrite PM in LR. exact (lbl_rel_nil_inv _ LR).
  Qed.

  Theorem lr_statics_ok : forall m d ps LA LBL, librepP m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegsUS m PDSL_STATICS cs.
  Proof using trep_cells.
    intros m d ps LA LBL (HA & ST & (TR & SL) & _). destruct ST as [(cs & Hsz & RW) FA]. destruct (trep_cells _ _ _ _ TR) as (cs' & Hsz' & RW').
    exists (cs ++ cs'). split; [rewrite cells_size_app, Hsz, Hsz'; reflexivity|].
    apply (proj2 (rw_cells_app psegsUS m PDSL_STATICS cs cs')). split; [exact RW|]. rewrite Hsz. exact RW'.
  Qed.
  Theorem lr_fa_ready_ok : forall m d ps LA LBL, librepP m d ps LA LBL -> rw_cells psegsUS m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  Proof using . intros m d ps LA LBL (HA & ST & _). exact (proj2 ST). Qed.

  Theorem lr_bytes_ok : forall m d ps LA LBL i o bs, librepP m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegsUS m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Proof using .
    intros m d ps LA LBL i o bs (HA & ST & (TR & SL) & _) Hi Ho HO. rewrite !nthN_nth in *.
    destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R). rewrite Ho in R.
    destruct HO as [-> | ->]; destruct R as (N1 & BY & ([[p A] t] & Hin & E & Rr)); (split; [exact N1| split; [exact BY| exists p, A, t; split; [apply pay_arena_sub; exact Hin| auto]]]).
  Qed.

  Ltac kiff := split; [intros X; first [discriminate X| repeat eexists; reflexivity]| intros X; decompose [ex] X; first [discriminate| reflexivity]].
                                                                                                                    
  Theorem lr_kinds_ok : LR_KINDS_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librepP hpP.
  Proof using .
    intros m d ps LA LBL (HA & ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI). split; [|split].
    - intros e He. destruct (In_nth _ _ h_empty He) as (i & Hi & <-).
      destruct (SL i ltac:(lia)) as (K & HP & _). rewrite K. clear K.
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|]; cbn [kind_of hpP] in HP |- *;
        cbv [K_DEF K_INF K_RAW K_ZBUF K_GZ K_FD];
        (split; [kiff|]); (split; [kiff|]); (split; [intros X; first [discriminate X| reflexivity]|]);
        (split; [first [exists (nth i ps 0); split; [exact HP| lia]| exists 0; split; [reflexivity| lia]]|]);
        (split; [kiff|]); (split; [kiff|]); (split; kiff).
    - intros i g Hi Hg. rewrite !nthN_nth in *. destruct (SL (N.to_nat i) ltac:(lia)) as (_ & _ & R). rewrite Hg in R. exact (proj1 R).
    - intros i fd Hi Hf. rewrite !nthN_nth in *. destruct (SL (N.to_nat i) ltac:(lia)) as (_ & _ & R). rewrite Hf in R.
      exact (conj (proj1 R) (proj1 (proj2 R))).                                                 
  Qed.

  Theorem lr_hp_none_ok : forall pv, hpP None pv <-> pv = 0.
  Proof using . intros pv. cbn. tauto. Qed.
  Theorem lr_hp_some_ok : forall (o : zobj) pv, 0 < pv < 2^64 -> hpP (Some o) pv.
  Proof using . intros o pv H. exact H. Qed.
  Theorem lr_hp_nz_ok : forall (o : zobj) pv, hpP (Some o) pv -> 0 < pv.
  Proof using . intros o pv H. cbn in H. lia. Qed.
                                                                                   
  Theorem lr_zstrm_ok : LR_ZSTRM_lawSU librepP.
  Proof using .
    intros m d ps LA LBL i o (HA & ST & (TR & SL) & _) Hi Ho HL. rewrite !nthN_nth in *.
    destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R). rewrite Ho in R.
    destruct HL as [(z & ds & ->)|(z & st & ->)]; destruct R as [([[p A] t] & Hin & E & Rr) _];
      exists p, A, t; (split; [apply pay_arena_sub; exact Hin|]); unfold blk_addr, blk_size in *; cbn in E, Rr; cbv [SIZEOF_z_stream] in Rr; lia.
  Qed.

                                                                           
                                                                                   
                                                                           
                                 
   
  Theorem lu_file_bytes : forall m d ps LA LBL HA i kind o bs pv n,
      librepPx m d ps LA LBL HA -> (i < 16)%nat -> nth i (d_h d) h_empty = h_empty ->
      (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> n = zlength bs -> 0 < pv < 2^64 ->
      bytes_at psegsUS m pv (to_bytes bs) -> in_lib_arena LA pv (zlength bs) ->
      (forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv) ->                          
      (forall a, pv <= a < pv + zlength bs -> tfp (d_t d) LA HA a -> False) ->                                                            
      librepPx m (sd_h d (set_nth i (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |})) (set_nth i ps pv) LA LBL HA.
  Proof using .
    intros m d ps LA LBL HA i kind o bs pv n (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) Hi HE HK -> Hpv BY IA NW NT.
    unfold librepPx. cbn [d_t d_blocks d_h sd_h]. rewrite !length_set_nth.
    split; [exact ST|]. split; [| split; [exact LR| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16| split; [apply words_apart_set; [exact DW| exact H16| exact P16| intros _; exact NW]|
      split; [apply ztinv_set; [exact ZI| destruct HK as [[_ ->]|[_ ->]]; exact I]| split]]]]]]]]].
    - split; [exact TR|]. intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. unfold slot_rep. cbn [h_kind h_p h_n].
        destruct HK as [[-> ->]|[-> ->]]; cbn [kind_of hpP]; (split; [reflexivity| split; [exact Hpv| split; [reflexivity| split; [exact BY| exact IA]]]]).
      + rewrite !nth_set_nth_other by exact NE. apply SL. exact Hj.
    - pose proof (slots_blks_set_nth (d_h d) i {| h_kind := kind; h_p := Some o; h_n := zlength bs |} ltac:(lia)) as P.
      rewrite HE in P.
      assert (E : obj_blks (Some o) = []) by (destruct HK as [[_ ->]|[_ ->]]; reflexivity).
      cbn [h_p] in P. rewrite E in P. cbn [obj_blks] in P. rewrite !app_nil_r in P.
      etransitivity; [exact PM| symmetry; exact P].
    - intros j a Hj HLj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. cbn [h_p] in HLj. destruct HK as [[_ ->]|[_ ->]]; destruct HLj as [(? & ? & E0)|(? & ? & E0)]; discriminate E0.           
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs' Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. cbn [h_p] in HBj.
        destruct HK as [[_ ->]|[_ ->]]; destruct HBj as [E|E]; inversion E; subst; exact (NT a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs' Hj HBj Hs).
    - unfold DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He;
      destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [destruct HK as [[_ ->]|[_ ->]]; exact I| exact (DB e He')].                     
  Qed.
                                                                
  Lemma slot_ids_in : forall (h : list (handle zobj)) (bl : list (N * (bptr * Z))) j b,
    Permutation (map fst bl) (slots_blks h) -> In b (obj_blks (h_p (nth j h h_empty))) -> In b (map fst bl).
  Proof using .
    intros h bl j b PM Hb. eapply Permutation_in; [symmetry; exact PM|].
    unfold slots_blks. apply in_flat_map. exists (nth j h h_empty). split; [| exact Hb].
    destruct (nth_in_or_default j h h_empty) as [Hin| E]; [exact Hin|]. rewrite E in Hb. cbn in Hb. destruct Hb.
  Qed.
  Lemma slot_rep_map : forall m L L' HA LA pv e, slot_rep m L HA LA pv e ->
    (forall b, In b (obj_blks (h_p e)) -> L' b = L b) -> slot_rep m L' HA LA pv e.
  Proof using srep_def_map srep_inf_map.                                       
    intros m L L' HA LA pv e (K & HP & R) HL. split; [exact K|]. split; [exact HP|].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact R.
    - destruct R as [IA SR]. split; [exact IA|]. eapply srep_def_map; [exact SR|]. intros b Hb. apply HL. exact Hb.
    - destruct R as [IA SR]. split; [exact IA|]. eapply srep_inf_map; [exact SR|]. intros b Hb. apply HL. exact Hb.
    - split; [exact (GzRepsCFrame.gz_handle_invC_map _ _ _ _ g (proj1 R) HL)|].                 
      intros a [Ha|(b & k & Hb & NE & Ek & Rk)]; apply (proj2 R); [left; exact Ha|].
      right. exists b, k. split; [exact Hb| split; [exact NE| split; [rewrite <- (HL b Hb); exact Ek| exact Rk]]].
  Qed.
  Lemma slot_rep_frame : forall m m' L HA LA pv e, slot_rep m L HA LA pv e ->
    (forall a, slot_fp L pv e a -> m' (wa a) = m (wa a)) -> slot_rep m' L HA LA pv e.
  Proof using srep_def_frame srep_inf_frame.                                       
    intros m m' L HA LA pv e (K & HP & R) AG. split; [exact K|]. split; [exact HP|]. unfold slot_fp in AG.
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact I.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA]. eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AG. rewrite length_to_bytes in Ha. exact Ha.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA]. eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AG. rewrite length_to_bytes in Ha. exact Ha.
    - destruct R as [IA SR]. split; [exact IA|]. eapply srep_def_frame; [exact SR| exact AG].
    - destruct R as [IA SR]. split; [exact IA|]. eapply srep_inf_frame; [exact SR| exact AG].
    - split; [exact (GzRepsCFrame.gz_handle_invC_frame _ _ _ _ g (proj1 R) AG)| exact (proj2 R)].                 
    - exact R.             
  Qed.

                                 


   
                                                                                                                            
  Lemma strm_lib_payload : forall (o : option zobj),
      ((exists z ds, o = Some (ZO_def z ds)) \/ (exists z st, o = Some (ZO_inf z st))) -> lib_payload o = true.
  Proof using . intros o [(z & ds & ->)|(z & st & ->)]; reflexivity. Qed.
  Theorem lu_replace : forall m m' d ps LA LBL HA i e' pv' (nb : list (N * (bptr * Z))) (NL : list block),
      librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blks (h_p (nth i (d_h d) h_empty))) (obj_blks (h_p e')) ->
      (forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                 \/ (exists j, (j < 16)%nat /\ j <> i /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                 m' (wa a) = m (wa a)) ->
      slot_rep m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strm pv' a -> tfp (d_t d) LA HA a -> False) ->                                     
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->                          
      zt_slot_ok (d_t d) e' ->                                                                                                                     
      bytes_tfp_new (tfp (d_t d) LA HA) pv' e' ->                                                                                      
      slot_blk e' ->                                                                                                      
      librepPx m' (sd_blocks (sd_h d (set_nth i (d_h d) e')) (nb ++ d_blocks d)) (set_nth i ps pv') LA (NL ++ LBL) HA.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map trep_frame.
    intros m m' d ps LA LBL HA i e' pv' nb NL (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) Hi Hnb Hfresh Hperm AG SR' APn NW ZOK BTn SBn.
    pose proof (ztinv_set d i e' ZI ZOK) as ZI'.
    unfold librepPx. cbn [d_t d_blocks d_h sd_h sd_blocks]. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                       split; [apply words_apart_set; [exact DW| exact H16| exact P16| exact NW]| split; [exact ZI'| split]]]]]]]]]];
      [| | | | | intros j a Hj HLj Hs; destruct (Nat.eq_dec j i) as [->|NE];
                 [rewrite nth_set_nth_same in HLj by lia; rewrite nth_set_nth_same in Hs by lia; exact (APn (strm_lib_payload _ HLj) a Hs)
                 | rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE; exact (AP j a Hj HLj Hs)]| |].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; left; try rewrite Hsz in Ha; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_frame; [exact TR|]. intros a Ha. apply AG. right; left. exact Ha.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. eapply slot_rep_map.
        * eapply slot_rep_frame; [apply SL; exact Hj|]. intros a Ha. apply AG. right; right. exists j. auto.
        * intros b Hb. apply (bmap_app_new nb NL (d_blocks d) LBL b Hnb). intros Hin.
          destruct (proj1 (in_map_iff fst (d_blocks d) b) (slot_ids_in _ _ j b PM Hb)) as (x & Ex & Hx).
          exact (Hfresh b x Hin Hx Ex).
    - apply lbl_rel_app; [exact Hnb| exact LR].
    - rewrite map_app. pose proof (slots_blks_set_nth (d_h d) i e' ltac:(lia)) as P.
      set (OB := obj_blks (h_p (nth i (d_h d) h_empty))) in *.
      assert (Q : Permutation (slots_blks (set_nth i (d_h d) e') ++ OB) ((map fst nb ++ slots_blks (d_h d)) ++ OB)).
      { etransitivity; [exact P|].
        etransitivity; [apply Permutation_app_head; symmetry; exact Hperm|].
        rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_comm. }
      apply Permutation_app_inv_r in Q.
      etransitivity; [| symmetry; exact Q]. apply Permutation_app_head. exact PM.
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. unfold bytes_tfp_new in BTn.
        destruct HBj as [E|E]; rewrite E in BTn; exact (BTn a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
    - unfold DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He;
      destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact SBn| exact (DB e He')].                     
  Qed.

                                                                                                                          
                                                                                                                                 
                                                                       
  Theorem lu_replace_wk : forall m m' d ps LA LBL HA i e' pv' (nb : list (N * (bptr * Z))) (NL : list block),
      librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blks (h_p (nth i (d_h d) h_empty))) (obj_blks (h_p e')) ->
      (forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                 \/ (exists j, (j < 16)%nat /\ j <> i /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                 m' (wa a) = m (wa a)) ->
      slot_rep m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strm pv' a -> tfp (d_t d) LA HA a -> False) ->                                     
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None ->
         ~ ((exists fd, h_p e' = Some (ZO_fd fd)) /\ (exists fd, h_p (nth j (d_h d) h_empty) = Some (ZO_fd fd))) ->
         nth j ps 0 <> pv') ->                                                   
      zt_slot_ok (d_t d) e' ->                                                                                                                     
      bytes_tfp_new (tfp (d_t d) LA HA) pv' e' ->                                                                                      
      slot_blk e' ->                                                                                                      
      librepPx m' (sd_blocks (sd_h d (set_nth i (d_h d) e')) (nb ++ d_blocks d)) (set_nth i ps pv') LA (NL ++ LBL) HA.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map trep_frame.
    intros m m' d ps LA LBL HA i e' pv' nb NL (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) Hi Hnb Hfresh Hperm AG SR' APn NW ZOK BTn SBn.
    pose proof (ztinv_set d i e' ZI ZOK) as ZI'.
    unfold librepPx. cbn [d_t d_blocks d_h sd_h sd_blocks]. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                       split; [apply words_apart_set_wk; [exact DW| exact H16| exact P16| exact NW]| split; [exact ZI'| split]]]]]]]]]];
      [| | | | | intros j a Hj HLj Hs; destruct (Nat.eq_dec j i) as [->|NE];
                 [rewrite nth_set_nth_same in HLj by lia; rewrite nth_set_nth_same in Hs by lia; exact (APn (strm_lib_payload _ HLj) a Hs)
                 | rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE; exact (AP j a Hj HLj Hs)]| |].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; left; try rewrite Hsz in Ha; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_frame; [exact TR|]. intros a Ha. apply AG. right; left. exact Ha.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. eapply slot_rep_map.
        * eapply slot_rep_frame; [apply SL; exact Hj|]. intros a Ha. apply AG. right; right. exists j. auto.
        * intros b Hb. apply (bmap_app_new nb NL (d_blocks d) LBL b Hnb). intros Hin.
          destruct (proj1 (in_map_iff fst (d_blocks d) b) (slot_ids_in _ _ j b PM Hb)) as (x & Ex & Hx).
          exact (Hfresh b x Hin Hx Ex).
    - apply lbl_rel_app; [exact Hnb| exact LR].
    - rewrite map_app. pose proof (slots_blks_set_nth (d_h d) i e' ltac:(lia)) as P.
      set (OB := obj_blks (h_p (nth i (d_h d) h_empty))) in *.
      assert (Q : Permutation (slots_blks (set_nth i (d_h d) e') ++ OB) ((map fst nb ++ slots_blks (d_h d)) ++ OB)).
      { etransitivity; [exact P|].
        etransitivity; [apply Permutation_app_head; symmetry; exact Hperm|].
        rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_comm. }
      apply Permutation_app_inv_r in Q.
      etransitivity; [| symmetry; exact Q]. apply Permutation_app_head. exact PM.
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. unfold bytes_tfp_new in BTn.
        destruct HBj as [E|E]; rewrite E in BTn; exact (BTn a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
    - unfold DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He;
      destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact SBn| exact (DB e He')].                     
  Qed.

  Theorem lu_same : forall m m' d ps LA LBL HA i e' pv',
      librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      Permutation (obj_blks (h_p (nth i (d_h d) h_empty))) (obj_blks (h_p e')) ->
      (forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                 \/ (exists j, (j < 16)%nat /\ j <> i /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                 m' (wa a) = m (wa a)) ->
      slot_rep m' (bmap (d_blocks d) LBL) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strm pv' a -> tfp (d_t d) LA HA a -> False) ->                                                                                               
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->                                                     
      zt_slot_ok (d_t d) e' ->                                         
      bytes_tfp_new (tfp (d_t d) LA HA) pv' e' ->                                                                                      
      slot_blk e' ->                                                                                                      
      librepPx m' (sd_h d (set_nth i (d_h d) e')) (set_nth i ps pv') LA LBL HA.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map trep_frame.
    intros m m' d ps LA LBL HA i e' pv' LR Hi Hperm AG SR' APn NW ZOK BTn SBn.
    pose proof (lu_replace m m' d ps LA LBL HA i e' pv' [] [] LR Hi I ltac:(intros b x Hb; destruct Hb) Hperm AG SR' APn NW ZOK BTn SBn) as R.
    cbn [map app] in R. replace (sd_blocks (sd_h d (set_nth i (d_h d) e')) (d_blocks d)) with (sd_h d (set_nth i (d_h d) e')) in R by (destruct d; reflexivity).
    exact R.
  Qed.
                                                                                                                              
                                                                          
  Lemma lux_words_apart : forall m d ps LA LBL HA, librepPx m d ps LA LBL HA -> slot_words_apart (d_h d) ps.
  Proof using . intros m d ps LA LBL HA (_ & _ & _ & _ & _ & _ & _ & _ & DW & _). exact DW. Qed.
  Lemma lux_words_same : forall m d ps LA LBL HA i, librepPx m d ps LA LBL HA -> (i < 16)%nat -> h_p (nth i (d_h d) h_empty) <> None ->
      ~ (exists fd, h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd)) ->                                                                 
      forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> nth i ps 0.
  Proof using .
    intros m d ps LA LBL HA i (_ & _ & _ & _ & _ & _ & _ & _ & DW & _) Hi Oi NFi j Hj NE Oj.
    exact (DW j i Hj Hi NE Oj Oi (fun X => NFi (proj2 X))).
  Qed.
                                                                                                 
  Lemma lux_slot_ok : forall m d ps LA LBL HA i, librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      zt_slot_ok (d_t d) (nth i (d_h d) h_empty).
  Proof using .
    intros m d ps LA LBL HA i LX Hi.
    apply ztinv_slot; [exact (lux_ztinv m d ps LA LBL HA LX)| rewrite (lux_h16 m d ps LA LBL HA LX); exact Hi].
  Qed.
                                                                                                                        
  Lemma bytes_tfp_new_lib : forall T pv e, lib_payload (h_p e) = true -> bytes_tfp_new T pv e.
  Proof using . intros T pv e HL. unfold bytes_tfp_new. destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try discriminate HL; exact I. Qed.
                                                                                            
  Lemma lux_bytes_new_same : forall m d ps LA LBL HA i e, librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      h_p e = h_p (nth i (d_h d) h_empty) -> bytes_tfp_new (tfp (d_t d) LA HA) (nth i ps 0) e.
  Proof using .
    intros m d ps LA LBL HA i e LX Hi E. unfold bytes_tfp_new. rewrite E.
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:EP; try exact I;
      intros a Ha Ht; exact (lux_bytes_tfp m d ps LA LBL HA LX i a bs Hi ltac:(auto) Ha Ht).
  Qed.
                                                                                                                                 
                                                                                                                  
  Lemma librepP_open : forall m d ps LA LBL, librepP m d ps LA LBL -> exists HA, librepPx m d ps LA LBL HA.
  Proof using . intros m d ps LA LBL H. exact H. Qed.

                                                                                                                                   
                                                                                                                              
  Theorem lu_kill : forall m d ps LA LBL HA i F,
      librepPx m d ps LA LBL HA -> (i < 16)%nat -> List.NoDup (map fst (d_blocks d)) ->
      Permutation F (obj_blks (h_p (nth i (d_h d) h_empty))) ->
      librepPx m (sd_blocks (hclr (N.of_nat i) d) (brems F (d_blocks d))) (set_nth i ps 0) LA (lrems F (d_blocks d) LBL) HA.
  Proof using srep_def_map srep_inf_map.
    intros m d ps LA LBL HA i F (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) Hi ND HF.
    unfold librepPx, hclr. rewrite set_nthN_set_nth, Nat2N.id. cbn [d_t d_blocks d_h sd_h sd_blocks]. rewrite !length_set_nth.
                                                                                                          
    assert (NDs : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty))) -> ~ In b F).
    { intros j b Hj NE Hb HbF. apply (slots_disjoint (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb).
      eapply Permutation_in; [exact HF| exact HbF]. }
    split; [exact ST|]. split; [split; [exact TR|]| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                       split; [apply words_apart_clear; assumption| split; [exact (ztinv_clear d i ZI)| split]]]]]]]]].
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. apply slot_rep_empty.
      + rewrite !nth_set_nth_other by exact NE. eapply slot_rep_map; [apply SL; exact Hj|].
        intros b Hb. apply bmap_rems; [exact ND| exact (OWN j b Hj NE Hb)| exact LR].
    - apply lbl_rel_rems. exact LR.
    - rewrite brems_rapply.
      pose proof (slots_blks_set_nth (d_h d) i h_empty ltac:(lia)) as P. cbn [h_p obj_blks] in P. rewrite app_nil_r in P.
      apply (rapply_frees_perm F []). etransitivity; [exact PM|].
      etransitivity; [| apply Permutation_app; [symmetry; exact HF| apply Permutation_refl]].
      etransitivity; [| apply Permutation_app_comm]. symmetry. exact P.
    - intros j a Hj HLj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. destruct HLj as [(? & ? & E)|(? & ? & E)]; discriminate E.                                      
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HBj as [E|E]; discriminate E.
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
    - unfold DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He; try rewrite set_nthN_set_nth, Nat2N.id in He;
      destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact I| exact (DB e He')].                     
  Qed.

                                                                                                                               
                                                                                                     

                                                                           
                                                                                                                                
                                                                                                                                 
                                                                                                         
                                                                           
  Lemma in_firstn_in {A} (n : nat) (l : list A) x : In x (firstn n l) -> In x l.
  Proof using . intros H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.
  Lemma lib_arena_sub : forall LA b, In b (lib_arena LA) -> In b LA.
  Proof using . intros LA b. unfold lib_arena. apply in_firstn_in. Qed.

                                                                                                    
  Lemma ids_apart_parts : forall (X L1 L2 : list block) b1 b2, List.NoDup (map blk_id (X ++ L1 ++ L2)) -> In b1 L1 -> In b2 L2 -> blk_id b1 <> blk_id b2.
  Proof using .
    intros X L1 L2 b1 b2 ND H1 H2 E. rewrite !map_app in ND. apply NoDup_app_remove_l in ND.
    apply (nodup_app_disj _ _ (blk_id b1) ND); [apply in_map; exact H1| rewrite E; apply in_map; exact H2].
  Qed.
  Lemma ids_apart_vals : forall (L : list block) b1 b2, List.NoDup (map blk_id L) -> In b1 L -> In b2 L -> b1 <> b2 -> blk_id b1 <> blk_id b2.
  Proof using .
    intros L b1 b2 ND H1 H2 NE E.
    destruct (In_nth_error _ _ H1) as [k1 K1]. destruct (In_nth_error _ _ H2) as [k2 K2].
    assert (L1 : (k1 < length L)%nat) by (destruct (Nat.lt_ge_cases k1 (length L)) as [LT|GE]; [exact LT| rewrite (proj2 (nth_error_None L k1) GE) in K1; discriminate K1]).
    assert (Hk : k1 = k2).
    { apply (proj1 (NoDup_nth_error _) ND k1 k2); [rewrite length_map; exact L1|]. rewrite !nth_error_map, K1, K2. cbn. rewrite E. reflexivity. }
    subst k2. rewrite K1 in K2. injection K2 as ->. exact (NE eq_refl).
  Qed.
                                                                               
  Lemma bmap_apart_ids : forall (bl : list (N * (bptr * Z))) LBL b b' B B', lbl_rel bl LBL -> List.NoDup (map blk_id LBL) -> b <> b' ->
      bmap bl LBL b = Some B -> bmap bl LBL b' = Some B' -> blk_id B <> blk_id B'.
  Proof using .
    induction bl as [|[b0 [p0 n0]] bl IH]; intros LBL b b' B B' LR ND NE E E'; destruct LBL as [|blk LBL]; cbn in E, E'; try discriminate E.
    cbn in LR. destruct LR as (_ & _ & LR). cbn [map] in ND. inversion ND as [|x l NI ND']; subst.
    destruct (N.eqb_spec b0 b) as [<-|N1]; destruct (N.eqb_spec b0 b') as [<-|N2].
    - exact (False_ind _ (NE eq_refl)).
    - injection E as <-. intros EQ. apply NI. rewrite EQ. apply in_map. eapply bmap_In. exact E'.
    - injection E' as <-. intros EQ. apply NI. rewrite <- EQ. apply in_map. eapply bmap_In. exact E.
    - exact (IH LBL b b' B B' LR ND' NE E E').
  Qed.
                                                                                                         
  Lemma rheap_apart : forall s L m b1 b2 a, RHEAP s L m -> In b1 L -> In b2 L -> blk_id b1 <> blk_id b2 ->
      blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> ~ (blk_addr b2 <= a < blk_addr b2 + blk_size b2).
  Proof using . intros s L m b1 b2 a HP H1 H2 NE Ra. pose proof (RHEAP_blocks_disjoint_proof s L m b1 b2 HP H1 H2 NE). lia. Qed.
                                                                                                                            
                                                                                                                                
  Lemma rheap_floor : forall s LB m b, RHEAP s LB m -> In b LB -> 4096 <= blk_addr b.
  Proof using .
    intros s LB m b (st & LB0 & HP & _ & MR & [_ AR]) HIN.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
    assert (IN0 : In b LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact HIN]).
    destruct (rblock_inside st LB0 m b MF MR IN0) as (r & g & idx & _ & _ & _ & LOB & _ & _ & Rg4 & _). lia.
  Qed.
  Lemma rheap_not_statics : forall s L m b a, RHEAP s L m -> In b L -> blk_addr b <= a < blk_addr b + blk_size b ->
      ~ (PDSL_STATICS <= a < PDSL_STATICS + 88).
  Proof using . intros s L m b a HP Hb Ra. pose proof (RHEAP_block_range_proof s L m b HP Hb) as (Rg1 & Rg2 & Rg3 & Rg4 & Rg5). unfold PDSL_STATICS. lia. Qed.
                                                                                                                               
  Lemma slot_rep_blk : forall m L HA LA pv e, slot_rep m L HA LA pv e -> h_p e <> None ->
      (forall g, h_p e <> Some (ZO_gz g)) -> (forall fd, h_p e <> Some (ZO_fd fd)) ->                                                          
      exists blk n, In blk (lib_arena LA) /\ pv = blk_addr blk + 16 /\ 16 + n <= blk_size blk /\ 0 <= n
                    /\ (forall a, slot_fp L pv e a -> (pv <= a < pv + n) \/ fp_blks L (obj_blks (h_p e)) a).
  Proof using .
    intros m L HA LA pv e (K & HP & R) HN HG HF. unfold slot_fp.
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|];
      [| | | | exact (False_ind _ (HG g eq_refl))| exact (False_ind _ (HF fd eq_refl))| exact (False_ind _ (HN eq_refl))].
    - destruct R as (_ & _ & (blk & Hblk & E & Rn)). exists blk, (zlength bs). unfold zlength in *. split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [lia| intros a Ha; left; exact Ha]]]].
    - destruct R as (_ & _ & (blk & Hblk & E & Rn)). exists blk, (zlength bs). unfold zlength in *. split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [lia| intros a Ha; left; exact Ha]]]].
    - destruct R as [(blk & Hblk & E & Rn) _]. exists blk, (Z.of_N SIZEOF_z_stream). split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [cbv; discriminate| intros a [Ha|Ha]; [left; exact Ha| right; exact Ha]]]]].
    - destruct R as [(blk & Hblk & E & Rn) _]. exists blk, (Z.of_N SIZEOF_z_stream). split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [cbv; discriminate| intros a [Ha|Ha]; [left; exact Ha| right; exact Ha]]]]].
  Qed.
                                                                                                                       
  Lemma slot_fp_split : forall m L HA LA pv e a, slot_rep m L HA LA pv e -> slot_fp L pv e a ->
      (exists blk n, In blk (lib_arena LA) /\ pv = blk_addr blk + 16 /\ 16 + n <= blk_size blk /\ 0 <= n /\ pv <= a < pv + n)
      \/ fp_blks L (obj_blks (h_p e)) a.
  Proof using .
    intros m L HA LA pv e a (K & HP & R) Ha. unfold slot_fp in Ha.
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|].
    - left. destruct R as (_ & _ & (blk & Hblk & E & Rn)). exists blk, (zlength bs).
      split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [unfold zlength; lia| exact Ha]]]].
    - left. destruct R as (_ & _ & (blk & Hblk & E & Rn)). exists blk, (zlength bs).
      split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [unfold zlength; lia| exact Ha]]]].
    - destruct Ha as [Ha|Ha]; [left| right; exact Ha]. destruct R as [(blk & Hblk & E & Rn) _]. exists blk, (Z.of_N SIZEOF_z_stream).
      split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [cbv; discriminate| exact Ha]]]].
    - destruct Ha as [Ha|Ha]; [left| right; exact Ha]. destruct R as [(blk & Hblk & E & Rn) _]. exists blk, (Z.of_N SIZEOF_z_stream).
      split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [cbv; discriminate| exact Ha]]]].
    - right. exact Ha.                                                    
    - destruct Ha.                           
    - destruct Ha.
  Qed.
  Lemma slot_fp_some : forall L pv e a, slot_fp L pv e a -> h_p e <> None.
  Proof using . intros L pv e a Hs E0. unfold slot_fp in Hs. rewrite E0 in Hs. exact Hs. Qed.

                                                                                                             
  Theorem lux_apart_blks : forall m d ps LA LBL HA s LB i j a,
      librepPx m d ps LA LBL HA -> RHEAP s (LB ++ LA ++ LBL) m -> List.NoDup (map fst (d_blocks d)) ->
      (i < 16)%nat -> (j < 16)%nat -> i <> j ->
      fp_blks (bmap (d_blocks d) LBL) (obj_blks (h_p (nth i (d_h d) h_empty))) a ->
      ~ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a
      /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ tfp (d_t d) LA HA a.
  Proof using trep_fp.
    intros m d ps LA LBL HA s LB i j a (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) HP ND Hi Hj NE (b & B & Hb & EB & Ra).
    pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (NDL : List.NoDup (map blk_id LBL)) by (rewrite !map_app in NDH; apply NoDup_app_remove_l in NDH; apply NoDup_app_remove_l in NDH; exact NDH).
    pose proof (bmap_In _ _ _ _ EB) as INB.
    assert (INB3 : In B (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INB).
    assert (AR : forall blk, In blk (lib_arena LA) -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
    { intros blk Hblk. apply (rheap_apart s _ m B blk a HP INB3); [apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hblk| | exact Ra].
      apply not_eq_sym. apply (ids_apart_parts LB LA LBL); [exact NDH| apply lib_arena_sub; exact Hblk| exact INB]. }
    split; [| split; [eapply rheap_not_statics; [exact HP| exact INB3| exact Ra]|]].
    - intros Hs. destruct (slot_fp_split _ _ _ _ _ _ _ (SL j Hj) Hs) as [(blk & n & Hblk & Epv & Rn & Hn & Ha)|(b' & B' & Hb' & EB' & Ra')].           
      + apply (AR blk Hblk). lia.
      + assert (NEb : b <> b').
        { intros <-. eapply (slots_disjoint (d_h d) i j b); [eapply Permutation_NoDup; [exact PM| exact ND]| exact NE| lia| lia| exact Hb| exact Hb']. }
        apply (rheap_apart s _ m B B' a HP INB3); [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact EB'
          | exact (bmap_apart_ids _ _ b b' B B' LR NDL NEb EB EB')| exact Ra| exact Ra'].
    - intros Ht. destruct (trep_fp _ _ _ _ _ TR Ht) as [Hh|(blk & Hblk & Rb)].
      + unfold ihdr_range in Hh. apply (rheap_not_statics s _ m B a HP INB3 Ra). lia.
      + exact (AR blk Hblk Rb).
  Qed.

                                 

   
  Theorem lux_apart_strm : forall m d ps LA LBL HA s LB i a,
      librepPx m d ps LA LBL HA -> RHEAP s (LB ++ LA ++ LBL) m -> List.NoDup (map fst (d_blocks d)) ->
      (i < 16)%nat ->
      ((exists z ds, h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st))) ->
                                                                                                            
      fp_strm (nth i ps 0) a ->
      ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ tfp (d_t d) LA HA a
      /\ (forall j, (j < 16)%nat -> j <> i -> nth j ps 0 <> nth i ps 0 -> ~ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a).
  Proof using .
    intros m d ps LA LBL HA s LB i a (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) HP ND Hi HLi Hs.
    pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    destruct (SL i Hi) as (K & HPi & R).
    assert (Bi : exists blk, In blk (lib_arena LA) /\ nth i ps 0 = blk_addr blk + 16 /\ 16 + Z.of_N SIZEOF_z_stream <= blk_size blk).
    { destruct HLi as [(z0 & ds0 & E0)|(z0 & st0 & E0)]; rewrite E0 in R;           
        destruct (proj1 R) as (blk & Hb & E1 & Rg1); (exists blk; split; [apply pay_arena_sub; exact Hb| split; assumption]). }
    destruct Bi as (B & INB & Epv & Rsz).
    assert (INB3 : In B (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact INB).
    assert (Ra : blk_addr B <= a < blk_addr B + blk_size B) by (unfold fp_strm in Hs; lia).
    split; [eapply rheap_not_statics; [exact HP| exact INB3| exact Ra]|]. split; [intros Ht; exact (AP i a Hi HLi Hs Ht)|].
    intros j Hj NE NW Hsj.
    destruct (slot_fp_split _ _ _ _ _ _ _ (SL j Hj) Hsj) as [(blk & n & Hblk & Epj & Rn & Hn & Ha)|(b' & B' & Hb' & EB' & Ra')].           
    -                                              
      apply (rheap_apart s _ m B blk a HP INB3); [apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hblk| | exact Ra| lia].
      apply (ids_apart_vals (LB ++ LA ++ LBL)); [exact NDH| exact INB3| apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hblk|].
      intros <-. apply NW. lia.
    -                                                           
      apply (rheap_apart s _ m B B' a HP INB3); [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact EB'| | exact Ra| exact Ra'].
      apply (ids_apart_parts LB LA LBL); [exact NDH| apply lib_arena_sub; exact INB| eapply bmap_In; exact EB'].
  Qed.

                                                                                                                                
                                                                                                                           
  Theorem lux_fresh : forall m d ps LA LBL HA s LB blk m',
      librepPx m d ps LA LBL HA -> RHEAP s (LB ++ (blk :: LA) ++ LBL) m' -> 0 < blk_size blk ->
      16 < blk_size blk ->                                                                                                             
      (forall a, blk_addr blk <= a < blk_addr blk + blk_size blk ->
          ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ tfp (d_t d) LA HA a /\ ~ tfp (d_t d) (blk :: LA) HA a
          /\ forall j, (j < 16)%nat -> ~ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)
      /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> blk_addr blk + 16).
  Proof using trep_fp trep_arena.                                       
    intros m d ps LA LBL HA s LB blk m' (ST & (TR & SL) & LR & PM & AP & HL4 & H16 & P16 & DW & ZI) HP Hsz Hsz16.
    assert (HL : (3 <= length LA)%nat) by lia.
    pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (INK : In blk (LB ++ (blk :: LA) ++ LBL)) by (apply in_or_app; right; left; reflexivity).
    assert (IDS : forall x, In x LA \/ In x LBL -> blk_id blk <> blk_id x).
    { intros x Hx. apply (ids_apart_parts LB [blk] (LA ++ LBL)); [exact NDH| left; reflexivity| apply in_or_app; exact Hx]. }
    assert (INX : forall x, In x LA \/ In x LBL -> In x (LB ++ (blk :: LA) ++ LBL)).
    { intros x [Hx|Hx]; apply in_or_app; right; [right; apply in_or_app; left; exact Hx| right; apply in_or_app; right; exact Hx]. }
    assert (AX : forall x a, In x LA \/ In x LBL -> blk_addr blk <= a < blk_addr blk + blk_size blk -> ~ (blk_addr x <= a < blk_addr x + blk_size x)).
    { intros x a Hx Ra. exact (rheap_apart s _ m' blk x a HP INK (INX x Hx) (IDS x Hx) Ra). }
    split.
    - intros a Ra.
      assert (NT : ~ tfp (d_t d) LA HA a).
      { intros Ht. destruct (trep_fp _ _ _ _ _ TR Ht) as [Hh|(x & Hx & Rx)].
        + unfold ihdr_range in Hh. apply (rheap_not_statics s _ m' blk a HP INK Ra). lia.
        + exact (AX x a (or_introl (lib_arena_sub _ _ Hx)) Ra Rx). }
      split; [exact (rheap_not_statics s _ m' blk a HP INK Ra)|]. split; [exact NT|]. split; [intros Ht; exact (NT (proj2 (trep_arena _ _ _ _ blk TR HL) a Ht))|].
      intros j Hj Hs. destruct (slot_fp_split _ _ _ _ _ _ _ (SL j Hj) Hs) as [(x & n & Hx & Epj & Rn & Hn & Ha)|(b' & B' & Hb' & EB' & Ra')].           
      + apply (AX x a (or_introl (lib_arena_sub _ _ Hx)) Ra). lia.
      + exact (AX B' a (or_intror (bmap_In _ _ _ _ EB')) Ra Ra').
    - intros j Hj HN E. pose proof (SL j Hj) as SLj.
      destruct (h_p (nth j (d_h d) h_empty)) as [o|] eqn:EJ; [| exact (HN eq_refl)].
      destruct o as [bs|bs|z ds|z st|g|fd].
      1-4: destruct (slot_rep_blk _ _ _ _ _ _ SLj ltac:(rewrite EJ; discriminate) ltac:(intros ? C; rewrite EJ in C; discriminate C)
                                   ltac:(intros ? C; rewrite EJ in C; discriminate C)) as (x & n & Hx & Epj & Rn & Hn & FP);
           apply (AX x (blk_addr blk) (or_introl (lib_arena_sub _ _ Hx))); lia.
      +                                                                                                                      
        destruct SLj as (_ & _ & R). rewrite EJ in R. destruct R as [GI _].
        destruct GI as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & Hs & _) & _).
        destruct Hs as (k & Hk & Ek & Rk).
        apply (AX k (blk_addr blk + 16) (or_intror (bmap_In _ _ _ _ Hk))); lia.
      +                                                                                                
        destruct SLj as (_ & _ & R). rewrite EJ in R. destruct R as (Epv & _ & Fb).
        pose proof (rheap_floor s _ m' blk HP INK) as FL. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD in Fb. lia.
  Qed.                                         

                                                                           
                                                                                                                
                                                                           
  Lemma bmap_some_ids : forall bl LBL b k, bmap bl LBL b = Some k -> In b (map fst bl).
  Proof using .
    induction bl as [|[b0 pn] bl IH]; intros [|k0 LBL] b k E; cbn in E |- *; try discriminate E.
    destruct (N.eqb_spec b0 b) as [->|NE]; [left; reflexivity| right; exact (IH LBL b k E)].
  Qed.
  Lemma bmap_lbl_some : forall bl LBL b, lbl_rel bl LBL -> In b (map fst bl) -> exists k, bmap bl LBL b = Some k.
  Proof using .
    induction bl as [|[b0 [p0 n0]] bl IH]; intros [|k0 LBL] b LR Hb; cbn in LR, Hb |- *; try contradiction.
    destruct (N.eqb_spec b0 b) as [->|NE]; [exists k0; reflexivity|].
    destruct Hb as [E|Hb]; [exfalso; exact (NE E)| exact (IH LBL b (proj2 (proj2 LR)) Hb)].
  Qed.
  Lemma slot_words_same_occ : forall (h : list (handle zobj)) ps i e, slot_words_apart h ps -> (i < length h)%nat ->
      h_p (nth i h h_empty) <> None -> h_p e <> None ->
      ~ (exists fd, h_p (nth i h h_empty) = Some (ZO_fd fd)) ->                                                                                 
      slot_words_apart (set_nth i h e) ps.
  Proof using .
    intros h ps i e DW Hi Oi Oe NFi j1 j2 H1 H2 NE O1 O2 FD.
    assert (OC : forall j, h_p (nth j (set_nth i h e) h_empty) <> None -> h_p (nth j h h_empty) <> None).
    { intros j Oj. destruct (Nat.eq_dec j i) as [->|N]; [exact Oi| rewrite nth_set_nth_other in Oj by exact N; exact Oj]. }
    assert (FC : forall j, (exists fd, h_p (nth j h h_empty) = Some (ZO_fd fd)) ->
                 exists fd, h_p (nth j (set_nth i h e) h_empty) = Some (ZO_fd fd)).
    { intros j Fj. destruct (Nat.eq_dec j i) as [->|N]; [exfalso; exact (NFi Fj)| rewrite nth_set_nth_other by exact N; exact Fj]. }
    exact (DW j1 j2 H1 H2 NE (OC j1 O1) (OC j2 O2) (fun X => FD (conj (FC j1 (proj1 X)) (FC j2 (proj2 X))))).
  Qed.

  Lemma lu_refile_strm : forall m m' d d' ps LA LBL LBL' HA i e' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) s LB,
      librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      ((exists z ds, h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st))) ->
      d_h d' = set_nth i (d_h d) e' ->
      zt_win (d_t d') = zt_win (d_t d) -> zt_ihdr (d_t d') = zt_ihdr (d_t d) -> zt_heads (d_t d') = zt_heads (d_t d) ->
      zt_ibufs (d_t d') = zt_ibufs (d_t d) ->
      incl F (obj_blks (h_p (nth i (d_h d) h_empty))) ->
      d_blocks d' = nb ++ brems F (d_blocks d) -> LBL' = NL ++ lrems F (d_blocks d) LBL -> lbl_rel nb NL ->
      List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
      Permutation (map fst (d_blocks d')) (slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
      RHEAP s (LB ++ LA ++ LBL) m ->
      (forall a, in_block (lrems (obj_blks (h_p (nth i (d_h d) h_empty))) (d_blocks d) LBL) a
                 \/ (in_block (lib_arena LA) a /\ ~ (nth i ps 0 <= a < nth i ps 0 + 112))
                 \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
      slot_rep m' (bmap (d_blocks d') LBL') HA LA (nth i ps 0) e' ->
      ((exists z ds, h_p e' = Some (ZO_def z ds)) \/ (exists z st, h_p e' = Some (ZO_inf z st))) ->
      slot_blk e' ->
      librepPx m' d' ps LA LBL' HA.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map tfp_t trep_fp trep_frame trep_t.
    intros m m' d d' ps LA LBL LBL' HA i e' F nb NL s LB LX Hi HS Eh Ew Ei Ehd Eib HF Eb EL Hnb ND ND' PM' ZI' HP AG SR' HS' SB.
    pose proof LX as (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB).
    assert (Oi : h_p (nth i (d_h d) h_empty) <> None) by (destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E; discriminate).
    assert (NFi : ~ (exists fd, h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd)))                                                
      by (intros (fd & Efd); destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E in Efd; discriminate Efd).
    assert (Oe : h_p e' <> None) by (destruct HS' as [(? & ? & E)|(? & ? & E)]; rewrite E; discriminate).
    assert (TF : forall a, tfp (d_t d') LA HA a -> tfp (d_t d) LA HA a) by (intros a; apply tfp_t; assumption).
    assert (NDs : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
                                                                                  
    assert (APJ : forall j a, (j < 16)%nat -> j <> i -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
                  ~ (nth i ps 0 <= a < nth i ps 0 + 112)).
    { intros j a Hj NE Hs Ha.
      pose proof (DW j i Hj Hi NE (slot_fp_some _ _ _ _ Hs) Oi (fun X => NFi (proj2 X))) as NW.
      destruct (lux_apart_strm m d ps LA LBL HA s LB i a LX HP ND Hi HS ltac:(unfold fp_strm; cbv [SIZEOF_z_stream]; lia)) as (_ & _ & X).
      exact (X j Hj NE NW Hs). }
                                                                    
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty)))
                  -> ~ In b (obj_blks (h_p (nth i (d_h d) h_empty)))).
    { intros j b Hj NE Hb Hbi. exact (slots_disjoint (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb Hbi). }
    assert (MAPJ : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty))) ->
                   bmap (nb ++ brems F (d_blocks d)) (NL ++ lrems F (d_blocks d) LBL) b = bmap (d_blocks d) LBL b).
    { intros j b Hj NE Hb.
      assert (NF : ~ In b F) by (intros Hf; exact (OWN j b Hj NE Hb (HF b Hf))).
      assert (Hbl : In b (map fst (d_blocks d))) by (eapply slot_ids_in; [exact PM| exact Hb]).
      destruct (bmap_lbl_some _ _ _ LR Hbl) as (k & Ek).
      assert (Ek' : bmap (brems F (d_blocks d)) (lrems F (d_blocks d) LBL) b = Some k)
        by (rewrite bmap_rems; [exact Ek| exact ND| exact NF| exact LR]).
      assert (NIN : ~ In b (map fst nb)).
      { intros Hin. rewrite Eb, map_app in ND'. exact (nodup_app_disj _ _ b ND' Hin (bmap_some_ids _ _ _ _ Ek')). }
      rewrite (bmap_app_new nb NL (brems F (d_blocks d)) (lrems F (d_blocks d) LBL) b Hnb NIN). rewrite Ek', Ek. reflexivity. }
    unfold librepPx, DEF_BLK. rewrite Eh, Eb, EL. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                        split; [apply slot_words_same_occ; [exact DW| lia| exact Oi| exact Oe| exact NFi]| split; [exact ZI'| split]]]]]]]]]].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; right; right; try rewrite Hsz in Ha;
         cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_t; [| exact Ew| exact Ei| exact Ehd| exact Eib].
      eapply trep_frame; [exact TR|]. intros a Ha. apply AG.
      destruct (trep_fp _ _ _ _ _ TR Ha) as [Hh|Hb]; [right; right; unfold ihdr_range in Hh; lia|].
      right; left. split; [exact Hb|]. intros Hr. exact (AP i a Hi HS ltac:(unfold fp_strm; cbv [SIZEOF_z_stream]; lia) Ha).
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same by lia. rewrite <- Eb, <- EL. exact SR'.
      + rewrite nth_set_nth_other by exact NE. eapply slot_rep_map.
        * eapply slot_rep_frame; [apply SL; exact Hj|]. intros a Ha. apply AG.
          destruct (slot_fp_split _ _ _ _ _ _ _ (SL j Hj) Ha) as [(blk & n & Hblk & Epj & Rn & Hn & Hr)|(b & k & Hb & Ek & Rk)].
          -- right; left. split; [exists blk; split; [exact Hblk| lia]| exact (APJ j a Hj NE Ha)].
          -- left. exists k. split; [| exact Rk].
             assert (Ek' : bmap (brems (obj_blks (h_p (nth i (d_h d) h_empty))) (d_blocks d)) (lrems (obj_blks (h_p (nth i (d_h d) h_empty))) (d_blocks d) LBL) b = Some k)
               by (rewrite bmap_rems; [exact Ek| exact ND| exact (OWN j b Hj NE Hb)| exact LR]).
             eapply bmap_In. exact Ek'.
        * intros b Hb. exact (MAPJ j b Hj NE Hb).
    - apply lbl_rel_app; [exact Hnb| apply lbl_rel_rems; exact LR].
    - rewrite <- Eb, <- Eh. exact PM'.
    - intros j a Hj HLj Hs Ht. apply TF in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + exact (AP i a Hi HS Hs Ht).
      + rewrite nth_set_nth_other in HLj by exact NE. exact (AP j a Hj HLj Hs Ht).
    - intros j a bs Hj HBj Hs Ht. apply TF in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HS' as [(? & ? & E)|(? & ? & E)]; rewrite E in HBj; destruct HBj as [E'|E']; discriminate E'.
      + rewrite nth_set_nth_other in HBj by exact NE. exact (BT j a bs Hj HBj Hs Ht).
    - intros e He. destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact SB| exact (DB e He')].
  Qed.

                                                                                                                            
                                                                                                                       
  Lemma lu_refile_gz : forall m m' d d' ps LA LBL LBL' HA i g e' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block),
      librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      h_p (nth i (d_h d) h_empty) = Some (ZO_gz g) ->
      d_h d' = set_nth i (d_h d) e' ->
      zt_win (d_t d') = zt_win (d_t d) -> zt_ihdr (d_t d') = zt_ihdr (d_t d) -> zt_heads (d_t d') = zt_heads (d_t d) ->
      zt_ibufs (d_t d') = zt_ibufs (d_t d) ->
      incl F (GzStateS.gz_blks g) ->
      d_blocks d' = nb ++ brems F (d_blocks d) -> LBL' = NL ++ lrems F (d_blocks d) LBL -> lbl_rel nb NL ->
      List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
      Permutation (map fst (d_blocks d')) (slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
      (forall a, in_block (lrems (GzStateS.gz_blks g) (d_blocks d) LBL) a \/ in_block (lib_arena LA) a
                 \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
      slot_rep m' (bmap (d_blocks d') LBL') HA LA (nth i ps 0) e' ->
      (exists g', h_p e' = Some (ZO_gz g')) ->
      librepPx m' d' ps LA LBL' HA.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map tfp_t trep_fp trep_frame trep_t.
    intros m m' d d' ps LA LBL LBL' HA i g e' F nb NL LX Hi Hg Eh Ew Ei Ehd Eib HF Eb EL Hnb ND ND' PM' ZI' AG SR' (g' & Eg').
    pose proof LX as (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB).
    assert (Oi : h_p (nth i (d_h d) h_empty) <> None) by (rewrite Hg; discriminate).
    assert (NFi : ~ (exists fd, h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd)))                                            
      by (intros (fd & Efd); rewrite Hg in Efd; discriminate Efd).
    assert (Oe : h_p e' <> None) by (rewrite Eg'; discriminate).
    assert (TF : forall a, tfp (d_t d') LA HA a -> tfp (d_t d) LA HA a) by (intros a; apply tfp_t; assumption).
    assert (NDs : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (EO : obj_blks (h_p (nth i (d_h d) h_empty)) = GzStateS.gz_blks g) by (rewrite Hg; reflexivity).
                                                                    
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty)))
                  -> ~ In b (GzStateS.gz_blks g)).
    { intros j b Hj NE Hb Hbi. rewrite <- EO in Hbi. exact (slots_disjoint (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb Hbi). }
    assert (MAPJ : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty))) ->
                   bmap (nb ++ brems F (d_blocks d)) (NL ++ lrems F (d_blocks d) LBL) b = bmap (d_blocks d) LBL b).
    { intros j b Hj NE Hb.
      assert (NF : ~ In b F) by (intros Hf; exact (OWN j b Hj NE Hb (HF b Hf))).
      assert (Hbl : In b (map fst (d_blocks d))) by (eapply slot_ids_in; [exact PM| exact Hb]).
      destruct (bmap_lbl_some _ _ _ LR Hbl) as (k & Ek).
      assert (Ek' : bmap (brems F (d_blocks d)) (lrems F (d_blocks d) LBL) b = Some k)
        by (rewrite bmap_rems; [exact Ek| exact ND| exact NF| exact LR]).
      assert (NIN : ~ In b (map fst nb)).
      { intros Hin. rewrite Eb, map_app in ND'. exact (nodup_app_disj _ _ b ND' Hin (bmap_some_ids _ _ _ _ Ek')). }
      rewrite (bmap_app_new nb NL (brems F (d_blocks d)) (lrems F (d_blocks d) LBL) b Hnb NIN). rewrite Ek', Ek. reflexivity. }
    unfold librepPx, DEF_BLK. rewrite Eh, Eb, EL. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                        split; [apply slot_words_same_occ; [exact DW| lia| exact Oi| exact Oe| exact NFi]| split; [exact ZI'| split]]]]]]]]]].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; right; right; try rewrite Hsz in Ha;
         cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_t; [| exact Ew| exact Ei| exact Ehd| exact Eib].
      eapply trep_frame; [exact TR|]. intros a Ha. apply AG.
      destruct (trep_fp _ _ _ _ _ TR Ha) as [Hh|Hb]; [right; right; unfold ihdr_range in Hh; lia| right; left; exact Hb].
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same by lia. rewrite <- Eb, <- EL. exact SR'.
      + rewrite nth_set_nth_other by exact NE. eapply slot_rep_map.
        * eapply slot_rep_frame; [apply SL; exact Hj|]. intros a Ha. apply AG.
          destruct (slot_fp_split _ _ _ _ _ _ _ (SL j Hj) Ha) as [(blk & n & Hblk & Epj & Rn & Hn & Hr)|(b & k & Hb & Ek & Rk)].
          -- right; left. exists blk. split; [exact Hblk| lia].
          -- left. exists k. split; [| exact Rk].
             assert (Ek' : bmap (brems (GzStateS.gz_blks g) (d_blocks d)) (lrems (GzStateS.gz_blks g) (d_blocks d) LBL) b = Some k)
               by (rewrite bmap_rems; [exact Ek| exact ND| exact (OWN j b Hj NE Hb)| exact LR]).
             eapply bmap_In. exact Ek'.
        * intros b Hb. exact (MAPJ j b Hj NE Hb).
    - apply lbl_rel_app; [exact Hnb| apply lbl_rel_rems; exact LR].
    - rewrite <- Eb, <- Eh. exact PM'.
    - intros j a Hj HLj Hs Ht. apply TF in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. rewrite Eg' in HLj.
        destruct HLj as [(? & ? & E)|(? & ? & E)]; discriminate E.
      + rewrite nth_set_nth_other in HLj by exact NE. exact (AP j a Hj HLj Hs Ht).
    - intros j a bs Hj HBj Hs Ht. apply TF in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite Eg' in HBj. destruct HBj as [E'|E']; discriminate E'.
      + rewrite nth_set_nth_other in HBj by exact NE. exact (BT j a bs Hj HBj Hs Ht).
    - intros e He. destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [| exact (DB e He')].
      apply slot_blk_nondef. intros z ds E. rewrite Eg' in E. discriminate E.
  Qed.

  Lemma slot_rep_mono : forall m L HA HA' LA pv e, slot_rep m L HA LA pv e -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      slot_rep m L HA' LA pv e.
  Proof using srep_def_mono srep_inf_mono.
    intros m L HA HA' LA pv e (K & HP & R) M. split; [exact K|]. split; [exact HP|].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact R.
    - destruct R as [IA SR]. split; [exact IA| eapply srep_def_mono; [exact SR| exact M]].
    - destruct R as [IA SR]. split; [exact IA| eapply srep_inf_mono; [exact SR| exact M]].
  Qed.
  Lemma rheap_arena_apart : forall s LB LA LBL m b1 b2 a, RHEAP s (LB ++ LA ++ LBL) m -> In b1 LA -> In b2 LA ->
      blk_addr b1 <> blk_addr b2 -> blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> blk_addr b2 <= a < blk_addr b2 + blk_size b2 -> False.
  Proof using .
    intros s LB LA LBL m b1 b2 a HP H1 H2 NE Rg1 Rg2.
    pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (I1 : In b1 (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact H1).
    assert (I2 : In b2 (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact H2).
    assert (ID : blk_id b1 <> blk_id b2) by (apply (ids_apart_vals _ b1 b2 NDH I1 I2); intros ->; exact (NE eq_refl)).
    exact (rheap_apart s _ m b1 b2 a HP I1 I2 ID Rg1 Rg2).
  Qed.
                                                                                                            
  Lemma slot_fp_split_x : forall m d ps LA LBL HA j a, librepPx m d ps LA LBL HA -> (j < 16)%nat ->
      slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
      (exists blk n, In blk (lib_arena LA) /\ nth j ps 0 = blk_addr blk + 16 /\ 16 + n <= blk_size blk /\ 0 <= n
                     /\ nth j ps 0 <= a < nth j ps 0 + n /\ ~ tfp (d_t d) LA HA a)
      \/ fp_blks (bmap (d_blocks d) LBL) (obj_blks (h_p (nth j (d_h d) h_empty))) a.
  Proof using .
    intros m d ps LA LBL HA j a LX Hj Hs.
    pose proof (lux_slot_rep m d ps LA LBL HA LX j Hj) as (K & HP & R).
    pose proof (lux_strm_tfp m d ps LA LBL HA LX) as AP. pose proof (lux_bytes_tfp m d ps LA LBL HA LX) as BT.
    unfold slot_fp in Hs.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:E.
    - left. destruct R as (_ & _ & (blk & Hblk & E1 & Rn)). exists blk, (zlength bs).
      split; [apply pay_arena_sub; exact Hblk| split; [exact E1| split; [exact Rn| split; [unfold zlength; lia| split; [exact Hs|]]]]].
      intros Ht. exact (BT j a bs Hj (or_introl E) Hs Ht).
    - left. destruct R as (_ & _ & (blk & Hblk & E1 & Rn)). exists blk, (zlength bs).
      split; [apply pay_arena_sub; exact Hblk| split; [exact E1| split; [exact Rn| split; [unfold zlength; lia| split; [exact Hs|]]]]].
      intros Ht. exact (BT j a bs Hj (or_intror E) Hs Ht).
    - destruct Hs as [Hs|Hs]; [left| right; exact Hs]. destruct R as [(blk & Hblk & E1 & Rn) _]. exists blk, (Z.of_N SIZEOF_z_stream).
      split; [apply pay_arena_sub; exact Hblk| split; [exact E1| split; [exact Rn| split; [cbv; discriminate| split; [exact Hs|]]]]].
      intros Ht. exact (AP j a Hj (or_introl (ex_intro _ z (ex_intro _ ds E))) Hs Ht).
    - destruct Hs as [Hs|Hs]; [left| right; exact Hs]. destruct R as [(blk & Hblk & E1 & Rn) _]. exists blk, (Z.of_N SIZEOF_z_stream).
      split; [apply pay_arena_sub; exact Hblk| split; [exact E1| split; [exact Rn| split; [cbv; discriminate| split; [exact Hs|]]]]].
      intros Ht. exact (AP j a Hj (or_intror (ex_intro _ z (ex_intro _ st E))) Hs Ht).
    - right. exact Hs.
    - destruct Hs.
    - destruct Hs.
  Qed.

  Lemma lu_refile_gen : forall m m' d d' ps LA LBL LBL' HA HA' i e' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) s LB
      (FRESH : Z -> Prop),
      librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      ((exists z ds, h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st))) ->
      d_h d' = set_nth i (d_h d) e' ->
      (forall a h, HA a = Some h -> HA' a = Some h) ->
      trep m' (d_t d') LA HA' ->
      (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/ FRESH a) ->
      (forall a, FRESH a ->
         (exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                      /\ forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> blk_addr blk + 16)
         /\ ~ (nth i ps 0 <= a < nth i ps 0 + 112)) ->
      incl F (obj_blks (h_p (nth i (d_h d) h_empty))) ->
      d_blocks d' = nb ++ brems F (d_blocks d) -> LBL' = NL ++ lrems F (d_blocks d) LBL -> lbl_rel nb NL ->
      List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
      Permutation (map fst (d_blocks d')) (slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
      RHEAP s (LB ++ LA ++ LBL) m ->
      (forall a, in_block (lrems (obj_blks (h_p (nth i (d_h d) h_empty))) (d_blocks d) LBL) a
                 \/ (in_block (lib_arena LA) a /\ ~ (nth i ps 0 <= a < nth i ps 0 + 112) /\ ~ tfp (d_t d) LA HA a /\ ~ FRESH a)
                 \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
      slot_rep m' (bmap (d_blocks d') LBL') HA' LA (nth i ps 0) e' ->
      ((exists z ds, h_p e' = Some (ZO_def z ds)) \/ (exists z st, h_p e' = Some (ZO_inf z st))) ->
      slot_blk e' ->
      librepPx m' d' ps LA LBL' HA'.
  Proof using srep_def_frame srep_def_map srep_def_mono srep_inf_frame srep_inf_map srep_inf_mono.
    intros m m' d d' ps LA LBL LBL' HA HA' i e' F nb NL s LB FRESH LX Hi HS Eh MO TRm TFX FR HF Eb EL Hnb ND ND' PM' ZI' HP AG SR' HS' SB.
    pose proof LX as (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB).
    assert (Oi : h_p (nth i (d_h d) h_empty) <> None) by (destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E; discriminate).
    assert (NFi : ~ (exists fd, h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd)))                                                
      by (intros (fd & Efd); destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E in Efd; discriminate Efd).
    assert (Oe : h_p e' <> None) by (destruct HS' as [(? & ? & E)|(? & ? & E)]; rewrite E; discriminate).
    assert (NDs : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (APJ : forall j a, (j < 16)%nat -> j <> i -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
                  ~ (nth i ps 0 <= a < nth i ps 0 + 112)).
    { intros j a Hj NE Hs Ha.
      pose proof (DW j i Hj Hi NE (slot_fp_some _ _ _ _ Hs) Oi (fun X => NFi (proj2 X))) as NW.
      destruct (lux_apart_strm m d ps LA LBL HA s LB i a LX HP ND Hi HS ltac:(unfold fp_strm; cbv [SIZEOF_z_stream]; lia)) as (_ & _ & X).
      exact (X j Hj NE NW Hs). }
                                                                                                
    assert (NFR : forall j a B, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> In B LA -> nth j ps 0 = blk_addr B + 16 ->
                  blk_addr B <= a < blk_addr B + blk_size B -> ~ FRESH a).
    { intros j a B Hj Oj HB EB RB Hf. destruct (FR a Hf) as ((blk & Hblk & Rb & NWb) & _).
      apply (rheap_arena_apart s LB LA LBL m B blk a HP HB (lib_arena_sub _ _ Hblk)); [| exact RB| exact Rb].
      intros E. apply (NWb j Hj Oj). lia. }
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty)))
                  -> ~ In b (obj_blks (h_p (nth i (d_h d) h_empty)))).
    { intros j b Hj NE Hb Hbi. exact (slots_disjoint (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb Hbi). }
    assert (MAPJ : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty))) ->
                   bmap (nb ++ brems F (d_blocks d)) (NL ++ lrems F (d_blocks d) LBL) b = bmap (d_blocks d) LBL b).
    { intros j b Hj NE Hb.
      assert (NF : ~ In b F) by (intros Hf; exact (OWN j b Hj NE Hb (HF b Hf))).
      assert (Hbl : In b (map fst (d_blocks d))) by (eapply slot_ids_in; [exact PM| exact Hb]).
      destruct (bmap_lbl_some _ _ _ LR Hbl) as (k & Ek).
      assert (Ek' : bmap (brems F (d_blocks d)) (lrems F (d_blocks d) LBL) b = Some k)
        by (rewrite bmap_rems; [exact Ek| exact ND| exact NF| exact LR]).
      assert (NIN : ~ In b (map fst nb)).
      { intros Hin. rewrite Eb, map_app in ND'. exact (nodup_app_disj _ _ b ND' Hin (bmap_some_ids _ _ _ _ Ek')). }
      rewrite (bmap_app_new nb NL (brems F (d_blocks d)) (lrems F (d_blocks d) LBL) b Hnb NIN). rewrite Ek', Ek. reflexivity. }
                                                                                          
    assert (TFA : forall j a B n, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> In B LA -> nth j ps 0 = blk_addr B + 16 ->
                  16 + n <= blk_size B -> nth j ps 0 <= a < nth j ps 0 + n -> ~ tfp (d_t d) LA HA a -> ~ tfp (d_t d') LA HA' a).
    { intros j a B n Hj Oj HB EB Rn Ha NT Ht. destruct (TFX a Ht) as [Ht0|Hf]; [exact (NT Ht0)|].
      exact (NFR j a B Hj Oj HB EB ltac:(lia) Hf). }
    unfold librepPx, DEF_BLK. rewrite Eh, Eb, EL. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                        split; [apply slot_words_same_occ; [exact DW| lia| exact Oi| exact Oe| exact NFi]| split; [exact ZI'| split]]]]]]]]]].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; right; right; try rewrite Hsz in Ha;
         cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - exact TRm.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same by lia. rewrite <- Eb, <- EL. exact SR'.
      + rewrite nth_set_nth_other by exact NE. eapply slot_rep_mono; [| exact MO]. eapply slot_rep_map.
        * eapply slot_rep_frame; [apply SL; exact Hj|]. intros a Ha. apply AG.
          destruct (slot_fp_split_x m d ps LA LBL HA j a LX Hj Ha) as [(blk & n & Hblk & Epj & Rn & Hn & Hr & NT)|(b & k & Hb & Ek & Rk)].
          -- right; left. split; [exists blk; split; [exact Hblk| lia]|]. split; [exact (APJ j a Hj NE Ha)|]. split; [exact NT|].
             exact (NFR j a blk Hj (slot_fp_some _ _ _ _ Ha) (lib_arena_sub _ _ Hblk) Epj ltac:(lia)).
          -- left. exists k. split; [| exact Rk].
             assert (Ek' : bmap (brems (obj_blks (h_p (nth i (d_h d) h_empty))) (d_blocks d)) (lrems (obj_blks (h_p (nth i (d_h d) h_empty))) (d_blocks d) LBL) b = Some k)
               by (rewrite bmap_rems; [exact Ek| exact ND| exact (OWN j b Hj NE Hb)| exact LR]).
             eapply bmap_In. exact Ek'.
        * intros b Hb. exact (MAPJ j b Hj NE Hb).
    - apply lbl_rel_app; [exact Hnb| apply lbl_rel_rems; exact LR].
    - rewrite <- Eb, <- Eh. exact PM'.
    - intros j a Hj HLj Hs Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + destruct (TFX a Ht) as [Ht0|Hf]; [exact (AP i a Hi HS Hs Ht0)|].
        apply (proj2 (FR a Hf)). unfold fp_strm in Hs. cbv [SIZEOF_z_stream] in Hs. lia.
      + rewrite nth_set_nth_other in HLj by exact NE.
        pose proof (SL j Hj) as (_ & _ & R).
        assert (Bj : exists B, In B (pay_arena LA) /\ nth j ps 0 = blk_addr B + 16 /\ 16 + Z.of_N SIZEOF_z_stream <= blk_size B).
        { destruct HLj as [(z0 & ds0 & E0)|(z0 & st0 & E0)]; rewrite E0 in R; exact (proj1 R). }
        destruct Bj as (B & HB & EB & RB).
        refine (TFA j a B (Z.of_N SIZEOF_z_stream) Hj _ (lib_arena_sub _ _ (pay_arena_sub _ _ HB)) EB RB Hs (AP j a Hj HLj Hs) Ht).
        destruct HLj as [(? & ? & E0)|(? & ? & E0)]; rewrite E0; discriminate.
    - intros j a bs Hj HBj Hs Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HS' as [(? & ? & E)|(? & ? & E)]; rewrite E in HBj; destruct HBj as [E'|E']; discriminate E'.
      + rewrite nth_set_nth_other in HBj by exact NE.
        pose proof (SL j Hj) as (_ & _ & R).
        assert (Bj : exists B, In B (pay_arena LA) /\ nth j ps 0 = blk_addr B + 16 /\ 16 + zlength bs <= blk_size B).
        { destruct HBj as [E0|E0]; rewrite E0 in R; destruct R as (_ & _ & X); exact X. }
        destruct Bj as (B & HB & EB & RB).
        refine (TFA j a B (zlength bs) Hj _ (lib_arena_sub _ _ (pay_arena_sub _ _ HB)) EB RB Hs (BT j a bs Hj HBj Hs) Ht).
        destruct HBj as [E0|E0]; rewrite E0; discriminate.
    - intros e He. destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact SB| exact (DB e He')].
  Qed.


                                                                           
                                 


   
                                                                           
  Definition librepPat (LA0 : list block) (HA : Z -> option Z) : mem -> DS -> list Z -> list block -> list block -> Prop :=
    fun m d ps LA LBL => LA = LA0 /\ librepPx m d ps LA LBL HA.
  Definition MemInvSUcx (F : actxSU) (d : DS) (s : PState) (m : mem) (c : vmc) (LA : list block) (HA : Z -> option Z) : Prop :=
    MemInvSUc (librepPat LA HA) hpP F d s m c.
  Definition MemInvSUKcx (F : actxSU) (i : N) (pv : Z) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (HA : Z -> option Z) : Prop :=
    MemInvSUKc (librepPat LA HA) hpP F i pv d s m c LA LBL.
                                                                                                                               
                                                                
  Definition kill_stmtSUx (entry : Z) (act : DS -> Monad.M PState (unit * DS)) (pv : Z) (F : actxSU) (i : N) (d : DS) : Prop :=
    forall LA HA, kill_stmtSU.kill_stmtPSU (librepPat LA HA) hpP entry kill_stmtSU.KILL_STACK_SU kill_frame act pv F i d.                                     

  Lemma MemInvPKc_open : forall F i pv d s m c LA LBL,
      MemInvSUKc librepP hpP F i pv d s m c LA LBL -> exists HA, MemInvSUKc (librepPat LA HA) hpP F i pv d s m c LA LBL.
  Proof using .
    intros F i pv d s m c LA LBL H. unfold MemInvSUKc in H.                                  
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    lazymatch goal with X : librepP _ _ _ _ _ |- _ => destruct X as [HA HX] end.
    exists HA. unfold MemInvSUKc. repeat (split; [first [assumption| split; [reflexivity| assumption]]|]). assumption.
  Qed.
  Lemma MemInvPc_close : forall F d s m c LA HA, MemInvSUc (librepPat LA HA) hpP F d s m c -> MemInvSUc librepP hpP F d s m c.
  Proof using .
    intros F d s m c LA HA (LA' & LBL & H). exists LA', LBL.                    
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    lazymatch goal with X : librepPat _ _ _ _ _ _ _ |- _ => destruct X as [_ HX] end.
    repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
  Qed.
  Theorem kill_stmtP_of_x : forall entry act pv F i d, kill_stmtSUx entry act pv F i d -> kill_stmtSU.kill_stmtPSU librepP hpP entry kill_stmtSU.KILL_STACK_SU kill_frame act pv F i d.
  Proof using .
    intros entry act pv F i d KX. unfold kill_stmtSU.kill_stmtPSU. intros until LBL. intros AOK MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc HLOC HLOC2.
    destruct (MemInvPKc_open _ _ _ _ _ _ _ _ _ MK) as [HA MKx].
    eapply implM_mono with (Q := kill_stmtSU.kill_postPSU (librepPat LA HA) hpP kill_frame F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11); [pose proof (KX LA HA) as K; red in K; eapply K; eassumption|].
    intros [u d'] s' ms' P. unfold kill_stmtSU.kill_postPSU in P |- *.
    destruct P as (t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & FR' & fc' & m'' & E & FRM & MI & REST).
    exists t0', t1', t2', b0, b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', FR', fc', m''.
    split; [exact E|]. split; [exact FRM|]. split; [eapply MemInvPc_close; exact MI| exact REST].
  Qed.

                                                                           
                                                                                                                           
                                                                                                                 
                                                                                                          
                                                        
                                                                           
  Definition librepPH (HA : Z -> option Z) : mem -> DS -> list Z -> list block -> list block -> Prop :=
    fun m d ps LA LBL => librepPx m d ps LA LBL HA.

  Section AtH.
    Variable HA : Z -> option Z.
    #[local] Abbreviation LH := (librepPH HA).
    Theorem lrH_frame : forall m m' d ps LA LBL, LH m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> LH m' d ps LA LBL.
    Proof using srep_def_frame srep_inf_frame trep_fp trep_frame. intros m m' d ps LA LBL H AG _. exact (lrx_frame m m' d ps LA LBL HA H AG). Qed.
    Theorem lrH_frame_s : forall m m' d ps LA LBL, LH m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> LH m' d ps LA LBL.
    Proof using srep_def_frame srep_inf_frame trep_fp trep_frame.
      intros m m' d ps LA LBL H AG _. eapply lrx_frame_fine; [exact H|]. intros a Ha. apply AG. eapply lib_fp_sub; [exact H| exact Ha].
    Qed.
    Theorem lrH_vm : forall m d d' ps LA LBL, LH m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
        d_arena d' = d_arena d -> LH m d' ps LA LBL.
    Proof using . intros m d d' ps LA LBL H Eh Et Eb _. eapply lrx_vm; eassumption. Qed.
    Theorem lrH_clear : forall m d ps LA LBL i, LH m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
        LH m (hclr i d) (set_nthN i ps 0) LA LBL.
    Proof using .
      intros m d ps LA LBL i H NL. rewrite nthN_nth in NL.
      pose proof (lrx_clear m d ps LA LBL HA (N.to_nat i) H NL) as R. rewrite N2Nat.id in R. rewrite set_nthN_set_nth. exact R.
    Qed.
    Theorem lrH_arena : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b ->
        d_t d = d_t b -> d_blocks d = d_blocks b -> LH m b ps LA LBL -> LH m d ps ((p, A, n) :: LA) LBL.
    Proof using trep_arena. intros m d ps LA LBL b p A n Ea Eh Et Eb H. eapply lrx_vm; [apply lrx_arena; exact H| auto| auto| auto]. Qed.
    Theorem lrH_bytes : forall m d ps LA LBL i o bs, LH m d ps LA LBL -> (i < 16)%N ->
        h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
        h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegsUS m (nthN i ps 0) (to_bytes bs)
        /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
    Proof using . intros m d ps LA LBL i o bs H. exact (lr_bytes_ok m d ps LA LBL i o bs (ex_intro _ HA H)). Qed.
    Theorem lrH_kinds : forall m d ps LA LBL e, LH m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hpP (h_p e) pv /\ 0 <= pv < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs', h_p e = Some (ZO_raw bs')) /\ (h_kind e = K_ZBUF <-> exists bs', h_p e = Some (ZO_zbuf bs')).
    Proof using .                                                              
      intros m d ps LA LBL e H He.
      destruct (proj1 (lr_kinds_ok m d ps LA LBL (ex_intro _ HA H)) e He) as (A1 & A2 & A3 & A4 & A5 & A6 & _).
      exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 A6))))).
    Qed.
    Theorem lrH_zstrm : forall m d ps LA LBL i o, LH m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
        ((exists z ds, o = ZO_def z ds) \/ (exists z st, o = ZO_inf z st)) ->                                               
        exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ nthN i ps 0 + 112 <= A + t.                        
    Proof using . intros m d ps LA LBL i o H. exact (lr_zstrm_ok m d ps LA LBL i o (ex_intro _ HA H)). Qed.
    Theorem lrH_empty : forall m d ps LA LBL, LH m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
    Proof using . intros m d ps LA LBL H. exact (lr_empty_ok m d ps LA LBL (ex_intro _ HA H)). Qed.
    Theorem lrH_statics : forall m d ps LA LBL, LH m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegsUS m PDSL_STATICS cs.
    Proof using trep_cells. intros m d ps LA LBL H. exact (lr_statics_ok m d ps LA LBL (ex_intro _ HA H)). Qed.
    Theorem lrH_fa_ready : forall m d ps LA LBL, LH m d ps LA LBL -> rw_cells psegsUS m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
    Proof using . intros m d ps LA LBL H. exact (lr_fa_ready_ok m d ps LA LBL (ex_intro _ HA H)). Qed.

                                                                                                                           
                                                                                                                        
    Theorem lrH_file : lr_file_stmtSU LH.
    Proof using trep_arena trep_fp.
      unfold lr_file_stmtSU.
      intros m d ps LA LBL i kind o bs pv H Hi HE HK Hpv BY (p & A & t & Hin & E & R) NW m0 d0 ps0 LA0 LBL0 blk H0 Et0 ELA FR.
      unfold librepPH in *. rewrite !set_nthN_set_nth. rewrite nthN_nth in HE.
      apply (lu_file_bytes m d ps LA LBL HA (N.to_nat i) kind o bs pv (zlength bs) H ltac:(lia) HE HK eq_refl Hpv BY).
      - exists (p, A, t). unfold blk_addr, blk_size. cbn. auto.
      - intros j Hj NE Oj. pose proof (NW (N.of_nat j) ltac:(lia) ltac:(lia)) as X. rewrite !nthN_nth, !Nat2N.id in X. exact (X Oj).
      - intros a Ha Ht. destruct (FR a Ha) as [NS NA]. subst LA.
        pose proof (lux_trep m0 d0 ps0 LA0 LBL0 HA H0) as TR0. pose proof (lux_la3 m0 d0 ps0 LA0 LBL0 HA H0) as L3.
        rewrite Et0 in TR0.
        pose proof (proj2 (trep_arena _ _ _ _ blk TR0 ltac:(lia)) a Ht) as Ht0.
        destruct (trep_fp _ _ _ _ _ TR0 Ht0) as [Hh|Hb]; [apply NS; unfold ihdr_range in Hh; lia| exact (NA Hb)].
    Qed.

                                                                   
    Lemma MemInvPc_closeH : forall F d s m c, MemInvSUc LH hpP F d s m c -> MemInvSUc librepP hpP F d s m c.
    Proof using .
      intros F d s m c (LA & LBL & H). exists LA, LBL.                    
      repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
      repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
    Qed.
    Theorem kill_stmtP_H_of_x : forall entry act pv F i d, kill_stmtSUx entry act pv F i d -> kill_stmtSU.kill_stmtPSU LH hpP entry kill_stmtSU.KILL_STACK_SU kill_frame act pv F i d.
    Proof using .
      intros entry act pv F i d KX. unfold kill_stmtSU.kill_stmtPSU. intros until LBL. intros AOK MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc HLOC HLOC2.
      assert (MKx : MemInvSUKc (librepPat LA HA) hpP F i pv d s m c LA LBL).
      { pose proof MK as H. unfold MemInvSUKc in H |- *.                    
        repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
        repeat (split; [first [assumption| split; [reflexivity| assumption]]|]). assumption. }
      eapply implM_mono with (Q := kill_stmtSU.kill_postPSU (librepPat LA HA) hpP kill_frame F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [pose proof (KX LA HA) as K; red in K; eapply K; eassumption|].
      intros [u d'] s' ms' P. unfold kill_stmtSU.kill_postPSU in P |- *.
      destruct P as (t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & FR' & fc' & m'' & E & FRM & MI & REST).
      exists t0', t1', t2', b0, b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', FR', fc', m''.
      split; [exact E|]. split; [exact FRM|]. split; [| exact REST].
      destruct MI as (LA' & LBL' & H). exists LA', LBL'.                    
      repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
      lazymatch goal with X : librepPat _ _ _ _ _ _ _ |- _ => destruct X as [_ HX] end.
      repeat (split; [assumption|]). assumption.
    Qed.
  End AtH.
  Lemma MemInvPc_openH : forall F d s m c, MemInvSUc librepP hpP F d s m c -> exists HA, MemInvSUc (librepPH HA) hpP F d s m c.
  Proof using .
    intros F d s m c (LA & LBL & H).                    
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    lazymatch goal with X : librepP _ _ _ _ _ |- _ => destruct X as [HA HX] end.
    exists HA, LA, LBL. repeat (split; [assumption|]). assumption.
  Qed.

                                                                           
                                                                                       
                                                                           
                                  
  Theorem lib_lawsP_ok : lib_lawsP librepP hpP.
  Proof using srep_def_frame srep_inf_frame trep_arena trep_begin trep_cells trep_fp trep_frame.
    exact (mkLibLawsP librepP hpP lr_frame_ok lr_frame_s_ok lr_vm_ok lr_clear_ok lr_arena_ok lr_begin_ok lr_empty_ok lr_statics_ok lr_fa_ready_ok
             lr_bytes_ok lr_kinds_ok lr_hp_none_ok lr_hp_some_ok lr_hp_nz_ok lr_zstrm_ok).
  Qed.

                                                                                                                                    
                                                                                                 
  Lemma lrx_t : forall m d d' ps LA LBL HA, librepPx m d ps LA LBL HA -> d_h d' = d_h d -> d_blocks d' = d_blocks d ->
      zt_win (d_t d') = zt_win (d_t d) -> zt_ihdr (d_t d') = zt_ihdr (d_t d) -> zt_heads (d_t d') = zt_heads (d_t d) ->
      zt_ibufs (d_t d') = zt_ibufs (d_t d) -> ZtInvU.ztinv d' -> librepPx m d' ps LA LBL HA.
  Proof using tfp_t trep_t.
    intros m d d' ps LA LBL HA (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) Eh Eb Ew Ei Ehd Eib ZI'.
    assert (TF : forall a, tfp (d_t d') LA HA a -> tfp (d_t d) LA HA a) by (intros a; apply tfp_t; assumption).
    unfold librepPx, DEF_BLK. rewrite Eh, Eb.
    split; [exact ST|]. split; [split; [eapply trep_t; [exact TR| exact Ew| exact Ei| exact Ehd| exact Eib]| exact SL]|].
    split; [exact LR|]. split; [exact PM|]. split; [intros j a Hj HLj Hs Ht; exact (AP j a Hj HLj Hs (TF a Ht))|].
    split; [exact HL|]. split; [exact H16|]. split; [exact P16|]. split; [exact DW|]. split; [exact ZI'|].
    split; [intros j a bs Hj HBj Hs Ht; exact (BT j a bs Hj HBj Hs (TF a Ht))| exact DB].
  Qed.

                                                                                                                               
                                                                                                                               
  Theorem lr_ztinv_ok : LR_ZTINV_lawSU librepP.
  Proof using . intros m d ps LA LBL [HA H]. exact (lux_ztinv m d ps LA LBL HA H). Qed.
  Theorem lr_blks_ok : LR_BLKS_lawSU librepP.
  Proof using . intros m d ps LA LBL [HA H]. exact (conj (lux_perm m d ps LA LBL HA H) (lux_lbl_rel m d ps LA LBL HA H)). Qed.
  Theorem lr_refile_gz_ok : LR_REFILE_GZ_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librepP.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map tfp_t trep_fp trep_frame trep_t.                                                                     
    intros m m' d d' ps LA LBL LBL' i g g' s' e' F nb NL [HA LX] Hi Hg Eh Et Ea HF Eb EL Hnb ND ND' PM' ZI' GH AG APN.
    exists HA. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    refine (lu_refile_gz m m' d d' ps LA LBL LBL' HA (N.to_nat i) g _ F nb NL LX _ Hg Eh _ _ _ _ HF Eb EL Hnb ND ND' PM' ZI' AG _ _).
    - lia.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|]. split; [exact GH|].
      intros a Ha. exact (proj2 (proj2 (APN a Ha))).
    - exists g'. reflexivity.
  Qed.
  Theorem lr_refile_def_ok : LR_REFILE_DEF_lawSU librepP srep_def.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map tfp_t trep_fp trep_frame trep_t.                                                   
    intros m m' d d' ps LA LBL LBL' i z z' ds ds' s' e' F nb NL [HA LX] Hi Hg Eh Et Ea HF Eb EL Hnb ND ND' PM' ZI' DB' TRS AG _ (s & LB & HP).
    exists HA. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    refine (lu_refile_strm m m' d d' ps LA LBL LBL' HA (N.to_nat i) _ F nb NL s LB LX _ _ Eh _ _ _ _ _ Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - left. exists z, ds. exact Hg.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Hg. exact HF.
    - rewrite Hg. exact AG.
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|]. split; [exact (proj1 R)| exact (TRS HA (proj2 R))].
    - left. do 2 eexists. reflexivity.
    - first [exact DB'| exact I].                             
  Qed.
  Theorem lr_refile_inf_ok : LR_REFILE_INF_lawSU librepP srep_inf.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map tfp_t trep_fp trep_frame trep_t.                                                   
    intros m m' d d' ps LA LBL LBL' i z z' st st' s' e' F nb NL [HA LX] Hi Hg Eh Et Ea HF Eb EL Hnb ND ND' PM' ZI' TRS AG _ (s & LB & HP).
    exists HA. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    refine (lu_refile_strm m m' d d' ps LA LBL LBL' HA (N.to_nat i) _ F nb NL s LB LX _ _ Eh _ _ _ _ _ Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - right. exists z, st. exact Hg.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Hg. exact HF.
    - rewrite Hg. exact AG.
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|]. split; [exact (proj1 R)| exact (TRS HA (proj2 R))].
    - right. do 2 eexists. reflexivity.
    - exact I.
  Qed.
  Theorem lr_slot_def_ok : LR_SLOT_DEF_lawSU librepP srep_def.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map tfp_t trep_fp trep_frame trep_t.                                                   
    intros m d ps LA LBL i z ds [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !nthN_nth in *.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|].
    intros m' d' LBL' z' ds' s' e' F nb NL Eh Et Ea HF Eb EL Hnb ND ND' PM' ZI' DB' SR' AG _.
    exists HA. rewrite set_nthN_set_nth in Eh.
    refine (lu_refile_strm m m' d d' ps LA LBL LBL' HA (N.to_nat i) _ F nb NL s LB LX _ _ Eh _ _ _ _ _ Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - left. exists z, ds. exact Hg.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Et. reflexivity.
    - rewrite Hg. exact HF.
    - rewrite Hg. exact AG.
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|]. split; [exact (proj1 R)| exact SR'].
    - left. do 2 eexists. reflexivity.
    - first [exact DB'| exact I].                             
  Qed.
  Theorem lr_slot_inf_ok : LR_SLOT_INF_lawSU librepP srep_inf trep tfp hfp.
  Proof using hfp_tfp srep_def_frame srep_def_map srep_def_mono srep_inf_frame srep_inf_map srep_inf_mono tfp_t trep_fp trep_frame trep_t.                                                                                                
    intros m d ps LA LBL i z st [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !nthN_nth in *.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (lux_trep m d ps LA LBL HA LX)|]. split.
    - intros m' d' LBL' z' st' s' e' F nb NL Eh Et Ea HF Eb EL Hnb ND ND' PM' ZI' SR' AG _.
      exists HA. rewrite set_nthN_set_nth in Eh.
      refine (lu_refile_strm m m' d d' ps LA LBL LBL' HA (N.to_nat i) _ F nb NL s LB LX _ _ Eh _ _ _ _ _ Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
      + lia.
      + right. exists z, st. exact Hg.
      + rewrite Et. reflexivity.
      + rewrite Et. reflexivity.
      + rewrite Et. reflexivity.
      + rewrite Et. reflexivity.
      + rewrite Hg. exact HF.
      + rewrite Hg. exact AG.
      + unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|]. split; [exact (proj1 R)| exact SR'].
      + right. do 2 eexists. reflexivity.
      + exact I.
    - intros m' d' LBL' z' st' F nb NL NZ Eh Ea Ew Eib Ei Ek Eo TRm TFH HF Eb EL Hnb ND ND' PM' ZI' SR' AG _.
      exists HA. rewrite set_nthN_set_nth in Eh.
      refine (lu_refile_gen m m' d d' ps LA LBL LBL' HA HA (N.to_nat i) _ F nb NL s LB (fun _ => False) LX _ _ Eh (fun a h E => E) TRm _ _ _
                Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
      + lia.
      + right. exists z, st. exact Hg.
      + intros a Ha. left. destruct (TFH a Ha) as [X|X]; [exact X| exact (hfp_tfp _ _ _ _ _ X)].
      + intros a [].
      + rewrite Hg. exact HF.
      + rewrite Hg. intros a [X|[(X1 & X2 & X3 & _)|X]]; apply AG; [left; exact X| right; left; split; [exact X1| split; [exact X2| intros [T _]; exact (X3 T)]]| right; right; exact X].
      + unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|]. split; [exact (proj1 R)| exact SR'].
      + right. do 2 eexists. reflexivity.
      + exact I.
  Qed.
  Theorem lr_slot_defhdr_ok : LR_SLOT_DEFHDR_lawSU librepP srep_def trep tfp.
  Proof using srep_def_frame srep_def_map srep_def_mono srep_inf_frame srep_inf_map srep_inf_mono.                                                                            
    intros m d ps LA LBL i z ds [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !nthN_nth in Hg. rewrite !nthN_nth.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (lux_trep m d ps LA LBL HA LX)|].
    intros m' d' LBL' z' ds' F nb NL HA' Eh Ea Ew Eib Ei Ekeep HF Eb EL Hnb ND ND' PM' ZI' DB' MO TRm SR' TFX AG _.
    exists HA'. rewrite set_nthN_set_nth in Eh.
    refine (lu_refile_gen m m' d d' ps LA LBL LBL' HA HA' (N.to_nat i) _ F nb NL s LB _ LX _ _ Eh MO TRm TFX _ _
              Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - left. exists z, ds. exact Hg.
    - intros a ((blk & Hblk & Rb & NW) & NS & _). split; [| exact NS].
      exists blk. split; [exact Hblk|]. split; [exact Rb|]. intros j Hj Oj.
      specialize (NW (N.of_nat j) ltac:(lia)). rewrite !nthN_nth, !Nat2N.id in NW. exact (NW Oj).
    - rewrite Hg. exact HF.
    - rewrite Hg. intros a [X|[(X1 & X2 & X3 & X4)|X]]; apply AG; [left; exact X| | right; right; exact X].
      right; left. split; [exact X1| exact X2].
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|].
      split; [exact (proj1 R)| exact SR'].
    - left. do 2 eexists. reflexivity.
    - first [exact DB'| exact I].                             
  Qed.
  Theorem lr_slot_infhdr_ok : LR_SLOT_INFHDR_lawSU librepP srep_inf trep tfp.
  Proof using srep_def_frame srep_def_map srep_def_mono srep_inf_frame srep_inf_map srep_inf_mono.                                                                            
    intros m d ps LA LBL i z st [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !nthN_nth in Hg. rewrite !nthN_nth.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (lux_trep m d ps LA LBL HA LX)|].
    intros m' d' LBL' z' st' F nb NL HA' Eh Ea Ew Eib Ei Ekeep HF Eb EL Hnb ND ND' PM' ZI' MO TRm SR' TFX AG _.
    exists HA'. rewrite set_nthN_set_nth in Eh.
    refine (lu_refile_gen m m' d d' ps LA LBL LBL' HA HA' (N.to_nat i) _ F nb NL s LB _ LX _ _ Eh MO TRm TFX _ _
              Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - right. exists z, st. exact Hg.
    - intros a ((blk & Hblk & Rb & NW) & NS & _). split; [| exact NS].
      exists blk. split; [exact Hblk|]. split; [exact Rb|]. intros j Hj Oj.
      specialize (NW (N.of_nat j) ltac:(lia)). rewrite !nthN_nth, !Nat2N.id in NW. exact (NW Oj).
    - rewrite Hg. exact HF.
    - rewrite Hg. intros a [X|[(X1 & X2 & X3 & X4)|X]]; apply AG; [left; exact X| | right; right; exact X].
      right; left. split; [exact X1| split; [exact X2| intros [T' NT]; destruct (TFX a T') as [T|Fr]; [exact (NT T)| exact (X4 Fr)]]].
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|].
      split; [exact (proj1 R)| exact SR'].
    - right. do 2 eexists. reflexivity.
    - exact I.
  Qed.
  Theorem lr_drop_gz_ok : LR_DROP_GZ_lawSU librepP.
  Proof using srep_def_frame srep_def_map srep_inf_frame srep_inf_map tfp_t trep_fp trep_frame trep_t.                                                                    
    intros m m' d d' ps LA LBL i g s' e' [HA LX] Hi Hg Eh Et Ea Eb ND PM' ZI' AG. exists HA.
    rewrite nthN_nth in Hg.
    pose proof (lu_kill m d ps LA LBL HA (N.to_nat i) (GzStateS.gz_blks g) LX ltac:(lia) ND
                  ltac:(rewrite Hg; apply Permutation_refl)) as K.
    rewrite N2Nat.id in K. rewrite set_nthN_set_nth.
    assert (K' : librepPx m d' (set_nth (N.to_nat i) ps 0) LA (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) HA).
    { eapply lrx_t; [exact K| rewrite Eh; reflexivity| rewrite Eb; reflexivity| rewrite Et; reflexivity| rewrite Et; reflexivity
                    | rewrite Et; reflexivity| rewrite Et; reflexivity| exact ZI']. }
    eapply lrx_frame_fine; [exact K'|]. intros a Ha. apply AG.
    pose proof (lib_fp_sub _ _ _ _ _ _ _ K' Ha) as [Hb|[Hb|Hb]]; [left; exact Hb| right; left; exact Hb| right; right; exact Hb].
  Qed.

                                                                                                                  
                                                                                                                               
                                                                                                                               
                                                                                                                         
                                                  
  Theorem lr_slot_defhdr_zs_ok : forall m d ps LA LBL i z ds,
    librepP m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_def m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z ds
      /\ trep m (d_t d) LA HA
      /\ (forall a, tfp (d_t d) LA HA a -> ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
      /\ forall m' d' LBL' z' ds' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) ->
        LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
        (forall a h, HA a = Some h -> HA' a = Some h) ->
        trep m' (d_t d') LA HA' ->
        srep_def m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' ds' ->
        (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a)) ->
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds') ->
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a
           /\ ~ in_block (lib_arena LA) a /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librepP m' d' ps LA LBL'.
  Proof using srep_def_frame srep_def_map srep_def_mono srep_inf_frame srep_inf_map srep_inf_mono.                                                                                                      
    intros m d ps LA LBL i z ds [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !nthN_nth in Hg. rewrite !nthN_nth.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (lux_trep m d ps LA LBL HA LX)|].
    split.
    { intros a Ta Ra. pose proof (lux_strm_tfp m d ps LA LBL HA LX) as AP.
      exact (AP (N.to_nat i) a ltac:(lia) (or_introl (ex_intro _ z (ex_intro _ ds Hg)))
                ltac:(unfold fp_strm; cbv [SIZEOF_z_stream]; lia) Ta). }
    intros m' d' LBL' z' ds' F nb NL HA' Eh Ea Ew Eib Ei Ekeep HF Eb EL Hnb ND ND' PM' ZI' DB' MO TRm SR' TFX AG _.
    exists HA'. rewrite set_nthN_set_nth in Eh.
    refine (lu_refile_gen m m' d d' ps LA LBL LBL' HA HA' (N.to_nat i) _ F nb NL s LB _ LX _ _ Eh MO TRm TFX _ _
              Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - left. exists z, ds. exact Hg.
    - intros a ((blk & Hblk & Rb & NW) & NS & _). split; [| exact NS].
      exists blk. split; [exact Hblk|]. split; [exact Rb|]. intros j Hj Oj.
      specialize (NW (N.of_nat j) ltac:(lia)). rewrite !nthN_nth, !Nat2N.id in NW. exact (NW Oj).
    - rewrite Hg. exact HF.
    - rewrite Hg. intros a [X|[(X1 & X2 & X3 & X4)|X]]; apply AG; [left; exact X| | right; right; exact X].
      right; left. split; [exact X1| exact X2].
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|].
      split; [exact (proj1 R)| exact SR'].
    - left. do 2 eexists. reflexivity.
    - first [exact DB'| exact I].                             
  Qed.
  Theorem lr_slot_infhdr_zs_ok : forall m d ps LA LBL i z st,
    librepP m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_inf m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z st
      /\ trep m (d_t d) LA HA
      /\ (forall a, tfp (d_t d) LA HA a -> ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
      /\ forall m' d' LBL' z' st' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) ->
        LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        (forall a h, HA a = Some h -> HA' a = Some h) ->
        trep m' (d_t d') LA HA' ->
        srep_inf m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' st' ->
        (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a)) ->
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
                       /\ ~ (tfp (d_t d') LA HA' a /\ ~ tfp (d_t d) LA HA a))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st') ->
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
           /\ ~ in_block (lib_arena LA) a /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librepP m' d' ps LA LBL'.
  Proof using srep_def_frame srep_def_map srep_def_mono srep_inf_frame srep_inf_map srep_inf_mono.                                                                                                      
    intros m d ps LA LBL i z st [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !nthN_nth in Hg. rewrite !nthN_nth.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (lux_trep m d ps LA LBL HA LX)|].
    split.
    { intros a Ta Ra. pose proof (lux_strm_tfp m d ps LA LBL HA LX) as AP.
      exact (AP (N.to_nat i) a ltac:(lia) (or_intror (ex_intro _ z (ex_intro _ st Hg)))
                ltac:(unfold fp_strm; cbv [SIZEOF_z_stream]; lia) Ta). }
    intros m' d' LBL' z' st' F nb NL HA' Eh Ea Ew Eib Ei Ekeep HF Eb EL Hnb ND ND' PM' ZI' MO TRm SR' TFX AG _.
    exists HA'. rewrite set_nthN_set_nth in Eh.
    refine (lu_refile_gen m m' d d' ps LA LBL LBL' HA HA' (N.to_nat i) _ F nb NL s LB _ LX _ _ Eh MO TRm TFX _ _
              Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - right. exists z, st. exact Hg.
    - intros a ((blk & Hblk & Rb & NW) & NS & _). split; [| exact NS].
      exists blk. split; [exact Hblk|]. split; [exact Rb|]. intros j Hj Oj.
      specialize (NW (N.of_nat j) ltac:(lia)). rewrite !nthN_nth, !Nat2N.id in NW. exact (NW Oj).
    - rewrite Hg. exact HF.
    - rewrite Hg. intros a [X|[(X1 & X2 & X3 & X4)|X]]; apply AG; [left; exact X| | right; right; exact X].
      right; left. split; [exact X1| split; [exact X2| intros [T' NT]; destruct (TFX a T') as [T|Fr]; [exact (NT T)| exact (X4 Fr)]]].
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|].
      split; [exact (proj1 R)| exact SR'].
    - right. do 2 eexists. reflexivity.
    - exact I.
  Qed.

                                                                                                                         
                                                                                                                            
                                                                                                                        
                                                                                                                     
  Theorem lr_slot_inf_head_ok : forall m d ps LA LBL i z st,
    librepP m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_inf m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z st
      /\ trep m (d_t d) LA HA
      /\ forall m' d' LBL' z' st' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        trep m' (d_t d') LA HA ->
        (forall a, tfp (d_t d') LA HA a -> tfp (d_t d) LA HA a \/ hfp (d_t d) LA HA (is_head st) a) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) ->
        LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        srep_inf m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA (nthN i ps 0) z' st' ->
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
                       /\ ~ (tfp (d_t d) LA HA a /\ hfp (d_t d) LA HA (is_head st) a))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st') ->
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
           /\ ~ in_block (lib_arena LA) a /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librepP m' d' ps LA LBL'.
  Proof using hfp_tfp srep_def_frame srep_def_map srep_def_mono srep_inf_frame srep_inf_map srep_inf_mono.                                                      
    intros m d ps LA LBL i z st [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !nthN_nth in *.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (lux_trep m d ps LA LBL HA LX)|].
    intros m' d' LBL' z' st' F nb NL Eh TRm TFH HF Eb EL Hnb ND ND' PM' ZI' SR' AG _.
    exists HA. rewrite set_nthN_set_nth in Eh.
    refine (lu_refile_gen m m' d d' ps LA LBL LBL' HA HA (N.to_nat i) _ F nb NL s LB (fun _ => False) LX _ _ Eh (fun a h E => E) TRm _ _ _
              Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - right. exists z, st. exact Hg.
    - intros a Ha. left. destruct (TFH a Ha) as [X|X]; [exact X| exact (hfp_tfp _ _ _ _ _ X)].
    - intros a [].
    - rewrite Hg. exact HF.
    - rewrite Hg. intros a [X|[(X1 & X2 & X3 & _)|X]]; apply AG; [left; exact X| right; left; split; [exact X1| split; [exact X2| intros [T _]; exact (X3 T)]]| right; right; exact X].
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|]. split; [exact (proj1 R)| exact SR'].
    - right. do 2 eexists. reflexivity.
    - exact I.
  Qed.

  Section Record.                                                    
    Variable zstepS : N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj Z.
    Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zkill_gz : GzStateS.gzst -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
    Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
    Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
    Variable zser_fd : zt -> Z -> list Z.
    #[local] Abbreviation AST := (@arm_stmtSUxB rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librepP hpP).                      
    #[local] Abbreviation SST := (@ser_stmtSU rc librepP hpP).
    Theorem arm_machSU_of :                                                                                               
      (forall k, (k < 59)%N -> k <> 27%N -> AST k) ->
      SST K_DEF (ser_def_streamfSU zser_def) -> SST K_INF (ser_inf_streamfSU zser_inf) ->
      SST K_RAW ser_bytes_streamfSU -> SST K_ZBUF ser_bytes_streamfSU ->
      SST K_GZ (ser_gz_streamfSU zser_gz) -> SST K_FD (ser_fd_streamfSU zser_fd) ->
      LR_SER_NOWIN13_lawSU librepP ->
      @arm_machSU rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC
        librepP hpP srep_def srep_inf trep tfp hfp.                                 
    Proof using hfp_tfp srep_def_frame srep_def_map srep_def_mono srep_inf_frame srep_inf_map srep_inf_mono tfp_t trep_arena trep_begin trep_cells trep_fp trep_frame trep_t.
      intros STEP SD SI SR SZ SG SF NW.
      exact (arm_machSU_ofL librepP hpP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd srep_def srep_inf trep tfp hfp
               lib_lawsP_ok STEP SD SI SR SZ SG SF NW lr_refile_gz_ok lr_refile_def_ok lr_refile_inf_ok lr_slot_def_ok lr_slot_inf_ok
               lr_slot_defhdr_ok lr_slot_infhdr_ok lr_ztinv_ok lr_blks_ok lr_drop_gz_ok).
    Qed.

                                                                                                    
                                                                                                                        
                                                                       
    Ltac post_HA_hyp HA P :=
      unfold arm_postSU in P |- *; cbv beta iota zeta in P |- *;
      repeat match type of P with @ex _ _ => let x := fresh "x" in destruct P as [x P]; exists x end;
      let E := fresh "E" in let F0 := fresh "F0" in let RC := fresh "RC" in let c' := fresh "c'" in
      let MI' := fresh "MI'" in let REST := fresh "REST" in
      destruct P as (E & F0 & RC & [c' MI'] & REST);
      split; [exact E|]; split; [exact F0|]; split; [exact RC|];
      split; [exists c'; exact (MemInvPc_closeH HA _ _ _ _ _ MI')| exact REST].
    Ltac post_HA HA := let P := fresh "P" in intros [? ?] ? ? P; post_HA_hyp HA P.
    Theorem arm_stmtSU_of_H :forall k, (forall HA, @arm_stmtSU rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (librepPH HA) hpP k) ->
        @arm_stmtSU rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librepP hpP k.
    Proof using .                        
      intros k AH. unfold arm_stmtSU. intros until m. intros AOK [c MI] DI AR NB LSV SV LOC Egp Etp FC FS GR.                                               
      destruct (MemInvPc_openH _ _ _ _ _ MI) as [HA MIh].
      eapply implM_mono; [eapply (AH HA); try eassumption; exists c; exact MIh|].
      post_HA HA.
    Qed.
    Theorem arm_stmtSUx_of_H : forall k, (forall HA, @arm_stmtSUx rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (librepPH HA) hpP k) ->
        @arm_stmtSUx rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librepP hpP k.
    Proof using .                        
      intros k AH. unfold arm_stmtSUx. intros until m. intros AOK [c MI] DI AR NB LSV SV LOC Egp Etp FC FS GR EK.                                               
      destruct (MemInvPc_openH _ _ _ _ _ MI) as [HA MIh].
      eapply implM_mono; [eapply (AH HA); try eassumption; exists c; exact MIh|].
      post_HA HA.
    Qed.
                                                                                              
    Theorem arm_stmtSUxB_of_H : forall k, (forall HA, @arm_stmtSUxB rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (librepPH HA) hpP k) ->
        @arm_stmtSUxB rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librepP hpP k.
    Proof using .                        
      intros k AH. unfold arm_stmtSUxB. intros until m. intros AOK [c MI] DI AR NB LSV SV LOC Egp Etp FC FS GR EK BP.                                               
      destruct (MemInvPc_openH _ _ _ _ _ MI) as [HA MIh].
      eapply implM_mono; [eapply (AH HA); try eassumption; exists c; exact MIh|].
      intros [? ?] ? ? [P BPO]. split; [| exact BPO]. post_HA_hyp HA P.
    Qed.
  End Record.
                                                                                                                               
                                                                                                                            
  Definition SREP_DEF_CUR : Prop := forall m L HA pv z ds, srep_def m L HA pv z ds -> exists ni ai no ao : word, zs_curw m pv ni ai no ao.
  Definition SREP_INF_CUR : Prop := forall m L HA pv z st, srep_inf m L HA pv z st -> exists ni ai no ao : word, zs_curw m pv ni ai no ao.
  Definition SREP_DEF_CUR_FRAME : Prop := forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, (fp_strm pv a /\ ~ cur_ivl pv a) \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, zs_curw m' pv ni ai no ao) -> srep_def m' L HA pv z ds.
  Definition SREP_INF_CUR_FRAME : Prop := forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, (fp_strm pv a /\ ~ cur_ivl pv a) \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, zs_curw m' pv ni ai no ao) -> srep_inf m' L HA pv z st.
  Definition SREP_DEF_HA : Prop := forall m L HA HA' pv z ds, srep_def m L HA pv z ds ->
      HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def m L HA' pv z ds.
  Definition SREP_INF_HA : Prop := forall m L HA HA' pv z st, srep_inf m L HA pv z st ->
      HA' (is_head st) = HA (is_head st) -> srep_inf m L HA' pv z st.
                                                                                                                           
                                                                                                                       
                                                                                                                         
                                                                                                                             
                                                                                                                               
  Section PosKey.
    Hypothesis srep_def_monoP : forall m L HA HA' pv z ds, srep_def m L HA pv z ds ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) -> srep_def m L HA' pv z ds.
    Hypothesis srep_inf_monoP : forall m L HA HA' pv z st, srep_inf m L HA pv z st ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) -> srep_inf m L HA' pv z st.

  Lemma slot_rep_monoP : forall m L HA HA' LA pv e, slot_rep m L HA LA pv e -> (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
      slot_rep m L HA' LA pv e.
  Proof using srep_def_monoP srep_inf_monoP.
    intros m L HA HA' LA pv e (K & HP & R) M. split; [exact K|]. split; [exact HP|].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact R.
    - destruct R as [IA SR]. split; [exact IA| eapply srep_def_monoP; [exact SR| exact M]].
    - destruct R as [IA SR]. split; [exact IA| eapply srep_inf_monoP; [exact SR| exact M]].
  Qed.

  Lemma lu_refile_genP : forall m m' d d' ps LA LBL LBL' HA HA' i e' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) s LB
      (FRESH : Z -> Prop),
      librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      ((exists z ds, h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st))) ->
      d_h d' = set_nth i (d_h d) e' ->
      (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
      trep m' (d_t d') LA HA' ->
      (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/ FRESH a) ->
      (forall a, FRESH a ->
         (exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                      /\ forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> blk_addr blk + 16)
         /\ ~ (nth i ps 0 <= a < nth i ps 0 + 112)) ->
      incl F (obj_blks (h_p (nth i (d_h d) h_empty))) ->
      d_blocks d' = nb ++ brems F (d_blocks d) -> LBL' = NL ++ lrems F (d_blocks d) LBL -> lbl_rel nb NL ->
      List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
      Permutation (map fst (d_blocks d')) (slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
      RHEAP s (LB ++ LA ++ LBL) m ->
      (forall a, in_block (lrems (obj_blks (h_p (nth i (d_h d) h_empty))) (d_blocks d) LBL) a
                 \/ (in_block (lib_arena LA) a /\ ~ (nth i ps 0 <= a < nth i ps 0 + 112) /\ ~ tfp (d_t d) LA HA a /\ ~ FRESH a)
                 \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
      slot_rep m' (bmap (d_blocks d') LBL') HA' LA (nth i ps 0) e' ->
      ((exists z ds, h_p e' = Some (ZO_def z ds)) \/ (exists z st, h_p e' = Some (ZO_inf z st))) ->
      slot_blk e' ->
      librepPx m' d' ps LA LBL' HA'.
  Proof using srep_def_frame srep_def_map srep_def_monoP srep_inf_frame srep_inf_map srep_inf_monoP.
    intros m m' d d' ps LA LBL LBL' HA HA' i e' F nb NL s LB FRESH LX Hi HS Eh MO TRm TFX FR HF Eb EL Hnb ND ND' PM' ZI' HP AG SR' HS' SB.
    pose proof LX as (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB).
    assert (Oi : h_p (nth i (d_h d) h_empty) <> None) by (destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E; discriminate).
    assert (NFi : ~ (exists fd, h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd)))                                                
      by (intros (fd & Efd); destruct HS as [(? & ? & E)|(? & ? & E)]; rewrite E in Efd; discriminate Efd).
    assert (Oe : h_p e' <> None) by (destruct HS' as [(? & ? & E)|(? & ? & E)]; rewrite E; discriminate).
    assert (NDs : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (APJ : forall j a, (j < 16)%nat -> j <> i -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
                  ~ (nth i ps 0 <= a < nth i ps 0 + 112)).
    { intros j a Hj NE Hs Ha.
      pose proof (DW j i Hj Hi NE (slot_fp_some _ _ _ _ Hs) Oi (fun X => NFi (proj2 X))) as NW.
      destruct (lux_apart_strm m d ps LA LBL HA s LB i a LX HP ND Hi HS ltac:(unfold fp_strm; cbv [SIZEOF_z_stream]; lia)) as (_ & _ & X).
      exact (X j Hj NE NW Hs). }
                                                                                                
    assert (NFR : forall j a B, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> In B LA -> nth j ps 0 = blk_addr B + 16 ->
                  blk_addr B <= a < blk_addr B + blk_size B -> ~ FRESH a).
    { intros j a B Hj Oj HB EB RB Hf. destruct (FR a Hf) as ((blk & Hblk & Rb & NWb) & _).
      apply (rheap_arena_apart s LB LA LBL m B blk a HP HB (lib_arena_sub _ _ Hblk)); [| exact RB| exact Rb].
      intros E. apply (NWb j Hj Oj). lia. }
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty)))
                  -> ~ In b (obj_blks (h_p (nth i (d_h d) h_empty)))).
    { intros j b Hj NE Hb Hbi. exact (slots_disjoint (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb Hbi). }
    assert (MAPJ : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty))) ->
                   bmap (nb ++ brems F (d_blocks d)) (NL ++ lrems F (d_blocks d) LBL) b = bmap (d_blocks d) LBL b).
    { intros j b Hj NE Hb.
      assert (NF : ~ In b F) by (intros Hf; exact (OWN j b Hj NE Hb (HF b Hf))).
      assert (Hbl : In b (map fst (d_blocks d))) by (eapply slot_ids_in; [exact PM| exact Hb]).
      destruct (bmap_lbl_some _ _ _ LR Hbl) as (k & Ek).
      assert (Ek' : bmap (brems F (d_blocks d)) (lrems F (d_blocks d) LBL) b = Some k)
        by (rewrite bmap_rems; [exact Ek| exact ND| exact NF| exact LR]).
      assert (NIN : ~ In b (map fst nb)).
      { intros Hin. rewrite Eb, map_app in ND'. exact (nodup_app_disj _ _ b ND' Hin (bmap_some_ids _ _ _ _ Ek')). }
      rewrite (bmap_app_new nb NL (brems F (d_blocks d)) (lrems F (d_blocks d) LBL) b Hnb NIN). rewrite Ek', Ek. reflexivity. }
                                                                                          
    assert (TFA : forall j a B n, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> In B LA -> nth j ps 0 = blk_addr B + 16 ->
                  16 + n <= blk_size B -> nth j ps 0 <= a < nth j ps 0 + n -> ~ tfp (d_t d) LA HA a -> ~ tfp (d_t d') LA HA' a).
    { intros j a B n Hj Oj HB EB Rn Ha NT Ht. destruct (TFX a Ht) as [Ht0|Hf]; [exact (NT Ht0)|].
      exact (NFR j a B Hj Oj HB EB ltac:(lia) Hf). }
    unfold librepPx, DEF_BLK. rewrite Eh, Eb, EL. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                        split; [apply slot_words_same_occ; [exact DW| lia| exact Oi| exact Oe| exact NFi]| split; [exact ZI'| split]]]]]]]]]].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; right; right; try rewrite Hsz in Ha;
         cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - exact TRm.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same by lia. rewrite <- Eb, <- EL. exact SR'.
      + rewrite nth_set_nth_other by exact NE. eapply slot_rep_monoP; [| exact MO]. eapply slot_rep_map.
        * eapply slot_rep_frame; [apply SL; exact Hj|]. intros a Ha. apply AG.
          destruct (slot_fp_split_x m d ps LA LBL HA j a LX Hj Ha) as [(blk & n & Hblk & Epj & Rn & Hn & Hr & NT)|(b & k & Hb & Ek & Rk)].
          -- right; left. split; [exists blk; split; [exact Hblk| lia]|]. split; [exact (APJ j a Hj NE Ha)|]. split; [exact NT|].
             exact (NFR j a blk Hj (slot_fp_some _ _ _ _ Ha) (lib_arena_sub _ _ Hblk) Epj ltac:(lia)).
          -- left. exists k. split; [| exact Rk].
             assert (Ek' : bmap (brems (obj_blks (h_p (nth i (d_h d) h_empty))) (d_blocks d)) (lrems (obj_blks (h_p (nth i (d_h d) h_empty))) (d_blocks d) LBL) b = Some k)
               by (rewrite bmap_rems; [exact Ek| exact ND| exact (OWN j b Hj NE Hb)| exact LR]).
             eapply bmap_In. exact Ek'.
        * intros b Hb. exact (MAPJ j b Hj NE Hb).
    - apply lbl_rel_app; [exact Hnb| apply lbl_rel_rems; exact LR].
    - rewrite <- Eb, <- Eh. exact PM'.
    - intros j a Hj HLj Hs Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + destruct (TFX a Ht) as [Ht0|Hf]; [exact (AP i a Hi HS Hs Ht0)|].
        apply (proj2 (FR a Hf)). unfold fp_strm in Hs. cbv [SIZEOF_z_stream] in Hs. lia.
      + rewrite nth_set_nth_other in HLj by exact NE.
        pose proof (SL j Hj) as (_ & _ & R).
        assert (Bj : exists B, In B (pay_arena LA) /\ nth j ps 0 = blk_addr B + 16 /\ 16 + Z.of_N SIZEOF_z_stream <= blk_size B).
        { destruct HLj as [(z0 & ds0 & E0)|(z0 & st0 & E0)]; rewrite E0 in R; exact (proj1 R). }
        destruct Bj as (B & HB & EB & RB).
        refine (TFA j a B (Z.of_N SIZEOF_z_stream) Hj _ (lib_arena_sub _ _ (pay_arena_sub _ _ HB)) EB RB Hs (AP j a Hj HLj Hs) Ht).
        destruct HLj as [(? & ? & E0)|(? & ? & E0)]; rewrite E0; discriminate.
    - intros j a bs Hj HBj Hs Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HS' as [(? & ? & E)|(? & ? & E)]; rewrite E in HBj; destruct HBj as [E'|E']; discriminate E'.
      + rewrite nth_set_nth_other in HBj by exact NE.
        pose proof (SL j Hj) as (_ & _ & R).
        assert (Bj : exists B, In B (pay_arena LA) /\ nth j ps 0 = blk_addr B + 16 /\ 16 + zlength bs <= blk_size B).
        { destruct HBj as [E0|E0]; rewrite E0 in R; destruct R as (_ & _ & X); exact X. }
        destruct Bj as (B & HB & EB & RB).
        refine (TFA j a B (zlength bs) Hj _ (lib_arena_sub _ _ (pay_arena_sub _ _ HB)) EB RB Hs (BT j a bs Hj HBj Hs) Ht).
        destruct HBj as [E0|E0]; rewrite E0; discriminate.
    - intros e He. destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact SB| exact (DB e He')].
  Qed.

  Theorem lr_slot_defhdr_zs_okP : forall m d ps LA LBL i z ds,
    librepP m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_def m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z ds
      /\ trep m (d_t d) LA HA
      /\ (forall a, tfp (d_t d) LA HA a -> ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
      /\ forall m' d' LBL' z' ds' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) ->
        LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
        trep m' (d_t d') LA HA' ->
        srep_def m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' ds' ->
        (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a)) ->
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds') ->
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a
           /\ ~ in_block (lib_arena LA) a /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librepP m' d' ps LA LBL'.
  Proof using srep_def_frame srep_def_map srep_def_monoP srep_inf_frame srep_inf_map srep_inf_monoP.                                                                                                      
    intros m d ps LA LBL i z ds [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !nthN_nth in Hg. rewrite !nthN_nth.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (lux_trep m d ps LA LBL HA LX)|].
    split.
    { intros a Ta Ra. pose proof (lux_strm_tfp m d ps LA LBL HA LX) as AP.
      exact (AP (N.to_nat i) a ltac:(lia) (or_introl (ex_intro _ z (ex_intro _ ds Hg)))
                ltac:(unfold fp_strm; cbv [SIZEOF_z_stream]; lia) Ta). }
    intros m' d' LBL' z' ds' F nb NL HA' Eh Ea Ew Eib Ei Ekeep HF Eb EL Hnb ND ND' PM' ZI' DB' MO TRm SR' TFX AG _.
    exists HA'. rewrite set_nthN_set_nth in Eh.
    refine (lu_refile_genP m m' d d' ps LA LBL LBL' HA HA' (N.to_nat i) _ F nb NL s LB _ LX _ _ Eh MO TRm TFX _ _
              Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - left. exists z, ds. exact Hg.
    - intros a ((blk & Hblk & Rb & NW) & NS & _). split; [| exact NS].
      exists blk. split; [exact Hblk|]. split; [exact Rb|]. intros j Hj Oj.
      specialize (NW (N.of_nat j) ltac:(lia)). rewrite !nthN_nth, !Nat2N.id in NW. exact (NW Oj).
    - rewrite Hg. exact HF.
    - rewrite Hg. intros a [X|[(X1 & X2 & X3 & X4)|X]]; apply AG; [left; exact X| | right; right; exact X].
      right; left. split; [exact X1| exact X2].
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|].
      split; [exact (proj1 R)| exact SR'].
    - left. do 2 eexists. reflexivity.
    - first [exact DB'| exact I].                             
  Qed.

  Theorem lr_slot_infhdr_zs_okP : forall m d ps LA LBL i z st,
    librepP m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_inf m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z st
      /\ trep m (d_t d) LA HA
      /\ (forall a, tfp (d_t d) LA HA a -> ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
      /\ forall m' d' LBL' z' st' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) ->
        LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
        trep m' (d_t d') LA HA' ->
        srep_inf m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' st' ->
        (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a)) ->
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
                       /\ ~ (tfp (d_t d') LA HA' a /\ ~ tfp (d_t d) LA HA a))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st') ->
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
           /\ ~ in_block (lib_arena LA) a /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librepP m' d' ps LA LBL'.
  Proof using srep_def_frame srep_def_map srep_def_monoP srep_inf_frame srep_inf_map srep_inf_monoP.                                                                                                      
    intros m d ps LA LBL i z st [HA LX] Hi Hg (s & LB & HP). exists HA.
    rewrite !nthN_nth in Hg. rewrite !nthN_nth.
    destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (lux_trep m d ps LA LBL HA LX)|].
    split.
    { intros a Ta Ra. pose proof (lux_strm_tfp m d ps LA LBL HA LX) as AP.
      exact (AP (N.to_nat i) a ltac:(lia) (or_intror (ex_intro _ z (ex_intro _ st Hg)))
                ltac:(unfold fp_strm; cbv [SIZEOF_z_stream]; lia) Ta). }
    intros m' d' LBL' z' st' F nb NL HA' Eh Ea Ew Eib Ei Ekeep HF Eb EL Hnb ND ND' PM' ZI' MO TRm SR' TFX AG _.
    exists HA'. rewrite set_nthN_set_nth in Eh.
    refine (lu_refile_genP m m' d d' ps LA LBL LBL' HA HA' (N.to_nat i) _ F nb NL s LB _ LX _ _ Eh MO TRm TFX _ _
              Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - right. exists z, st. exact Hg.
    - intros a ((blk & Hblk & Rb & NW) & NS & _). split; [| exact NS].
      exists blk. split; [exact Hblk|]. split; [exact Rb|]. intros j Hj Oj.
      specialize (NW (N.of_nat j) ltac:(lia)). rewrite !nthN_nth, !Nat2N.id in NW. exact (NW Oj).
    - rewrite Hg. exact HF.
    - rewrite Hg. intros a [X|[(X1 & X2 & X3 & X4)|X]]; apply AG; [left; exact X| | right; right; exact X].
      right; left. split; [exact X1| split; [exact X2| intros [T' NT]; destruct (TFX a T') as [T|Fr]; [exact (NT T)| exact (X4 Fr)]]].
    - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|].
      split; [exact (proj1 R)| exact SR'].
    - right. do 2 eexists. reflexivity.
    - exact I.
  Qed.

                                                                                                                              
                                                                                                                         
                                                                                                                                 
    Hypothesis trep_arena_up : forall m t LA HA blk a, trep m t LA HA -> tfp t LA HA a -> tfp t (blk :: LA) HA a.
    Lemma lrx_arena_app : forall m d ps LA LBL HA pre, librepPx m d ps LA LBL HA -> librepPx m d ps (pre ++ LA) LBL HA.
    Proof using trep_arena.
      intros m d ps LA LBL HA pre LX. induction pre as [|b pre IH]; [exact LX|]. exact (lrx_arena m d ps (pre ++ LA) LBL HA b IH).
    Qed.
    Lemma trep_tfp_arena_app : forall m t LA HA pre a, (3 <= length LA)%nat -> trep m t LA HA -> tfp t LA HA a ->
        trep m t (pre ++ LA) HA /\ tfp t (pre ++ LA) HA a.
    Proof using trep_arena trep_arena_up.
      intros m t LA HA pre a L3 TR TA. induction pre as [|b pre IH]; [split; assumption|].
      destruct IH as [TR' TA']. cbn [app].
      assert (L3' : (3 <= length (pre ++ LA))%nat) by (rewrite length_app; lia).
      split; [exact (proj1 (trep_arena m t (pre ++ LA) HA b TR' L3'))| exact (trep_arena_up m t (pre ++ LA) HA b a TR' TA')].
    Qed.
    Lemma in_lib_arena_app : forall pre LA pv n, (3 <= length LA)%nat -> in_lib_arena LA pv n -> in_lib_arena (pre ++ LA) pv n.
    Proof using .
      induction pre as [|b pre IH]; intros LA pv n L3 H; [exact H|]. cbn [app].
      apply in_lib_arena_cons; [rewrite length_app; lia| exact (IH LA pv n L3 H)].
    Qed.
                                                                                                                              
                                                                                                                             
                                                                                                                                
                                       
    Theorem lr_slot_defhdr_B_okP :
   forall m d ps LA LBL i z ds,
    librepP m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_def m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z ds /\ trep m (d_t d) LA HA
      /\ forall (pre : list block) m' d' LBL' z' ds' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block)
                (HA' : Z -> option Z),
                                                         
        (exists (s : PState) (LB : list block), RHEAP s (LB ++ (pre ++ LA) ++ LBL) m) ->
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
                                                                                                       
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->           
        trep m' (d_t d') (pre ++ LA) HA' ->
        srep_def m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' ds' ->
        (forall a, tfp (d_t d') (pre ++ LA) HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena (pre ++ LA)) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a)) ->
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena (pre ++ LA)) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds') -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a /\ ~ in_block (lib_arena (pre ++ LA)) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librepP m' d' ps (pre ++ LA) LBL'.
    Proof using srep_def_frame srep_def_map srep_def_monoP srep_inf_frame srep_inf_map srep_inf_monoP trep_arena trep_arena_up.
      intros m d ps LA LBL i z ds [HA LX] Hi Hg (s & LB & HP). exists HA.
      rewrite !nthN_nth in Hg. rewrite !nthN_nth.
      destruct (lux_slot_rep m d ps LA LBL HA LX (N.to_nat i) ltac:(lia)) as (K & HPv & R). rewrite Hg in R, HPv.
      split; [exact (proj2 R)|]. split; [exact (lux_trep m d ps LA LBL HA LX)|].
      intros pre m' d' LBL' z' ds' F nb NL HA' (sg & LBg & HPg) Eh Ew Eib Ei Ekeep HF Eb EL Hnb ND ND' PM' ZI' DB' MO TRm SR' TFX AG _.
      exists HA'. rewrite set_nthN_set_nth in Eh.
      pose proof (lux_la3 m d ps LA LBL HA LX) as L3.
      pose proof (lux_trep m d ps LA LBL HA LX) as TR0.
      refine (lu_refile_genP m m' d d' ps (pre ++ LA) LBL LBL' HA HA' (N.to_nat i) _ F nb NL sg LBg _
                (lrx_arena_app m d ps LA LBL HA pre LX) _ _ Eh MO TRm _ _ _ Eb EL Hnb ND ND' PM' ZI' HPg _ _ _ _).
      - lia.
      - left. exists z, ds. exact Hg.
      -                                                   
        intros a Ta. destruct (TFX a Ta) as [T0|Fr].
        + left. exact (proj2 (trep_tfp_arena_app m (d_t d) LA HA pre a L3 TR0 T0)).
        + right. exact Fr.
      - intros a ((blk & Hblk & Rb & NW) & NS & _). split; [| exact NS].
        exists blk. split; [exact Hblk|]. split; [exact Rb|]. intros j Hj Oj.
        specialize (NW (N.of_nat j) ltac:(lia)). rewrite !nthN_nth, !Nat2N.id in NW. exact (NW Oj).
      - rewrite Hg. exact HF.
      - rewrite Hg. intros a [X|[(X1 & X2 & X3 & X4)|X]]; apply AG; [left; exact X| | right; right; exact X].
        right; left. split; [exact X1| exact X2].
      - unfold slot_rep. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPv|].
        split; [exact (in_lib_arena_app pre LA _ _ L3 (proj1 R))| exact SR'].
      - left. do 2 eexists. reflexivity.
      - first [exact DB'| exact I].                             
    Qed.
  End PosKey.
End LibRepP.

                                                                                    
Arguments lux_statics {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_statics40 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_fa_ready {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_trep {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_slot_rep {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_lbl_rel {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_perm {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_strm_tfp {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_la4 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_la3 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_h16 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_ps16 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_bytes_tfp {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_slot_tfp {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_def_blk {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.                     

                                                                                                                              
Ltac btn :=
  first [ exact I
        | apply bytes_tfp_new_lib;
          first [ reflexivity | assumption
                | match goal with E : h_p ?e = _ |- lib_payload (h_p ?e) = true => rewrite E; first [reflexivity| assumption] end ]
        | progress subst; btn ].
