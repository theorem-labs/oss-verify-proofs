(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.                           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.                           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio KLink.                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslPrimD.                                        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP StdioFiles SSpFrame.                                                        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCFrame.                                                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.                                       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillPendS.                                                                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HdropModelS.                        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.                       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC.                                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.                                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseHinvP.                                                            
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section HputL.
  Context {rc : runConstT}.
                                                                       
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
                                                                         
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

                                                                                                 
  Definition srep_of (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (o : DslZlibS.zobj) : Prop :=
    match o with
    | ZO_def z ds => srep_def m L HA pv z ds
    | ZO_inf z st => srep_inf m L HA pv z st
    | _ => False
    end.

                                                                                                                      
  Definition librepPend (o : DslZlibS.zobj) (pv n : Z) (nb : list (N * (bptr * Z))) (m : mem) (d : DS) (ps : list Z)
      (LA LBL : list block) : Prop :=
    exists (NL LBL0 : list block) (bl0 : list (N * (bptr * Z))) (HA : Z -> option Z),
      LBL = NL ++ LBL0 /\ lbl_rel nb NL /\ d_blocks d = nb ++ bl0
      /\ LIBX m (sd_blocks d bl0) ps LA LBL0 HA
      /\ lib_payload (Some o) = true /\ Permutation (map fst nb) (obj_blks (Some o))
      /\ (forall b x, In b (map fst nb) -> In x bl0 -> fst x <> b)
      /\ in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) /\ 0 < pv < 2^64
      /\ srep_of m (bmap (nb ++ bl0) (NL ++ LBL0)) HA pv o
      /\ (forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False)
      /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv)
      /\ zt_obj_ok (d_t d) o n.

                                                                                         
  Definition pend_laws_librepPend_stmt : Prop :=
    forall (kind : Z) (o : DslZlibS.zobj) (pv n : Z) (nb : list (N * (bptr * Z))), 0 < pv < 2^64 ->
      kind_okS kind o -> ((exists z ds, o = ZO_def z ds) \/ (exists z st, o = ZO_inf z st)) ->          
      (forall z ds, o = ZO_def z ds -> ZdRdiBlkDefU.dsk_blk ds) ->
      pend_lawsS zkill_def zkill_inf zkill_gz GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC LIB hpP (librepPend o pv n nb)
        kind o pv n.

                                                                           
                                                                                                                         
                                                                                                                          
                                                                                   
                                                                           
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
      srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a -> m' (wa a) = m (wa a)) ->
      srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.

  Lemma srep_of_frame : forall m m' L HA pv o, srep_of m L HA pv o ->
    (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some o)) a -> m' (wa a) = m (wa a)) ->
    srep_of m' L HA pv o.
  Proof.
    intros m m' L HA pv o SR AG. destruct o; cbn in SR |- *; try contradiction.
    - eapply srep_def_frame; [exact SR| exact AG].
    - eapply srep_inf_frame; [exact SR| exact AG].
  Qed.

  Lemma librepPend_frame : forall o pv n nb m m' d ps LA LBL, librepPend o pv n nb m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librepPend o pv n nb m' d ps LA LBL.
  Proof.
    intros o pv n nb m m' d ps LA LBL (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO) AG _.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LR|]. split; [exact EB|].
    split. { eapply (lrx_frame srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp); [exact LX|].
             intros a Ha. apply AG. destruct Ha as [(b & Hb & R)|Ha]; [left; exists b; split; [apply in_or_app; right; exact Hb| exact R]| right; exact Ha]. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PVR|].
    split; [| split; [exact TA| split; [exact DW| exact ZO]]].
    eapply srep_of_frame; [exact SR|]. intros a [Ha|Ha]; apply AG.
    - right; left. eapply in_lib_arena_strm; eassumption.
    - left. eapply fp_blks_in_block. exact Ha.
  Qed.

  Lemma librepPend_vm : forall o pv n nb m d d' ps LA LBL, librepPend o pv n nb m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librepPend o pv n nb m d' ps LA LBL.
  Proof.
    intros o pv n nb m d d' ps LA LBL (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO) Eh Et Eb Ea.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LR|]. split; [rewrite Eb; exact EB|].
    split. { eapply lrx_vm; [exact LX| | |]; destruct d, d'; cbn in *; congruence. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PVR|].
    split; [exact SR|]. split; [rewrite Et; exact TA| split; [rewrite Eh; exact DW| rewrite Et; exact ZO]].
  Qed.

                                                                                                             
  Lemma bmap_app_in : forall nb NL X Y b, lbl_rel nb NL -> In b (map fst nb) -> bmap (nb ++ X) (NL ++ Y) b = bmap nb NL b.
  Proof.
    induction nb as [|[i [p n]] nb IH]; intros [|blk NL] X Y b Hr Hin; cbn in Hr, Hin |- *; try contradiction.
    destruct (N.eqb_spec i b) as [->|NE]; [reflexivity|].
    apply IH; [tauto| destruct Hin as [E|Hin]; [exfalso; apply NE; exact E| exact Hin]].
  Qed.

  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.

  Lemma srep_of_map : forall m L L' HA pv o, srep_of m L HA pv o ->
    (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some o)) -> L' b = L b) -> srep_of m L' HA pv o.
  Proof.
    intros m L L' HA pv o SR HL. destruct o; cbn in SR, HL |- *; try contradiction.
    - eapply srep_def_map; [exact SR| exact HL].
    - eapply srep_inf_map; [exact SR| exact HL].
  Qed.

                                                       
  Lemma srep_of_remap : forall m nb NL X Y X' Y' HA pv o, lbl_rel nb NL ->
    Permutation (map fst nb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some o)) ->
    srep_of m (bmap (nb ++ X) (NL ++ Y)) HA pv o -> srep_of m (bmap (nb ++ X') (NL ++ Y')) HA pv o.
  Proof.
    intros m nb NL X Y X' Y' HA pv o LR PM SR. eapply srep_of_map; [exact SR|]. intros b Hb.
    assert (Hn : In b (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
    rewrite (bmap_app_in nb NL X' Y' b LR Hn), (bmap_app_in nb NL X Y b LR Hn). reflexivity.
  Qed.

                                                                              
  Lemma hp_nth_set_nth_empty : forall (l : list (handle DslZlibS.zobj)) j, h_p (nth j (set_nth j l h_empty) h_empty) = None.
  Proof.
    intros l j. destruct (Nat.lt_ge_cases j (length l)) as [Hl|Hl].
    - rewrite nth_set_nth_same by exact Hl. reflexivity.
    - rewrite nth_overflow by (rewrite length_set_nth; exact Hl). reflexivity.
  Qed.

                                                                                 
  Lemma kill_none_payload : forall o, kill_noneS o = true -> lib_payload o = false.
  Proof. intros [o|] H; [destruct o|]; cbn in H |- *; first [reflexivity| discriminate H]. Qed.

                                                                                                                    
  Lemma librepPend_clear : forall o pv n nb m d ps LA LBL i, librepPend o pv n nb m d ps LA LBL ->
    kill_noneS (h_p (nthN i (d_h d) h_empty)) = true -> librepPend o pv n nb m (hclr i d) (set_nthN i ps 0) LA LBL.
  Proof.
    intros o pv n nb m d ps LA LBL i (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO) KN.
    pose proof (kill_none_payload _ KN) as NP.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LR|]. split; [exact EB|].
    split.
    { rewrite nthN_nth in NP.
      pose proof (lrx_clear srep_def srep_inf trep tfp m (sd_blocks d bl0) ps LA LBL0 HA (N.to_nat i) LX NP) as X.
      rewrite N2Nat.id in X. rewrite set_nthN_set_nth. exact X. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PVR|].
    split; [exact SR|]. split; [exact TA|]. split; [| exact ZO].
    intros j Hj HN.
    assert (E : d_h (hclr i d) = set_nth (N.to_nat i) (d_h d) h_empty) by (unfold hclr; rewrite <- set_nthN_set_nth; reflexivity).
    rewrite E in HN. rewrite set_nthN_set_nth.
    destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE].
    - exfalso. exact (HN (hp_nth_set_nth_empty (d_h d) (N.to_nat i))).
    - rewrite nth_set_nth_other in HN by exact NE. rewrite nth_set_nth_other by exact NE. exact (DW j Hj HN).
  Qed.

                                                                                                               
  Lemma table_ids_not_grants : forall m d ps LA LBL0 HA (nb : list (N * (bptr * Z))) bl0 i b,
    LIBX m (sd_blocks d bl0) ps LA LBL0 HA ->
    (forall b x, In b (map fst nb) -> In x bl0 -> fst x <> b) ->
    In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p (nth i (d_h d) h_empty))) ->
    ~ In b (map fst nb).
  Proof.
    intros m d ps LA LBL0 HA nb bl0 i b LX FRS Hb Hn. pose proof (LibRepP.lux_perm LX) as PMX.
    destruct (proj1 (in_map_iff fst bl0 b) (LibRepP.slot_ids_in _ _ _ _ PMX Hb)) as (x & Ex & Hx).
    exact (FRS b x Hn Hx Ex).
  Qed.

                                                                    
  Lemma nodup_flat_map_in_slot : forall {A B} (f : A -> list B) (l : list A) x, List.NoDup (flat_map f l) -> In x l ->
    List.NoDup (f x).
  Proof.
    intros A B f l x. induction l as [|a l IH]; intros ND Hin; [destruct Hin|]. cbn in ND.
    destruct Hin as [<-|H]; [exact (NoDup_app_remove_r _ _ ND)| exact (IH (NoDup_app_remove_l _ _ ND) H)].
  Qed.
                                                                                                                      
                                                                                                                
  Lemma gzclose_ok_slotS : forall m (dc : DS) ps LA LBL HA i (g : GzStateS.gzst),
    LIBX m dc ps LA LBL HA -> dinv dc ->
    h_p (nthN i (d_h dc) h_empty) = Some (ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g.
  Proof.
    intros m dc ps LA LBL HA i g LX DI EP.
    assert (Hi : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [H|H]; [exact H|]. exfalso.
      rewrite nthN_nth, nth_overflow in EP by (rewrite (LibRepP.lux_h16 LX); exact H). discriminate EP. }
    pose proof (LibRepP.lux_slot_rep LX (N.to_nat i) Hi) as SR. pose proof EP as EP'. rewrite nthN_nth in EP'.
    unfold slot_rep in SR. rewrite EP' in SR. destruct SR as (_ & _ & GI & _).
    assert (ND : List.NoDup (GzStateS.gz_blks g)).
    { pose proof (LibRepP.lux_perm LX) as PMX. destruct (di_ids _ DI) as [_ NDb].
      pose proof (Permutation_NoDup PMX NDb) as NDs. unfold slots_blks in NDs.
      pose proof (nodup_flat_map_in_slot (fun e => obj_blks (h_p e)) (d_h dc) _ NDs
                    (nth_In (d_h dc) h_empty ltac:(rewrite (LibRepP.lux_h16 LX); exact Hi))) as X.
      cbn beta in X. rewrite EP' in X. exact X. }
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.GZ_HINV_CLOSEOK_C m _ _ g GI ND).
  Qed.

                                                                                                                       
                                                                                                   
  Lemma librepPend_kinds : forall o pv n nb,
    LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC (librepPend o pv n nb) hpP.
  Proof.
    intros o pv n nb m d ps LA LBL (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO).
    destruct (lr_kinds_ok srep_def srep_inf trep tfp m (sd_blocks d bl0) ps LA LBL0 (ex_intro _ HA LX)) as (K1 & K2 & K3).
    split; [exact K1|]. split; [| exact K3].
    intros i g Hi Hg. pose proof (K2 i g Hi Hg) as GH. cbn [d_blocks sd_blocks] in GH. rewrite EB.
    eapply GzRepsCFrame.gz_handle_invC_map; [exact GH|]. intros b Hb.
    apply bmap_app_new; [exact LR|].
    apply (table_ids_not_grants m d ps LA LBL0 HA nb bl0 (N.to_nat i) b LX FRS).
    rewrite <- nthN_nth, Hg. cbn. exact Hb.
  Qed.

                                                                                                                          
  Lemma file_pend : forall m (dc : DS) ps LA LBL0 HA (slot : nat) (e' : handle DslZlibS.zobj) pv (nb : list (N * (bptr * Z))) NL o,
    LIBX m dc ps LA LBL0 HA -> (slot < 16)%nat -> nth slot (d_h dc) h_empty = h_empty -> lbl_rel nb NL ->
    (forall b x, In b (map fst nb) -> In x (d_blocks dc) -> fst x <> b) ->
    Permutation (map fst nb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some o)) ->
    h_p e' = Some o -> h_kind e' = kind_of (Some o) -> lib_payload (Some o) = true ->
    in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) -> 0 < pv < 2^64 ->
    srep_of m (bmap (nb ++ d_blocks dc) (NL ++ LBL0)) HA pv o ->
    (forall a, fp_strm pv a -> tfp (d_t dc) LA HA a -> False) ->
    (forall j, (j < 16)%nat -> j <> slot -> h_p (nth j (d_h dc) h_empty) <> None -> nth j ps 0 <> pv) ->
    zt_obj_ok (d_t dc) o (h_n e') ->
    (forall z ds, o = ZO_def z ds -> ZdRdiBlkDefU.dsk_blk ds) ->
    LIBX m (sd_blocks (sd_h dc (set_nth slot (d_h dc) e')) (nb ++ d_blocks dc)) (set_nth slot ps pv) LA (NL ++ LBL0) HA.
  Proof.
    intros m dc ps LA LBL0 HA slot e' pv nb NL o LX Hs HE LR FRS PM EP EK LP IA PVR SR TA WD ZO OB.
    eapply (lu_replace srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame m m dc ps LA LBL0 HA slot e' pv nb NL);
      [exact LX| exact Hs| exact LR| exact FRS| | intros; reflexivity| | | | exact (zt_obj_slot _ _ _ ZO EP)
      | LibRepP.btn
      | unfold slot_blk; rewrite EP; destruct o; first [exact I| exact (OB _ _ eq_refl)] ].
    - rewrite HE, EP. cbn [h_p app]. cbn. rewrite app_nil_r. exact PM.
    - unfold slot_rep. rewrite EK, EP. split; [reflexivity|]. split; [cbn; exact PVR|].
      destruct o; cbn in LP, SR |- *; try discriminate LP; try contradiction; (split; [exact IA| exact SR]).
    - intros _ a FS TF. exact (TA a FS TF).
    - intros _. exact WD.
  Qed.

                                                                 
  Lemma kind_okS_of : forall kind o, kind_okS kind o -> kind = kind_of (Some o).
  Proof. intros kind o K. destruct o; exact K. Qed.

                                                                                                                        
  Lemma pend_shape : forall nb (d : DS) bl X, d_blocks d = nb ++ bl -> sd_blocks (sd_h (sd_blocks d bl) X) (nb ++ d_blocks (sd_blocks d bl)) = sd_h d X.
  Proof. intros nb d bl X E. destruct d; cbn in *. rewrite E. reflexivity. Qed.

  Lemma librepPend_file : forall kind o pv n nb m d ps LA LBL i, kind_okS kind o ->
    (forall z ds, o = ZO_def z ds -> ZdRdiBlkDefU.dsk_blk ds) ->
    librepPend o pv n nb m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
    LIB m (sd_h d (set_nthN i (d_h d) (hput_eS kind o n))) (set_nthN i ps pv) LA LBL.
  Proof.
    intros kind o pv n nb m d ps LA LBL i KO OB (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO) Hi HE.
    exists HA.
    assert (EK : h_kind (hput_eS kind o n) = kind_of (Some o)) by (exact (kind_okS_of kind o KO)).
    rewrite nthN_nth in HE.
    pose proof (file_pend m (sd_blocks d bl0) ps LA LBL0 HA (N.to_nat i) (hput_eS kind o n) pv nb NL o LX ltac:(lia) HE LR FRS PM
                  eq_refl EK LP IA PVR SR TA ltac:(intros j Hj _ HN; exact (DW j Hj HN)) ZO OB) as X.
    rewrite (pend_shape nb d bl0 _ EB) in X. rewrite !set_nthN_set_nth. exact X.
  Qed.

                                                                           
                                                                                                         
                                                                           
                                                                            
  Lemma ids_ok_addnb : forall (nb X Y : list (N * (bptr * Z))) n, ids_ok (nb ++ Y) n -> ids_ok X n ->
    (forall b x, In b (map fst nb) -> In x X -> fst x <> b) -> ids_ok (nb ++ X) n.
  Proof.
    intros nb X Y n [F1 N1] [F2 N2] FR. split.
    - apply Forall_app. split; [| exact F2]. apply Forall_app in F1. exact (proj1 F1).
    - rewrite map_app in N1 |- *. apply NoDup_app_remove_r in N1.
      assert (FR' : forall b, In b (map fst nb) -> In b (map fst X) -> False).
      { intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FR b x Hb Hx Ex). }
      clear FR. revert N1 N2 FR'. generalize (map fst X) as l2. generalize (map fst nb) as l1.
      intros l1 l2 Na Nb FR'. induction l1 as [| a l IH]; [exact Nb|]. inversion Na as [| ? ? Hn Na']; subst. cbn [app]. constructor.
      + intros Hin. apply in_app_or in Hin as [Hin | Hin]; [exact (Hn Hin)|]. exact (FR' a (or_introl eq_refl) Hin).
      + apply IH; [exact Na'|]. intros b Hb Hb'. exact (FR' b (or_intror Hb) Hb').
  Qed.
  Lemma dinv_blocks : forall (d : DS) bl, dinv d -> ids_ok bl (d_alloc_n d) -> dinv (sd_blocks d bl).
  Proof. intros d bl [W L A H0 B I] IO. constructor; cbn; try assumption. destruct W; constructor; cbn; assumption. Qed.
  Lemma addnb_sdb : forall nb (d : DS) bl, d_blocks d = nb ++ bl ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb nb (sd_blocks d bl) = d.
  Proof. intros nb d bl E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb. destruct d; cbn in *. rewrite E. reflexivity. Qed.
  Lemma sdb_addnb_back : forall nb (dk : DS), sd_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb nb dk) (d_blocks dk) = dk.
  Proof. intros nb dk. destruct dk; reflexivity. Qed.

                                                                                           
  Definition ctx_nl (F : actxS) (NL : list block) : actxS :=
    ACTXS (ac_sp F) (ac_gp F) (ac_buf F) (ac_lb F ++ NL) (ac_pay F) (ac_cfg F) (ac_lo F) (ac_ab F) (ac_k F).
  Lemma ctx_nl_ok : forall F NL, sactx_ok F -> sactx_ok (ctx_nl F NL).
  Proof.
    intros F NL (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold sactx_ok, ctx_nl; cbn [ac_sp ac_lo ac_ab ac_buf ac_lb ac_k ac_cfg].
    repeat (split; [assumption|]). split; [apply in_or_app; left; exact INB| exact PKC].
  Qed.
  Lemma presS_nl : forall F NL W m m', presS (ctx_nl F NL) W m m' -> presS F W m m'.
  Proof.
    intros F NL W m m' PR a Ha HC. apply PR; [exact Ha|]. unfold pclientS, ctx_nl in *. cbn [ac_sp ac_lb] in *.
    destruct HC as [HC|[(b & Hb & Rb)|HC]]; [left; exact HC| right; left; exists b; split; [apply in_or_app; left; exact Hb| exact Rb]| right; right; exact HC].
  Qed.

                                                                                               
  Lemma strm_apart : forall s L m (B1 B2 : block) p1 p2 a, RHEAP s L m -> In B1 L -> In B2 L ->
    p1 = blk_addr B1 + 16 -> p2 = blk_addr B2 + 16 -> 16 + 112 <= blk_size B1 -> 16 + 112 <= blk_size B2 -> p1 <> p2 ->
    p1 <= a < p1 + 112 -> ~ (p2 <= a < p2 + 112).
  Proof.
    intros s L m B1 B2 p1 p2 a HP H1 H2 E1 E2 S1 S2 NE Ra Rb.
    assert (NB : B1 <> B2) by (intros <-; apply NE; lia).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    pose proof (ids_apart_vals L B1 B2 ND H1 H2 NB) as NI.
    apply (rheap_apart s L m B1 B2 a HP H1 H2 NI); lia.
  Qed.

                                                                                                            
                                                                
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtSx srep_def srep_inf trep tfp S_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtSx srep_def srep_inf trep tfp S_INFLATE_END (zkill_inf z st) pv F i d.
  Hypothesis AM_KILL_GZX : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtPS (librepPat srep_def srep_inf trep tfp LA HA) hpP S_GZCLOSE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S kill_frame_gz (zkill_gz g) pv F i d.
                                                                                                                          
                                                                                                                  
                                                                                                                   
                                                                                                                    
                                                                                                   
  Hypothesis PEND_OKT_DEF : forall nb z ds,
      Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.pend_okT nb (zkill_def z ds).
  Hypothesis PEND_OKT_INF : forall nb z st,
      Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.pend_okT nb (zkill_inf z st).
  Hypothesis PEND_OKT_GZ : forall nb g,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g ->
      Forall (fun b => ~ In b (map fst nb)) (GzStateS.gz_blks g) ->
      forall (d : DS) st, 0 <= d_alloc_n d < 2^31 /\ Forall (fun b => Z.of_N b < d_alloc_n d) (map fst nb) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq
        (zkill_gz g (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb nb d) st)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mbind (zkill_gz g d)
           (fun r => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.liftnb nb r)) st).

  #[local] Abbreviation addnb := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb.
  #[local] Abbreviation liftnb := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.liftnb.

                                                                                                                           
  Lemma implM_addnbT_gz : forall nb (segs : list Segment) {A} (m : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (d : DS)
      (s : PState) (Q : A * DS -> PState -> machine_state -> Prop) ms,
    (forall (d0 : DS) st, 0 <= d_alloc_n d0 < 2^31 /\ Forall (fun b => Z.of_N b < d_alloc_n d0) (map fst nb) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq (m (addnb nb d0) st)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mbind (m d0) (fun r => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (liftnb nb r)) st)) ->
    0 <= d_alloc_n d < 2^31 /\ Forall (fun b => Z.of_N b < d_alloc_n d) (map fst nb) ->
    implM segs (m d) s Q ms ->
    implM segs (m (addnb nb d)) s (fun r s' ms' => exists r0, r = liftnb nb r0 /\ Q r0 s' ms') ms.
  Proof.
    intros nb segs A m d s Q ms PZ Pd IM.
    assert (IB : implM segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mbind (m d) (fun r => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (liftnb nb r))) s
                   (fun r s' ms' => exists r0, r = liftnb nb r0 /\ Q r0 s' ms') ms).
    { eapply implM_bind; [exact IM|]. intros r s' ms' HQ. apply implM_ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Exec.evt_done.
      exists r. split; [reflexivity| exact HQ]. }
    unfold implM in IB |- *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.impl_teq;
      [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_sym; apply (PZ d s Pd)| exact IB].
  Qed.

  Lemma pend_kill_def : forall o pv n nb F d i z ds pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtPS (librepPend o pv n nb) hpP S_DEFLATE_END KILL_STACK_S kill_frame (zkill_def z ds) pv' F i d.
  Proof.
    intros o pv n nb F d i z ds pv' EP. unfold kill_stmtPS.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM HLOC HLOC2.
    destruct MK as (V & REL & WF & CH & SCR & HP & BRK & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF & MEMI & ST & AUX).
    destruct LRP as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO).
    set (dc := sd_blocks d bl0) in *.
    set (F' := ctx_nl F NL).
    assert (AOK' : sactx_ok F') by (apply ctx_nl_ok; exact AOK).
    assert (HPK : RHEAP s (ac_lb F' ++ LA ++ LBL0) m).
    { eapply RHEAP_perm; [exact HP|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
    assert (IO1 : ids_ok (nb ++ bl0) (d_alloc_n d)) by (rewrite <- EB; exact (di_ids _ DINV)).
    assert (IO0 : ids_ok bl0 (d_alloc_n d)).
    { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1. exact (NoDup_app_remove_l _ _ N1). }
    assert (DINVc : dinv dc) by (apply dinv_blocks; [exact DINV| exact IO0]).
    assert (WFc : vm_wf dc) by (destruct WF; constructor; assumption).
    assert (MKc : MemInvSKc (librepPat srep_def srep_inf trep tfp LA HA) hpP F' i pv' dc s m c LA LBL0).
    { unfold MemInvSKc. repeat (split; [first [exact V| exact REL| exact WFc| exact CH| exact SCR| exact HPK| exact BRK| exact (conj eq_refl LX)
                                         | exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                                         | exact SYS| exact SBUF| exact MEMI| exact ST]|]). exact AUX. }
                                                
    assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds)).
    { apply Forall_forall. intros b' Hb. apply (table_ids_not_grants m d _ LA LBL0 HA nb bl0 (N.to_nat i) b' LX FRS).
      rewrite <- nthN_nth, EP. exact Hb. }
    assert (ED : hclr i d = addnb nb (hclr i dc)).
    { rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.hclr_addnb. f_equal. symmetry. apply addnb_sdb. exact EB. }
    rewrite ED.
    pose proof (AM_KILL_DEFX F' dc i z ds pv' EP LA HA) as KSt. unfold kill_stmtPS in KSt.
    eapply implM_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.implM_addnbT nb psegsS (zkill_def z ds) (hclr i dc) s _ _ (PEND_OKT_DEF nb z ds FA)).
      eapply (KSt s); first [exact AOK'| exact MKc| exact DINVc| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM| exact HLOC| exact HLOC2]. }
    cbv beta. intros [[] dk] st2 ms2 (r0 & Er & PO). destruct r0 as [[] dk0].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.liftnb in Er. cbn [fst snd] in Er. injection Er as Edk. subst dk.
    unfold kill_postPS in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
    pose proof MIc2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & SYS2 & SBUF2 & MEMI2 & ST2 & AUX2).
    destruct LR2 as [-> LX2].
    pose proof (kf_sub _ _ KF2) as DKB.
    pose proof (kf_eq _ _ KF2) as EDK. cbn [fst snd] in DKB, EDK.
    assert (DKT : d_t dk0 = d_t d) by (rewrite EDK; reflexivity).
    assert (DKH : d_h dk0 = set_nthN i (d_h d) h_empty) by (rewrite EDK; reflexivity).
    assert (DKT' : d_t (addnb nb dk0) = d_t d) by (rewrite <- DKT; destruct dk0; reflexivity).
    assert (DKH' : d_h (addnb nb dk0) = set_nthN i (d_h d) h_empty) by (rewrite <- DKH; destruct dk0; reflexivity).
                                                                                              
    assert (HL16 : length (d_h d) = 16%nat) by exact (vw_h_len d WF).
    assert (HI : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hl|Hl]; [exact Hl|].
      exfalso. rewrite nthN_nth, nth_overflow in EP by lia. discriminate EP. }
    assert (HLC : length (pws c) = 16%nat).
    { unfold pws. rewrite length_map. pose proof REL as RR. unfold vm_rel in RR.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
      match goal with H : hs_rel _ _ _ |- _ => rewrite <- (hs_rel_length _ _ _ H) end.
      unfold hclr. cbn [d_h sd_h]. rewrite set_nthN_set_nth, length_set_nth. exact HL16. }
    assert (VIC : exists B0, In B0 (lib_arena LA) /\ pv' = blk_addr B0 + 16 /\ 16 + 112 <= blk_size B0).
    { pose proof (LibRepP.lux_slot_rep LX) as SLX. destruct (SLX (N.to_nat i) HI) as (_ & _ & R).
      change (d_h dc) with (d_h d) in R. rewrite <- nthN_nth, EP in R. destruct R as [(B0 & HB0 & EB0 & RB0) _].
      exists B0. split; [exact (LibRepP.pay_arena_sub _ _ HB0)|].
      rewrite set_nthN_set_nth, nth_set_nth_same in EB0 by lia.
      split; [exact EB0|]. cbv [SIZEOF_z_stream] in RB0. lia. }
    assert (NEP : pv' <> pv).
    { intros E. apply (DW (N.to_nat i) HI); [rewrite <- nthN_nth, EP; discriminate|].
      rewrite set_nthN_set_nth, nth_set_nth_same by lia. exact E. }
                                                    
    assert (SR2 : srep_of m2 (bmap (nb ++ bl0) (NL ++ LBL0)) HA pv o).
    { eapply srep_of_frame; [exact SR|]. intros a Ha. destruct Ha as [Ha|(b' & B & Hb & EBb & Ra)].
      - destruct IA as (Bp & HBp & EBp & RBp). destruct VIC as (B0 & HB0 & EB0 & RB0).
        unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha, RBp.
        apply PA2.
        + exists Bp. split; [apply LibRepP.lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp)| lia].
        + apply (strm_apart s (ac_lb F ++ LA ++ NL ++ LBL0) m Bp B0 pv pv' a HP); try lia.
          * apply in_or_app; right; apply in_or_app; left; apply LibRepP.lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp).
          * apply in_or_app; right; apply in_or_app; left; apply LibRepP.lib_arena_sub; exact HB0.
      - assert (Hn : In b' (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
        rewrite (bmap_app_in nb NL bl0 LBL0 b' LRn Hn) in EBb. pose proof (bmap_In _ _ _ _ EBb) as HBn.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact HBn))
          as (R1 & _ & _ & R4 & _).
        refine (proj1 (PR2 a ltac:(lia) _)). unfold pclientS. cbn [ac_lb]. right. left. exists B. split; [apply in_or_app; right; exact HBn| exact Ra]. }
    assert (SR3 : srep_of m2 (bmap (nb ++ d_blocks dk0) (NL ++ LBL2)) HA pv o) by (eapply srep_of_remap; [exact LRn| exact PM| exact SR2]).
    assert (DINVk : dinv (addnb nb dk0)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb. apply dinv_blocks; [exact DINV2|]. pose proof (di_ids _ DINV2) as IOk.
      assert (DKN : d_alloc_n dk0 = d_alloc_n d) by (rewrite EDK; reflexivity). rewrite DKN in IOk |- *.
      apply (ids_ok_addnb nb (d_blocks dk0) bl0 (d_alloc_n d) IO1 IOk). intros b' x Hb Hx. exact (FRS b' x Hb (DKB x Hx)). }
    assert (KFk : kill_frame (addnb nb (hclr i dc)) (addnb nb dk0)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.kill_frame_addnb; exact KF2).
    assert (WFk : vm_wf (addnb nb dk0)) by (destruct WF2; constructor; assumption).
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    { cbn [snd]. exists LA, (NL ++ LBL2).
      do 5 (split; [first [exact V2| exact REL2| exact WFk| exact CH2| exact SCR2]|]).
      split.
      { eapply RHEAP_perm; [exact HP2|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
      split; [exact BRK2|].
      split; [| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact UR2
                                          | exact SYS2| exact SBUF2| exact MEMI2| exact ST2]|]); exact AUX2].
      { exists NL, LBL2, (d_blocks dk0), HA. split; [reflexivity|]. split; [exact LRn|].
        split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.d_blocks_addnb|].
        split; [rewrite sdb_addnb_back; exact LX2|]. split; [exact LP|]. split; [exact PM|].
        split; [intros b' x Hb Hx; exact (FRS b' x Hb (DKB x Hx))|]. split; [exact IA|]. split; [exact PVR|].
        split; [exact SR3|]. split; [intros a Ha Ht; apply (TA a Ha); rewrite DKT' in Ht; exact Ht|].
        split; [| rewrite DKT'; exact ZO].
        intros j Hj HN. rewrite DKH', set_nthN_set_nth in HN.
        destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE]; [exfalso; exact (HN (hp_nth_set_nth_empty (d_h d) (N.to_nat i)))|].
        rewrite nth_set_nth_other in HN by exact NE.
        intros E. apply (DW j Hj HN). rewrite set_nthN_set_nth, nth_set_nth_other by exact NE. exact E. } }
    split; [exact (presS_nl F NL _ m m2 PR2)|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINVk|]. split; [exact KFk|].
    intros a Ha HB HW. apply (WMk a Ha); [| exact HW]. change (ac_lb F') with (ac_lb F ++ NL).
    destruct HB as (b' & Hb & Rb). exists b'. split; [| exact Rb]. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; left; exact Hb| right; exact Hb].
  Qed.

  Lemma pend_kill_inf : forall o pv n nb F d i z st pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtPS (librepPend o pv n nb) hpP S_INFLATE_END KILL_STACK_S kill_frame (zkill_inf z st) pv' F i d.
  Proof.
    intros o pv n nb F d i z st pv' EP. unfold kill_stmtPS.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM HLOC HLOC2.
    destruct MK as (V & REL & WF & CH & SCR & HP & BRK & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF & MEMI & ST & AUX).
    destruct LRP as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO).
    set (dc := sd_blocks d bl0) in *.
    set (F' := ctx_nl F NL).
    assert (AOK' : sactx_ok F') by (apply ctx_nl_ok; exact AOK).
    assert (HPK : RHEAP s (ac_lb F' ++ LA ++ LBL0) m).
    { eapply RHEAP_perm; [exact HP|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
    assert (IO1 : ids_ok (nb ++ bl0) (d_alloc_n d)) by (rewrite <- EB; exact (di_ids _ DINV)).
    assert (IO0 : ids_ok bl0 (d_alloc_n d)).
    { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1. exact (NoDup_app_remove_l _ _ N1). }
    assert (DINVc : dinv dc) by (apply dinv_blocks; [exact DINV| exact IO0]).
    assert (WFc : vm_wf dc) by (destruct WF; constructor; assumption).
    assert (MKc : MemInvSKc (librepPat srep_def srep_inf trep tfp LA HA) hpP F' i pv' dc s m c LA LBL0).
    { unfold MemInvSKc. repeat (split; [first [exact V| exact REL| exact WFc| exact CH| exact SCR| exact HPK| exact BRK| exact (conj eq_refl LX)
                                         | exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                                         | exact SYS| exact SBUF| exact MEMI| exact ST]|]). exact AUX. }
                                                
    assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st)).
    { apply Forall_forall. intros b' Hb. apply (table_ids_not_grants m d _ LA LBL0 HA nb bl0 (N.to_nat i) b' LX FRS).
      rewrite <- nthN_nth, EP. exact Hb. }
    assert (ED : hclr i d = addnb nb (hclr i dc)).
    { rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.hclr_addnb. f_equal. symmetry. apply addnb_sdb. exact EB. }
    rewrite ED.
    pose proof (AM_KILL_INFX F' dc i z st pv' EP LA HA) as KSt. unfold kill_stmtPS in KSt.
    eapply implM_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.implM_addnbT nb psegsS (zkill_inf z st) (hclr i dc) s _ _ (PEND_OKT_INF nb z st FA)).
      eapply (KSt s); first [exact AOK'| exact MKc| exact DINVc| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM| exact HLOC| exact HLOC2]. }
    cbv beta. intros [[] dk] st2 ms2 (r0 & Er & PO). destruct r0 as [[] dk0].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.liftnb in Er. cbn [fst snd] in Er. injection Er as Edk. subst dk.
    unfold kill_postPS in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
    pose proof MIc2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & SYS2 & SBUF2 & MEMI2 & ST2 & AUX2).
    destruct LR2 as [-> LX2].
    pose proof (kf_sub _ _ KF2) as DKB.
    pose proof (kf_eq _ _ KF2) as EDK. cbn [fst snd] in DKB, EDK.
    assert (DKT : d_t dk0 = d_t d) by (rewrite EDK; reflexivity).
    assert (DKH : d_h dk0 = set_nthN i (d_h d) h_empty) by (rewrite EDK; reflexivity).
    assert (DKT' : d_t (addnb nb dk0) = d_t d) by (rewrite <- DKT; destruct dk0; reflexivity).
    assert (DKH' : d_h (addnb nb dk0) = set_nthN i (d_h d) h_empty) by (rewrite <- DKH; destruct dk0; reflexivity).
                                                                                              
    assert (HL16 : length (d_h d) = 16%nat) by exact (vw_h_len d WF).
    assert (HI : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hl|Hl]; [exact Hl|].
      exfalso. rewrite nthN_nth, nth_overflow in EP by lia. discriminate EP. }
    assert (HLC : length (pws c) = 16%nat).
    { unfold pws. rewrite length_map. pose proof REL as RR. unfold vm_rel in RR.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
      match goal with H : hs_rel _ _ _ |- _ => rewrite <- (hs_rel_length _ _ _ H) end.
      unfold hclr. cbn [d_h sd_h]. rewrite set_nthN_set_nth, length_set_nth. exact HL16. }
    assert (VIC : exists B0, In B0 (lib_arena LA) /\ pv' = blk_addr B0 + 16 /\ 16 + 112 <= blk_size B0).
    { pose proof (LibRepP.lux_slot_rep LX) as SLX. destruct (SLX (N.to_nat i) HI) as (_ & _ & R).
      change (d_h dc) with (d_h d) in R. rewrite <- nthN_nth, EP in R. destruct R as [(B0 & HB0 & EB0 & RB0) _].
      exists B0. split; [exact (LibRepP.pay_arena_sub _ _ HB0)|].
      rewrite set_nthN_set_nth, nth_set_nth_same in EB0 by lia.
      split; [exact EB0|]. cbv [SIZEOF_z_stream] in RB0. lia. }
    assert (NEP : pv' <> pv).
    { intros E. apply (DW (N.to_nat i) HI); [rewrite <- nthN_nth, EP; discriminate|].
      rewrite set_nthN_set_nth, nth_set_nth_same by lia. exact E. }
                                                    
    assert (SR2 : srep_of m2 (bmap (nb ++ bl0) (NL ++ LBL0)) HA pv o).
    { eapply srep_of_frame; [exact SR|]. intros a Ha. destruct Ha as [Ha|(b' & B & Hb & EBb & Ra)].
      - destruct IA as (Bp & HBp & EBp & RBp). destruct VIC as (B0 & HB0 & EB0 & RB0).
        unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha, RBp.
        apply PA2.
        + exists Bp. split; [apply LibRepP.lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp)| lia].
        + apply (strm_apart s (ac_lb F ++ LA ++ NL ++ LBL0) m Bp B0 pv pv' a HP); try lia.
          * apply in_or_app; right; apply in_or_app; left; apply LibRepP.lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp).
          * apply in_or_app; right; apply in_or_app; left; apply LibRepP.lib_arena_sub; exact HB0.
      - assert (Hn : In b' (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
        rewrite (bmap_app_in nb NL bl0 LBL0 b' LRn Hn) in EBb. pose proof (bmap_In _ _ _ _ EBb) as HBn.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact HBn))
          as (R1 & _ & _ & R4 & _).
        refine (proj1 (PR2 a ltac:(lia) _)). unfold pclientS. cbn [ac_lb]. right. left. exists B. split; [apply in_or_app; right; exact HBn| exact Ra]. }
    assert (SR3 : srep_of m2 (bmap (nb ++ d_blocks dk0) (NL ++ LBL2)) HA pv o) by (eapply srep_of_remap; [exact LRn| exact PM| exact SR2]).
    assert (DINVk : dinv (addnb nb dk0)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb. apply dinv_blocks; [exact DINV2|]. pose proof (di_ids _ DINV2) as IOk.
      assert (DKN : d_alloc_n dk0 = d_alloc_n d) by (rewrite EDK; reflexivity). rewrite DKN in IOk |- *.
      apply (ids_ok_addnb nb (d_blocks dk0) bl0 (d_alloc_n d) IO1 IOk). intros b' x Hb Hx. exact (FRS b' x Hb (DKB x Hx)). }
    assert (KFk : kill_frame (addnb nb (hclr i dc)) (addnb nb dk0)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.kill_frame_addnb; exact KF2).
    assert (WFk : vm_wf (addnb nb dk0)) by (destruct WF2; constructor; assumption).
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    { cbn [snd]. exists LA, (NL ++ LBL2).
      do 5 (split; [first [exact V2| exact REL2| exact WFk| exact CH2| exact SCR2]|]).
      split.
      { eapply RHEAP_perm; [exact HP2|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
      split; [exact BRK2|].
      split; [| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact UR2
                                          | exact SYS2| exact SBUF2| exact MEMI2| exact ST2]|]); exact AUX2].
      { exists NL, LBL2, (d_blocks dk0), HA. split; [reflexivity|]. split; [exact LRn|].
        split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.d_blocks_addnb|].
        split; [rewrite sdb_addnb_back; exact LX2|]. split; [exact LP|]. split; [exact PM|].
        split; [intros b' x Hb Hx; exact (FRS b' x Hb (DKB x Hx))|]. split; [exact IA|]. split; [exact PVR|].
        split; [exact SR3|]. split; [intros a Ha Ht; apply (TA a Ha); rewrite DKT' in Ht; exact Ht|].
        split; [| rewrite DKT'; exact ZO].
        intros j Hj HN. rewrite DKH', set_nthN_set_nth in HN.
        destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE]; [exfalso; exact (HN (hp_nth_set_nth_empty (d_h d) (N.to_nat i)))|].
        rewrite nth_set_nth_other in HN by exact NE.
        intros E. apply (DW j Hj HN). rewrite set_nthN_set_nth, nth_set_nth_other by exact NE. exact E. } }
    split; [exact (presS_nl F NL _ m m2 PR2)|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINVk|]. split; [exact KFk|].
    intros a Ha HB HW. apply (WMk a Ha); [| exact HW]. change (ac_lb F') with (ac_lb F ++ NL).
    destruct HB as (b' & Hb & Rb). exists b'. split; [| exact Rb]. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; left; exact Hb| right; exact Hb].
  Qed.

                                                                                                                                
                                                                                                                       
                                                                                                               
                                                                                                                 
  Hypothesis tfp_t : forall t t' LA HA a, zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.

  Lemma ids_ok_mono : forall bl n n', ids_ok bl n -> n <= n' -> ids_ok bl n'.
  Proof. intros bl n n' [F N] L. split; [| exact N]. eapply Forall_impl; [| exact F]. intros x Hx; cbn in Hx; lia. Qed.

  Lemma nodup_app_apart : forall {A B : Type} (f : A -> B) (l1 l2 : list A) x y,
    List.NoDup (map f (l1 ++ l2)) -> List.In x l1 -> List.In y l2 -> f x <> f y.
  Proof.
    intros A B f l1 l2 x y ND H1 H2 E. rewrite map_app in ND.
    revert ND H1. induction l1 as [|a l1 IH]; intros ND H1; [destruct H1|].
    cbn in ND. inversion ND as [|? ? Hn ND']; subst.
    destruct H1 as [<-|H1].
    - apply Hn. rewrite E. apply in_or_app. right. apply in_map. exact H2.
    - exact (IH ND' H1).
  Qed.

  Lemma pend_kill_gz : forall o pv n nb F d i g pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      kill_stmtPS (librepPend o pv n nb) hpP S_GZCLOSE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S kill_frame_gz (zkill_gz g) pv' F i d.
  Proof.
    intros o pv n nb F d i g pv' EP. unfold kill_stmtPS.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM HLOC HLOC2.
    destruct MK as (V & REL & WF & CH & SCR & HP & BRK & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF & MEMI & ST & AUX).
    destruct LRP as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO).
    set (dc := sd_blocks d bl0) in *.
    set (F' := ctx_nl F NL).
    assert (AOK' : sactx_ok F') by (apply ctx_nl_ok; exact AOK).
    assert (HPK : RHEAP s (ac_lb F' ++ LA ++ LBL0) m).
    { eapply RHEAP_perm; [exact HP|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
    assert (IO1 : ids_ok (nb ++ bl0) (d_alloc_n d)) by (rewrite <- EB; exact (di_ids _ DINV)).
    assert (IO0 : ids_ok bl0 (d_alloc_n d)).
    { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1. exact (NoDup_app_remove_l _ _ N1). }
    assert (DINVc : dinv dc) by (apply dinv_blocks; [exact DINV| exact IO0]).
    assert (WFc : vm_wf dc) by (destruct WF; constructor; assumption).
    assert (MKc : MemInvSKc (librepPat srep_def srep_inf trep tfp LA HA) hpP F' i pv' dc s m c LA LBL0).
    { unfold MemInvSKc. repeat (split; [first [exact V| exact REL| exact WFc| exact CH| exact SCR| exact HPK| exact BRK| exact (conj eq_refl LX)
                                         | exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                                         | exact SYS| exact SBUF| exact MEMI| exact ST]|]). exact AUX. }
                                                
    assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (GzStateS.gz_blks g)).
    { apply Forall_forall. intros b' Hb. apply (table_ids_not_grants m d _ LA LBL0 HA nb bl0 (N.to_nat i) b' LX FRS).
      rewrite <- nthN_nth, EP. cbn. exact Hb. }
                                                                                                                       
                         
    assert (OK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g) by exact (gzclose_ok_slotS m dc _ LA LBL0 HA i g LX DINVc EP).
    assert (GP : 0 <= d_alloc_n d < 2^31 /\ Forall (fun b => Z.of_N b < d_alloc_n d) (map fst nb)).
    { split; [pose proof WF as W0; destruct W0; assumption|].
      destruct IO1 as [F1 _]. apply Forall_app in F1. apply Forall_map. exact (proj1 F1). }
    assert (ED : hclr i d = addnb nb (hclr i dc)).
    { rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.hclr_addnb. f_equal. symmetry. apply addnb_sdb. exact EB. }
    rewrite ED.
    pose proof (AM_KILL_GZX F' dc i g pv' EP LA HA) as KSt. unfold kill_stmtPS in KSt.
    eapply implM_mono.
    { eapply (implM_addnbT_gz nb psegsS (zkill_gz g) (hclr i dc) s _ _ (PEND_OKT_GZ nb g OK FA) GP).
      eapply (KSt s); first [exact AOK'| exact MKc| exact DINVc| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM| exact HLOC| exact HLOC2]. }
    cbv beta. intros [[] dk] st2 ms2 (r0 & Er & PO). destruct r0 as [[] dk0].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.liftnb in Er. cbn [fst snd] in Er. injection Er as Edk. subst dk.
    unfold kill_postPS in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
    pose proof MIc2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & SYS2 & SBUF2 & MEMI2 & ST2 & AUX2).
    destruct LR2 as [-> LX2].
    pose proof (kg_sub _ _ KF2) as DKB.
    pose proof (kg_eq _ _ KF2) as EDK.
    pose proof (kg_ticks _ _ KF2) as DKN.
    assert (DKT : d_t dk0 = zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t dk0))) (zt_errno (d_t dk0))) by (rewrite EDK at 1; reflexivity).
    assert (DKH : d_h dk0 = set_nthN i (d_h d) h_empty) by (rewrite EDK; reflexivity).
    assert (DKT2 : d_t (addnb nb dk0) = d_t dk0) by (destruct dk0; reflexivity).
    assert (DKH' : d_h (addnb nb dk0) = set_nthN i (d_h d) h_empty) by (rewrite <- DKH; destruct dk0; reflexivity).
    assert (HL16 : length (d_h d) = 16%nat) by exact (vw_h_len d WF).
    assert (HI : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hl|Hl]; [exact Hl|].
      exfalso. rewrite nthN_nth, nth_overflow in EP by lia. discriminate EP. }
    assert (HLC : length (pws c) = 16%nat).
    { unfold pws. rewrite length_map. pose proof REL as RR. unfold vm_rel in RR.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
      match goal with H : hs_rel _ _ _ |- _ => rewrite <- (hs_rel_length _ _ _ H) end.
      unfold hclr. cbn [d_h sd_h]. rewrite set_nthN_set_nth, length_set_nth. exact HL16. }
                                                                                  
    assert (VIC : exists k, In k LBL0 /\ blk_addr k = pv' /\ 248 <= blk_size k).
    { pose proof (LibRepP.lux_slot_rep LX) as SLX. destruct (SLX (N.to_nat i) HI) as (_ & _ & R).
      change (d_h dc) with (d_h d) in R. rewrite <- nthN_nth, EP in R. destruct R as [(GR & _ & _) _].
      destruct GR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & BLK & _).
      destruct BLK as (k & Lk & Ak & Sk). exists k. split; [exact (bmap_In _ _ _ _ Lk)|].
      rewrite set_nthN_set_nth, nth_set_nth_same in Ak by lia. split; [exact Ak| exact Sk]. }
    assert (NEP : pv' <> pv).
    { intros E. apply (DW (N.to_nat i) HI); [rewrite <- nthN_nth, EP; discriminate|].
      rewrite set_nthN_set_nth, nth_set_nth_same by lia. exact E. }
                                                    
    assert (SR2 : srep_of m2 (bmap (nb ++ bl0) (NL ++ LBL0)) HA pv o).
    { eapply srep_of_frame; [exact SR|]. intros a Ha. destruct Ha as [Ha|(b' & B & Hb & EBb & Ra)].
      - destruct IA as (Bp & HBp & EBp & RBp). destruct VIC as (k & Hk & Ak & Sk).
        unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha, RBp.
        assert (HBpA : In Bp LA) by (apply LibRepP.lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp)).
        apply PA2.
        + exists Bp. split; [exact HBpA| lia].
        + intros Hk'.
          assert (HBpL : In Bp (ac_lb F ++ LA ++ NL ++ LBL0)) by (apply in_or_app; right; apply in_or_app; left; exact HBpA).
          assert (HkL : In k (ac_lb F ++ LA ++ NL ++ LBL0)) by (apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact Hk).
          assert (NI : blk_id Bp <> blk_id k).
          { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
            apply (nodup_app_apart blk_id LA (NL ++ LBL0) Bp k ND HBpA). apply in_or_app; right; exact Hk. }
          apply (rheap_apart s _ m Bp k a HP HBpL HkL NI); lia.
      - assert (Hn : In b' (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
        rewrite (bmap_app_in nb NL bl0 LBL0 b' LRn Hn) in EBb. pose proof (bmap_In _ _ _ _ EBb) as HBn.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact HBn))
          as (R1 & _ & _ & R4 & _).
        refine (proj1 (PR2 a ltac:(lia) _)). unfold pclientS. cbn [ac_lb]. right. left. exists B. split; [apply in_or_app; right; exact HBn| exact Ra]. }
    assert (SR3 : srep_of m2 (bmap (nb ++ d_blocks dk0) (NL ++ LBL2)) HA pv o) by (eapply srep_of_remap; [exact LRn| exact PM| exact SR2]).
    assert (DINVk : dinv (addnb nb dk0)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb. apply dinv_blocks; [exact DINV2|]. pose proof (di_ids _ DINV2) as IOk.
      assert (IO1' : ids_ok (nb ++ bl0) (d_alloc_n dk0)) by (eapply ids_ok_mono; [exact IO1| cbn in DKN; lia]).
      apply (ids_ok_addnb nb (d_blocks dk0) bl0 (d_alloc_n dk0) IO1' IOk). intros b' x Hb Hx. exact (FRS b' x Hb (DKB x Hx)). }
    assert (KFk : kill_frame_gz (addnb nb (hclr i dc)) (addnb nb dk0)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.kill_frame_gz_addnb; exact KF2).
    assert (WFk : vm_wf (addnb nb dk0)) by (destruct WF2; constructor; assumption).
    assert (TT : forall a, tfp (d_t (addnb nb dk0)) LA HA a -> tfp (d_t d) LA HA a).
    { intros a Ht. rewrite DKT2 in Ht. apply (tfp_t (d_t d) (d_t dk0) LA HA a); [rewrite DKT; reflexivity| rewrite DKT; reflexivity| rewrite DKT; reflexivity| rewrite DKT; reflexivity| exact Ht]. }
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    { cbn [snd]. exists LA, (NL ++ LBL2).
      do 5 (split; [first [exact V2| exact REL2| exact WFk| exact CH2| exact SCR2]|]).
      split.
      { eapply RHEAP_perm; [exact HP2|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
      split; [exact BRK2|].
      split; [| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact UR2
                                          | exact SYS2| exact SBUF2| exact MEMI2| exact ST2]|]); exact AUX2].
      { exists NL, LBL2, (d_blocks dk0), HA. split; [reflexivity|]. split; [exact LRn|].
        split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.d_blocks_addnb|].
        split; [rewrite sdb_addnb_back; exact LX2|]. split; [exact LP|]. split; [exact PM|].
        split; [intros b' x Hb Hx; exact (FRS b' x Hb (DKB x Hx))|]. split; [exact IA|]. split; [exact PVR|].
        split; [exact SR3|]. split; [intros a Ha Ht; exact (TA a Ha (TT a Ht))|].
        split; [| rewrite DKT2, DKT; exact ZO].
        intros j Hj HN. rewrite DKH', set_nthN_set_nth in HN.
        destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE]; [exfalso; exact (HN (hp_nth_set_nth_empty (d_h d) (N.to_nat i)))|].
        rewrite nth_set_nth_other in HN by exact NE.
        intros E. apply (DW j Hj HN). rewrite set_nthN_set_nth, nth_set_nth_other by exact NE. exact E. } }
    split; [exact (presS_nl F NL _ m m2 PR2)|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINVk|]. split; [exact KFk|].
    intros a Ha HB HW. apply (WMk a Ha); [| exact HW]. change (ac_lb F') with (ac_lb F ++ NL).
    destruct HB as (b' & Hb & Rb). exists b'. split; [| exact Rb]. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; left; exact Hb| right; exact Hb].
  Qed.

                                                                                                                          
                               
  Theorem pend_laws_librepPend : pend_laws_librepPend_stmt.
  Proof using rc zkill_def zkill_inf zkill_gz srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp
              srep_def_map srep_inf_map AM_KILL_DEFX AM_KILL_INFX AM_KILL_GZX PEND_OKT_DEF PEND_OKT_INF PEND_OKT_GZ tfp_t.
    unfold pend_laws_librepPend_stmt. intros kind o pv n nb PVR KO STR OB. constructor.
    - exact PVR.
    - intros m m' d ps LA LBL H AG AB. exact (librepPend_frame o pv n nb m m' d ps LA LBL H AG AB).
    - intros m d d' ps LA LBL H Eh Et Eb Ea. exact (librepPend_vm o pv n nb m d d' ps LA LBL H Eh Et Eb Ea).
    - exact (librepPend_kinds o pv n nb).
    - intros m d ps LA LBL i H KN. exact (librepPend_clear o pv n nb m d ps LA LBL i H KN).
    - intros F d i pv'. unfold kill_stmtS.
      destruct (h_p (nthN i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:EP; try exact I.
      + exact (pend_kill_def o pv n nb F d i z ds pv' EP).
      + exact (pend_kill_inf o pv n nb F d i z st pv' EP).
      + exact (pend_kill_gz o pv n nb F d i g pv' EP).
    - intros m d ps LA LBL i H Hi HE. exact (librepPend_file kind o pv n nb m d ps LA LBL i KO OB H Hi HE).
  Qed.
End HputL.
