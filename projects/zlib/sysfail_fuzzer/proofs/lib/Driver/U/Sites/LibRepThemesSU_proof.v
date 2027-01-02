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
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepCurDef_r2.          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation mem := (word -> option byte).

Section LibRepThemesSU.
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
   
  Hypothesis SREP_DEF_ZSH : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists za zf S, ZRepU.zsrep_hz za zf m pv S z.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

   
  Lemma set_nth_nth_sameSU {A} : forall (l : list A) i d, (i < length l)%nat -> set_nth i l (nth i l d) = l.
  Proof. induction l as [|x l IH]; intros [|i] d H; cbn in *; try lia; [reflexivity| rewrite IH by lia; reflexivity]. Qed.    
  Lemma wb_clear_usedSU : forall n, DslZlib.WB_OF (Z.land n (Z.lnot DslZlib.DEF_USED)) = DslZlib.WB_OF n.
  Proof.
    intros n. unfold DslZlib.WB_OF, DslZlib.DEF_USED. rewrite <- Z.land_assoc.
    replace (Z.land (Z.lnot 256) 255) with 255 by reflexivity. reflexivity.
  Qed.

   
  Theorem LR_WORDS_APART_ok : LR_WORDS_APART_stmt LIB.
  Proof.
    intros m d ps LA LBL i j [HA LX] Hi Hj Nij Pi Pj FD.
    assert (WA : slot_words_apart (d_h d) ps) by (eapply lux_words_apart; eassumption).
    rewrite !nthN_nth in *.
    apply (WA (N.to_nat i) (N.to_nat j)); [lia| lia| intros E; apply Nij; lia| exact Pi| exact Pj| exact FD].
  Qed.

  

  Theorem LibRepCur_def_align_r2_ok : LibRepCur_def_align_r2_stmt LIB hpP.
  Proof.
    unfold LibRepCur_def_align_r2_stmt.
    intros F d st m c slot z ds AOK MI SLT HPS.
    unfold MemInvSUc in MI. destruct MI as (LA & LBL & _ & _ & _ & _ & _ & HP & _ & LR & _).
    destruct LR as [HA LX].
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (lux_slot_rep LX (N.to_nat slot) SLT') as SR.
    rewrite nthN_nth in HPS. rewrite nthN_nth.
    unfold slot_rep in SR. destruct SR as (_ & _ & SR). rewrite HPS in SR. cbv beta iota in SR.
    destruct SR as [IA _]. destruct IA as (blk & INb & EPV & SZ).
    assert (INbL : In blk (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. apply lib_arena_sub. apply pay_arena_sub. exact INb. }
    pose proof (RHEAP_block_range_proof _ _ _ _ HP INbL) as RR. unfold rblock_range in RR. decompose [and] RR.
    assert (E : blk_addr blk = 16 * (blk_addr blk / 16)) by (pose proof (Z.div_mod (blk_addr blk) 16 ltac:(lia)); lia).
    rewrite EPV, E. replace (16 * (blk_addr blk / 16) + 16) with ((2 * (blk_addr blk / 16) + 2) * 8) by lia.
    apply Z.mod_mul. lia.
  Qed.

   
  Theorem LR_DEF_HN_CLEAR_ok : LR_DEF_HN_CLEAR_stmt LIB.
  Proof.
    intros m d ps LA LBL slot z ds n [HA LX] SLT NTH NR ST. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    assert (PS16 : length ps = 16%nat) by exact (lux_ps16 LX).
    set (e' := {| h_kind := DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := Z.land n (Z.lnot DslZlib.DEF_USED) |}).
    assert (HP : h_p e' = h_p (nth (N.to_nat slot) (d_h d) h_empty)) by (rewrite NTHn; reflexivity).
    pose proof (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame m m d ps LA LBL HA (N.to_nat slot) e' (nth (N.to_nat slot) ps 0) LX SLT') as LS.
    unfold def_slot_set. rewrite set_nthN_set_nth.
    rewrite <- (set_nth_nth_sameSU ps (N.to_nat slot) 0) by lia.
    apply LS.
    -   rewrite HP. apply Permutation_refl.
    -   intros a _. reflexivity.
    -  
      pose proof (lux_slot_rep LX (N.to_nat slot) SLT') as SR.
      rewrite NTHn in SR. unfold slot_rep in SR |- *. subst e'. cbn [h_kind h_p h_n] in SR |- *. exact SR.
    -  
      intros _ a FS TF. pose proof (lux_strm_tfp LX) as AP.
      apply (AP (N.to_nat slot) a SLT'); [rewrite NTHn; left; exists z, ds; reflexivity| exact FS| exact TF].    
    -  
      intros _. apply (lux_words_same srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat slot) LX SLT'); rewrite NTHn; [discriminate| intros (fd & E); discriminate E].
    -  
      pose proof (lux_slot_ok srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat slot) LX SLT') as OK.
      eapply zt_slot_ok_def_keep; [exact OK| rewrite NTHn; reflexivity| subst e'; reflexivity| reflexivity|].
      rewrite NTHn. cbn [h_n]. subst e'. cbn [h_n]. intros (H1 & H2 & H3).
      split; [exact H1|]. split; [rewrite wb_clear_usedSU; exact H2| intros _; exact ST].
    -   apply bytes_tfp_new_lib. subst e'. reflexivity.
    -   exact I.
  Qed.

  

  Theorem LibRepCur_def_cnt_r2_ok : LibRepCur_def_cnt_r2_stmt LIB hpP.
  Proof.
    unfold LibRepCur_def_cnt_r2_stmt.
    intros F d st m c slot z ds AOK MI SLT HPS.
    unfold MemInvSUc in MI. destruct MI as (LA & LBL & _ & _ & _ & _ & _ & HP & _ & LR & _).
    destruct LR as [HA LX].
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (lux_slot_rep LX (N.to_nat slot) SLT') as SR.
    rewrite nthN_nth in HPS. rewrite nthN_nth.
    unfold slot_rep in SR. destruct SR as (_ & _ & SR). rewrite HPS in SR. cbv beta iota in SR.
    destruct SR as [_ SD].
    destruct (SREP_DEF_ZSH _ _ _ _ _ _ SD) as (za & zf & S & ZS).
    unfold ZRepU.zsrep_hz in ZS.
    destruct ZS as (_ & _ & _ & _ & T1 & T2 & T3 & T4 & _ & _ & R1 & R2 & R3 & R4 & _).
    unfold zs_cntR. exact (conj T1 (conj T2 (conj T3 (conj T4 (conj R1 (conj R2 (conj R3 R4))))))).
  Qed.
End LibRepThemesSU.
