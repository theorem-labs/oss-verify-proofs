(*                      for        (piece                     ,            ,    ,    ,    ): the PROOF of ONE of the three facts of
   the UBSan (DU) theme file                                  (           's DU twin of          's LibRepDef2_r2) at the
   concrete DU representation librepP of          's D17b/DU/Tr2/LibRepP.v (        ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef2_r2_proof.
   The DU port of          's plain proof                                      Section = DU LibRepP's Section LibRepP word for
   word (as the plain proof takes the plain one); def_slot_set is the image-free plain site LibRepDef_r2's, as the DU theme file
   imports it.
   - LR_DEF_HN_SET: PROVED, the plain proof (11-15 P_dparams.v l.357-362 lrx_set_n4 at n' = n | DEF_USED, with
     A_deffU.dho_set_used, l.713) over DU LibRepP; its last step (the re-filed slot's block fact) is `I`: the DU block invariant
     is trivial (DU LibRepP header item (2): slot_blk := True, as 11-15 LibRepU has none).
   - LR_DEF_BLK: NOT PROVABLE at the DU librepP. DU LibRepP does not state lux_slot_blk (its header item (2)); in 11-15 the
     UBSan arm 4 took dsk_blk from the arm budget (bud_pre, BudDef.dbud's per-slot fact: 11-15 D17b/DU/Sp/A4.v l.6-30,
     A4_closed.v l.10), not from LibRepU. Reported to       ,             and the lead.
   - LR_DEF_MSG: PROVED (      's word       ) from ONE more Section hypothesis, the 11-15 UBSan srep-level law SREP_DEF_ZS
     (11-15 D17b/DU/Sp/A6.v:98: srep_def -> exists S, ZRepU.zsrep m pv S z; the plain SREP_DEF_ZS_P of P_dparams.v:329 is its
     P projection): zsrep carries the msg cell (zmsgU, the same body as the theme's note_msg_siteO_r2.zmsgP_r2) and the
     8-alignment of the slot word, so no RHEAP premise is needed on DU.
   No open proof, no assumed statement. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* zsrep (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* def_slot_set: the image-free plain site, as du/LibRepDef2_r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepDef2_r2.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(**          's plain LibRepDef_r2_proof.v:41 (   ; that file is image-dependent DP, not imported on DU) *)
Lemma set_nth_nth_same : forall {A} (l : list A) i d, (i < length l)%nat -> set_nth i l (nth i l d) = l.
Proof. induction l as [|x l IH]; intros [|i] d H; cbn in *; try lia; [reflexivity| rewrite IH by lia; reflexivity]. Qed.

Section LibRepDef2ProofU.
  Context {rc : runConstT}.
  (** DU Tr2/LibRepP.v Section LibRepP's Variables and Hypotheses, word for word *)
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
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  (** LR_DEF_HN_SET at the DU librepP (11-15 P_dparams.v l.357-362 lrx_set_n4 at n' = n | DEF_USED, with A_deffU.dho_set_used) *)
  Theorem LR_DEF_HN_SET_ok : LR_DEF_HN_SET_stmt LIB.
  Proof.
    intros m d ps LA LBL slot z ds n s LB [HA LX] HP ND SLT NTH. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    assert (PS16 : length ps = 16%nat) by (eapply lux_ps16; exact LX).
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor n DEF_USED |}).
    assert (HPe : h_p e' = h_p (nth (N.to_nat slot) (d_h d) h_empty)) by (rewrite NTHn; reflexivity).
    pose proof (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
                  m m d ps LA LBL HA (N.to_nat slot) e' (nth (N.to_nat slot) ps 0) LX SLT') as LS.
    unfold def_slot_set. rewrite set_nthN_set_nth.
    rewrite <- (set_nth_nth_same ps (N.to_nat slot) 0) by lia.
    apply LS.
    - (* the slot's blocks *) rewrite HPe. apply Permutation_refl.
    - (* the memory is the same *) intros a _. reflexivity.
    - (* the slot's representation: the same payload at the same word *)
      pose proof (lux_slot_rep LX (N.to_nat slot) SLT') as SR.
      rewrite NTHn in SR. unfold slot_rep in SR |- *. subst e'. cbn [h_kind h_p h_n] in SR |- *. exact SR.
    - (* the stream apart from the tables' footprint *)
      intros _ a FS TF. pose proof (lux_strm_tfp LX) as AP.
      apply (AP (N.to_nat slot) a SLT'); [rewrite NTHn; reflexivity| exact FS| exact TF].
    - (* the word differs from every other occupied slot's *)
      intros _. apply (lux_words_same srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat slot) LX SLT'). rewrite NTHn. discriminate.
    - (* the table agreement at the set n *)
      pose proof (lux_slot_ok srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat slot) LX SLT') as OK.
      eapply zt_slot_ok_def_keep; [exact OK| rewrite NTHn; reflexivity| subst e'; reflexivity| reflexivity|].
      rewrite NTHn. cbn [h_n]. subst e'. cbn [h_n]. apply A_deffU.dho_set_used.
    - (* a stream: no byte payload *) apply bytes_tfp_new_lib. subst e'. reflexivity.
    - (* DU: the block invariant is trivial (slot_blk := True) *) exact I.
  Qed.

  (** 11-15 UBSan D17b/DU/Sp/A6.v:98 (       's ask B): a deflate stream's z_stream cells *)
  Hypothesis SREP_DEF_ZS : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists S, ZRepU.zsrep m pv S z.

  (** LR_DEF_MSG at the DU librepP: the slot's stream (LibRepP.lux_slot_rep), its z_stream cells (SREP_DEF_ZS): the msg cell and
      the 8-alignment *)
  Theorem LR_DEF_MSG_ok : LR_DEF_MSG_stmt LIB.
  Proof.
    intros m d ps LA LBL i z ds hn [HA LX] SLT NTH.
    assert (SLT' : (N.to_nat i < 16)%nat) by lia.
    pose proof (lux_slot_rep LX (N.to_nat i) SLT') as SR.
    rewrite nthN_nth in NTH. rewrite NTH in SR. unfold slot_rep in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & _ & _ & SREP).
    destruct (SREP_DEF_ZS _ _ _ _ _ _ SREP) as (S & ZS).
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & EM & MC) & _ & _ & _ & _ & _ & _ & PV8 & _).
    exists ma. rewrite nthN_nth. split; [exact EM| split; [exact MC| exact PV8]].
  Qed.
End LibRepDef2ProofU.
