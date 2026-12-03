(*                             for        (piece             ,            ,    ,    ): PROOFS of the three facts of the    
   theme file                               (         , md5         ) at the CONCRETE representation librepP of
   D17b/DP/Tr2/LibRepP.v (      ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef2_r2_proof.
   The Section's Variables and Hypotheses are Tr2/LibRepP's Section LibRepP (srep_def, srep_inf, trep, their laws, tfp, the
   trep laws), as in LibRepDef_r2_proof, PLUS (      's Plan A word,       ) the one 11-15 srep-level hypothesis that
   LR_DEF_MSG's 11-15 discharge used: SREP_DEF_ZS_P, word for word from 11-15 D17b/DP/Sp/P_dparams.v:329, discharged at the
   concrete srep_def by ZdLawsP.srep_def_zs_ok. LR_DEF_HN_SET_ok and LR_DEF_BLK_ok do not use it.
   The 11-15 discharge (from the theme file's header, 11-15 D17b/DP/Sp/P_dparams.v Section Arm4O):
   - LR_DEF_HN_SET: lrx_set_n4 (l.357-362) at n' = n | DEF_USED with A_deffU.dho_set_used (l.713): LibRepP.lu_same at the same
     memory and word, the stream apart from the tables by lux_strm_tfp, the DEF table step by dho_set_used;
   - LR_DEF_BLK: LibRepP.lux_slot_blk (l.829-830);
   - LR_DEF_MSG: l.1148-1151: the slot's srep_def (def_slot_lowO = lux_slot_rep), SREP_DEF_ZS_P's zsrep: its msg conjunct and
     the word's 8-alignment.
   No open proof, no assumed statement. Built rc 0 in dbe61061 against       (Tr2/LibRepP 70232a51, ZRepP 5e8d18ed). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2 LibRepDef_r2_proof LibRepDef2_r2.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section LibRepDef2Proof.
  Context {rc : runConstT}.
  (** Tr2/LibRepP.v Section LibRepP's Variables and Hypotheses, word for word *)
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

  (** PLUS the one 11-15 srep-level hypothesis LR_DEF_MSG's 11-15 discharge used (      's Plan A word of       ), word for
      word from 11-15 D17b/DP/Sp/P_dparams.v:329; discharged at the concrete srep_def by ZdLawsP.srep_def_zs_ok *)
  Hypothesis SREP_DEF_ZS_P : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists S, ZRepP.zsrep m pv S z.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  (** LR_DEF_BLK at librepP (11-15 P_dparams.v l.829-830: LibRepP.lux_slot_blk) *)
  Theorem LR_DEF_BLK_ok : LR_DEF_BLK_stmt LIB.
  Proof.
    intros m d ps LA LBL slot z ds [HA LX] SLT E. rewrite nthN_nth in E.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia. eapply lux_slot_blk; [exact LX| exact SLT'| exact E].
  Qed.

  (** LR_DEF_HN_SET at librepP (11-15 P_dparams.v l.357-362 lrx_set_n4 at n' = n | DEF_USED, with A_deffU.dho_set_used) *)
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
    - (* the block invariant of the same ds *)
      subst e'. apply slot_blk_def.
      eapply lux_slot_blk; [exact LX| exact SLT'| rewrite NTHn; reflexivity].
  Qed.
  (** LR_DEF_MSG at librepP (11-15 P_dparams.v l.1148-1151: the slot's srep_def (def_slot_lowO = lux_slot_rep), then
      SREP_DEF_ZS_P's zsrep: its msg conjunct and the word's 8-alignment) *)
  Theorem LR_DEF_MSG_ok : LR_DEF_MSG_stmt LIB.
  Proof.
    intros m d ps LA LBL i z ds hn [HA LX] Hi NTH.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    pose proof (lux_slot_rep LX (N.to_nat i) Hi') as SR.
    rewrite NTHn in SR. unfold slot_rep in SR. cbn [h_kind h_p h_n] in SR.
    destruct SR as (_ & _ & _ & SREP).
    destruct (SREP_DEF_ZS_P _ _ _ _ _ _ SREP) as (S & ZS).
    unfold ZRepP.zsrep, ZRepP.zsrep_hz in ZS.
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & ZM & MSG) & _ & _ & _ & _ & _ & _ & PV8 & _).
    exists ma. rewrite nthN_nth. split; [exact ZM| split; [exact MSG| exact PV8]].
  Qed.
End LibRepDef2Proof.
