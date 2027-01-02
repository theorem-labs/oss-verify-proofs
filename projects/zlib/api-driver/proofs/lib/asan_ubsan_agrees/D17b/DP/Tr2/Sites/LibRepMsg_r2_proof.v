(*                               for        (piece             ,            ,    ,    ): the PROOF of the     theme file
                                (         , md5                                   the republished text with the RHEAP premise,
       finding of            ) at the CONCRETE representation librepP of D17b/DP/Tr2/LibRepP.v (      md5         ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepMsg_r2_proof. Form:          's LibRepDef_r2_proof.
   Section = Tr2/LibRepP's Section LibRepP (Variables + its ten Hypotheses, word for word) PLUS the 11-15 srep-level hypothesis
   the 11-15 discharge used:
   - SREP_INF_MSG_P : w2 D17b/DP/Sp/P_setdictO.v l.113 (INTERIM in 11-15, "the P projection of U's SREP_INF_ZS"), word for word;
     ZdStmtDP.zmsgP is       's Tr2/Sp/ZdStmtDP.zmsgP (note_msg_siteO_r2.zmsgP_r2 is a notation for it since a3ad6050).
   The 11-15 discharge of LR_INF_MSG: P_setdictO.v l.585-590 (LibRepP.lux_slot_rep at the K_INF slot, then SREP_INF_MSG_P) and
   l.591 (PV8: the word is a 16-aligned block address + 16; here the block's alignment from RHEAP_block_range_proof).
   Print Assumptions LR_INF_MSG_ok: kernel primitives only (see the .DONE note). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepMsg_r2.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(**     local copy of                                     (11-15 P_fr_lib.v:126 in_lib_arena) *)
Lemma In_lib_arena : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

Section LibRepMsgProof.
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
  (** 11-15 w2 D17b/DP/Sp/P_setdictO.v l.113 (INTERIM there), word for word *)
  Hypothesis SREP_INF_MSG_P : forall m L HA pv z st, srep_inf m L HA pv z st ->
      exists ma, ZdStmtDP.zmsgP (zs_msg z) = Some ma /\ rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)].

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  (** LR_INF_MSG at librepP (11-15 P_setdictO.v l.585-591) *)
  Theorem LR_INF_MSG_ok : LR_INF_MSG_stmt LIB.
  Proof.
    intros m d ps LA LBL i z st hn stH LB [HA LX] HP Hi NTH.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    pose proof (lux_slot_rep LX (N.to_nat i) Hi') as SR.
    rewrite nthN_nth in NTH. unfold slot_rep in SR. rewrite NTH in SR. cbn [h_kind h_p h_n kind_of] in SR.
    destruct SR as (_ & _ & (blk & Hb & Epv & Hsz) & SREP).
    destruct (SREP_INF_MSG_P _ _ _ _ _ _ SREP) as (ma & ZM & MSG).
    exists ma. rewrite nthN_nth. split; [exact ZM|]. split; [exact MSG|].
    assert (INb : In blk (LB ++ LA ++ LBL)).
    { apply in_or_app. right. apply in_or_app. left. apply In_lib_arena. apply pay_arena_sub. exact Hb. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (R1 & R2 & _).
    rewrite Epv. clear - R2. Z.div_mod_to_equations. lia.
  Qed.
End LibRepMsgProof.
