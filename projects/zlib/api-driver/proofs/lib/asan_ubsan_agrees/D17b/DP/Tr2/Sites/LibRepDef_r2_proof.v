(*                             for        (piece             ,            ,    ,    ): the PROOFS of the     theme file
                                (         , md5         ) at the CONCRETE representation librepP of D17b/DP/Tr2/LibRepP.v
   (      ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2_proof.
   The Section's Variables and Hypotheses are EXACTLY Tr2/LibRepP's Section LibRepP (srep_def, srep_inf, trep, their laws,
   tfp, the trep laws), so P_C_COMPOSE's instance applies each theorem as LibRepP.arm_machP_of instantiates LibRepP.
   The 11-15 discharge (from the theme file's header):
   - LR_DEF_UNUSED: arm 9 P_dprimeO_r.v l.162-166: LibRepP.lux_ztinv, ztinv_slot, zt_slot_ok_defhdr (def_hdr_ok's third
     conjunct, DU/ZtInvU.v l.48-51);
   - LR_DEF_HN_CLEAR: arm 9 P_dprimeO_rs (LibRepP.lu_same at the same memory and word, lux_slot_ok, A_deffU.wb_clear_used,
     A_deffU.dho_set_n: def_hdr_ok survives the cleared DEF_USED bit, WB_OF n kept);
   - LR_WORDS_APART: P_dprimeO_rs (LibRepP.lux_words_apart).
   No open proof, no assumed statement. Built rc 0 in dbe61061 against       (Tr2/LibRepP built there): 1.95 s, slowest
   sentence 0.29 s, 0.67 GiB. Print Assumptions of LR_DEF_UNUSED_ok, LR_DEF_HN_CLEAR_ok, LR_WORDS_APART_ok: kernel primitives
   only (PrimInt63.*, PrimString.*, PrimArray.array). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** re-filing a slot with its own word changes no address word *)
Lemma set_nth_nth_same : forall {A} (l : list A) i d, (i < length l)%nat -> set_nth i l (nth i l d) = l.
Proof. induction l as [|x l IH]; intros [|i] d H; cbn in *; try lia; [reflexivity| rewrite IH by lia; reflexivity]. Qed.

Section LibRepDefProof.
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

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  (** LR_DEF_UNUSED at librepP (11-15 P_dprimeO_r.v l.162-166) *)
  Theorem LR_DEF_UNUSED_ok : LR_DEF_UNUSED_stmt LIB.
  Proof.
    intros m d ps LA LBL slot z ds n [HA LX] SLT NTH NU.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (lux_slot_ok srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat slot) LX SLT') as OK.
    rewrite nthN_nth in NTH. rewrite NTH in OK.
    pose proof (zt_slot_ok_defhdr _ _ z ds OK eq_refl) as (_ & _ & DU). cbn [h_n] in DU. exact (DU NU).
  Qed.

  (** LR_WORDS_APART at librepP (11-15 P_dprimeO_rs: LibRepP.lux_words_apart) *)
  Theorem LR_WORDS_APART_ok : LR_WORDS_APART_stmt LIB.
  Proof.
    intros m d ps LA LBL i j [HA LX] Hi Hj Nij Pi Pj.
    pose proof (lux_words_apart srep_def srep_inf trep tfp m d ps LA LBL HA LX) as WA.
    rewrite !nthN_nth in *.
    apply (WA (N.to_nat i) (N.to_nat j)); [lia| lia| intros E; apply Nij; lia| exact Pi| exact Pj].
  Qed.

  (** LR_DEF_HN_CLEAR at librepP (11-15 P_dprimeO_rs: lu_same at the same memory and word; the slot's table agreement by
      A_deffU.dho_set_n and wb_clear_used) *)
  Theorem LR_DEF_HN_CLEAR_ok : LR_DEF_HN_CLEAR_stmt LIB.
  Proof.
    intros m d ps LA LBL slot z ds n [HA LX] SLT NTH NR ST. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    assert (PS16 : length ps = 16%nat) by (eapply lux_ps16; exact LX).
    assert (H16 : length (d_h d) = 16%nat) by (eapply lux_h16; exact LX).
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.land n (Z.lnot DEF_USED) |}).
    assert (HP : h_p e' = h_p (nth (N.to_nat slot) (d_h d) h_empty)) by (rewrite NTHn; reflexivity).
    pose proof (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame m m d ps LA LBL HA (N.to_nat slot) e' (nth (N.to_nat slot) ps 0) LX SLT') as LS.
    unfold def_slot_set. rewrite set_nthN_set_nth.
    rewrite <- (set_nth_nth_same ps (N.to_nat slot) 0) by lia.
    apply LS.
    - (* the slot's blocks *) rewrite HP. apply Permutation_refl.
    - (* the memory is the same *) intros a _. reflexivity.
    - (* the slot's representation: the same payload at the same word *)
      pose proof (lux_slot_rep LX (N.to_nat slot) SLT') as SR.
      rewrite NTHn in SR. unfold slot_rep in SR |- *. subst e'. cbn [h_kind h_p h_n] in SR |- *. exact SR.
    - (* the stream apart from the tables' footprint *)
      intros _ a FS TF. pose proof (lux_strm_tfp LX) as AP.
      apply (AP (N.to_nat slot) a SLT'); [rewrite NTHn; reflexivity| exact FS| exact TF].
    - (* the word differs from every other occupied slot's *)
      intros _. apply (lux_words_same srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat slot) LX SLT'). rewrite NTHn. discriminate.
    - (* the table agreement at the cleared n *)
      pose proof (lux_slot_ok srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat slot) LX SLT') as OK.
      eapply zt_slot_ok_def_keep; [exact OK| rewrite NTHn; reflexivity| subst e'; reflexivity| reflexivity|].
      rewrite NTHn. cbn [h_n]. subst e'. cbn [h_n]. intros D.
      apply (A_deffU.dho_set_n _ n _ ds D); [apply A_deffU.wb_clear_used| exact ST].
    - (* a stream: no byte payload *) apply bytes_tfp_new_lib. subst e'. reflexivity.
    - (* the block invariant of the same ds *)
      subst e'. apply slot_blk_def.
      eapply lux_slot_blk; [exact LX| exact SLT'| rewrite NTHn; reflexivity].
  Qed.
End LibRepDefProof.
