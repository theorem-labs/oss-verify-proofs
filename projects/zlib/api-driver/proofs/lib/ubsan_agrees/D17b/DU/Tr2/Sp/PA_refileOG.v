(* DU STATEMENT NOTE (           ): refile_def_out_nG, refile_def_outG, refile_def_out_n0G and refile_def_out0G DROP the
   plain-only last premise `ZdRdiBlkDefU.dsk_blk ds'` of the DP twin: the DU             has slot_blk := True and no dsk_blk
   invariant (its lux_slot_blk is plain only), so no DU caller could supply it; every other statement is the DP one. *)
(*                        (          ,                , claim                   ): the r2 UBSan (DU) twin of my                text
   (md5             ), same module and lemma names (   ), made by                            in          's DU PA_supd conventions:
   the D17b/DU modules (AddrU, DUImg, DU RMalloc*, StdioFiles, RDriver_iface, RMalloc_ifaceP, DU Tr2 vocabulary, DU Tr2/Sp
   twins, DU Tr2/LibRepP), D17b/DU/Sp/USpPres for PSpPres,       's DU ZdStmtDU / ZdStmt2DU; pactx_ok with 6 names (no C1
   conjunct in DU); pconsts_transport with the three DU band facts; PVO = 504. The DP header follows. *)
(*                        (          ,                , claim                ): r2 port of 11-15 D17b/DP/Sp/PA_refileOG.v
   (w2 text, md5         ) to D17b/DP/Tr2/Sp/PA_refileOG.v (RULING      same module and lemma names). Changes only: the imports
   (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/LibRepP 70232a51, Tr2/Sp PA_fr_lib / PA_lib / PA_minv / PA_model,         's Tr2/Sp/PA_supd,
   my Tr2/Sp/PA_supdS         ,       's Tr2/Sp/ZdStmtDP / ZdStmt2DP); ArmGrowP replaced by its exports ZArmsD ZArmsGen and
   its one used lemma hstore_dinv restated (   ); pactx_ok destructs take the 7th name PKC (CHANGES C1); the two
   pconsts_transport calls pass the r2 two disjointness facts (   ). The comments below are the 11-15 text (11-15 offsets). *)
(*        (                ), seat of              on loan to             ,             PA_refileOG, edition g0: RE-FILING A
   K_DEF SLOT after an in-place library call that ALSO writes dsl.c's output buffer (deflate / deflateParams with
   next_out = sc_out), on the ORIGINAL (no-patch) plain image, FOR AN INLINED ARM: THE CALL's sp AND THE CALLER's FRAME
   CELLS ARE PARAMETERS (the form of        's A_noteGO: the caller's frame cells from [sp] up to SPF = ac_sp F; an
   inlined arm calls at sp = SPF with frame = []). A SHARED text (arms 4 and 10 cite it); no arm-specific premise.
   MADE FROM           's Orig/DP/Sp/PA_refileO.v afce642f (c2p-c5; its trep_munch_outP, refile_def_out_nP,
   refile_def_outP) and the helpers of its PA_refile.v cefa09ad (restated here under G names, so that this text
   Requires neither): the statement generalized over the call sp and the frame cells. WHAT DIFFERS FROM afce642f:
   (1) `ac_sp F + -304` (the patched arm's 304-byte frame) is the parameter [sp]: the premises are `ac_lo F <= sp`,
       `rw_cells psegs m sp frame`, `sp + Z.of_nat (cells_size frame) = ac_sp F`, `munch (W ++ [(ac_lo F, sp)]) m m'`,
       `stk psegs m' (ac_lo F) sp`; the frame comes back at m';
   (2) ONE MORE PREMISE, `PCONSTS_any F m` (          's word,           ): the Orig close
       PA_supdS.minvc_close_supdS takes `PCONSTS_any F m'` LAST (its 35th premise); it is given here by
       PA_minv.pconsts_transport over the call's munch. THE BAND's APARTNESS NEEDS NO PREMISE OF ITS OWN: every
       interval of the munch ends at or below [sp] <= ac_sp F (heap intervals end below ATOP <= ac_lo F <= sp), and the
       constant band is [ac_sp F + 96, ac_sp F + 288);
   (3) the interim hypothesis LUX_WORDS is gone: LibRepP r2b proves it (LibRepP.lux_words_apart);
   (4) the unused premise `stk psegs m (ac_lo F) (ac_sp F)` of afce642f is dropped;
   (5)           's c2 argument (`dsk_blk ds'`: the call keeps the block invariant) stays LAST.
   The shape is unit-d's O route: step 1 the slot by LibRepP.lu_same (r2b), step 2 the invariant by
   PA_supdS.minvc_close_supdS at ac_sp F. Readers:            and unit-d. TRIAL TEXT; not handed in before their read. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.   (* the DEF part: def_hdr_ok, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_minv. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_model. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_supd. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_supdS.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.   (* LAST; r2: ArmGrowP's two exports (ArmGrowP is not built on r2; its
   hstore_dinv is restated below by RULING    ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require SpinePure.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** RULING      the 11-15 D17b/DslSpec/ArmGrowP.v:38 [hstore_dinv], same statement and proof (ArmGrowP has no r2 build yet;
    its helper [dinv_set_h] cited from DslSpec/SpinePure, where ArmGrowP's import took it) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply SpinePure.dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.

(* ===================================================================== *)
(** ** footprints as interval lists (          's PA_refile          helpers, restated under G names) *)
(* ===================================================================== *)
Lemma outside_appG : forall W1 W2 a, outside W1 a -> outside W2 a -> outside (W1 ++ W2) a.
Proof. induction W1 as [|[l h] W1 IH]; cbn; intros W2 a H1 H2; [exact H2|]. destruct H1 as [N1 H1]. split; [exact N1| apply IH; assumption]. Qed.

Lemma outside_blk_ivlsG : forall L ids a, ~ fp_blks L ids a -> outside (blk_ivls L ids) a.
Proof.
  intros L ids a. unfold blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [exact I|].
  apply outside_appG.
  - destruct (L b) as [blk|] eqn:E; cbn [outside]; [| exact I]. split; [| exact I].
    intros R. apply H. exists b, blk. split; [left; reflexivity| split; [exact E| exact R]].
  - apply IH. intros (b' & blk' & Hb' & E' & R'). apply H. exists b', blk'. split; [right; exact Hb'| split; [exact E'| exact R']].
Qed.

Lemma outside_strm_ivlsG : forall L pv ds a, ~ fp_strm pv a -> ~ fp_blks L (def_blks ds) a -> outside (strm_ivls L pv ds) a.
Proof.
  intros L pv ds a H1 H2. unfold strm_ivls. cbn [outside]. split; [| apply outside_blk_ivlsG; exact H2].
  unfold fp_strm, ZSTRM_SIZE in *. change (Z.of_N SIZEOF_z_stream) with 112 in H1. exact H1.
Qed.

Lemma blk_ivls_forallG : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (blk_ivls L ids).
Proof.
  intros L ids P. unfold blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.

Lemma disjoint_of_forallG : forall (W : list (Z * Z)) A n, Forall (fun iv => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
Proof. induction W as [|[l h] W IH]; cbn; intros A n HF; [exact I|]. inversion HF; subst. split; [assumption| apply IH; assumption]. Qed.

Lemma hs_rel_sameG : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.

Lemma outside_forallG : forall (W : list (Z * Z)) a, (forall iv, In iv W -> ~ (fst iv <= a < snd iv)) -> outside W a.
Proof.
  induction W as [|[l h] W IH]; cbn; intros a H; [exact I|].
  split; [exact (H (l, h) (or_introl eq_refl))| apply IH; intros iv Hiv; exact (H iv (or_intror Hiv))].
Qed.

(** a scratch-tail block is apart from every library block and lib_arena block (PA_refileO.scr_blk_apartO, restated) *)
Lemma scr_blk_apartG {rc : runConstT} : forall st LB LA LBL m b b0 a, RHEAP st (LB ++ LA ++ LBL) m -> In b (scr_tail LA) ->
  (In b0 LBL \/ In b0 (lib_arena LA)) -> blk_addr b0 <= a < blk_addr b0 + blk_size b0 -> ~ (blk_addr b <= a < blk_addr b + blk_size b).
Proof.
  intros st LB LA LBL m b b0 a HP Hb Hb0 R0 R.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (HbL : In b (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hb).
  assert (Hb0L : In b0 (LB ++ LA ++ LBL)).
  { destruct Hb0 as [X|X]; [apply in_or_app; right; apply in_or_app; right; exact X| apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact X]. }
  destruct (bptr_eq_dec (blk_id b) (blk_id b0)) as [E|NE].
  - pose proof (nodup_map_inj blk_id _ b b0 ND HbL Hb0L E) as <-.
    destruct Hb0 as [X|X]; [exact (lbl_not_tail st LB LA LBL m b HP X Hb)| exact (lib_arena_not_tail st LB LA LBL m b HP X Hb)].
  - pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HbL Hb0L NE). lia.
Qed.

Section RefileOG.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  Let LUX_APART_BLKS := lux_apart_blks srep_def srep_inf trep tfp trep_fp.
  Let LUX_APART_STRM := lux_apart_strm srep_def srep_inf trep tfp.

  (** a slot's footprint lies in the library's domain (PA_refile.slot_fp_domR, restated) *)
  Lemma slot_fp_domG : forall m (d : DS) ps LA LBL HA j a,
    LIBX m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.

  (** deflate_stmtP's / deflateParams_stmtP's munch premise over trep: the table's representation reads nothing a
      deflate call on slot [slot] writes: the stream and its blocks, output intervals inside scratch-tail blocks (with
      the byte below the payload), the free stack (PA_refileO.trep_munch_outP, word for word: it had no frame in it) *)
  Lemma trep_munch_outG : forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (HA : Z -> option Z)
      (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z) (O : list (Z * Z)) (lo sp : Z),
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    Forall (fun iv : Z * Z => exists b, In b (scr_tail LA) /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) O ->
    ATOP <= lo ->
    forall m' : mem, munch (strm_ivls (bmap (d_blocks d) LBL) pv ds ++ O ++ [(lo, sp)]) m m' -> trep m' (d_t d) LA HA.
  Proof.
    intros F d st m c LA LBL HA slot z ds hn pv O lo sp HP LRX DI SLT NTH PWSL OSC ALO m' MU.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (proj2 (di_ids _ DI)) as ND.
    pose proof (LibRepP.lux_trep LRX) as TR.
    eapply trep_frame; [exact TR|]. intros a Ha.
    assert (ALOW : 0 <= a < ATOP).
    { destruct (trep_fp _ _ _ _ _ TR Ha) as [W1|(b0 & Hb0 & R0)].
      - unfold ihdr_range, PDSL_STATICS in W1. clear -W1 AL. lia.
      - assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _). clear -R0 R1 R4. lia. }
    apply MU. rewrite wa_unsigned by (clear -ALOW AH; lia). apply outside_appG; [| apply outside_appG].
    - apply outside_strm_ivlsG.
      + intros Fs.
        assert (Fs' : fp_strm (nth (N.to_nat slot) (pws c) 0) a) by (rewrite PWSL; exact Fs).
        destruct (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT' ltac:(rewrite NTH; reflexivity) Fs')
          as (_ & NT & _).
        exact (NT Ha).
      + intros Fb.
        assert (Fb' : fp_blks (bmap (d_blocks d) LBL) (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a) by (rewrite NTH; exact Fb).
        assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
        destruct J0 as (j0 & Hj0 & NE0).
        destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND SLT' Hj0 (not_eq_sym NE0) Fb') as (_ & _ & NT).
        exact (NT Ha).
    - apply outside_forallG. intros iv Hiv Ra.
      pose proof (proj1 (Forall_forall _ _) OSC iv Hiv) as (B & HB & B1 & B2).
      assert (HBL : In B (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact HB).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBL) as (R1 & _ & R3 & R4 & R5).
      destruct (trep_fp _ _ _ _ _ TR Ha) as [W1|(b0 & Hb0 & R0)].
      + unfold ihdr_range, PDSL_STATICS in W1. clear -W1 R3 R5 Ra B1 B2. lia.
      + exact (scr_blk_apartG st (ac_lb F) LA LBL m B b0 a HP HB (or_intror Hb0) R0 ltac:(lia)).
    - cbn [outside]. split; [lia| exact I].
  Qed.

  (** THE RE-FILE, at the library side's n [hnL] (an arm that runs the call BEFORE its dsl_hset of hn | DEF_USED) *)
  Theorem refile_def_out_nG : forall (F : actxP) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (HA : Z -> option Z) (errv : word)
      (slot : N) (z z' : zstrm) (ds ds' : deflate_state) (hn hnL pv : Z) (W O : list (Z * Z)) (sp : Z) (frame : list cell),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    (* the call: its write set inside the slot's own footprint and the output intervals *)
    incl W (strm_ivls (bmap (d_blocks d) LBL) pv ds ++ O) ->
    Forall (fun iv : Z * Z => exists b, In b (scr_tail LA) /\ blk_addr b + 16 <= fst iv /\ snd iv <= blk_addr b + blk_size b) O ->
    (* the call's sp, and the caller's frame cells from sp up to SPF (an inlined arm: sp = ac_sp F, frame = []) *)
    ac_lo F <= sp -> rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F ->
    munch (W ++ [(ac_lo F, sp)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' (ac_lo F) sp ->
    srep_def m' (bmap (d_blocks d) LBL) HA pv z' ds' -> def_blks ds' = def_blks ds ->
    ds_gzhead ds' = ds_gzhead ds ->   (* ztinv: the call keeps the gzhead *)
    (ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) hnL ds') ->   (* the DEF part: the call's step, to the library-side n *)
    scratch_ok m' d LA ->
    PCONSTS_any F m ->   (* Orig: the constant band at m (transported here over the call's munch) *)
    let d' := sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn |}) in
    let dN := sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}) in
    MemInvPc (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dN ps0 LA0 LBL0) hpP F d' st m' c
    /\ rw_cells psegs m' sp frame /\ presP F (winVP F) m m' /\ dinv d'
    /\ LIBX m' dN (pws c) LA LBL HA.
  Proof.
    intros F d st m m' c LA LBL HA errv slot z z' ds ds' hn hnL pv W O sp frame AOK V REL WF CH SCR HP LRX ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX DI
           SLT NTH PWSL INC OSC LOSP FR FSZ MU0 WM MI' ST' SREP' EBLK EGZ DSTEP SCR' BAND d' dN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (SPLE : sp <= ac_sp F) by (clear -FSZ; lia).
    set (L := bmap (d_blocks d) LBL) in *.
    assert (MU : munch ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)]) m m').
    { eapply munch_weaken; [| exact MU0]. intros x Ox.
      assert (G : forall W1 W2, incl W1 W2 -> outside W2 x -> outside W1 x).
      { intros W1 W2 I12 O2. induction W1 as [|[l h] W1 IH]; cbn; [exact I|].
        assert (Oi : forall iv, In iv W2 -> fst iv <= x < snd iv -> False).
        { clear -O2. induction W2 as [|[l2 h2] W2 IH2]; intros iv Hiv Hr; [destruct Hiv|]. cbn in O2. destruct O2 as [N2 O2].
          destruct Hiv as [<-|Hiv]; [cbn in Hr; lia| exact (IH2 O2 iv Hiv Hr)]. }
        split; [intros Rr; exact (Oi (l, h) (I12 _ (or_introl eq_refl)) ltac:(cbn; lia))|].
        apply IH. intros iv Hiv. apply I12. right. exact Hiv. }
      apply outside_appG.
      - apply (G W (strm_ivls L pv ds ++ O) INC). eapply (G (strm_ivls L pv ds ++ O) ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)])); [| exact Ox].
        intros iv Hiv. apply in_or_app. left. exact Hiv.
      - eapply (G [(ac_lo F, sp)] ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)])); [| exact Ox].
        intros iv Hiv. apply in_or_app. right. exact Hiv. }
    clear MU0 INC.
    (* the slot *)
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL.
    pose proof (LibRepP.lux_statics LRX) as STC. pose proof (LibRepP.lux_trep LRX) as TR. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (LibRepP.lux_lbl_rel LRX) as LBR.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold slot_rep in SR.
    rewrite NTH, PWSL in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & PVP & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    pose proof (proj2 (di_ids _ DI)) as ND.
    assert (OCC : h_p (nth (N.to_nat slot) (d_h d) h_empty) <> None) by (rewrite NTH; discriminate).
    (* the written intervals lie in heap blocks *)
    assert (OIV : Forall (fun iv : Z * Z => exists B, In B (ac_lb F ++ LA ++ LBL) /\ blk_addr B <= fst iv /\ snd iv <= blk_addr B + blk_size B) O).
    { eapply Forall_impl; [| exact OSC]. intros iv (B & HB & B1 & B2). exists B.
      split; [apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact HB| lia]. }
    assert (SIV : Forall (fun iv : Z * Z => exists B, In B (ac_lb F ++ LA ++ LBL) /\ blk_addr B <= fst iv /\ snd iv <= blk_addr B + blk_size B)
                    (strm_ivls L pv ds ++ O)).
    { apply Forall_app. split; [| exact OIV]. unfold strm_ivls. constructor.
      - exists sblk. split; [exact INsblkL|]. cbn [fst snd]. unfold ZSTRM_SIZE. lia.
      - apply blk_ivls_forallG. intros b blk Hb E. exists blk.
        split; [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact E| cbn [fst snd]; lia]. }
    assert (SIVR : Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv)) (strm_ivls L pv ds ++ O)).
    { eapply Forall_impl; [| exact SIV]. intros [l h] (B & HB & B1 & B2). cbn [fst snd] in *.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HB) as (R1 & _ & R3 & R4 & R5). lia. }
    set (XL := fun a => fp_strm pv a \/ fp_blks L (def_blks ds) a \/ (exists iv, In iv O /\ fst iv <= a < snd iv)).
    assert (XDOM : libdomS LA LBL XL).
    { intros a [Fs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|(iv & Hiv & Ra)]].
      - right. left. exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
      - right. right. pose proof (proj1 (Forall_forall _ _) OSC iv Hiv) as (B & HB & B1 & B2). exists B. split; [exact HB| lia]. }
    assert (WX : Forall (fun iv : Z * Z => (forall a, fst iv <= a < snd iv -> lupX (ac_lo F) (ac_sp F) XL a) \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F))
                   (strm_ivls L pv ds ++ O)).
    { apply Forall_app. split.
      - unfold strm_ivls. constructor.
        + left. intros a Ra. right. left. unfold fp_strm. unfold ZSTRM_SIZE in Ra. change (Z.of_N SIZEOF_z_stream) with 112. cbn [fst snd] in Ra. lia.
        + apply blk_ivls_forallG. intros b blk Hb E. left. intros a Ra. right. right. left. exists b, blk. split; [exact Hb| split; [exact E| cbn [fst snd] in Ra; lia]].
      - apply Forall_forall. intros iv Hiv. left. intros a Ra. right. right. right. exists iv. split; [exact Hiv| exact Ra]. }
    assert (WD5 : Forall (fun iv : Z * Z => (0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv))
                              \/ (ac_lo F <= fst iv /\ snd iv <= sp))
                   ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)])).
    { apply Forall_app. split; [eapply Forall_impl; [| exact SIVR]; intros iv X; left; exact X| constructor; [right; cbn; lia| constructor]]. }
    (* the transports *)
    assert (FR' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. apply disjoint_of_forallG.
      eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd] in *. lia. }
    assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply disjoint_of_forallG.
      eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd] in *. unfold VSIZE, P_V_OFF. lia. }
    unfold P_V_OFF in V'.   (* Orig: V' as the context has V (536), for the lia below *)
    assert (BAND' : PCONSTS_any F m').
    { (* r2 (RULING    ): DU: three disjointness facts, bands C [SPF + P_BANDC_OFF, +16), A [SPF + P_BAND_OFF, +48), B [SPF + P_BANDB_OFF, +112) *)
      apply (pconsts_transport F m m' _ BAND MU WM); (apply disjoint_of_forallG;
        eapply Forall_impl; [| exact WD5]; intros [l h] X; cbn [fst snd] in *; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; lia). }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp _ ST' FR' ltac:(lia)) as X. rewrite FSZ in X. exact X. }
    assert (HP' : RHEAP st (ac_lb F ++ LA ++ LBL) m').
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st _ m m' _ HP MU WM). apply Forall_app. split.
      - eapply Forall_impl; [| exact SIV]. intros iv (B & HB & B1 & B2). right. right. exists B. split; [exact HB| lia].
      - constructor; [left; cbn; lia| constructor]. }
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. apply disjoint_of_forallG.
      eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd cells_size csize Nat.add] in *. unfold RERRNO. lia. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply (rauxv_ok_frame m m' (ac_ab F) _ AUX MU WM). eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd] in *.
      unfold RAUXV_CELL. lia. }
    assert (PR : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m').
    { eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ _ m m' HP MU WM); [| exact CE| clear -AL CE; lia].
      apply Forall_app. split; [exact WX| constructor; [right; cbn; lia| constructor]]. }
    assert (PRP : presP F (winVP F) m m') by (eapply (presP_supdS F st LA LBL XL m m'); [exact HP| exact AOK| exact PR| exact XDOM]).
    (* the slot re-filed: memory outside its own footprint and the output is unchanged *)
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                  \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp L (nth j (pws c) 0) (nth j (d_h d) h_empty) a) ->
                  m' (wa a) = m (wa a)).
    { intros a Ha.
      (* where such an address lies: the image statics, or one library / lib_arena block *)
      assert (WHERE : (PDSL_STATICS <= a < PDSL_STATICS + 48) \/ ihdr_range a
                      \/ (exists b0, (In b0 LBL \/ In b0 (lib_arena LA)) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0)).
      { destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
        - left. lia.
        - destruct (trep_fp _ _ _ _ _ TR Ha) as [IH|(b0 & Hb0 & R0)]; [right; left; exact IH| right; right; exists b0; split; [right; exact Hb0| exact R0]].
        - destruct (slot_fp_domG m d (pws c) LA LBL HA j a LRX Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
          + right. right. exists b0. split; [left; exact Hb0| exact R0].
          + right. right. exists b0. split; [right; exact Hb0| lia]. }
      assert (ALOW : 0 <= a < ATOP).
      { destruct WHERE as [W1|[W1|(b0 & Hb0 & R0)]].
        - unfold PDSL_STATICS in W1. clear -W1 AL. lia.
        - unfold ihdr_range, PDSL_STATICS in W1. clear -W1 AL. lia.
        - assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)).
          { destruct Hb0 as [X|X]; [apply in_or_app; right; apply in_or_app; right; exact X| apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact X]. }
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _). clear -R0 R1 R4. lia. }
      (* not in an output interval *)
      assert (NOUT : forall iv, In iv O -> ~ (fst iv <= a < snd iv)).
      { intros iv Hiv Ra. pose proof (proj1 (Forall_forall _ _) OSC iv Hiv) as (B & HB & B1 & B2).
        assert (HBL : In B (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact HB).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBL) as (R1 & _ & R3 & R4 & R5).
        destruct WHERE as [W1|[W1|(b0 & Hb0 & R0)]].
        - unfold PDSL_STATICS in W1. clear -W1 R3 R5 Ra B1 B2. lia.
        - unfold ihdr_range, PDSL_STATICS in W1. clear -W1 R3 R5 Ra B1 B2. lia.
        - exact (scr_blk_apartG st (ac_lb F) LA LBL m B b0 a HP HB Hb0 R0 ltac:(lia)). }
      apply MU. rewrite wa_unsigned by (clear -ALOW AH; lia). apply outside_appG; [apply outside_appG|].
      - apply outside_strm_ivlsG.
        + intros Fs.
          assert (Fs' : fp_strm (nth (N.to_nat slot) (pws c) 0) a) by (rewrite PWSL; exact Fs).
          destruct (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT' ltac:(rewrite NTH; reflexivity) Fs')
            as (NS & NT & NJ).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]]; [apply NS; unfold PDSL_STATICS in *; lia| exact (NT Ha)|].
          apply (NJ j Hj NE); [| exact FPj].
          exact (lux_words_apart srep_def srep_inf trep tfp m d (pws c) LA LBL HA LRX j (N.to_nat slot) Hj SLT' NE (slot_fp_some _ _ _ _ FPj) OCC).
        + intros Fb.
          assert (Fb' : fp_blks L (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a) by (rewrite NTH; exact Fb).
          assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
          destruct J0 as (j0 & Hj0 & NE0).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          * destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND SLT' Hj0 (not_eq_sym NE0) Fb') as (_ & NS & _).
            apply NS. unfold PDSL_STATICS in *. lia.
          * destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND SLT' Hj0 (not_eq_sym NE0) Fb') as (_ & _ & NT).
            exact (NT Ha).
          * destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j a LRX HP ND SLT' Hj (not_eq_sym NE) Fb') as (NJ & _ & _).
            exact (NJ FPj).
      - exact (outside_forallG O a NOUT).
      - cbn [outside]. split; [lia| exact I]. }
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn |}) in *.
    set (eN := {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}) in *.
    assert (LRX' : LIBX m' dN (pws c) LA LBL HA).
    { pose proof (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
                    m m' d (pws c) LA LBL HA (N.to_nat slot) eN pv LRX SLT') as LS.
      assert (PERM : Permutation (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) (obj_blks (h_p eN))).
      { rewrite NTH. unfold eN. cbn [h_p obj_blks]. rewrite EBLK. apply Permutation_refl. }
      specialize (LS PERM AG).
      assert (LPS : length (pws c) = 16%nat) by (exact (LibRepP.lux_ps16 LRX)).
      rewrite (set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (rewrite <- PWSL; apply nth_error_nth'; rewrite LPS; exact SLT').
      unfold dN. rewrite set_nthN_set_nth. apply LS.
      - unfold eN. unfold slot_rep. cbn [h_kind h_p h_n kind_of hpP]. split; [reflexivity|]. split; [exact PVP|]. split; [| exact SREP'].
        exists sblk. split; [exact INsblk|]. split; [exact EPV| change (Z.of_N SIZEOF_z_stream) with 112; lia].
      - intros _ a FS TF. refine (proj1 (proj2 (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT' _ _)) TF).
        + rewrite NTH. reflexivity.
        + rewrite PWSL. exact FS.
      - (* the slot keeps its word *)
        intros _. rewrite <- PWSL. apply (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT').
        rewrite NTH. cbn [h_p]. discriminate.
      - (* ztinv; the call kept the gzhead; the DEF part: and its step to hnL *)
        eapply zt_slot_ok_def_keep;
          [exact (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT')
          | rewrite NTH; reflexivity| unfold eN; reflexivity| exact EGZ| rewrite NTH; unfold eN; cbn [h_n]; exact DSTEP].
      - (* the new content is not a byte object, apart by [bytes_tfp_new] *) LibRepP.btn.
      - (*            Orig c2: the new slot block invariant, from the call *)
        unfold eN. exact I.   (* DU: slot_blk is True (DU Tr2/LibRepP l.742) *) }
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      assert (IN : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact SLT').
      pose proof (HW _ IN) as X. rewrite NTH in X. unfold h_wf in X. cbn in X. tauto. }
    assert (DI' : dinv d') by (unfold d', e'; apply hstore_dinv; [exact DI| reflexivity| unfold K_DEF; lia| exact HNR]).
    assert (REL' : vm_rel hpP (ac_pay F) (ac_cfg F) d' c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold d'. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_sameG; [exact HSR| rewrite (vw_h_len _ WF); exact SLT'| exact NTH| reflexivity
                                                 | unfold e'; cbn [h_n]; reflexivity| intros pv0 Hp; exact Hp]. }
    assert (MC' : MemInvPc (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dN ps0 LA0 LBL0) hpP F d' st m' c).
    { eapply (minvc_close_supdS (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dN ps0 LA0 LBL0) hpP F d d' st m m' XL c c LA LBL errv);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact ALLOCINJ | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact AOK | exact PR | exact XDOM | exact MI' | exact STF' | exact HP' | exact ERR' | exact AUX'
        | exists HA; exact LRX' | exact SCR' | exact V' | exact REL' | exact (di_wf _ DI') | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | exact BAND' ]. }
    split; [exact MC'|]. split; [exact FR'|]. split; [exact PRP|]. split; [exact DI'| exact LRX'].
  Qed.

  (** THE RE-FILE at the slot's own n (deflateParams after its DEF_USED store): refile_def_out_nG at hnL = hn *)
  Theorem refile_def_outG : forall (F : actxP) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (HA : Z -> option Z) (errv : word)
      (slot : N) (z z' : zstrm) (ds ds' : deflate_state) (hn pv : Z) (W O : list (Z * Z)) (sp : Z) (frame : list cell),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    incl W (strm_ivls (bmap (d_blocks d) LBL) pv ds ++ O) ->
    Forall (fun iv : Z * Z => exists b, In b (scr_tail LA) /\ blk_addr b + 16 <= fst iv /\ snd iv <= blk_addr b + blk_size b) O ->
    ac_lo F <= sp -> rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F ->
    munch (W ++ [(ac_lo F, sp)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' (ac_lo F) sp ->
    srep_def m' (bmap (d_blocks d) LBL) HA pv z' ds' -> def_blks ds' = def_blks ds ->
    ds_gzhead ds' = ds_gzhead ds ->
    (ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) hn ds') ->   (* the DEF part: the call's step *)
    scratch_ok m' d LA ->
    PCONSTS_any F m ->
    let d' := sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn |}) in
    MINVC F d' st m' c /\ rw_cells psegs m' sp frame /\ presP F (winVP F) m m' /\ dinv d'
    /\ LIBX m' d' (pws c) LA LBL HA.
  Proof.
    intros F d st m m' c LA LBL HA errv slot z z' ds ds' hn pv W O sp frame AOK V REL WF CH SCR HP LRX ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX DI
           SLT NTH PWSL INC OSC LOSP FR FSZ MU0 WM MI' ST' SREP' EBLK EGZ DSTEP SCR' BAND d'.
    exact (refile_def_out_nG F d st m m' c LA LBL HA errv slot z z' ds ds' hn hn pv W O sp frame AOK V REL WF CH SCR HP LRX ALLOCINJ SO PAY CFG
             IB1 IB2 IB3 ERR UP UR AUX DI SLT NTH PWSL INC OSC LOSP FR FSZ MU0 WM MI' ST' SREP' EBLK EGZ DSTEP SCR' BAND).
  Qed.
  (* ===================================================================== *)
  (** ** EDITION g1 (      ,           ; the     's block ..-2285): ADDITIVE. Every line of g0 (        ) stands above
      word for word; what follows is new.
      g0's LACK: its re-file takes `ds_gzhead ds' = ds_gzhead ds` (the call keeps the gzhead). zlib 1.4's deflateReset /
      deflateResetKeep CLEAR the gzhead when they succeed and keep it otherwise, so a re-file after a reset cannot give
      that premise. THE TWO THEOREMS BELOW take "KEPT OR 0" instead:
          ds_gzhead ds' = ds_gzhead ds \/ ds_gzhead ds' = 0
      THE FORM IS TAKEN FROM (both read in the round's tree):
      - the model's law DU/Sp/A_deffU.reset_any_gzhead:
          Lemma reset_any_gzhead : forall (full : bool) s zc s' zr,
            (if full then Api14.deflateReset14_m s zc else Api14.deflateResetKeep14_m s zc) = (s', zr) ->
            ds_gzhead s' = ds_gzhead s \/ ds_gzhead s' = 0.
      - the built Orig/DslSpec/LibRepP.zt_slot_ok_def_keep0:
          Lemma zt_slot_ok_def_keep0 : forall t e e' z ds z' ds', zt_slot_ok t e -> h_p e = Some (ZO_def z ds) ->
            h_p e' = Some (ZO_def z' ds') -> ds_gzhead ds' = ds_gzhead ds \/ ds_gzhead ds' = 0 ->
            (ZtInvU.def_hdr_ok t (h_n e) ds -> ZtInvU.def_hdr_ok t (h_n e') ds') -> zt_slot_ok t e'.
      refile_def_out_n0G = refile_def_out_nG's statement with that ONE premise changed and its proof with ONE token
      changed (zt_slot_ok_def_keep -> zt_slot_ok_def_keep0: the only place the premise is used);
      refile_def_out0G = refile_def_outG likewise (hnL = hn). Every other premise, the conclusion and the order of the
      arguments are the same: a caller of the g0 form passes `or_introl EGZ` where it passed EGZ.
      NOT COVERED (on purpose): a call that SETS the gzhead (deflateSetHeader): it also changes the header table, which
      this re-file keeps (d' differs from d in the one slot only). *)
  (* ===================================================================== *)
  (** THE RE-FILE at the library side's n [hnL], gzhead KEPT OR 0 (after a 1.4 reset) *)
  Theorem refile_def_out_n0G : forall (F : actxP) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (HA : Z -> option Z) (errv : word)
      (slot : N) (z z' : zstrm) (ds ds' : deflate_state) (hn hnL pv : Z) (W O : list (Z * Z)) (sp : Z) (frame : list cell),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    (* the call: its write set inside the slot's own footprint and the output intervals *)
    incl W (strm_ivls (bmap (d_blocks d) LBL) pv ds ++ O) ->
    Forall (fun iv : Z * Z => exists b, In b (scr_tail LA) /\ blk_addr b + 16 <= fst iv /\ snd iv <= blk_addr b + blk_size b) O ->
    (* the call's sp, and the caller's frame cells from sp up to SPF (an inlined arm: sp = ac_sp F, frame = []) *)
    ac_lo F <= sp -> rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F ->
    munch (W ++ [(ac_lo F, sp)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' (ac_lo F) sp ->
    srep_def m' (bmap (d_blocks d) LBL) HA pv z' ds' -> def_blks ds' = def_blks ds ->
    ds_gzhead ds' = ds_gzhead ds \/ ds_gzhead ds' = 0 ->   (* ztinv: the call keeps the gzhead OR CLEARS it (g1) *)
    (ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) hnL ds') ->   (* the DEF part: the call's step, to the library-side n *)
    scratch_ok m' d LA ->
    PCONSTS_any F m ->   (* Orig: the constant band at m (transported here over the call's munch) *)
    let d' := sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn |}) in
    let dN := sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}) in
    MemInvPc (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dN ps0 LA0 LBL0) hpP F d' st m' c
    /\ rw_cells psegs m' sp frame /\ presP F (winVP F) m m' /\ dinv d'
    /\ LIBX m' dN (pws c) LA LBL HA.
  Proof.
    intros F d st m m' c LA LBL HA errv slot z z' ds ds' hn hnL pv W O sp frame AOK V REL WF CH SCR HP LRX ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX DI
           SLT NTH PWSL INC OSC LOSP FR FSZ MU0 WM MI' ST' SREP' EBLK EGZ DSTEP SCR' BAND d' dN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (SPLE : sp <= ac_sp F) by (clear -FSZ; lia).
    set (L := bmap (d_blocks d) LBL) in *.
    assert (MU : munch ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)]) m m').
    { eapply munch_weaken; [| exact MU0]. intros x Ox.
      assert (G : forall W1 W2, incl W1 W2 -> outside W2 x -> outside W1 x).
      { intros W1 W2 I12 O2. induction W1 as [|[l h] W1 IH]; cbn; [exact I|].
        assert (Oi : forall iv, In iv W2 -> fst iv <= x < snd iv -> False).
        { clear -O2. induction W2 as [|[l2 h2] W2 IH2]; intros iv Hiv Hr; [destruct Hiv|]. cbn in O2. destruct O2 as [N2 O2].
          destruct Hiv as [<-|Hiv]; [cbn in Hr; lia| exact (IH2 O2 iv Hiv Hr)]. }
        split; [intros Rr; exact (Oi (l, h) (I12 _ (or_introl eq_refl)) ltac:(cbn; lia))|].
        apply IH. intros iv Hiv. apply I12. right. exact Hiv. }
      apply outside_appG.
      - apply (G W (strm_ivls L pv ds ++ O) INC). eapply (G (strm_ivls L pv ds ++ O) ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)])); [| exact Ox].
        intros iv Hiv. apply in_or_app. left. exact Hiv.
      - eapply (G [(ac_lo F, sp)] ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)])); [| exact Ox].
        intros iv Hiv. apply in_or_app. right. exact Hiv. }
    clear MU0 INC.
    (* the slot *)
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL.
    pose proof (LibRepP.lux_statics LRX) as STC. pose proof (LibRepP.lux_trep LRX) as TR. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (LibRepP.lux_lbl_rel LRX) as LBR.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold slot_rep in SR.
    rewrite NTH, PWSL in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & PVP & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    pose proof (proj2 (di_ids _ DI)) as ND.
    assert (OCC : h_p (nth (N.to_nat slot) (d_h d) h_empty) <> None) by (rewrite NTH; discriminate).
    (* the written intervals lie in heap blocks *)
    assert (OIV : Forall (fun iv : Z * Z => exists B, In B (ac_lb F ++ LA ++ LBL) /\ blk_addr B <= fst iv /\ snd iv <= blk_addr B + blk_size B) O).
    { eapply Forall_impl; [| exact OSC]. intros iv (B & HB & B1 & B2). exists B.
      split; [apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact HB| lia]. }
    assert (SIV : Forall (fun iv : Z * Z => exists B, In B (ac_lb F ++ LA ++ LBL) /\ blk_addr B <= fst iv /\ snd iv <= blk_addr B + blk_size B)
                    (strm_ivls L pv ds ++ O)).
    { apply Forall_app. split; [| exact OIV]. unfold strm_ivls. constructor.
      - exists sblk. split; [exact INsblkL|]. cbn [fst snd]. unfold ZSTRM_SIZE. lia.
      - apply blk_ivls_forallG. intros b blk Hb E. exists blk.
        split; [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact E| cbn [fst snd]; lia]. }
    assert (SIVR : Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv)) (strm_ivls L pv ds ++ O)).
    { eapply Forall_impl; [| exact SIV]. intros [l h] (B & HB & B1 & B2). cbn [fst snd] in *.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HB) as (R1 & _ & R3 & R4 & R5). lia. }
    set (XL := fun a => fp_strm pv a \/ fp_blks L (def_blks ds) a \/ (exists iv, In iv O /\ fst iv <= a < snd iv)).
    assert (XDOM : libdomS LA LBL XL).
    { intros a [Fs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|(iv & Hiv & Ra)]].
      - right. left. exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
      - right. right. pose proof (proj1 (Forall_forall _ _) OSC iv Hiv) as (B & HB & B1 & B2). exists B. split; [exact HB| lia]. }
    assert (WX : Forall (fun iv : Z * Z => (forall a, fst iv <= a < snd iv -> lupX (ac_lo F) (ac_sp F) XL a) \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F))
                   (strm_ivls L pv ds ++ O)).
    { apply Forall_app. split.
      - unfold strm_ivls. constructor.
        + left. intros a Ra. right. left. unfold fp_strm. unfold ZSTRM_SIZE in Ra. change (Z.of_N SIZEOF_z_stream) with 112. cbn [fst snd] in Ra. lia.
        + apply blk_ivls_forallG. intros b blk Hb E. left. intros a Ra. right. right. left. exists b, blk. split; [exact Hb| split; [exact E| cbn [fst snd] in Ra; lia]].
      - apply Forall_forall. intros iv Hiv. left. intros a Ra. right. right. right. exists iv. split; [exact Hiv| exact Ra]. }
    assert (WD5 : Forall (fun iv : Z * Z => (0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv))
                              \/ (ac_lo F <= fst iv /\ snd iv <= sp))
                   ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)])).
    { apply Forall_app. split; [eapply Forall_impl; [| exact SIVR]; intros iv X; left; exact X| constructor; [right; cbn; lia| constructor]]. }
    (* the transports *)
    assert (FR' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. apply disjoint_of_forallG.
      eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd] in *. lia. }
    assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply disjoint_of_forallG.
      eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd] in *. unfold VSIZE, P_V_OFF. lia. }
    unfold P_V_OFF in V'.   (* Orig: V' as the context has V (536), for the lia below *)
    assert (BAND' : PCONSTS_any F m').
    { (* r2 (RULING    ): DU: three disjointness facts, bands C [SPF + P_BANDC_OFF, +16), A [SPF + P_BAND_OFF, +48), B [SPF + P_BANDB_OFF, +112) *)
      apply (pconsts_transport F m m' _ BAND MU WM); (apply disjoint_of_forallG;
        eapply Forall_impl; [| exact WD5]; intros [l h] X; cbn [fst snd] in *; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; lia). }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp _ ST' FR' ltac:(lia)) as X. rewrite FSZ in X. exact X. }
    assert (HP' : RHEAP st (ac_lb F ++ LA ++ LBL) m').
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st _ m m' _ HP MU WM). apply Forall_app. split.
      - eapply Forall_impl; [| exact SIV]. intros iv (B & HB & B1 & B2). right. right. exists B. split; [exact HB| lia].
      - constructor; [left; cbn; lia| constructor]. }
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. apply disjoint_of_forallG.
      eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd cells_size csize Nat.add] in *. unfold RERRNO. lia. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply (rauxv_ok_frame m m' (ac_ab F) _ AUX MU WM). eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd] in *.
      unfold RAUXV_CELL. lia. }
    assert (PR : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m').
    { eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ _ m m' HP MU WM); [| exact CE| clear -AL CE; lia].
      apply Forall_app. split; [exact WX| constructor; [right; cbn; lia| constructor]]. }
    assert (PRP : presP F (winVP F) m m') by (eapply (presP_supdS F st LA LBL XL m m'); [exact HP| exact AOK| exact PR| exact XDOM]).
    (* the slot re-filed: memory outside its own footprint and the output is unchanged *)
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                  \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp L (nth j (pws c) 0) (nth j (d_h d) h_empty) a) ->
                  m' (wa a) = m (wa a)).
    { intros a Ha.
      (* where such an address lies: the image statics, or one library / lib_arena block *)
      assert (WHERE : (PDSL_STATICS <= a < PDSL_STATICS + 48) \/ ihdr_range a
                      \/ (exists b0, (In b0 LBL \/ In b0 (lib_arena LA)) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0)).
      { destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
        - left. lia.
        - destruct (trep_fp _ _ _ _ _ TR Ha) as [IH|(b0 & Hb0 & R0)]; [right; left; exact IH| right; right; exists b0; split; [right; exact Hb0| exact R0]].
        - destruct (slot_fp_domG m d (pws c) LA LBL HA j a LRX Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
          + right. right. exists b0. split; [left; exact Hb0| exact R0].
          + right. right. exists b0. split; [right; exact Hb0| lia]. }
      assert (ALOW : 0 <= a < ATOP).
      { destruct WHERE as [W1|[W1|(b0 & Hb0 & R0)]].
        - unfold PDSL_STATICS in W1. clear -W1 AL. lia.
        - unfold ihdr_range, PDSL_STATICS in W1. clear -W1 AL. lia.
        - assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)).
          { destruct Hb0 as [X|X]; [apply in_or_app; right; apply in_or_app; right; exact X| apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact X]. }
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _). clear -R0 R1 R4. lia. }
      (* not in an output interval *)
      assert (NOUT : forall iv, In iv O -> ~ (fst iv <= a < snd iv)).
      { intros iv Hiv Ra. pose proof (proj1 (Forall_forall _ _) OSC iv Hiv) as (B & HB & B1 & B2).
        assert (HBL : In B (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact HB).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBL) as (R1 & _ & R3 & R4 & R5).
        destruct WHERE as [W1|[W1|(b0 & Hb0 & R0)]].
        - unfold PDSL_STATICS in W1. clear -W1 R3 R5 Ra B1 B2. lia.
        - unfold ihdr_range, PDSL_STATICS in W1. clear -W1 R3 R5 Ra B1 B2. lia.
        - exact (scr_blk_apartG st (ac_lb F) LA LBL m B b0 a HP HB Hb0 R0 ltac:(lia)). }
      apply MU. rewrite wa_unsigned by (clear -ALOW AH; lia). apply outside_appG; [apply outside_appG|].
      - apply outside_strm_ivlsG.
        + intros Fs.
          assert (Fs' : fp_strm (nth (N.to_nat slot) (pws c) 0) a) by (rewrite PWSL; exact Fs).
          destruct (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT' ltac:(rewrite NTH; reflexivity) Fs')
            as (NS & NT & NJ).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]]; [apply NS; unfold PDSL_STATICS in *; lia| exact (NT Ha)|].
          apply (NJ j Hj NE); [| exact FPj].
          exact (lux_words_apart srep_def srep_inf trep tfp m d (pws c) LA LBL HA LRX j (N.to_nat slot) Hj SLT' NE (slot_fp_some _ _ _ _ FPj) OCC).
        + intros Fb.
          assert (Fb' : fp_blks L (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a) by (rewrite NTH; exact Fb).
          assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
          destruct J0 as (j0 & Hj0 & NE0).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          * destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND SLT' Hj0 (not_eq_sym NE0) Fb') as (_ & NS & _).
            apply NS. unfold PDSL_STATICS in *. lia.
          * destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND SLT' Hj0 (not_eq_sym NE0) Fb') as (_ & _ & NT).
            exact (NT Ha).
          * destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j a LRX HP ND SLT' Hj (not_eq_sym NE) Fb') as (NJ & _ & _).
            exact (NJ FPj).
      - exact (outside_forallG O a NOUT).
      - cbn [outside]. split; [lia| exact I]. }
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn |}) in *.
    set (eN := {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}) in *.
    assert (LRX' : LIBX m' dN (pws c) LA LBL HA).
    { pose proof (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
                    m m' d (pws c) LA LBL HA (N.to_nat slot) eN pv LRX SLT') as LS.
      assert (PERM : Permutation (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) (obj_blks (h_p eN))).
      { rewrite NTH. unfold eN. cbn [h_p obj_blks]. rewrite EBLK. apply Permutation_refl. }
      specialize (LS PERM AG).
      assert (LPS : length (pws c) = 16%nat) by (exact (LibRepP.lux_ps16 LRX)).
      rewrite (set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (rewrite <- PWSL; apply nth_error_nth'; rewrite LPS; exact SLT').
      unfold dN. rewrite set_nthN_set_nth. apply LS.
      - unfold eN. unfold slot_rep. cbn [h_kind h_p h_n kind_of hpP]. split; [reflexivity|]. split; [exact PVP|]. split; [| exact SREP'].
        exists sblk. split; [exact INsblk|]. split; [exact EPV| change (Z.of_N SIZEOF_z_stream) with 112; lia].
      - intros _ a FS TF. refine (proj1 (proj2 (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT' _ _)) TF).
        + rewrite NTH. reflexivity.
        + rewrite PWSL. exact FS.
      - (* the slot keeps its word *)
        intros _. rewrite <- PWSL. apply (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT').
        rewrite NTH. cbn [h_p]. discriminate.
      - (* ztinv; the call kept the gzhead or cleared it; the DEF part: and its step to hnL *)
        eapply zt_slot_ok_def_keep0;
          [exact (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT')
          | rewrite NTH; reflexivity| unfold eN; reflexivity| exact EGZ| rewrite NTH; unfold eN; cbn [h_n]; exact DSTEP].
      - (* the new content is not a byte object, apart by [bytes_tfp_new] *) LibRepP.btn.
      - (*            Orig c2: the new slot block invariant, from the call *)
        unfold eN. exact I.   (* DU: slot_blk is True (DU Tr2/LibRepP l.742) *) }
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      assert (IN : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact SLT').
      pose proof (HW _ IN) as X. rewrite NTH in X. unfold h_wf in X. cbn in X. tauto. }
    assert (DI' : dinv d') by (unfold d', e'; apply hstore_dinv; [exact DI| reflexivity| unfold K_DEF; lia| exact HNR]).
    assert (REL' : vm_rel hpP (ac_pay F) (ac_cfg F) d' c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold d'. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_sameG; [exact HSR| rewrite (vw_h_len _ WF); exact SLT'| exact NTH| reflexivity
                                                 | unfold e'; cbn [h_n]; reflexivity| intros pv0 Hp; exact Hp]. }
    assert (MC' : MemInvPc (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dN ps0 LA0 LBL0) hpP F d' st m' c).
    { eapply (minvc_close_supdS (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dN ps0 LA0 LBL0) hpP F d d' st m m' XL c c LA LBL errv);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact ALLOCINJ | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact AOK | exact PR | exact XDOM | exact MI' | exact STF' | exact HP' | exact ERR' | exact AUX'
        | exists HA; exact LRX' | exact SCR' | exact V' | exact REL' | exact (di_wf _ DI') | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | exact BAND' ]. }
    split; [exact MC'|]. split; [exact FR'|]. split; [exact PRP|]. split; [exact DI'| exact LRX'].
  Qed.

  (** THE RE-FILE at the slot's own n, gzhead KEPT OR 0: refile_def_out_n0G at hnL = hn *)
  Theorem refile_def_out0G : forall (F : actxP) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (HA : Z -> option Z) (errv : word)
      (slot : N) (z z' : zstrm) (ds ds' : deflate_state) (hn pv : Z) (W O : list (Z * Z)) (sp : Z) (frame : list cell),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    incl W (strm_ivls (bmap (d_blocks d) LBL) pv ds ++ O) ->
    Forall (fun iv : Z * Z => exists b, In b (scr_tail LA) /\ blk_addr b + 16 <= fst iv /\ snd iv <= blk_addr b + blk_size b) O ->
    ac_lo F <= sp -> rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F ->
    munch (W ++ [(ac_lo F, sp)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' (ac_lo F) sp ->
    srep_def m' (bmap (d_blocks d) LBL) HA pv z' ds' -> def_blks ds' = def_blks ds ->
    ds_gzhead ds' = ds_gzhead ds \/ ds_gzhead ds' = 0 ->   (* g1: kept or 0 *)
    (ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) hn ds') ->   (* the DEF part: the call's step *)
    scratch_ok m' d LA ->
    PCONSTS_any F m ->
    let d' := sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn |}) in
    MINVC F d' st m' c /\ rw_cells psegs m' sp frame /\ presP F (winVP F) m m' /\ dinv d'
    /\ LIBX m' d' (pws c) LA LBL HA.
  Proof.
    intros F d st m m' c LA LBL HA errv slot z z' ds ds' hn pv W O sp frame AOK V REL WF CH SCR HP LRX ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX DI
           SLT NTH PWSL INC OSC LOSP FR FSZ MU0 WM MI' ST' SREP' EBLK EGZ DSTEP SCR' BAND d'.
    exact (refile_def_out_n0G F d st m m' c LA LBL HA errv slot z z' ds ds' hn hn pv W O sp frame AOK V REL WF CH SCR HP LRX ALLOCINJ SO PAY CFG
             IB1 IB2 IB3 ERR UP UR AUX DI SLT NTH PWSL INC OSC LOSP FR FSZ MU0 WM MI' ST' SREP' EBLK EGZ DSTEP SCR' BAND).
  Qed.
End RefileOG.
