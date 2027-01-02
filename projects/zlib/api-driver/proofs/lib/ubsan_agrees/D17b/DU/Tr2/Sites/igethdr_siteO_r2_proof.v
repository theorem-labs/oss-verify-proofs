(*                        (                              ;              's assignment       ;         R3,    ,    ,    ,    ,    ,
      ,     b,     ,    ): the PROOF of the DU site                                     (         , revision 2              's
   "a present header buffer has 0 < its max", without which the statement had no proof) at the DU representation
   LibRepP.librepP srep_def srep_inf ZtRepU.trep ZtRepU.tfp / LibRepP.hpP (DU Tr2/LibRepP). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.igethdr_siteO_r2_proof (   ,    ).
   ROUTE: the 11-15 arm 18 top w2 D17b/DP/Sp/P_infhdrO.v (               r1, plain tactics) l.1084-1450 (hd_new, ib_put,
   inflateGetHeader, hd_put, hstore, the close m9 -> m11 over PINX) and l.1547-1577 (the ihdr record: SETIHDR at the pinned
   map), l.474-493 (PINX, pinx_frame, pinx_vm), at the site's (d, c, m) in place of the arm's (d9, c9, m10); the call / re-file /
   close skeleton in the form of          's DU inflatePrime_siteP_r2_proof (lux_slot_rep, the contract, AG, minvc_close_supd,
   presP_supd, the three UBSan bands). The arm's pinned relation at [b] is moved to [d] by LibRepP.lrx_vm (as          's
   plain dsethdr_siteO_r2_proof).
   PROVED SITES USED (no hypothesis): HDNEW = D17b/DU/Tr2/Sp/A_hdnewO.hd_new_siteO (        ), IBPUT / SETIHDR =
   D17b/DU/Tr2/Sp/A_ihdrO.ib_put_site_ok / set_ihdr_site_ok (9785e942), the K_INF re-file
   D17b/DU/Tr2/Sp/P_infpush_lib.lu_replace_hd (        ) under HEAD_PUT_SYNC := D17b/DU/Tr2/Sp/ZtSyncU.trep_head_put_sync_ok
   (             ,         ); trep laws at ZtRepU by D17b/DU/Tr2/Sp/ZtRepLawsU (trep_frame_ok, trep_fp_ok) and
   ZtLawsPfU.trep_new_head_ok.
   SECTION HYPOTHESES: the representation's laws (srep_def / srep_inf frame, map, HA: the 11-15 Section Arm18O's and
   A_hdnewO's, word for word) and ZI_GH := D17b/DU/Tr2/Sp/ZiStmt2DU.inflateGetHeader_stmtU srep_inf ZtHrepU.hrep ZtHrepU.hfp
   (    b: the zlib contract stays a premise).
   P := PINX (pre ++ LA0) LBL HAn: the relation pinned at the arena list and the header map HDNEW filed.
   Local pure lemmas (RULING    ) name their 11-15 source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateCarrier.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU PA_fr_lib PA_lib PA_minv PA_model PA_hnO PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZtLawsU ZtRepLawsU ZtLawsPfU ZtSyncU ZtHrepU ZiStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require A_hdnewO_stmt A_hdnewO A_ihdrO_stmt A_ihdrO P_infpush_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import igethdr_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** local pure lemmas (RULING    , each under its 11-15 name)           *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/P_infhdrO.v:117-163: re-filing a record or a view under a listed id with what it already holds *)
Lemma hd_update_lookup_idIH : forall l id, In id (map fst l) -> hd_update l id (hd_lookup l id) = l.
Proof.
  induction l as [|[i x] r IH]; intros id Hin; cbn in Hin |- *; [destruct Hin|].
  destruct (Z.eqb_spec i id) as [E|NE]; [reflexivity|].
  destruct Hin as [E|Hin]; [contradiction|]. f_equal. apply IH. exact Hin.
Qed.
Lemma ib_update_lookup_idIH : forall l id, In id (map fst l) -> ib_update l id (ib_lookup l id) = l.
Proof.
  induction l as [|[i x] r IH]; intros id Hin; cbn in Hin |- *; [destruct Hin|].
  destruct (Z.eqb_spec i id) as [E|NE]; [reflexivity|].
  destruct Hin as [E|Hin]; [contradiction|]. f_equal. apply IH. exact Hin.
Qed.
Lemma ib_update_has_keyIH : forall l id b, In id (map fst (ib_update l id b)).
Proof.
  induction l as [|[i x] r IH]; intros id b; cbn; [left; reflexivity|].
  destruct (Z.eqb_spec i id) as [E|NE]; cbn; [left; exact E| right; apply IH].
Qed.
Lemma ib_lookup_update_sameIH : forall l id b, ib_lookup (ib_update l id b) id = b.
Proof.
  induction l as [|[i x] r IH]; intros id b; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec i id) as [E|NE]; cbn.
  - rewrite E, Z.eqb_refl. reflexivity.
  - replace (i =? id) with false by (symmetry; apply Z.eqb_neq; exact NE). apply IH.
Qed.
Lemma bufs_kept_reflIH : forall g, ZtLawsU.bufs_kept g g.
Proof.
  intros g. unfold ZtLawsU.bufs_kept, ZtLawsU.buf_kept.
  destruct (gzh_extra g) as [l1|], (gzh_name g) as [l2|], (gzh_comment g) as [l3|]; repeat split; eauto.
Qed.
Lemma zt_set_heads_idIH : forall t, zt_set_heads t (zt_heads t) = t.
Proof. intros []. reflexivity. Qed.
Lemma sd_t_idIH : forall d : DS, sd_t d (d_t d) = d.
Proof. intros []. reflexivity. Qed.
Lemma put_sync_idIH : forall t id g, In id (map fst (zt_heads t)) -> In id (map fst (zt_ibufs t)) -> hd_lookup (zt_heads t) id = g ->
  ib_lookup (zt_ibufs t) id = {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |} ->
  ZtLawsU.put_sync t id g = t.
Proof.
  intros t id g H1 H2 E1 E2. unfold ZtLawsU.put_sync. cbn [zt_ibufs zt_set_heads].
  rewrite E2.
  replace (ib_sync {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |} g)
    with {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}
    by (unfold ib_sync; cbn [ib_extra ib_name ib_comm]; destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity).
  rewrite <- E2, ib_update_lookup_idIH by exact H2.
  rewrite <- E1, hd_update_lookup_idIH by exact H1.
  destruct t; reflexivity.
Qed.

(** 11-15 P_infhdrO.v:165 *)
Lemma rw_cells_addrIH : forall m A B cs, A = B -> rw_cells psegs m A cs -> rw_cells psegs m B cs.
Proof. intros m A B cs -> H. exact H. Qed.

(** 11-15 P_infhdrO.v:224: inflateGetHeader's model hands back the record it was given when its done field is already 0 *)
Lemma gethead_factsIH : forall ist hid h ist' rcv h', InflateApi2.inflateGetHeader_m ist hid h = (ist', rcv, h') -> gzh_done h = 0 ->
  h' = h /\ ((ist' = ist /\ rcv = Z_STREAM_ERROR) \/ (ist' = iset_head ist hid /\ rcv = Z_OK)).
Proof.
  intros ist hid h ist' rcv h' E D. unfold InflateApi2.inflateGetHeader_m in E.
  match type of E with (if ?b1 then _ else _) = _ => destruct b1 end; [injection E as <- <- <-; auto|].
  match type of E with (if ?b2 then _ else _) = _ => destruct b2 end; [injection E as <- <- <-; auto|].
  injection E as <- <- <-. split; [destruct h; cbn in D |- *; subst; reflexivity| right; auto].
Qed.

(** 11-15 P_infhdrO.v:288: the ihdr record's zero pad word as 4 zero bytes *)
Lemma c4zero_cb4IH : forall m A (w1 w2 w3 w4 w5 w6 w7 : word),
  rw_cells psegs m A [C8 w1; C8 w2; C8 w3; C8 w4; C4 w5; C4 w6; C4 w7; C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m A [C8 w1; C8 w2; C8 w3; C8 w4; C4 w5; C4 w6; C4 w7; CB 4 (repeat (Z_to_bv 8 0) 4)].
Proof.
  intros m A w1 w2 w3 w4 w5 w6 w7 H. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite le4_zero. reflexivity.
Qed.

(** 11-15 P_infhdrO.v:297 (ZtRepP -> ZtRepU, A_hdnewO_stmt.hdr_cellsO -> HdNew_r2.hdr_cellsO): the three buffer pointers a
    represented record files are the ones its struct holds *)
Lemma hdr_ptrs_IH : forall m LA HA id g s pe pn pc,
  ZtRepU.head_rep m LA HA (id, g) -> HA id = Some s -> hdr_cellsO m s g pe pn pc ->
  0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
  ZtRepU.obuf_ptr HA (ZtRepU.hkey id 1) (gzh_extra g) pe /\ ZtRepU.obuf_ptr HA (ZtRepU.hkey id 2) (gzh_name g) pn
  /\ ZtRepU.obuf_ptr HA (ZtRepU.hkey id 3) (gzh_comment g) pc.
Proof.
  intros m LA HA id g s pe pn pc (_ & (s' & HAs & _ & GC) & OE & ON & OC) HAid HC PER PNR PCR.
  rewrite HAid in HAs. injection HAs as <-.
  destruct GC as (_ & _ & _ & ex & nm & cm & PE & PN & PC & _ & _ & _ & _ & CX & _ & _ & CN & _ & CC & _).
  destruct HC as (_ & _ & _ & _ & HX & _ & _ & HN & _ & HCm & _).
  assert (EQ : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> Z_to_bv 64 x = Z_to_bv 64 y -> x = y).
  { intros x y Hx Hy E. rewrite <- (unsigned_lit x Hx), <- (unsigned_lit y Hy), E. reflexivity. }
  assert (RG : forall key o p, ZtRepU.obuf_ptr HA key o p -> ZtRepU.obuf_cells m LA HA key o -> 0 <= p < 2^64).
  { intros key [l|] p P C; cbn in P, C; [| subst p; lia].
    destruct C as (q & Hq & _ & _ & Q0 & Q1 & _). rewrite P in Hq. injection Hq as <-. pose proof (Nat2Z.is_nonneg (length l)). lia. }
  pose proof (EQ _ _ (RG _ _ _ PE OE) PER (P_infpush_lib.rw_cells_C8_eq20 _ _ _ _ CX HX)) as ->.
  pose proof (EQ _ _ (RG _ _ _ PN ON) PNR (P_infpush_lib.rw_cells_C8_eq20 _ _ _ _ CN HN)) as ->.
  pose proof (EQ _ _ (RG _ _ _ PC OC) PCR (P_infpush_lib.rw_cells_C8_eq20 _ _ _ _ CC HCm)) as ->.
  exact (conj PE (conj PN PC)).
Qed.

(** 11-15 D17b/DslSpec/ArmGrowP.v:38 (as          's DU inflatePrime_siteP_r2_proof restates it) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.

(** an optional buffer's pointer (HdNew_r2.hbufO) is a word: 0, or a payload address of a block of the heap picture (mine) *)
Lemma hbuf_ptr_rangeIH {rc : runConstT} : forall st LB pre LA LBL m o b p,
  RHEAP st (LB ++ (pre ++ LA) ++ LBL) m -> hbufO m pre o b p -> 0 <= p < 2^64.
Proof.
  intros st LB pre LA LBL m [l|] b p HP H; cbn in H; [| subst p; lia].
  destruct H as (Hb & -> & SZ & _).
  assert (HbL : In b (LB ++ (pre ++ LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb).
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
  pose proof ATOP_hi as AH. lia.
Qed.

(** a present buffer of the model's header record fits its cap (the site's premises: the cap is the buffer's length, and
         a present buffer has 0 < its cap); 11-15 had it from op_inf_header, which allocates only when em <> 0 (mine) *)
Lemma bfit_ofIH : forall o mx, mx = (match o with Some l => zlength l | None => 0 end) -> (o <> None -> 0 < mx) ->
  ZiHdKept.bfit o mx.
Proof.
  intros [l|] mx E P; cbn; [| exact I].
  specialize (P ltac:(discriminate)). subst mx. cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
Qed.

Section IgethdrSiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis srep_def_HA : forall m L HA HA' pv z ds, srep_def m L HA pv z ds ->
      HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def m L HA' pv z ds.
  Hypothesis srep_inf_HA : forall m L HA HA' pv z st, srep_inf m L HA pv z st ->
      HA' (is_head st) = HA (is_head st) -> srep_inf m L HA' pv z st.
  (** the zlib contract (    b) *)
  Hypothesis ZI_GH : ZiStmt2DU.inflateGetHeader_stmtU srep_inf ZtHrepU.hrep ZtHrepU.hfp.
  #[local] Notation trep := ZtRepU.trep (only parsing).
  #[local] Notation tfp := ZtRepU.tfp (only parsing).
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  Let TRF := ZtRepLawsU.trep_frame_ok.
  Let TFP := ZtRepLawsU.trep_fp_ok.

  (** 11-15 P_infhdrO.v:474-488: the library relation PINNED to given lists and a given header map *)
  Definition PINX (LAp LBLp : list block) (HAp : Z -> option Z) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
    LA = LAp /\ LBL = LBLp /\ LIBX m d ps LA LBL HAp.
  Lemma pinx_frame : forall LAp LBLp HAp, LR_FRAME_law (PINX LAp LBLp HAp).
  Proof.
    intros LAp LBLp HAp m m' d ps LA LBL (E1 & E2 & LX) AG _.
    split; [exact E1| split; [exact E2| exact (lrx_frame srep_def srep_inf trep srep_def_frame srep_inf_frame tfp TRF TFP m m' d ps LA LBL HAp LX AG)]].
  Qed.
  Lemma pinx_vm : forall LAp LBLp HAp, LR_VM_law (PINX LAp LBLp HAp).
  Proof.
    intros LAp LBLp HAp m d d' ps LA LBL (E1 & E2 & LX) EH ET EB _.
    split; [exact E1| split; [exact E2| exact (lrx_vm srep_def srep_inf trep tfp m d d' ps LA LBL HAp LX EH ET EB)]].
  Qed.

  (** the record close (11-15 P_infhdrO.v l.1547-1577, as one lemma): the 48-byte ihdr record over PINX gives the library
      relation at the table naming [hid] *)
  Lemma pinx_close_ok : forall (LAp LBLp : list block) (HAp : Z -> option Z) (t : DslZlib.zt) (hid H pe pn pc emx nmx cmx : Z),
    hid <> 0 -> In hid (map fst (zt_heads t)) -> In hid (map fst (zt_ibufs t)) -> HAp hid = Some H ->
    ZtRepU.obuf_ptr HAp (ZtRepU.hkey hid 1) (ib_extra (ZtRepU.hview (zt_set_ihdr t hid) hid)) pe ->
    ZtRepU.obuf_ptr HAp (ZtRepU.hkey hid 2) (ib_name (ZtRepU.hview (zt_set_ihdr t hid) hid)) pn ->
    ZtRepU.obuf_ptr HAp (ZtRepU.hkey hid 3) (ib_comm (ZtRepU.hview (zt_set_ihdr t hid) hid)) pc ->
    emx = gzh_extra_max (hd_lookup (zt_heads t) hid) -> nmx = gzh_name_max (hd_lookup (zt_heads t) hid) ->
    cmx = gzh_comm_max (hd_lookup (zt_heads t) hid) ->
    (forall l, ib_extra (ZtRepU.hview (zt_set_ihdr t hid) hid) = Some l -> Z.of_nat (length l) = emx) ->
    (forall l, ib_name (ZtRepU.hview (zt_set_ihdr t hid) hid) = Some l -> Z.of_nat (length l) = nmx) ->
    (forall l, ib_comm (ZtRepU.hview (zt_set_ihdr t hid) hid) = Some l -> Z.of_nat (length l) = cmx) ->
    forall (st : PState) (m m' : mem) (d : DS) (ps : list Z) (LB LA LBL : list block),
      PINX LAp LBLp HAp m d ps LA LBL -> RHEAP st (LB ++ LA ++ LBL) m -> d_t d = t ->
      rw_cells psegs m' (PDSL_STATICS + 40) [C8 (Z_to_bv 64 H); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                                             C4 (Z_to_bv 64 emx); C4 (Z_to_bv 64 nmx); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0)] ->
      munch [(PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegs m m' ->
      LIB m' (sd_t d (zt_set_ihdr (d_t d) hid)) ps LA LBL.
  Proof.
    intros LAp LBLp HAp t hid H pe pn pc emx nmx cmx HNZ HIN IBV HAH OPE OPN OPC EMX ENX ECX LE LN LC
           st m m' d ps LB LA LBL (E1 & E2 & LX) HP ET REC MU WM.
    exists HAp.
    apply (A_ihdrO.set_ihdr_site_ok srep_def srep_inf srep_def_frame srep_inf_frame st m m' d ps LB LA LBL HAp hid LX HP HNZ
             ltac:(rewrite ET; exact IBV)); [| exact MU| exact WM].
    rewrite ET.
    exists H, pe, pn, pc, emx, nmx, cmx, (repeat (Z_to_bv 8 0) 4).
    split; [exact (c4zero_cb4IH _ _ _ _ _ _ _ _ _ REC)|].
    split; [reflexivity|].
    change (zt_ihdr (zt_set_ihdr t hid)) with hid. rewrite (proj2 (Z.eqb_neq hid 0) HNZ). cbv zeta.
    change (zt_heads (zt_set_ihdr t hid)) with (zt_heads t).
    split; [exact HIN|]. split; [exact HAH|]. split; [exact OPE|]. split; [exact OPN|]. split; [exact OPC|].
    split; [exact EMX|]. split; [exact ENX|]. split; [exact ECX|]. split; [exact LE|]. split; [exact LN| exact LC].
  Qed.

  (** THE SITE at librepP / hpP *)
  Theorem igethdr_siteO_r2_proof : igethdr_siteO_r2_stmt LIB hpP.
  Proof.
    unfold igethdr_siteO_r2_stmt.
    intros F d b st m c LA0 pre LBL errv eo no co emx nmx cmx hb eb nb cb pe pn pc slot z ist hn
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK V REL WF BAND CH SCR HP EAR EH ET EB LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX DIT
           SLT NTH EMX ENX ECX PE0 PN0 PC0 ZE ZN ZC INhb HBS HCELLS HFITS HBE HBN HBC DE DN DC X1E FRM.
    (* the statement's [let g] is inlined by the unfold: name it again *)
    set (g := igethdr_g eo emx no nmx co cmx) in *.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (LOSP : ac_lo F <= ac_sp F) by lia.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    unfold igethdr_postO, igethdr_d, igethdr_rc, igethdr_res, igethdr_hid, igethdr_t2, igethdr_ib.
    change (fst (zt_new_head (d_t d) g)) with (zt_next_hid (d_t d)).
    cbv zeta.
    (* ---- the pin opened: the relation held at [b] stands at [d] (the same slots, table and blocks) ---- *)
    destruct LR as [HA0 LRXb].
    assert (LRX0 : LIBX m d (pws c) LA0 LBL HA0) by exact (lrx_vm srep_def srep_inf trep tfp m b d (pws c) LA0 LBL HA0 LRXb EH ET EB).
    (* ---- the struct's block ---- *)
    assert (INhbL : In hb (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INhb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INhbL) as (RH1 & RH2 & RH3 & RH4 & RH5).
    (* ==== hid <- hd_new g (HDNEW, proved: A_hdnewO.hd_new_siteO) ==== *)
    pose proof (A_hdnewO.hd_new_siteO srep_def srep_inf srep_def_frame srep_inf_frame srep_def_HA srep_inf_HA TRF
                  ZtLawsPfU.trep_new_head_ok F st m d (pws c) LA0 LBL pre HA0 g hb eb nb cb pe pn pc
                  LRX0 HP INhb HBS HCELLS HFITS HBE HBN HBC DE DN DC) as HN.
    cbv zeta in HN. destruct HN as (HAn & HAhid & HIDP & LXN & HINH & HLK & HNIB).
    set (hid := zt_next_hid (d_t d)) in *.
    assert (EHID : hid = zt_next_hid (d_t d)) by reflexivity.
    set (tN := snd (zt_new_head (d_t d) g)) in *.
    (* ==== ib_put hid (g's three buffers) (IBPUT, proved: A_ihdrO.ib_put_site_ok) ==== *)
    pose proof (lux_ztinv srep_def srep_inf trep tfp m d (pws c) LA0 LBL HA0 LRX0) as (ZF & ZIB & ZDN & ZIHd & ZIV & _).
    assert (IHNE : zt_ihdr (d_t (sd_t d tN)) <> hid).
    { change (zt_ihdr (d_t (sd_t d tN))) with (zt_ihdr (d_t d)). intros E.
      destruct (Z.eq_dec (zt_ihdr (d_t d)) 0) as [Z0|NZ]; [clear - E Z0 HIDP; lia|].
      apply HNIB. rewrite <- E. change (zt_ibufs tN) with (zt_ibufs (d_t d)). exact (ZIV NZ). }
    assert (NODEF : forall e z0 ds, In e (d_h (sd_t d tN)) -> h_p e = Some (ZO_def z0 ds) -> ds_gzhead ds <> hid).
    { intros e z0 ds He Hp E. change (d_h (sd_t d tN)) with (d_h d) in He.
      destruct (ZDN e z0 ds He Hp) as [G0|[Gin _]]; [clear - E G0 HIDP; lia|].
      destruct ZF as [ZF1 _]. rewrite Forall_forall in ZF1. apply in_map_iff in Gin. destruct Gin as ([i g0] & Ei & Hig).
      pose proof (ZF1 _ Hig) as R. cbn [fst] in Ei, R. clear - E Ei R EHID. lia. }
    set (bb := {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}).
    assert (LXB : LIBX m (sd_t (sd_t d tN) (zt_set_ibufs (d_t (sd_t d tN)) (ib_update (zt_ibufs (d_t (sd_t d tN))) hid bb)))
                    (pws c) (pre ++ LA0) LBL HAn).
    { apply (A_ihdrO.ib_put_site_ok srep_def srep_inf m (sd_t d tN) (pws c) (pre ++ LA0) LBL HAn hid bb LXN HINH HNIB IHNE NODEF);
        change (zt_heads (d_t (sd_t d tN))) with (zt_heads tN); rewrite HLK; reflexivity. }
    set (t2 := zt_set_ibufs tN (ib_update (zt_ibufs tN) hid bb)) in *.
    change (LIBX m (sd_t d t2) (pws c) (pre ++ LA0) LBL HAn) in LXB.
    set (d10 := sd_t d t2) in *.
    (* ---- the stream's slot at d10 / c ---- *)
    rewrite nthN_nth in NTH. rewrite nthN_nth.
    set (pv := nth (N.to_nat slot) (pws c) 0) in *.
    assert (NTH10 : nth (N.to_nat slot) (d_h d10) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |}) by exact NTH.
    pose proof (lux_slot_rep LXB (N.to_nat slot) SLT') as SR10. unfold slot_rep in SR10.
    rewrite NTH10 in SR10. fold pv in SR10. cbn [h_kind h_p kind_of] in SR10.
    destruct SR10 as (_ & PVP & ILA & SREP10). cbn [hpP] in PVP.
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (INsblkL : In sblk (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (QB1 & QB2 & QB3 & QB4 & QB5).
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HF. rewrite Forall_forall in HF.
      assert (IN : In {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} (d_h d)).
      { rewrite <- NTH. apply nth_In. rewrite (vw_h_len _ WF). exact SLT'. }
      destruct (HF _ IN) as [_ X]. exact X. }
    pose proof (proj2 (di_ids _ DIT)) as ND.
    assert (ND10 : List.NoDup (map fst (d_blocks d10))) by exact ND.
    set (L10 := bmap (d_blocks d10) LBL) in *.
    (* ---- the header record as the call reads it ---- *)
    assert (HIN10 : In (hid, g) (zt_heads (d_t d10))).
    { change (zt_heads (d_t d10)) with (zt_heads tN). rewrite <- HLK. exact (P_infpush_lib.hd_lookup_In20 _ _ HINH). }
    assert (HR10 : ZtRepU.head_rep m (pre ++ LA0) HAn (hid, g)).
    { pose proof (P_infpush_lib.head_rep_lookup20 m (d_t d10) (pre ++ LA0) HAn hid (lux_trep LXB) HINH) as X.
      change (zt_heads (d_t d10)) with (zt_heads tN) in X. rewrite HLK in X. exact X. }
    (* ==== the model's pure call, then the machine's (ZI_GH at sp = SPF) ==== *)
    destruct (InflateApi2.inflateGetHeader_m ist hid g) as [[ist' rcv] h'] eqn:EGH.
    destruct (gethead_factsIH _ _ _ _ _ _ EGH ltac:(reflexivity)) as [-> EIST].
    unfold wz in *.
    change (Z_to_bv 64 P_INFLATEGETHEADER_r2) with (Z_to_bv 64 ZiStmt2DU.U_INFLATEGETHEADER).
    eapply evt_cut.
    { eapply (ZI_GH st (ac_lb F ++ (pre ++ LA0) ++ LBL) L10 HAn m FR fc errv)
        with (lo := ac_lo F) (ab := ac_ab F) (hp := blk_addr hb + 16) (hid := hid) (z := z) (ist := ist) (h := g).
      - unfold zi_pure_pre. rewrite !unsigned_lit by (clear - ALO CE AL AH AAB AB47; lia).
        split; [exact SREP10|]. split; [exact HP|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|]. split; [exact ST|].
        split; [exact CE|]. split; [unfold ZI_STACK_U; clear - ALO; lia|]. split; [clear - AAB; lia|]. split; [exact AB47|].
        split; [clear - A16; Z.div_mod_to_equations; lia|]. split; [reflexivity|]. split; [exact X1E|]. split; [exact FRM|].
        split; [exact (proj1 PVP)|]. split; [rewrite EPV; clear - QB2; Z.div_mod_to_equations; lia|].
        split; [right; right; exists sblk; split; [exact INsblkL| rewrite EPV; change ZSTRM_SIZE' with 112;
                                                    change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ; lia]|].
        intros b0 blk Hb0 Hblk. apply in_or_app. right. apply in_or_app. right. eapply bmap_In. exact Hblk.
      - clear - HIDP. lia.
      - exact HAhid.
      - clear - RH1 RH4 HBS AH. lia.
      - exact (ZtHrepU.hrep_of_head_rep _ _ _ _ _ HR10).
      - intros a (r & Hr & Rr).
        destruct (P_infpush_lib.head_ranges_arena20 _ _ _ _ _ _ HR10 Hr) as (bq & Hbq & Ebq & Sbq).
        split.
        + intros Fs.
          refine (proj1 (proj2 (lux_apart_strm srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) a
                                  LXB HP ND10 SLT' ltac:(rewrite NTH10; reflexivity) Fs))
                    (P_infpush_lib.head_ranges_tfp20 _ _ _ _ _ _ HIN10 Hr Rr)).
        + intros (b0 & blk0 & Hb0 & Hblk0 & R0).
          exact (P_infpush_lib.arena_lbl_apart20 st (ac_lb F) (pre ++ LA0) LBL m bq blk0 a HP (LibRepP.pay_arena_sub _ _ Hbq)
                   ltac:(eapply bmap_In; exact Hblk0) R0 ltac:(clear - Rr Ebq Sbq; lia)).
      - exists hb. split; [exact INhbL| clear - HBS; lia].
      - exact (P_infpush_lib.head_ranges_apart20 _ _ _ _ _ (lux_trep LXB) HIN10). }
    cbv beta. intros ms11 PO11. rewrite EGH in PO11. cbv beta iota zeta in PO11.
    destruct PO11 as [RC11 PO11]. unfold ZiStmt2DU.zi_pure_postP in PO11.
    destruct PO11 as (u0 & u1 & u2 & aa1 & aa2 & aa3 & aa4 & aa5 & aa6 & aa7 & u3 & u4 & u5 & u6 & fc11 & m11 & errv11
                      & -> & FRM11 & HP11 & ERR11 & AUX11 & MI11 & ST11 & PR11 & SREP11 & HREP11).
    rewrite !unsigned_lit in ST11, PR11 by (clear - ALO CE AL AH AAB AB47; lia).
    (* ==== the model: hd_put hid g (the record it holds: the table is unchanged) ; hstore slot K_INF (ZO_inf z ist') hn ==== *)
    assert (HPID : zt_set_heads t2 (hd_update (zt_heads t2) hid g) = t2).
    { change (zt_heads t2) with (zt_heads tN). rewrite <- HLK. rewrite hd_update_lookup_idIH by exact HINH.
      change (zt_heads tN) with (zt_heads t2). apply zt_set_heads_idIH. }
    rewrite HPID.
    set (e' := {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}).
    set (d11 := sd_h (sd_t d t2) (set_nthN slot (d_h d) e')).
    (* ---- the table facts of the re-file ---- *)
    assert (IBV : In hid (map fst (zt_ibufs t2))) by exact (ib_update_has_keyIH (zt_ibufs tN) hid bb).
    assert (PUT : ZtLawsU.put_sync t2 hid g = t2)
      by exact (put_sync_idIH t2 hid g HINH IBV HLK (ib_lookup_update_sameIH (zt_ibufs tN) hid bb)).
    (* the record fits its caps: the cap is each present buffer's length, and (   ) a present buffer has 0 < its cap *)
    assert (HFIT : ZiHdKept.hfit g)
      by exact (conj (bfit_ofIH eo emx EMX PE0) (conj (bfit_ofIH no nmx ENX PN0) (bfit_ofIH co cmx ECX PC0))).
    assert (HIDNZ : (hid =? 0) = false) by (apply Z.eqb_neq; clear - HIDP; lia).
    pose proof (lux_slot_ok srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn (N.to_nat slot) LXB SLT') as OK10.
    unfold zt_slot_ok in OK10. rewrite NTH10 in OK10. cbn [h_p] in OK10. destruct OK10 as (HD0 & CAR0 & CARQ0 & CARW0).
    assert (ZOK : zt_slot_ok (if hid =? 0 then d_t d10 else ZtLawsU.put_sync (d_t d10) hid g) e').
    { rewrite HIDNZ. change (d_t d10) with t2. rewrite PUT. unfold zt_slot_ok. subst e'. cbn [h_p].
      split; [| split; [exact (InflateCarrier.car_getheader _ _ _ _ _ _ EGH CAR0)| split;
             [exact (ZtKeepQ.igetheader_carq _ _ _ _ _ _ EGH CARQ0)| exact (ZtKeepQ.igetheader_carw _ _ _ _ _ _ EGH CARW0)]]].
      destruct EIST as [(-> & _)|(-> & _)]; [exact HD0|].
      right. change (is_head (iset_head ist hid)) with hid. split; [exact IBV|].
      change (hd_lookup (zt_heads t2) hid) with (hd_lookup (zt_heads tN) hid). rewrite HLK. exact HFIT. }
    assert (HDX : hid <> 0 -> In hid (map fst (zt_heads (d_t d10))) /\ (zt_ihdr (d_t d10) = hid -> In hid (map fst (zt_ibufs (d_t d10))))
                    /\ ZtLawsU.bufs_kept (hd_lookup (zt_heads (d_t d10)) hid) g /\ ZtRepU.head_rep m11 (pre ++ LA0) HAn (hid, g)).
    { intros _. split; [exact HINH|]. split; [intros _; exact IBV|].
      split; [change (hd_lookup (zt_heads (d_t d10)) hid) with (hd_lookup (zt_heads tN) hid); rewrite HLK; apply bufs_kept_reflIH|].
      exact (ZtHrepU.head_rep_of_hrep _ _ _ _ _ _ _ HR10 HREP11 (ZtHrepU.bufs_kept_refl _ _ eq_refl eq_refl eq_refl)). }
    assert (PERM : Permutation (map fst (@nil (N * (bptr * Z))) ++ obj_blks (h_p (nth (N.to_nat slot) (d_h d10) h_empty))) (obj_blks (h_p e'))).
    { rewrite NTH10. subst e'. cbn [map app h_p obj_blks].
      destruct EIST as [(-> & _)|(-> & _)]; apply Permutation_refl. }
    assert (IAP : ZtLawsU.ihdr_apart (pre ++ LA0)).
    { intros a (bq & Hbq & Rbq) Hi. apply lib_arena_sub in Hbq.
      apply (rheap_not_statics st _ m bq a HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hbq) Rbq).
      unfold ihdr_range, PDSL_STATICS in *. clear - Hi. lia. }
    (* ---- what the call kept (its footprint: the stream's blocks and the record's ranges) ---- *)
    set (XL := fun a => X_state L10 ist a \/ ZtHrepU.hfp HAn hid g a).
    assert (XDOM : libdom (pre ++ LA0) LBL XL).
    { intros a [(b0 & blk0 & Hb0 & Hblk0 & R0)|(r & Hr & Rr)].
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
      - right. destruct (P_infpush_lib.head_ranges_arena20 _ _ _ _ _ _ HR10 Hr) as (bq & Hbq & Ebq & Sbq).
        exists bq. split; [exact (LibRepP.pay_arena_sub _ _ Hbq)| clear - Rr Ebq Sbq; lia]. }
    assert (PRw : rpres (ac_lb F ++ (pre ++ LA0) ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m11).
    { eapply rpres_weaken; [exact PR11| lia| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40)
                   \/ (ZtRepU.tfp (d_t d10) (pre ++ LA0) HAn a /\ (hid <> 0 -> forall r, In r (ZtRepU.head_ranges HAn (hid, g)) -> ~ (fst r <= a < fst r + snd r)))
                   \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp (bmap (d_blocks d10) LBL) (nth j (pws c) 0) (nth j (d_h d10) h_empty) a) ->
                 m11 (wa a) = m (wa a)).
    { intros a Ha.
      assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
      destruct J0 as (j0 & Hj0 & NE0).
      assert (XFP : forall a0, X_state L10 ist a0 -> fp_blks L10 (obj_blks (h_p (nth (N.to_nat slot) (d_h d10) h_empty))) a0).
      { intros a0 Xa. rewrite NTH10. cbn [h_p obj_blks]. exact Xa. }
      assert (NX : ~ XL a).
      { intros [Xs|Xh].
        - pose proof (XFP a Xs) as Fb.
          destruct Ha as [Ha|[(Ha & _)|(j & Hj & NE & FPj)]].
          + destruct (lux_apart_blks srep_def srep_inf trep tfp TFP m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) j0 a
                        LXB HP ND10 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & NS & _).
            apply NS. lia.
          + destruct (lux_apart_blks srep_def srep_inf trep tfp TFP m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) j0 a
                        LXB HP ND10 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & _ & NT).
            exact (NT Ha).
          + destruct (lux_apart_blks srep_def srep_inf trep tfp TFP m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) j a
                        LXB HP ND10 SLT' Hj (not_eq_sym NE) Fb) as (NJ & _ & _).
            exact (NJ FPj).
        - destruct Ha as [Ha|[(Ha & NHR)|(j & Hj & NE & FPj)]].
          + destruct Xh as (r0 & Hr0 & Rr0).
            destruct (P_infpush_lib.head_ranges_arena20 _ _ _ _ _ _ HR10 Hr0) as (bq & Hbq & Ebq & Sbq).
            assert (Hbq3 : In bq (ac_lb F ++ (pre ++ LA0) ++ LBL))
              by (apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ Hbq)).
            pose proof (rheap_not_statics st _ m bq a HP Hbq3 ltac:(clear - Rr0 Ebq Sbq; lia)) as NS. lia.
          + destruct Xh as (r1 & Hr1 & Rr1). exact (NHR ltac:(clear - HIDP; lia) r1 Hr1 Rr1).
          + exact (P_infpush_lib.slot_not_tfp20 srep_def srep_inf TFP m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) j a LXB HP ND10 Hj FPj
                     (ZtHrepU.hfp_tfp _ _ _ _ _ _ HIN10 Xh)). }
      destruct Ha as [Ha|[(Ha & _)|(j & Hj & NE & FPj)]].
      - apply (pl_img (ac_lo F) (ac_sp F) XL st (ac_lb F) (pre ++ LA0) LBL m m11 HP XDOM CE LOSP PRw); unfold PDSL_STATICS in Ha;
          unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - destruct (TFP _ _ _ _ _ (lux_trep LXB) Ha) as [IH|(b0 & Hb0 & R0)].
        + unfold ihdr_range, PDSL_STATICS in IH.
          apply (pl_img (ac_lo F) (ac_sp F) XL st (ac_lb F) (pre ++ LA0) LBL m m11 HP XDOM CE LOSP PRw);
            unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
        + assert (Hb0L : In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR11; [clear - R0 R1 R4 AH AL; lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
      - destruct (P_infpush_lib.slot_fp_domP srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn j a LXB Hj FPj)
          as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
        + assert (Hb0L : In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR11; [clear - R0 R1 R4 AH AL; lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
        + assert (Hb0L : In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR11; [clear - R0 R1 R4 AH AL; lia| right; right; exists b0; split; [exact Hb0L| clear - R0; lia]| exact NX]. }
    assert (SR11 : slot_rep srep_def srep_inf m11 (bmap ([] ++ d_blocks d10) ([] ++ LBL)) HAn (pre ++ LA0) pv e').
    { unfold slot_rep. subst e'. cbn [h_kind h_p h_n kind_of hpP app]. split; [reflexivity|]. split; [exact PVP|].
      split; [exists sblk; split; [exact INsblk| split; [exact EPV| exact SBSZ]]| exact SREP11]. }
    assert (APN : lib_payload (h_p e') = true -> forall a, fp_strm pv a -> ZtRepU.tfp (d_t d10) (pre ++ LA0) HAn a -> False).
    { intros _ a FS TF.
      exact (proj1 (proj2 (lux_apart_strm srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) a
                             LXB HP ND10 SLT' ltac:(rewrite NTH10; reflexivity) FS)) TF). }
    assert (NWD : h_p e' <> None -> forall j, (j < 16)%nat -> j <> N.to_nat slot -> h_p (nth j (d_h d10) h_empty) <> None -> nth j (pws c) 0 <> pv).
    { intros _ j Hj NE Oj.
      exact (lux_words_same srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn (N.to_nat slot) LXB SLT'
               ltac:(rewrite NTH10; discriminate) j Hj NE Oj). }
    (* ---- the library at m11: the slot re-filed, the record re-represented (P_infpush_lib.lu_replace_hd) ---- *)
    assert (LXR : LIBX m11 d11 (pws c) (pre ++ LA0) LBL HAn).
    { pose proof (P_infpush_lib.lu_replace_hd srep_def srep_inf srep_def_frame srep_inf_frame srep_def_map srep_inf_map TRF
                    ZtSyncU.trep_head_put_sync_ok m m11 d10 (pws c) (pre ++ LA0) LBL HAn (N.to_nat slot) e' pv [] [] hid g LXB SLT' IAP HDX I
                    ltac:(intros b0 x Hb; destruct Hb) PERM AG SR11 APN NWD (fun _ => conj IBV HFIT) ZOK ltac:(LibRepP.btn) I) as LS.
      replace (if hid =? 0 then d_t d10 else ZtLawsU.put_sync (d_t d10) hid g) with (d_t d10) in LS
        by (rewrite HIDNZ; change (d_t d10) with t2; rewrite PUT; reflexivity).
      rewrite sd_t_idIH in LS. cbn [app] in LS.
      assert (LPS : length (pws c) = 16%nat) by (exact (lux_ps16 LXB)).
      rewrite (set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (apply nth_error_nth'; rewrite LPS; exact SLT').
      eapply P_infpush_lib.librepPx_ext; [| | | exact LS].
      - subst d11 d10. cbn [d_h sd_h sd_blocks sd_t]. rewrite set_nthN_set_nth. reflexivity.
      - reflexivity.
      - reflexivity. }
    (* ---- the new D-state keeps the invariants ---- *)
    assert (DI11 : dinv d11).
    { exact (hstore_dinv (sd_t d t2) slot K_INF (ZO_inf z ist') hn (P_infpush_lib.dinv_sd_t20 d t2 DIT) eq_refl
               ltac:(unfold K_INF; lia) HNR). }
    assert (REL11 : vm_rel hpP (ac_pay F) (ac_cfg F) d11 c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d11. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply P_infpush_lib.hs_rel_sameS; [exact HSR| rewrite (vw_h_len _ WF); exact SLT'| exact NTH| reflexivity| reflexivity| intros pv0 Hp; exact Hp]. }
    (* ---- V and the constant bands at m11 (inflateGetHeader writes the heap only) ---- *)
    assert (V11 : VAT psegs m11 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR11| exact V| left; unfold P_V_OFF; lia|].
      intros a Ha Xa. destruct (xl_heap XL st (ac_lb F) (pre ++ LA0) LBL m HP XDOM a Xa) as [X1 X2].
      rewrite vcells_size in Ha. unfold VSIZE, P_V_OFF in Ha. clear - Ha X1 CE ALO. lia. }
    assert (BAND11 : PCONSTS_any F m11).
    { eapply pconsts_rpresO; [exact BAND| exact PR11| unfold P_BANDC_OFF; lia| | |].
      - intros a Ha Xa. destruct (xl_heap XL st (ac_lb F) (pre ++ LA0) LBL m HP XDOM a Xa) as [X1 X2]. unfold P_BANDC_OFF in Ha. clear - Ha X1 CE ALO. lia.
      - intros a Ha Xa. destruct (xl_heap XL st (ac_lb F) (pre ++ LA0) LBL m HP XDOM a Xa) as [X1 X2]. unfold P_BAND_OFF in Ha. clear - Ha X1 CE ALO. lia.
      - intros a Ha Xa. destruct (xl_heap XL st (ac_lb F) (pre ++ LA0) LBL m HP XDOM a Xa) as [X1 X2]. unfold P_BANDB_OFF in Ha. clear - Ha X1 CE ALO. lia. }
    (* ==== THE CLOSE, m -> m11, in one step (PA_supd.minvc_close_supd over PINX; its state of before carries the new table) ==== *)
    assert (MC11 : MemInvPc (PINX (pre ++ LA0) LBL HAn) hpP F d11 st m11 c).
    { eapply (minvc_close_supd (PINX (pre ++ LA0) LBL HAn) hpP F (sd_t d t2) d11 st m m11 XL c c (pre ++ LA0) LBL errv11);
        [ exact V | exact REL | exact (di_wf _ (P_infpush_lib.dinv_sd_t20 d t2 DIT)) | exact CH | exact SCR | exact HP | exact ALLOCINJ | exact PAY | exact CFG
        | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact AOK | exact PRw | exact XDOM | exact MI11 | exact ST11 | exact HP11 | exact ERR11 | exact AUX11
        | exact (conj eq_refl (conj eq_refl LXR)) | exact V11 | exact REL11 | exact (di_wf _ DI11) | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity | exact BAND11 ]. }
    assert (PRM : presP F (winVP F) m m11) by exact (presP_supd F st (pre ++ LA0) LBL XL m m11 HP AOK PRw XDOM).
    (* ---- the record close's facts at the table t2 (11-15 l.1547-1575) ---- *)
    pose proof (hdr_ptrs_IH m (pre ++ LA0) HAn hid g (blk_addr hb + 16) pe pn pc HR10 HAhid HCELLS
                  (hbuf_ptr_rangeIH st (ac_lb F) pre LA0 LBL m _ _ _ HP HBE)
                  (hbuf_ptr_rangeIH st (ac_lb F) pre LA0 LBL m _ _ _ HP HBN)
                  (hbuf_ptr_rangeIH st (ac_lb F) pre LA0 LBL m _ _ _ HP HBC)) as (OPE & OPN & OPC).
    assert (HV : ZtRepU.hview (zt_set_ihdr t2 hid) hid = bb).
    { unfold ZtRepU.hview. change (zt_ibufs (zt_set_ihdr t2 hid)) with (ib_update (zt_ibufs tN) hid bb).
      change (zt_heads (zt_set_ihdr t2 hid)) with (zt_heads tN).
      rewrite ib_lookup_update_sameIH, HLK. subst bb. unfold ib_sync. cbn [ib_extra ib_name ib_comm].
      destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity. }
    (* ==== the site's post ==== *)
    apply evt_done.
    exists u0, u1, u2, aa1, aa2, aa3, aa4, aa5, aa6, aa7, u3, u4, u5, u6, fc11, m11, (PINX (pre ++ LA0) LBL HAn).
    split; [reflexivity|]. split; [exact FRM11|]. split; [exact RC11|].
    split; [exact (pinx_frame _ _ _)|]. split; [exact (pinx_vm _ _ _)|].
    split; [exact MC11|]. split; [exact DI11|].
    split; [intros m0 d0 ps0 LA' LBL' (_ & _ & LX0); exists HAn; exact LX0|].
    split; [| exact PRM].
    unfold igethdr_close_ok. cbn [d_t sd_h sd_t].
    apply (pinx_close_ok (pre ++ LA0) LBL HAn t2 hid (blk_addr hb + 16) pe pn pc).
    - clear - HIDP. lia.
    - exact HINH.
    - exact IBV.
    - exact HAhid.
    - rewrite HV. exact OPE.
    - rewrite HV. exact OPN.
    - rewrite HV. exact OPC.
    - change (zt_heads t2) with (zt_heads tN). rewrite HLK. reflexivity.
    - change (zt_heads t2) with (zt_heads tN). rewrite HLK. reflexivity.
    - change (zt_heads t2) with (zt_heads tN). rewrite HLK. reflexivity.
    - rewrite HV. intros l E. change (ib_extra bb) with eo in E. rewrite E in EMX. change (gzh_extra_max g) with emx. rewrite EMX. reflexivity.
    - rewrite HV. intros l E. change (ib_name bb) with no in E. rewrite E in ENX. change (gzh_name_max g) with nmx. rewrite ENX. reflexivity.
    - rewrite HV. intros l E. change (ib_comm bb) with co in E. rewrite E in ECX. change (gzh_comm_max g) with cmx. rewrite ECX. reflexivity.
  Qed.
End IgethdrSiteProof.
