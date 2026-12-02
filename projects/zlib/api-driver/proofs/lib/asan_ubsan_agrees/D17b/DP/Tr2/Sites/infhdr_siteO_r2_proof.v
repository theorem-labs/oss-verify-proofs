(*                             (        R3, R7,    ,    ,    ,    ,     b,    ;                           ,              's word
         , for       ): the PROOF of the site                                 r2 (        ; r1 =         's          after
   the     's                the struct's padding bytes are inflateGetHeader's; r2 = RULING      a present header buffer has
   a positive maximum, which HFIT below needs) at the concrete representation
   LibRepP.librepP srep_def srep_inf ZtRepP.trep ZtRepP.tfp / hpP. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.
   infhdr_siteO_r2_proof.
   ROUTE: the 11-15 arm 18 top, w2 D17b/DP/Sp/P_infhdrO.v l.1084-1452 (hd_new, ib_put, the call, hd_put + hstore, the re-file,
   the close) and l.1547-1577 (the ihdr record at the pinned map), over the r2 vocabulary:
   - the pinned relation at [b] moved to [d] (                  ), as          's twin dsethdr_siteO_r2_proof;
   - HDNEW = Tr2/Sp/A_hdnewO.hd_new_siteO (         ), IBPUT / SETIHDR = Tr2/Sp/A_ihdrO (         ), the re-file
     Tr2/Sp/P_infpush_lib.lu_replace_hd (         ; 11-15 P_infpushO) under TREP_HEAD_PUT_SYNC = Tr2/Sp/ZtSyncP.
     trep_head_put_sync_ok (           ), the trep laws Tr2/Sp/ZtRepLawsP / ZtLawsPfP (           );
   - the call: ZI_GH, the contract, a PREMISE (    b);
   - the close: Tr2/Sp/PA_supd.minvc_close_supd into P := PINX (the relation pinned to the lists and the header map,
     11-15 l.474-493), whose ihdr-record law is SETIHDR at that map.
   SECTION HYPOTHESES: the srep laws srep_def_frame, srep_inf_frame, srep_def_map, srep_inf_map (11-15 Arm18O l.348-355),
   srep_def_HA, srep_inf_HA (A_hdnewO's), and ZI_GH : ZiStmt2DP.inflateGetHeader_stmtP srep_inf ZtHrepP.hrep ZtHrepP.hfp
   (11-15 l.370). Local pure lemmas (   ) name their 11-15 source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateCarrier GzHeader.
Import -(notations) ZIface DeflateState InflateState InflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_minv PA_supd PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZtLawsP ZtLawsPfP ZtRepLawsP ZtHrepP ZtSyncP ZiStmtDP ZiStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require A_ihdrO A_hdnewO P_infpush_lib PA_refileOG PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2 note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import infhdr_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** local pure lemmas (RULING    )                                     *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/P_infhdrO.v:117-149 *)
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
Lemma bufs_kept_reflIH : forall g, ZtLawsP.bufs_kept g g.
Proof.
  intros g. unfold ZtLawsP.bufs_kept, ZtLawsP.buf_kept.
  destruct (gzh_extra g) as [l1|], (gzh_name g) as [l2|], (gzh_comment g) as [l3|]; repeat split; eauto.
Qed.
Lemma zt_set_heads_idIH : forall t, zt_set_heads t (zt_heads t) = t.
Proof. intros []. reflexivity. Qed.
Lemma sd_t_idIH : forall d : DS, sd_t d (d_t d) = d.
Proof. intros []. reflexivity. Qed.
(** 11-15 P_infhdrO.v:151: ZtLawsP.put_sync of the record a view already shows: the table itself *)
Lemma put_sync_idIH : forall t id g, In id (map fst (zt_heads t)) -> In id (map fst (zt_ibufs t)) -> hd_lookup (zt_heads t) id = g ->
  ib_lookup (zt_ibufs t) id = {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |} ->
  ZtLawsP.put_sync t id g = t.
Proof.
  intros t id g H1 H2 E1 E2. unfold ZtLawsP.put_sync. cbn [zt_ibufs zt_set_heads].
  rewrite E2.
  replace (ib_sync {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |} g)
    with {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}
    by (unfold ib_sync; cbn [ib_extra ib_name ib_comm]; destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity).
  rewrite <- E2, ib_update_lookup_idIH by exact H2.
  rewrite <- E1, hd_update_lookup_idIH by exact H1.
  destruct t; reflexivity.
Qed.
Lemma rw_cells_addrIH : forall m A B cs, A = B -> rw_cells psegs m A cs -> rw_cells psegs m B cs.
Proof. intros m A B cs -> H. exact H. Qed.
(** 11-15 P_infhdrO.v:224: inflateGetHeader's model with done = 0 hands back the record; the state is the old one or names it *)
Lemma gethead_factsIH : forall ist hid h ist' rcv h', InflateApi2.inflateGetHeader_m ist hid h = (ist', rcv, h') -> gzh_done h = 0 ->
  h' = h /\ ((ist' = ist /\ rcv = Z_STREAM_ERROR) \/ (ist' = iset_head ist hid /\ rcv = Z_OK)).
Proof.
  intros ist hid h ist' rcv h' E D. unfold InflateApi2.inflateGetHeader_m in E.
  match type of E with (if ?b1 then _ else _) = _ => destruct b1 end; [injection E as <- <- <-; auto|].
  match type of E with (if ?b2 then _ else _) = _ => destruct b2 end; [injection E as <- <- <-; auto|].
  injection E as <- <- <-. split; [destruct h; cbn in D |- *; subst; reflexivity| right; auto].
Qed.
(** 11-15 P_infhdrO.v:288: the ihdr record's last word as the 4 pad bytes ihdr_rep reads *)
Lemma c4zero_cb4IH : forall m A (w1 w2 w3 w4 w5 w6 w7 : word),
  rw_cells psegs m A [C8 w1; C8 w2; C8 w3; C8 w4; C4 w5; C4 w6; C4 w7; C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m A [C8 w1; C8 w2; C8 w3; C8 w4; C4 w5; C4 w6; C4 w7; CB 4 (repeat (Z_to_bv 8 0) 4)].
Proof.
  intros m A w1 w2 w3 w4 w5 w6 w7 H. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite le4_zero. reflexivity.
Qed.
(** 11-15 P_infhdrO.v:215: a grant of [pre] is a lib_arena block of [pre ++ LA0] *)
Lemma lib_arena_preIH : forall (pre LA0 : list block) b, (3 <= length LA0)%nat -> In b pre -> In b (lib_arena (pre ++ LA0)).
Proof.
  intros pre LA0 b HL Hb. unfold lib_arena. rewrite length_app.
  replace (length pre + length LA0 - 3)%nat with (length pre + (length LA0 - 3))%nat by lia.
  rewrite firstn_app_2. apply in_or_app. left. exact Hb.
Qed.
(**          's dsethdr_siteO_r2_proof l.66-80 (11-15 A_hdnewO.v:59): ids of three parts of a list *)
Lemma nodup_app_disjIH {A} : forall (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND]. destruct H1 as [<-|H1].
  - apply NI. apply in_or_app. right. exact H2.
  - exact (IH l2 x ND H1 H2).
Qed.
Lemma nodup_mid_lastIH {A} : forall (l0 l1 l2 : list A) x, List.NoDup (l0 ++ l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l0 as [|a l0 IH]; intros l1 l2 x ND H1 H2; cbn [app] in ND.
  - exact (nodup_app_disjIH l1 l2 x ND H1 H2).
  - apply List.NoDup_cons_iff in ND. destruct ND as [_ ND]. exact (IH l1 l2 x ND H1 H2).
Qed.
(** mine: two memories holding the same cells at [A] agree on their bytes off the image (no ROM view there:
    DPImg.ref_seg_rom_none) *)
Lemma rw_cells_same_bytesIH : forall (m m' : mem) A cs, rw_cells psegs m A cs -> rw_cells psegs m' A cs ->
  forall a, A <= a < A + Z.of_nat (cells_size cs) -> 0 <= a < 2^64 -> (a + 1 <= AddrP.img_lo \/ AddrP.img_hi <= a) ->
  m' (wa a) = m (wa a).
Proof.
  intros m m' A cs [[WF (B0 & B1 & BB)] _] [[_ (B0' & B1' & BB')] _] a Ha HR HI.
  rewrite cells_bytes_length in BB, BB' by exact WF.
  pose proof (BB (Z.to_nat (a - A)) ltac:(lia)) as E. pose proof (BB' (Z.to_nat (a - A)) ltac:(lia)) as E'.
  unfold mrd in E, E'. replace (A + Z.of_nat (Z.to_nat (a - A))) with a in E, E' by lia.
  assert (U : bv_unsigned (wa a) + 1 <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned (wa a)) by (rewrite wa_unsigned by lia; exact HI).
  rewrite (ref_seg_rom_none (wa a) U) in E, E'.
  destruct (m (wa a)) as [x|]; destruct (m' (wa a)) as [y|]; congruence.
Qed.
(** mine: an optional buffer's word lies in [0, 2^64) (a payload of a heap block, or 0) *)
Lemma hbuf_rangeIH {rc : runConstT} : forall st LB m pre o b p, RHEAP st LB m -> (forall x, In x pre -> In x LB) ->
  hbufO m pre o b p -> 0 <= p < 2^64.
Proof.
  intros st LB m pre [l|] b p HP INC H; cbn in H; [| subst p; lia].
  destruct H as (Hb & -> & _). pose proof ATOP_hi as AH.
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INC b Hb)) as (R1 & R2 & R3 & R4 & R5). lia.
Qed.
(** 11-15 P_infhdrO.v:297 (hdr_ptrs_IH): the three buffer words a represented record files are the ones its struct holds *)
Lemma hdr_ptrsIH : forall m LA HA id g s pe pn pc,
  ZtRepP.head_rep m LA HA (id, g) -> HA id = Some s -> hdr_cellsO m s g pe pn pc ->
  0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
  ZtRepP.obuf_ptr HA (ZtRepP.hkey id 1) (gzh_extra g) pe /\ ZtRepP.obuf_ptr HA (ZtRepP.hkey id 2) (gzh_name g) pn
  /\ ZtRepP.obuf_ptr HA (ZtRepP.hkey id 3) (gzh_comment g) pc.
Proof.
  intros m LA HA id g s pe pn pc (_ & (s' & HAs & _ & GC) & OE & ON & OC) HAid HC PER PNR PCR.
  rewrite HAid in HAs. injection HAs as <-.
  destruct GC as (_ & _ & _ & ex & nm & cm & PE & PN & PC & _ & _ & _ & _ & CX & _ & _ & CN & _ & CC & _).
  destruct HC as (_ & _ & _ & _ & HX & _ & _ & HN & _ & HCm & _).
  assert (EQ : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> Z_to_bv 64 x = Z_to_bv 64 y -> x = y).
  { intros x y Hx Hy E. rewrite <- (unsigned_lit x Hx), <- (unsigned_lit y Hy), E. reflexivity. }
  assert (RG : forall key o p, ZtRepP.obuf_ptr HA key o p -> ZtRepP.obuf_cells m LA HA key o -> 0 <= p < 2^64).
  { intros key [l|] p P C; cbn in P, C; [| subst p; lia].
    destruct C as (q & Hq & _ & _ & Q0 & Q1 & _). rewrite P in Hq. injection Hq as <-. pose proof (Nat2Z.is_nonneg (length l)). lia. }
  pose proof (EQ _ _ (RG _ _ _ PE OE) PER (P_infpush_lib.rw_cells_C8_eq20 _ _ _ _ CX HX)) as ->.
  pose proof (EQ _ _ (RG _ _ _ PN ON) PNR (P_infpush_lib.rw_cells_C8_eq20 _ _ _ _ CN HN)) as ->.
  pose proof (EQ _ _ (RG _ _ _ PC OC) PCR (P_infpush_lib.rw_cells_C8_eq20 _ _ _ _ CC HCm)) as ->.
  exact (conj PE (conj PN PC)).
Qed.
(** mine: an [obuf_ptr] word is unique *)
Lemma obuf_ptr_uniqIH : forall HA key o p q, ZtRepP.obuf_ptr HA key o p -> ZtRepP.obuf_ptr HA key o q -> p = q.
Proof. intros HA key [l|] p q P Q; cbn in P, Q; [rewrite P in Q; injection Q as ->; reflexivity| subst; reflexivity]. Qed.
(** mine: the struct's fields at [m'] from [hrep], the buffer words being the ones filed *)
Lemma hdr_cells_of_hrepIH : forall m HA id g s pe pn pc, ZtHrepP.hrep m HA id g -> HA id = Some s ->
  ZtRepP.obuf_ptr HA (ZtRepP.hkey id 1) (gzh_extra g) pe -> ZtRepP.obuf_ptr HA (ZtRepP.hkey id 2) (gzh_name g) pn ->
  ZtRepP.obuf_ptr HA (ZtRepP.hkey id 3) (gzh_comment g) pc -> hdr_cellsO m s g pe pn pc.
Proof.
  intros m HA id g s pe pn pc (_ & (s' & HAs & GC) & _) HAid OPE OPN OPC.
  rewrite HAid in HAs. injection HAs as <-.
  destruct GC as (_ & _ & _ & ex & nm & cm & PE & PN & PC & C1 & C2 & C3 & C4 & CX & C6 & C7 & CN & C9 & CC & C11 & C12 & C13 & _).
  pose proof (obuf_ptr_uniqIH _ _ _ _ _ OPE PE) as E1. pose proof (obuf_ptr_uniqIH _ _ _ _ _ OPN PN) as E2.
  pose proof (obuf_ptr_uniqIH _ _ _ _ _ OPC PC) as E3. subst ex nm cm.
  exact (conj C1 (conj C2 (conj C3 (conj C4 (conj CX (conj C6 (conj C7 (conj CN (conj C9 (conj CC (conj C11 (conj C12 C13)))))))))))).
Qed.
(** mine: a buffer whose bytes [hrep] pins at m' and [hbufO] pins at m: the same bytes *)
Lemma buf_sameIH : forall (m m' : mem) HA key l p, HA key = Some p ->
  rw_cells psegs m p [CB (length l) (map (fun v => Z_to_bv 8 v) l)] -> ZtHrepP.obuf_cells0 m' HA key (Some l) ->
  forall a, p <= a < p + Z.of_nat (length l) -> 0 <= a < 2^64 -> (a + 1 <= AddrP.img_lo \/ AddrP.img_hi <= a) ->
  m' (wa a) = m (wa a).
Proof.
  intros m m' HA key l p HK R (q & Hq & R' & _) a Ha HR HI. rewrite HK in Hq. injection Hq as <-.
  apply (rw_cells_same_bytesIH m m' p [CB (length l) (map (fun v => Z_to_bv 8 v) l)] R R'); [cbn [cells_size csize]; lia| exact HR| exact HI].
Qed.
(** mine: a buffer address range, decidably *)
Definition inbufIH (o : option (list Z)) (p a : Z) : Prop := match o with Some l => p <= a < p + Z.of_nat (length l) | None => False end.
Lemma inbuf_decIH : forall o p a, inbufIH o p a \/ ~ inbufIH o p a.
Proof. intros [l|] p a; cbn; [lia| right; intros []]. Qed.
(** mine: a buffer of [pre] keeps its bytes across a call whose post re-represents it (hrep's obuf_cells0) *)
Lemma buf_keptIH : forall (m m' : mem) pre HA key o b p a, ZtRepP.obuf_ptr HA key o p -> hbufO m pre o b p ->
  ZtHrepP.obuf_cells0 m' HA key o -> inbufIH o p a -> 0 <= a < 2^64 -> (a + 1 <= AddrP.img_lo \/ AddrP.img_hi <= a) ->
  m' (wa a) = m (wa a).
Proof.
  intros m m' pre HA key [l|] b p a P H C I HR HI; cbn [ZtRepP.obuf_ptr hbufO inbufIH] in P, H, I; [| destruct I].
  destruct H as (_ & _ & _ & R & _). exact (buf_sameIH m m' HA key l p P R C a I HR HI).
Qed.
(** mine: a header footprint address is in the struct or in one of the buffers *)
Lemma hfp_casesIH : forall HA id g s pe pn pc a, HA id = Some s ->
  ZtRepP.obuf_ptr HA (ZtRepP.hkey id 1) (gzh_extra g) pe -> ZtRepP.obuf_ptr HA (ZtRepP.hkey id 2) (gzh_name g) pn ->
  ZtRepP.obuf_ptr HA (ZtRepP.hkey id 3) (gzh_comment g) pc -> ZtHrepP.hfp HA id g a ->
  (s <= a < s + 80) \/ inbufIH (gzh_extra g) pe a \/ inbufIH (gzh_name g) pn a \/ inbufIH (gzh_comment g) pc a.
Proof.
  intros HA id g s pe pn pc a HAs OPE OPN OPC (r & Hr & Ra). unfold ZtRepP.head_ranges in Hr. rewrite HAs in Hr.
  assert (OB : forall key o p, ZtRepP.obuf_ptr HA key o p -> In r (ZtRepP.obuf_range HA key o) -> inbufIH o p a).
  { intros key [l|] p P Hin; [| cbn in Hin; destruct Hin]. cbn in P. unfold ZtRepP.obuf_range in Hin. rewrite P in Hin.
    destruct Hin as [<-|[]]. cbn [fst snd] in Ra. cbn. exact Ra. }
  apply in_app_or in Hr. destruct Hr as [[<-|[]]|Hr].
  - left. cbn [fst snd] in Ra. change (Z.of_N SIZEOF_gz_header) with 80 in Ra. exact Ra.
  - apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [right; left; exact (OB _ _ _ OPE Hr)|].
    apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [right; right; left; exact (OB _ _ _ OPN Hr)| right; right; right; exact (OB _ _ _ OPC Hr)].
Qed.

Section InfhdrSiteProof.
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
  (** the contract (RULING     b) *)
  Hypothesis ZI_GH : ZiStmt2DP.inflateGetHeader_stmtP srep_inf ZtHrepP.hrep ZtHrepP.hfp.
  #[local] Notation trep := ZtRepP.trep (only parsing).
  #[local] Notation tfp := ZtRepP.tfp (only parsing).
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  (** the trep laws, proved for ZtRepP.trep (           's ports) *)
  Let TRF := ZtRepLawsP.trep_frame_ok.
  Let TRFP := ZtRepLawsP.trep_fp_ok.
  Let HPS := ZtSyncP.trep_head_put_sync_ok.

  (** 11-15 P_infhdrO.v:474-493: the relation pinned to the lists and the header map *)
  Definition PINX (LAp LBLp : list block) (HAp : Z -> option Z) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
    LA = LAp /\ LBL = LBLp /\ LIBX m d ps LA LBL HAp.
  Lemma pinx_frame : forall LAp LBLp HAp, LR_FRAME_law (PINX LAp LBLp HAp).
  Proof.
    intros LAp LBLp HAp m m' d ps LA LBL (E1 & E2 & LX) AG _.
    split; [exact E1| split; [exact E2| exact (lrx_frame srep_def srep_inf trep srep_def_frame srep_inf_frame tfp TRF TRFP m m' d ps LA LBL HAp LX AG)]].
  Qed.
  Lemma pinx_vm : forall LAp LBLp HAp, LR_VM_law (PINX LAp LBLp HAp).
  Proof.
    intros LAp LBLp HAp m d d' ps LA LBL (E1 & E2 & LX) EH ET EB _.
    split; [exact E1| split; [exact E2| exact (lrx_vm srep_def srep_inf trep tfp m d d' ps LA LBL HAp LX EH ET EB)]].
  Qed.
  Lemma pinx_lib : forall LAp LBLp HAp m d ps LA LBL, PINX LAp LBLp HAp m d ps LA LBL -> LIB m d ps LA LBL.
  Proof. intros LAp LBLp HAp m d ps LA LBL (_ & _ & LX). exists HAp. exact LX. Qed.

  Theorem infhdr_siteO_r2_proof : infhdr_siteO_r2_stmt LIB hpP.
  Proof.
    unfold infhdr_siteO_r2_stmt.
    intros F d b st m c LA0 pre LBL errv g hb eb nb cb pe pn pcm slot z ist hn
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK V REL WF BAND CH SCR HP EAR EH ET EB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX DIT
           SLT NTH INhb HBS HCELLS HFITS HDONE MXE MXN MXC HBE HBN HBC DE DN DC X1E FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (LOSP : ac_lo F <= ac_sp F) by lia.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (H16 : length (d_h d) = 16%nat) by exact (vw_h_len _ (di_wf _ DIT)).
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    assert (PREIN : forall x, In x pre -> In x (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (intros x Hx; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hx).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (PREIN hb INhb)) as (RH1 & RH2 & RH3 & RH4 & RH5).
    pose proof (hbuf_rangeIH st _ m pre _ eb pe HP PREIN HBE) as PER.
    pose proof (hbuf_rangeIH st _ m pre _ nb pn HP PREIN HBN) as PNR.
    pose proof (hbuf_rangeIH st _ m pre _ cb pcm HP PREIN HBC) as PCR.
    (* ---- the pin opened: the relation held at [b] stands at [d] (the same slots, table and blocks) ---- *)
    destruct LR as [HA0 LRXb].
    assert (LRX0 : LIBX m d (pws c) LA0 LBL HA0) by (eapply lrx_vm; [exact LRXb| exact EH| exact ET| exact EB]).
    (* ==== hd_new g: the header-node site (Tr2/Sp/A_hdnewO.hd_new_siteO,          ) ==== *)
    assert (HDNEW : A_hdnewO_stmt.hd_new_site_stmtO srep_def srep_inf trep tfp).
    { eapply A_hdnewO.hd_new_siteO; first [eassumption| exact ZtLawsPfP.trep_new_head_ok| exact ZtRepLawsP.trep_frame_ok]. }
    pose proof (HDNEW F st m d (pws c) LA0 LBL pre HA0 g hb eb nb cb pe pn pcm LRX0 HP INhb HBS HCELLS HFITS HBE HBN HBC DE DN DC) as HN.
    cbv zeta in HN. destruct HN as (HAn & HAH & HIDP & LXN & HINH & HLK & HNIB).
    unfold infhdr_postO, infhdr_d, infhdr_rc, infhdr_call, infhdr_hid, infhdr_t2, infhdr_view, P_INFLATEGETHEADER_r2.
    cbv zeta.
    change (fst (zt_new_head (d_t d) g)) with (zt_next_hid (d_t d)).
    set (hid := zt_next_hid (d_t d)) in *.
    assert (EHID : hid = zt_next_hid (d_t d)) by reflexivity.
    set (tN := snd (zt_new_head (d_t d) g)) in *.
    (* ==== ib_put hid (g's three buffers): Tr2/Sp/A_ihdrO.ib_put_site_ok ==== *)
    pose proof (lux_ztinv srep_def srep_inf trep tfp _ _ _ _ _ _ LRX0) as (ZF & ZIB & ZDN & ZIHd & ZIV & _).
    assert (IHNE : zt_ihdr (d_t (sd_t d tN)) <> hid).
    { change (zt_ihdr (d_t (sd_t d tN))) with (zt_ihdr (d_t d)). intros E.
      destruct (Z.eq_dec (zt_ihdr (d_t d)) 0) as [Z0|NZ]; [clear - E Z0 HIDP; lia|].
      apply HNIB. rewrite <- E. change (zt_ibufs tN) with (zt_ibufs (d_t d)). exact (ZIV NZ). }
    assert (NODEF : forall e z0 ds, In e (d_h (sd_t d tN)) -> h_p e = Some (ZO_def z0 ds) -> ds_gzhead ds <> hid).
    { intros e z0 ds He Hp E. change (d_h (sd_t d tN)) with (d_h d) in He.
      destruct (ZDN e z0 ds He Hp) as [G0|[Gin _]]; [clear - E G0 HIDP; lia|].
      destruct ZF as [ZF1 _]. rewrite Forall_forall in ZF1. apply in_map_iff in Gin. destruct Gin as ([i g0] & Ei & Hig).
      pose proof (ZF1 _ Hig) as R. cbn [fst] in Ei, R. clear - E Ei R EHID. lia. }
    set (bb := {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}) in *.
    set (t2 := zt_set_ibufs tN (ib_update (zt_ibufs tN) hid bb)) in *.
    set (d10 := sd_t (sd_t d tN) t2).
    assert (LXB : LIBX m d10 (pws c) (pre ++ LA0) LBL HAn).
    { apply (A_ihdrO.ib_put_site_ok srep_def srep_inf m (sd_t d tN) (pws c) (pre ++ LA0) LBL HAn hid bb LXN HINH HNIB IHNE NODEF);
        change (zt_heads (d_t (sd_t d tN))) with (zt_heads tN); rewrite HLK; reflexivity. }
    (* ---- the stream's slot at d10 ---- *)
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL : nth (N.to_nat slot) (pws c) 0 = pv) by (unfold pv; rewrite nthN_nth; reflexivity).
    assert (NTH10 : nth (N.to_nat slot) (d_h d10) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |}) by exact NTHn.
    pose proof (lux_slot_rep LXB (N.to_nat slot) SLT') as SR10. unfold slot_rep in SR10.
    rewrite NTH10, PWSL in SR10. cbn [h_kind h_p kind_of] in SR10.
    destruct SR10 as (_ & PVP & (sblk & INsblk & EPV & SBSZ) & SREP10).
    assert (INsblkL : In sblk (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (QB1 & QB2 & QB3 & QB4 & QB5).
    assert (ND10 : List.NoDup (map fst (d_blocks d10))) by exact (proj2 (di_ids _ DIT)).
    set (L10 := bmap (d_blocks d10) LBL) in *.
    (* ---- the header record as the call reads it ---- *)
    assert (HIN10 : In (hid, g) (zt_heads (d_t d10))).
    { change (zt_heads (d_t d10)) with (zt_heads tN). rewrite <- HLK. exact (P_infpush_lib.hd_lookup_In20 _ _ HINH). }
    assert (HR10 : ZtRepP.head_rep m (pre ++ LA0) HAn (hid, g)).
    { pose proof (P_infpush_lib.head_rep_lookup20 m (d_t d10) (pre ++ LA0) HAn hid (lux_trep LXB) HINH) as X.
      change (zt_heads (d_t d10)) with (zt_heads tN) in X. rewrite HLK in X. exact X. }
    destruct (hdr_ptrsIH m (pre ++ LA0) HAn hid g (blk_addr hb + 16) pe pn pcm HR10 HAH HCELLS PER PNR PCR) as (OPE & OPN & OPC).
    (* ==== the model's pure call, then the machine's (ZiStmt2DP.inflateGetHeader_stmtP at sp = SPF;     b) ==== *)
    destruct (InflateApi2.inflateGetHeader_m ist hid g) as [[ist' rcv] h'] eqn:EGH.
    destruct (gethead_factsIH _ _ _ _ _ _ EGH HDONE) as [-> EIST].
    unfold wz.
    eapply evt_cut.
    { eapply (ZI_GH st (ac_lb F ++ (pre ++ LA0) ++ LBL) L10 HAn m FR fc errv) with (lo := ac_lo F) (ab := ac_ab F)
        (hp := blk_addr hb + 16) (hid := hid) (z := z) (ist := ist) (h := g).
      - unfold ZiStmtDP.zi_pure_pre. rewrite !(unsigned_lit (ac_sp F)) by (clear - CE ALO AAB AB47 AL; lia).
        split; [exact SREP10|]. split; [exact HP|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|]. split; [exact ST|].
        split; [exact CE|]. split; [unfold ZiStmtDP.ZI_STACK_P; clear - ALO; lia|]. split; [clear - AAB; lia|]. split; [exact AB47|].
        split; [clear - A16; Z.div_mod_to_equations; lia|]. split; [reflexivity|]. split; [exact X1E|]. split; [exact FRM|].
        split; [exact (proj1 PVP)|]. split; [rewrite EPV; clear - QB2; Z.div_mod_to_equations; lia|].
        split; [right; right; exists sblk; split; [exact INsblkL| rewrite EPV; change ZiStmtDP.ZSTRM_SIZE' with 112;
                change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ; clear - SBSZ; lia]|].
        intros b0 blk Hb0 Hblk. apply in_or_app. right. apply in_or_app. right. eapply bmap_In. exact Hblk.
      - clear - HIDP. lia.
      - exact HAH.
      - clear - RH1 RH4 HBS AH. lia.
      - exact (ZtHrepP.hrep_of_head_rep _ _ _ _ _ HR10).
      - intros a (r & Hr & Rr).
        destruct (P_infpush_lib.head_ranges_arena20 _ _ _ _ _ _ HR10 Hr) as (bq & Hbq & Ebq & Sbq).
        split.
        + intros Fs.
          refine (proj1 (proj2 (lux_apart_strm srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) a
                                  LXB HP ND10 SLT' ltac:(rewrite NTH10; reflexivity) ltac:(rewrite PWSL; exact Fs)))
                    (P_infpush_lib.head_ranges_tfp20 _ _ _ _ _ _ HIN10 Hr Rr)).
        + intros (b0 & blk0 & Hb0 & Hblk0 & R0).
          exact (P_infpush_lib.arena_lbl_apart20 st (ac_lb F) (pre ++ LA0) LBL m bq blk0 a HP (LibRepP.pay_arena_sub _ _ Hbq)
                   ltac:(eapply bmap_In; exact Hblk0) R0 ltac:(clear - Rr Ebq Sbq; lia)).
      - exists hb. split; [exact (PREIN hb INhb)| clear - HBS; lia].
      - exact (P_infpush_lib.head_ranges_apart20 _ _ _ _ _ (lux_trep LXB) HIN10). }
    cbv beta. intros ms11 PO11. rewrite EGH in PO11.
    destruct PO11 as [RC11 (u0 & u1 & u2 & aa1 & aa2 & aa3 & aa4 & aa5 & aa6 & aa7 & u3 & u4 & u5 & u6 & fc11 & m11 & errv11
                            & -> & FRM11 & HP11 & ERR11 & AUX11 & MI11 & ST11 & PR11 & SREP11 & HREP11)].
    rewrite (unsigned_lit (ac_sp F)) in ST11, PR11 by (clear - CE ALO AAB AB47 AL; lia).
    apply evt_done. cbv beta iota.
    (* ==== the model's hd_put hid g (the record it holds: the table is unchanged) ; hstore slot K_INF (ZO_inf z ist') hn ==== *)
    assert (HPID : zt_set_heads t2 (hd_update (zt_heads t2) hid g) = t2).
    { change (hd_update (zt_heads t2) hid g) with (hd_update (zt_heads tN) hid g).
      rewrite <- HLK, hd_update_lookup_idIH by exact HINH. change (zt_heads tN) with (zt_heads t2). apply zt_set_heads_idIH. }
    rewrite HPID.
    set (e' := {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}) in *.
    set (d11 := sd_h (sd_t d t2) (set_nthN slot (d_h (sd_t d t2)) e')) in *.
    (* ---- the table facts of the re-file ---- *)
    assert (IBV : In hid (map fst (zt_ibufs t2))) by exact (ib_update_has_keyIH (zt_ibufs tN) hid bb).
    assert (PUT : ZtLawsP.put_sync t2 hid g = t2)
      by exact (put_sync_idIH t2 hid g HINH IBV HLK (ib_lookup_update_sameIH (zt_ibufs tN) hid bb)).
    assert (HFIT : ZiHdKept.hfit g).   (* r2's 0 < max (RULING    ) *)
    { unfold ZiHdKept.hfit, ZiHdKept.bfit. unfold infhdr_max_ok in MXE, MXN, MXC.
      split; [| split]; [destruct (gzh_extra g) | destruct (gzh_name g) | destruct (gzh_comment g)]; try exact I; lia. }
    assert (HIDNZ : (hid =? 0) = false) by (apply Z.eqb_neq; clear - HIDP; lia).
    pose proof (lux_slot_ok srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn (N.to_nat slot) LXB SLT') as OK10.
    unfold zt_slot_ok in OK10. rewrite NTH10 in OK10. cbn [h_p] in OK10. destruct OK10 as (HD0 & CAR0 & CARQ0 & CARW0).
    assert (ZOK : zt_slot_ok (if hid =? 0 then d_t d10 else ZtLawsP.put_sync (d_t d10) hid g) e').
    { rewrite HIDNZ. change (d_t d10) with t2. rewrite PUT. unfold zt_slot_ok, e'. cbn [h_p].
      split; [| split; [exact (InflateCarrier.car_getheader _ _ _ _ _ _ EGH CAR0)| split;
             [exact (ZtKeepQ.igetheader_carq _ _ _ _ _ _ EGH CARQ0)| exact (ZtKeepQ.igetheader_carw _ _ _ _ _ _ EGH CARW0)]]].
      destruct EIST as [(-> & _)|(-> & _)]; [exact HD0|].
      right. change (is_head (iset_head ist hid)) with hid. split; [exact IBV|].
      change (hd_lookup (zt_heads t2) hid) with (hd_lookup (zt_heads tN) hid). rewrite HLK. exact HFIT. }
    assert (HDX : hid <> 0 -> In hid (map fst (zt_heads (d_t d10))) /\ (zt_ihdr (d_t d10) = hid -> In hid (map fst (zt_ibufs (d_t d10))))
                    /\ ZtLawsP.bufs_kept (hd_lookup (zt_heads (d_t d10)) hid) g /\ ZtRepP.head_rep m11 (pre ++ LA0) HAn (hid, g)).
    { intros _. split; [exact HINH|]. split; [intros _; exact IBV|].
      split; [change (hd_lookup (zt_heads (d_t d10)) hid) with (hd_lookup (zt_heads tN) hid); rewrite HLK; apply bufs_kept_reflIH|].
      exact (ZtHrepP.head_rep_of_hrep _ _ _ _ _ _ _ HR10 HREP11 (ZtHrepP.bufs_kept_refl _ _ eq_refl eq_refl eq_refl)). }
    assert (PERM : Permutation (map fst (@nil (N * (bptr * Z))) ++ obj_blks (h_p (nth (N.to_nat slot) (d_h d10) h_empty))) (obj_blks (h_p e'))).
    { rewrite NTH10. unfold e'. cbn [map app h_p obj_blks].
      destruct EIST as [(-> & _)|(-> & _)]; apply Permutation_refl. }
    assert (IAP : ZtLawsP.ihdr_apart (pre ++ LA0)).
    { intros a (bq & Hbq & Rbq) Hi. apply lib_arena_sub in Hbq.
      apply (rheap_not_statics st _ m bq a HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hbq) Rbq).
      unfold ihdr_range, PDSL_STATICS in *. clear - Hi. lia. }
    pose proof (lux_trep LXB) as TR10.
    (* ---- what the call kept (its footprint: the stream's blocks and the record's ranges) ---- *)
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40)
                   \/ (ZtRepP.tfp (d_t d10) (pre ++ LA0) HAn a /\ (hid <> 0 -> forall r, In r (ZtRepP.head_ranges HAn (hid, g)) -> ~ (fst r <= a < fst r + snd r)))
                   \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp (bmap (d_blocks d10) LBL) (nth j (pws c) 0) (nth j (d_h d10) h_empty) a) ->
                 m11 (wa a) = m (wa a)).
    { intros a Ha.
      assert (AR : 0 <= a < 2^64 /\ rclient_addr (ac_lb F ++ (pre ++ LA0) ++ LBL) (ac_sp F) a).
      { destruct Ha as [Ha|[[Ha _]|(j & Hj & NE & FPj)]].
        - unfold PDSL_STATICS in Ha. split; [clear - Ha; lia|]. right; left. split; [clear - Ha; lia|].
          unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. clear - Ha. lia.
        - destruct (TRFP _ _ _ _ _ TR10 Ha) as [IH|(b0 & Hb0 & R0)].
          + unfold ihdr_range, PDSL_STATICS in IH. split; [clear - IH; lia|]. right; left. split; [clear - IH; lia|].
            unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. clear - IH. lia.
          + apply lib_arena_sub in Hb0.
            assert (Hb0L : In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb0).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & R2 & R3 & R4 & R5).
            split; [clear - R0 R1 R3 R4 AH; lia|]. right; right; exists b0; split; [exact Hb0L| exact R0].
        - destruct (P_infpush_lib.slot_fp_domP srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn j a LXB Hj FPj)
            as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
          + assert (Hb0L : In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & R2 & R3 & R4 & R5).
            split; [clear - R0 R1 R3 R4 AH; lia|]. right; right; exists b0; split; [exact Hb0L| exact R0].
          + assert (Hb0L : In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & R2 & R3 & R4 & R5).
            split; [clear - R0 R1 R3 R4 AH; lia|]. right; right; exists b0; split; [exact Hb0L| clear - R0; lia]. }
      destruct AR as (AR & RC).
      refine (proj1 (PR11 a AR RC _)). intros [Xs|Xh].
      - (* the stream's blocks *)
        assert (XFP : fp_blks (bmap (d_blocks d10) LBL) (obj_blks (h_p (nth (N.to_nat slot) (d_h d10) h_empty))) a) by (rewrite NTH10; exact Xs).
        assert (KD : exists k, (k < 16)%nat /\ k <> N.to_nat slot) by (destruct (N.to_nat slot) as [|s']; [exists 1%nat| exists 0%nat]; clear; lia).
        destruct KD as (kd & Hkd & NEkd).
        destruct Ha as [Ha|[[Ha _]|(j & Hj & NE & FPj)]].
        + refine (proj1 (proj2 (lux_apart_blks srep_def srep_inf trep tfp TRFP m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) kd a
                                  LXB HP ND10 SLT' Hkd (fun E => NEkd (eq_sym E)) XFP)) _).
          unfold PDSL_STATICS in Ha |- *. clear - Ha. lia.
        + exact (proj2 (proj2 (lux_apart_blks srep_def srep_inf trep tfp TRFP m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) kd a
                                 LXB HP ND10 SLT' Hkd (fun E => NEkd (eq_sym E)) XFP)) Ha).
        + exact (proj1 (lux_apart_blks srep_def srep_inf trep tfp TRFP m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) j a
                          LXB HP ND10 SLT' Hj (fun E => NE (eq_sym E)) XFP) FPj).
      - (* the record's ranges *)
        destruct Ha as [Ha|[(Ha & NHR)|(j & Hj & NE & FPj)]].
        + destruct Xh as (r0 & Hr0 & Rr0).
          destruct (P_infpush_lib.head_ranges_arena20 _ _ _ _ _ _ HR10 Hr0) as (bq & Hbq & Ebq & Sbq).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ Hbq))) as (R1 & R2 & R3 & R4 & R5).
          unfold PDSL_STATICS in Ha. clear - Ha R1 R4 R5 Rr0 Ebq Sbq AL. lia.
        + destruct Xh as (r1 & Hr1 & Rr1). exact (NHR ltac:(clear - HIDP; lia) r1 Hr1 Rr1).
        + apply (P_infpush_lib.slot_not_tfp20 srep_def srep_inf TRFP m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) j a LXB HP ND10 Hj FPj).
          exact (ZtHrepP.hfp_tfp _ _ _ _ _ _ HIN10 Xh). }
    assert (SR11 : slot_rep srep_def srep_inf m11 (bmap ([] ++ d_blocks d10) ([] ++ LBL)) HAn (pre ++ LA0) pv e').
    { unfold slot_rep, e'. cbn [h_kind h_p h_n kind_of app]. split; [reflexivity|]. split; [exact PVP|].
      split; [exists sblk; split; [exact INsblk| split; [exact EPV| exact SBSZ]]| exact SREP11]. }
    assert (APN : lib_payload (h_p e') = true -> forall a, fp_strm pv a -> ZtRepP.tfp (d_t d10) (pre ++ LA0) HAn a -> False).
    { intros _ a FS TF.
      exact (proj1 (proj2 (lux_apart_strm srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn st (ac_lb F) (N.to_nat slot) a
                             LXB HP ND10 SLT' ltac:(rewrite NTH10; reflexivity) ltac:(rewrite PWSL; exact FS))) TF). }
    assert (NWD : h_p e' <> None -> forall j, (j < 16)%nat -> j <> N.to_nat slot -> h_p (nth j (d_h d10) h_empty) <> None -> nth j (pws c) 0 <> pv).
    { intros _ j Hj NE Oj. rewrite <- PWSL.
      exact (lux_words_same srep_def srep_inf trep tfp m d10 (pws c) (pre ++ LA0) LBL HAn (N.to_nat slot) LXB SLT' ltac:(rewrite NTH10; discriminate) j Hj NE Oj). }
    (* ---- the library at m11: the slot re-filed, the record re-represented (Tr2/Sp/P_infpush_lib.lu_replace_hd) ---- *)
    assert (LXR : LIBX m11 d11 (pws c) (pre ++ LA0) LBL HAn).
    { pose proof (P_infpush_lib.lu_replace_hd srep_def srep_inf srep_def_frame srep_inf_frame srep_def_map srep_inf_map TRF HPS
                    m m11 d10 (pws c) (pre ++ LA0) LBL HAn (N.to_nat slot) e' pv [] [] hid g LXB SLT' IAP HDX I
                    ltac:(intros b0 x Hb; destruct Hb) PERM AG SR11 APN NWD (fun _ => conj IBV HFIT) ZOK I I) as LS.
      replace (if hid =? 0 then d_t d10 else ZtLawsP.put_sync (d_t d10) hid g) with (d_t d10) in LS by (rewrite HIDNZ; exact (eq_sym PUT)).
      rewrite sd_t_idIH in LS. cbn [app] in LS.
      assert (LPS : length (pws c) = 16%nat) by exact (lux_ps16 LXB).
      rewrite (PA_model.set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (rewrite <- PWSL; apply nth_error_nth'; rewrite LPS; exact SLT').
      eapply P_infpush_lib.librepPx_ext; [| | | exact LS].
      - unfold d11, d10. cbn [d_h sd_h sd_blocks sd_t]. rewrite set_nthN_set_nth. reflexivity.
      - reflexivity.
      - reflexivity. }
    (* ---- dinv at d11 ---- *)
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HF. rewrite Forall_forall in HF.
      assert (IN : In {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} (d_h d)).
      { rewrite <- NTHn. apply nth_In. rewrite H16. exact SLT'. }
      destruct (HF _ IN) as [_ X]. exact X. }
    assert (DI11 : dinv d11).
    { unfold d11, e'. apply PA_refileOG.hstore_dinv; [exact (P_infpush_lib.dinv_sd_t20 d t2 DIT)| reflexivity| unfold K_INF; lia| exact HNR]. }
    (* ==== THE CLOSE m -> m11 (PA_supd.minvc_close_supd into PINX; its state of before carries the new table) ==== *)
    set (XL := fun a => ZiStmtDP.X_state L10 ist a \/ ZtHrepP.hfp HAn hid g a).
    assert (XDOM : libdom (pre ++ LA0) LBL XL).
    { intros a [(b0 & blk0 & Hb0 & Hblk0 & R0)|(r & Hr & Rr)].
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
      - right. destruct (P_infpush_lib.head_ranges_arena20 _ _ _ _ _ _ HR10 Hr) as (bq & Hbq & Ebq & Sbq).
        exists bq. split; [exact (LibRepP.pay_arena_sub _ _ Hbq)| clear - Rr Ebq Sbq; lia]. }
    assert (PR : rpres (ac_lb F ++ (pre ++ LA0) ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m11).
    { eapply rpres_weaken; [exact PR11| apply Z.le_refl| intros b0 Hb0; exact Hb0|]. intros a X. right. exact X. }
    assert (NXL : forall a, ac_lo F <= a -> ~ XL a).
    { intros a Ha X. destruct (xl_heap XL st (ac_lb F) (pre ++ LA0) LBL m HP XDOM a X) as [X1 _]. clear - Ha X1 CE. lia. }
    assert (TS : forall A0 cs, rw_cells psegs m A0 cs -> ac_sp F <= A0 -> rw_cells psegs m11 A0 cs).
    { intros A0 cs H HAa. eapply rpres_rw_cells; [exact PR11| exact H| left; exact HAa|].
      intros a Ha X. apply (NXL a); [clear - Ha HAa ALO; lia| exact X]. }
    assert (V11 : VAT psegs m11 (ac_sp F + P_V_OFF) c) by (unfold VAT in *; apply TS; [exact V| unfold P_V_OFF; clear - ALO; lia]).
    assert (BAND11 : PCONSTS_any F m11).
    { eapply PA_hnO.pconsts_rpresO; [exact BAND| exact PR11| idtac ..];
        first [ unfold P_BAND_OFF; clear - ALO; lia
              | intros a Ha Xa; apply (NXL a); [unfold P_BAND_OFF, P_PRIME_OFF in Ha; clear - Ha ALO; lia| exact Xa]
              | intros a Ha Xa; apply (NXL a); [clear - Ha ALO; lia| exact Xa] ]. }
    assert (REL11 : vm_rel hpP (ac_pay F) (ac_cfg F) d11 c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold d11. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply P_infpush_lib.hs_rel_sameS; [exact HSR| | exact NTHn| reflexivity| reflexivity| intros pv0 Hp; exact Hp].
      match goal with |- (_ < length ?h)%nat => change h with (d_h d) end. rewrite H16. exact SLT'. }
    assert (MC11 : MemInvPc (PINX (pre ++ LA0) LBL HAn) hpP F d11 st m11 c).
    { eapply (minvc_close_supd (PINX (pre ++ LA0) LBL HAn) hpP F (sd_t d t2) d11 st m m11 XL c c (pre ++ LA0) LBL errv11);
        [ exact V | exact REL | exact (di_wf _ (P_infpush_lib.dinv_sd_t20 d t2 DIT)) | exact CH | exact SCR | exact HP | exact AEF
        | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact UP | exact UR | exact SO | exact AOK | exact PR | exact XDOM
        | exact MI11 | exact ST11 | exact HP11 | exact ERR11 | exact AUX11
        | exact (conj eq_refl (conj eq_refl LXR)) | exact V11 | exact REL11 | exact (di_wf _ DI11) | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity | reflexivity | exact BAND11 ]. }
    assert (PRP : presP F (winVP F) m m11) by exact (presP_supd F st (pre ++ LA0) LBL XL m m11 HP AOK PR XDOM).
    (* ---- the arm's blocks [pre] outside the struct: kept by the call or re-represented with the same bytes ---- *)
    pose proof HREP11 as (_ & _ & OE11 & ON11 & OC11).
    assert (PREK : forall a, in_block pre a -> ~ (blk_addr hb + 16 <= a < blk_addr hb + 96) -> m11 (wa a) = m (wa a)).
    { intros a (x & Hx & Rx) NS.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (PREIN x Hx)) as (Q1 & Q2 & Q3 & Q4 & Q5).
      assert (AR : 0 <= a < 2^64) by (clear - Rx Q1 Q2 Q3 Q4 AH; lia).
      assert (AI : a + 1 <= AddrP.img_lo \/ AddrP.img_hi <= a) by (clear - Rx Q5; lia).
      destruct (inbuf_decIH (gzh_extra g) pe a) as [IE|IE]; [exact (buf_keptIH m m11 pre HAn _ _ eb pe a OPE HBE OE11 IE AR AI)|].
      destruct (inbuf_decIH (gzh_name g) pn a) as [IN|IN]; [exact (buf_keptIH m m11 pre HAn _ _ nb pn a OPN HBN ON11 IN AR AI)|].
      destruct (inbuf_decIH (gzh_comment g) pcm a) as [IC|IC]; [exact (buf_keptIH m m11 pre HAn _ _ cb pcm a OPC HBC OC11 IC AR AI)|].
      refine (proj1 (PR11 a AR _ _)).
      - right; right. exists x. split; [exact (PREIN x Hx)| exact Rx].
      - intros [Xs|Xh].
        + destruct Xs as (b0 & blk0 & Hb0 & Eb0 & R0).
          assert (Hb0L : In blk0 (ac_lb F ++ (pre ++ LA0) ++ LBL))
            by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Eb0).
          destruct (bptr_eq_dec (blk_id x) (blk_id blk0)) as [E|NE].
          * pose proof (nodup_map_inj blk_id _ x blk0 (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (PREIN x Hx) Hb0L E) as <-.
            pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite !map_app in ND.
            apply (nodup_mid_lastIH _ _ _ (blk_id x) ND).
            -- apply in_or_app. left. apply in_map. exact Hx.
            -- apply in_map. eapply bmap_In. exact Eb0.
          * pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (PREIN x Hx) Hb0L NE) as DJ. clear - DJ Rx R0. lia.
        + destruct (hfp_casesIH HAn hid g (blk_addr hb + 16) pe pn pcm a HAH OPE OPN OPC Xh) as [S|[E1|[E2|E3]]];
            [exact (NS ltac:(clear - S; lia)) | exact (IE E1) | exact (IN E2) | exact (IC E3)]. }
    assert (HC11 : hdr_cellsO m11 (blk_addr hb + 16) g pe pn pcm)
      by exact (hdr_cells_of_hrepIH m11 HAn hid g (blk_addr hb + 16) pe pn pcm HREP11 HAH OPE OPN OPC).
    (* ==== the post ==== *)
    exists u0, u1, u2, aa1, aa2, aa3, aa4, aa5, aa6, aa7, u3, u4, u5, u6, fc11, m11, (PINX (pre ++ LA0) LBL HAn).
    split; [reflexivity|]. split; [exact FRM11|]. split; [exact RC11|].
    split; [apply pinx_frame|]. split; [apply pinx_vm|]. split; [exact (pinx_lib (pre ++ LA0) LBL HAn)|].
    split.
    { (* the ihdr-record law: SETIHDR at the pinned map (11-15 l.1547-1577) *)
      intros st0 m1 m2 d' ps LB LA LBL' (E1 & E2 & LXp) Eh Et Eb Ea RH RW MU WM. subst LA LBL'.
      exists HAn.
      assert (HV : ZtRepP.hview (zt_set_ihdr t2 hid) hid = bb).
      { unfold ZtRepP.hview. change (zt_ibufs (zt_set_ihdr t2 hid)) with (ib_update (zt_ibufs tN) hid bb).
        change (zt_heads (zt_set_ihdr t2 hid)) with (zt_heads tN).
        rewrite ib_lookup_update_sameIH, HLK. unfold bb, ib_sync. cbn [ib_extra ib_name ib_comm].
        destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity. }
      assert (IHR : ZtRepP.ihdr_rep m2 (zt_set_ihdr (d_t d') hid) HAn).
      { exists (blk_addr hb + 16), pe, pn, pcm, (gzh_extra_max g), (gzh_name_max g), (gzh_comm_max g), (repeat (Z_to_bv 8 0) 4).
        split; [eapply rw_cells_addrIH; [| exact (c4zero_cb4IH _ _ _ _ _ _ _ _ _ RW)]; unfold PDSL_STATICS; reflexivity|].
        split; [reflexivity|].
        rewrite Et. change (d_t d11) with t2. change (zt_ihdr (zt_set_ihdr t2 hid)) with hid. rewrite HIDNZ. cbv beta iota zeta.
        rewrite HV. change (zt_heads (zt_set_ihdr t2 hid)) with (zt_heads tN). rewrite HLK.
        split; [exact HINH|]. split; [exact HAH|].
        unfold bb; cbn [ib_extra ib_name ib_comm].
        split; [exact OPE|]. split; [exact OPN|]. split; [exact OPC|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        unfold infhdr_max_ok in MXE, MXN, MXC.
        split; [| split]; intros l E;
          [rewrite E in MXE; exact (eq_sym (proj1 MXE))| rewrite E in MXN; exact (eq_sym (proj1 MXN))| rewrite E in MXC; exact (eq_sym (proj1 MXC))]. }
      assert (IBV' : In hid (map fst (zt_ibufs (d_t d')))) by (rewrite Et; exact IBV).
      assert (MU' : munch [(PDSL_STATICS + 40, PDSL_STATICS + 88)] m1 m2).
      { replace (PDSL_STATICS + 40) with AddrP.d_ihdr by (unfold PDSL_STATICS; reflexivity).
        replace (PDSL_STATICS + 88) with (AddrP.d_ihdr + 48) by (unfold PDSL_STATICS; reflexivity). exact MU. }
      exact (A_ihdrO.set_ihdr_site_ok srep_def srep_inf srep_def_frame srep_inf_frame st0 m1 m2 d' ps LB (pre ++ LA0) LBL HAn hid LXp RH
               ltac:(clear - HIDP; lia) IBV' IHR MU' WM). }
    split; [exact HIDP|]. split; [exact MC11|]. split; [exact DI11|]. split; [exact PRP|]. split; [exact PREK| exact HC11].
  Qed.
End InfhdrSiteProof.
