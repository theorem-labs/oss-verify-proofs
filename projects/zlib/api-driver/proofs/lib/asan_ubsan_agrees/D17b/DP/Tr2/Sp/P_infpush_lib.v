(*                             (                        ; agreed with                   ;             /     /    ):
                                 , module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.P_infpush_lib. ONE shared copy of
   the image-free helper lemmas of the 11-15 arm-20 top (w2 D17b/DP/Sp/P_infpushO.v,                r3, plain tactics) that
   arm 20's site (inflate_siteP_r2,            ) and arm 18's site (infhdr_siteO_r2,          ) both cite: the table / view
   list facts, the footprint facts, and the K_INF slot re-file lu_replace_hd (lu_replace_sync under ZtLawsP.TREP_HEAD_PUT_SYNC).
   Text: P_infpushO.v l.108-160, l.213-224 (zs_curw, cur_ivl), l.226-534, l.557-650 (pure part) and l.1201-1371 (the Section
   part: hfit_bufs_kept20, lu_replace_sync, slot_not_tfp20, lu_replace_hd, inf_slot_low20), cut by            's
                       ; names and proofs unchanged. Changed: the imports (11-15 D17b/DslSpec LibRepP, ArmStmtP, D17b/DP/Sp
   PSpFrame, PA_fr_lib, PA_minv, PA_supd, D17b/DP ZtRepP, ZtLawsP, ZtHrepP -> D17b/DP/Tr2, D17b/DP/Tr2/Sp), one qualified
   name (D17b.DP.Sp.PA_fr_lib.implMD_pure_bind -> D17b.DP.Tr2.Sp.PA_fr_lib), and the Section head carries only what the five
   Section lemmas use (11-15 Section Arm20O l.962-1016: srep_def / srep_inf, trep := Tr2/Sp/ZtRepP.trep, tfp, the four srep
   laws, trep_frame, trep_fp, HEAD_PUT_SYNC : ZtLawsP.TREP_HEAD_PUT_SYNC, LUX_APART_BLKS / LUX_APART_STRM). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateHead GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP RDriver_facts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD LibInvD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_minv PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZtLawsP ZtHrepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP.   (* LAST, as in 11-15: mf, hstore_mf0 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ==== 11-15 D17b/DP/Sp/P_infpushO.v l.213-224 ==== *)
(** the two cursor intervals: an address is outside them or inside one *)
(** the z_stream's four cursor cells at [pv] (next_in 8, avail_in 4, next_out 8, avail_out 4 bytes) over words, and an address
    inside one of them: LibRepU's zs_curw / cur_ivl on the plain image (LibRepP has no cursor laws yet; arm 20 names them, SIC
    / SICF below, as U's walks do) *)
Definition zs_curw (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegs m (pv + AddrP.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_out) [C4 ao].
Definition cur_ivl (pv a : Z) : Prop :=
  (pv + AddrP.o_z_stream__next_in <= a < pv + AddrP.o_z_stream__next_in + 8)
  \/ (pv + AddrP.o_z_stream__avail_in <= a < pv + AddrP.o_z_stream__avail_in + 4)
  \/ (pv + AddrP.o_z_stream__next_out <= a < pv + AddrP.o_z_stream__next_out + 8)
  \/ (pv + AddrP.o_z_stream__avail_out <= a < pv + AddrP.o_z_stream__avail_out + 4).

(* ==== 11-15 D17b/DP/Sp/P_infpushO.v l.108-160 ==== *)
(* ===================================================================== *)
(** ** list facts of the header / view tables (A_rihT's and U_header's, restated: DP imports no DU arm file) *)
(* ===================================================================== *)
Lemma hd_lookup_in20 : forall (l : list (Z * gz_header)) id g, NoDup (map fst l) -> In (id, g) l -> hd_lookup l id = g.
Proof.
  induction l as [|[i h] l IH]; intros id g ND IN; [destruct IN|]. cbn [map fst] in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [hd_lookup]. destruct IN as [E|IN].
  - injection E as -> ->. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [| apply IH; assumption].
    exfalso. apply (in_map fst) in IN. cbn [fst] in IN.
    first [exact (NI IN)| apply NI; apply elem_of_list_In; exact IN| apply NI; apply list_elem_of_In; exact IN| rewrite elem_of_list_In in NI; exact (NI IN)].
Qed.
Lemma ib_lookup_in20 : forall (l : list (Z * ibufs)) id b, NoDup (map fst l) -> In (id, b) l -> ib_lookup l id = b.
Proof.
  induction l as [|[i h] l IH]; intros id b ND IN; [destruct IN|]. cbn [map fst] in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [ib_lookup]. destruct IN as [E|IN].
  - injection E as -> ->. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [| apply IH; assumption].
    exfalso. apply (in_map fst) in IN. cbn [fst] in IN.
    first [exact (NI IN)| apply NI; apply elem_of_list_In; exact IN| apply NI; apply list_elem_of_In; exact IN| rewrite elem_of_list_In in NI; exact (NI IN)].
Qed.
Lemma flat_map_hd_update20 : forall (f : Z * gz_header -> list (Z * Z)) l id g' r,
  In id (map fst l) -> (forall r, In r (f (id, g')) -> In r (f (id, hd_lookup l id))) ->
  In r (flat_map f (hd_update l id g')) -> In r (flat_map f l).
Proof.
  intros f l id g' r. induction l as [|[i x] l IH]; intros Hid Hf Hr; [destruct Hid|].
  cbn [hd_update hd_lookup map fst In] in *. destruct (Z.eqb_spec i id) as [->|NE].
  - cbn [flat_map] in Hr |- *. apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; apply Hf; exact Hr| right; exact Hr].
  - cbn [flat_map] in Hr |- *. apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; exact Hr| right].
    destruct Hid as [E|Hid]; [exfalso; exact (NE E)|]. exact (IH Hid Hf Hr).
Qed.
Lemma ib_update_in20 : forall (l : list (Z * ibufs)) id v i b, In (i, b) (ib_update l id v) -> (i = id /\ b = v) \/ In (i, b) l.
Proof.
  induction l as [|[j x] l IH]; intros id v i b H; cbn [ib_update In] in *.
  - destruct H as [E|[]]. injection E as -> ->. left. auto.
  - destruct (Z.eqb_spec j id) as [->|NE]; cbn [In] in H.
    + destruct H as [E|H]; [injection E as -> ->; left; auto| right; right; exact H].
    + destruct H as [E|H]; [right; left; exact E|]. destruct (IH id v i b H) as [X|X]; [left; exact X| right; right; exact X].
Qed.
Lemma hd_lookup_update_same20 : forall (l : list (Z * gz_header)) id g, hd_lookup (hd_update l id g) id = g.
Proof.
  induction l as [|[i x] l IH]; intros id g; cbn [hd_update hd_lookup]; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [hd_lookup]; [rewrite Z.eqb_refl; reflexivity|].
  rewrite (proj2 (Z.eqb_neq i id) NE). apply IH.
Qed.
Lemma hd_lookup_update_other20 : forall (l : list (Z * gz_header)) id g k, k <> id -> hd_lookup (hd_update l id g) k = hd_lookup l k.
Proof.
  induction l as [|[i x] l IH]; intros id g k NE; cbn [hd_update hd_lookup].
  - rewrite (proj2 (Z.eqb_neq id k)) by congruence. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NI]; cbn [hd_lookup].
    + rewrite (proj2 (Z.eqb_neq id k)) by congruence. reflexivity.
    + destruct (i =? k); [reflexivity| apply IH; exact NE].
Qed.

(* ==== 11-15 D17b/DP/Sp/P_infpushO.v l.226-370 ==== *)
Lemma outside_dec_cur : forall pv a, outside [(pv, pv + 12); (pv + 24, pv + 36)] a \/ ~ outside [(pv, pv + 12); (pv + 24, pv + 36)] a.
Proof.
  intros pv a. cbn [outside].
  destruct (Z_le_dec pv a), (Z_lt_dec a (pv + 12)), (Z_le_dec (pv + 24) a), (Z_lt_dec a (pv + 36));
    first [left; repeat split; lia | right; intros (H1 & H2 & _); lia].
Qed.
Lemma cur_of_not_outside : forall pv a, ~ outside [(pv, pv + 12); (pv + 24, pv + 36)] a -> cur_ivl pv a.
Proof.
  intros pv a H. unfold cur_ivl. cbn [outside] in H.
  destruct (Z_le_dec pv a), (Z_lt_dec a (pv + 12)), (Z_le_dec (pv + 24) a), (Z_lt_dec a (pv + 36)); try lia;
    exfalso; apply H; repeat split; lia.
Qed.

(** a lib_arena block is apart from every library (LBL) block (       's A10_push.arena_lbl_apart, restated) *)
Lemma arena_lbl_apart20 {rc : runConstT} : forall st LB LA LBL m b b0 a, RHEAP st (LB ++ LA ++ LBL) m -> In b (lib_arena LA) ->
  In b0 LBL -> blk_addr b0 <= a < blk_addr b0 + blk_size b0 -> ~ (blk_addr b <= a < blk_addr b + blk_size b).
Proof.
  intros st LB LA LBL m b b0 a HP Hb Hb0 R0 R.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (HbL : In b (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
  assert (Hb0L : In b0 (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
  destruct (bptr_eq_dec (blk_id b) (blk_id b0)) as [E|NE].
  - pose proof (nodup_map_inj blk_id _ b b0 ND HbL Hb0L E) as <-.
    rewrite map_app in ND. apply NoDup_app_remove_l in ND. rewrite map_app in ND.
    exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ (In_lib_arena _ _ Hb)) (in_map _ _ _ Hb0)).
  - pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HbL Hb0L NE). lia.
Qed.

(** sizes of a two-way CB split (the literal 16384 is a Nat.of_num_uint term lia cannot read) *)
Lemma split_sizes : forall k n : nat, (k <= n)%nat -> sum_nat [k; (n - k)%nat] = n.
Proof. intros k n H. cbn [sum_nat]. lia. Qed.
Lemma ztonat_le_lit : forall z (n : nat), 0 <= z <= Z.of_nat n -> (Z.to_nat z <= n)%nat.
Proof. intros z n H. lia. Qed.
Lemma nat16384 : Z.of_nat 16384 = 16384.
Proof. reflexivity. Qed.

(** a scratch-tail block is apart from every lib_arena block and every library (LBL) block *)
Lemma tail_apart_arena20 {rc : runConstT} : forall st LB LA LBL m bt b a, RHEAP st (LB ++ LA ++ LBL) m -> In bt (scr_tail LA) ->
  In b (lib_arena LA) -> blk_addr bt <= a < blk_addr bt + blk_size bt -> ~ (blk_addr b <= a < blk_addr b + blk_size b).
Proof.
  intros st LB LA LBL m bt b a HP Ht Hb Rt R.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (HtL : In bt (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Ht).
  assert (HbL : In b (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
  destruct (bptr_eq_dec (blk_id bt) (blk_id b)) as [E|NE].
  - pose proof (nodup_map_inj blk_id _ bt b ND HtL HbL E) as <-. exact (lib_arena_not_tail st LB LA LBL m bt HP Hb Ht).
  - pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HtL HbL NE). lia.
Qed.
Lemma tail_apart_lbl20 {rc : runConstT} : forall st LB LA LBL m bt b a, RHEAP st (LB ++ LA ++ LBL) m -> In bt (scr_tail LA) ->
  In b LBL -> blk_addr bt <= a < blk_addr bt + blk_size bt -> ~ (blk_addr b <= a < blk_addr b + blk_size b).
Proof.
  intros st LB LA LBL m bt b a HP Ht Hb Rt R.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (HtL : In bt (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Ht).
  assert (HbL : In b (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
  destruct (bptr_eq_dec (blk_id bt) (blk_id b)) as [E|NE].
  - pose proof (nodup_map_inj blk_id _ bt b ND HtL HbL E) as <-. exact (lbl_not_tail st LB LA LBL m bt HP Hb Ht).
  - pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HtL HbL NE). lia.
Qed.

(** every range of a represented header lies in one lib_arena grant, past its 16-byte chain header *)
Lemma obuf_range_arena20 : forall m LA HA key o r, ZtRepP.obuf_cells m LA HA key o -> In r (ZtRepP.obuf_range HA key o) ->
  LibRepP.in_lib_arena LA (fst r) (snd r).
Proof.
  intros m LA HA key [l|] r H Hr; cbn in H, Hr; [| destruct Hr].
  destruct H as (p & Hp & IL & _). rewrite Hp in Hr. destruct Hr as [<-|[]]. exact IL.
Qed.
Lemma head_ranges_arena20 : forall m LA HA id g r, ZtRepP.head_rep m LA HA (id, g) -> In r (ZtRepP.head_ranges HA (id, g)) ->
  LibRepP.in_lib_arena LA (fst r) (snd r).
Proof.
  intros m LA HA id g r (IDP & (s & HAs & ILs & _) & OE & ON & OC) Hr.
  unfold ZtRepP.head_ranges in Hr. rewrite HAs in Hr. apply in_app_or in Hr.
  destruct Hr as [[<-|[]]|Hr]; [exact ILs|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena20 _ _ _ _ _ _ OE Hr)|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena20 _ _ _ _ _ _ ON Hr)| exact (obuf_range_arena20 _ _ _ _ _ _ OC Hr)].
Qed.

(** INFL_HP_FITS (       , arm 20's riders): a heap block's payload is writable. rblock_inside puts the block in a group
    region, and rmrep's shadow clause makes that whole region wr_at *)
Lemma RHEAP_block_wr20 {rc : runConstT} : forall s LB m b, RHEAP s LB m -> In b LB -> wr_at psegs m (blk_addr b) (blk_size b).
Proof.
  intros s LB m b (st & LB0 & HP & _ & MR & [_ AR]) HIN. pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  assert (IN0 : In b LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact HIN]).
  destruct (RMalloc_ifaceP.rblock_inside st LB0 m b MF MR IN0) as (r & g & idx & Hr & Hk & SL & LOB & HIB & BZ & R4 & RC & RI1).
  destruct MR as (_ & _ & _ & _ & _ & SH). destruct (SH _ _ Hr Hk) as [(W0 & W1 & W) _].
  split; [lia|]. split; [lia|]. intros i Hi.
  replace (blk_addr b + i) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Malloc.r_base r
    + (blk_addr b - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Malloc.r_base r + i)) by lia. apply W. lia.
Qed.

(** ranges_apart of a list holds of every contiguous piece of it *)
Lemma ranges_apart_mid20 : forall P B Q, ZtRepP.ranges_apart (P ++ B ++ Q) -> ZtRepP.ranges_apart B.
Proof.
  intros P B Q H i j a b Hij Ha Hb.
  apply (H (length P + i)%nat (length P + j)%nat a b); [lia| |].
  - rewrite nth_error_app2 by lia. replace (length P + i - length P)%nat with i by lia.
    rewrite nth_error_app1; [exact Ha|]. apply nth_error_Some. rewrite Ha. discriminate.
  - rewrite nth_error_app2 by lia. replace (length P + j - length P)%nat with j by lia.
    rewrite nth_error_app1; [exact Hb|]. apply nth_error_Some. rewrite Hb. discriminate.
Qed.

(** a listed header's ranges: apart (a piece of trep's ranges_apart), and inside tfp *)
Lemma head_ranges_apart20 : forall m t LA HA e, ZtRepP.trep m t LA HA -> In e (zt_heads t) ->
  ZtRepP.ranges_apart (ZtRepP.head_ranges HA e).
Proof.
  intros m t LA HA e (_ & _ & _ & _ & _ & AP & _) HIn. unfold ZtRepP.trep_ranges in AP.
  destruct (in_split _ _ HIn) as (l1 & l2 & El). rewrite El in AP. rewrite flat_map_app in AP. cbn [flat_map] in AP.
  rewrite !app_assoc in AP. rewrite <- (app_assoc _ (ZtRepP.head_ranges HA e)) in AP.
  exact (ranges_apart_mid20 _ _ _ AP).
Qed.
Lemma head_ranges_tfp20 : forall t LA HA e r a, In e (zt_heads t) -> In r (ZtRepP.head_ranges HA e) ->
  fst r <= a < fst r + snd r -> ZtRepP.tfp t LA HA a.
Proof.
  intros t LA HA e r a HIn Hr Ra. right. exists r. split; [| exact Ra].
  unfold ZtRepP.trep_ranges. apply in_or_app; right. apply in_or_app; right. apply in_flat_map. exists e. split; assumption.
Qed.

(** the header a table lists is represented (ZtLawsU r3's TREP_HEAD_READ, proved for ZtRepP.trep) *)
Lemma head_rep_lookup20 : forall m t LA HA id, ZtRepP.trep m t LA HA -> In id (map fst (zt_heads t)) ->
  ZtRepP.head_rep m LA HA (id, hd_lookup (zt_heads t) id).
Proof.
  intros m t LA HA id (_ & _ & HR & ND & _) HIn.
  apply in_map_iff in HIn. destruct HIn as [[id' g] [Eid HIg]]. cbn [fst] in Eid. subst id'.
  rewrite (hd_lookup_in20 _ _ _ ND HIg). exact (proj1 (Forall_forall _ _) HR _ HIg).
Qed.

(** a write window off the image leaves the allocator's image cells (   ) in place (                         over heap windows) *)
Lemma disj_off_img20 : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W ->
  AddrP.img_lo <= A -> A + n <= AddrP.img_hi -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; cbn; intros A n HF H1 H2; [exact I|]. inversion HF as [|? ? F1 F2]; subst. cbn [fst snd] in F1.
  split; [lia| apply IH; assumption].
Qed.
Lemma aef_cells_heap20 : forall m m' W (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros m m' W d (A1 & A2 & A3 & rest & LR & A4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [| split; [| split]].
  - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply disj_off_img20; [exact FW| cbn; lia| cbn; lia]].
  - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply disj_off_img20; [exact FW| cbn; lia| cbn; lia]].
  - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply disj_off_img20; [exact FW| cbn; lia| cbn; lia]].
  - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
    apply disj_off_img20; [exact FW| cbn; lia| change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096; lia].
Qed.


(* ==== 11-15 D17b/DP/Sp/P_infpushO.v l.371-456 ==== *)
(* ------------------------------------------------------------------ *)
(** *** hd_put_sync shrinks the tables' footprint                     *)
(* ------------------------------------------------------------------ *)
(** a field after the write-back: its range is the old view's or the old record's *)
Lemma field_range_sub : forall HA key (og og' ov : option (list Z)) r, ZtLawsP.buf_kept og og' ->
  (forall l, og = Some l -> ov = Some l) ->
  In r (ZtRepP.obuf_range HA key (ZtRepP.cleared og' ov)) ->
  In r (ZtRepP.obuf_range HA key (ZtRepP.cleared og ov)) \/ In r (ZtRepP.obuf_range HA key og).
Proof.
  intros HA key og [l'|] ov r BK SY Hr; cbn [ZtRepP.cleared] in Hr; [cbn in Hr; destruct Hr|].
  destruct og as [l|]; cbn [ZtRepP.cleared]; [right; rewrite (SY l eq_refl) in Hr; exact Hr| left; exact Hr].
Qed.
Lemma obuf_range_kept : forall HA key (o o' : option (list Z)) r, ZtLawsP.buf_kept o o' ->
  In r (ZtRepP.obuf_range HA key o') -> In r (ZtRepP.obuf_range HA key o).
Proof.
  intros HA key o [l'|] r BK Hr; [| cbn in Hr; destruct Hr].
  destruct BK as (l & -> & EL). unfold ZtRepP.obuf_range in *. rewrite EL in Hr. exact Hr.
Qed.
Lemma ib_lookup_none : forall (l : list (Z * ibufs)) id, ~ In id (map fst l) -> ib_lookup l id = ib_empty.
Proof.
  induction l as [|[i b] l IH]; intros id H; [reflexivity|]. cbn [ib_lookup map fst In] in *.
  destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply H; left; reflexivity| apply IH; intros X; apply H; right; exact X].
Qed.

Lemma tfp_put_sync_sub {rc : runConstT} : forall m t LA HA id g' a, ZtRepP.trep m t LA HA -> In id (map fst (zt_heads t)) ->
  ZtLawsP.bufs_kept (hd_lookup (zt_heads t) id) g' -> ZtRepP.tfp (ZtLawsP.put_sync t id g') LA HA a -> ZtRepP.tfp t LA HA a.
Proof.
  intros m t LA HA id g' a TR Hid BK [IH|(r & Hr & Ra)]; [left; exact IH| right; exists r; split; [| exact Ra]].
  destruct TR as (_ & _ & HRs & NDH & _ & _ & SY & _ & NDV).
  assert (GIN : In (id, hd_lookup (zt_heads t) id) (zt_heads t)).
  { pose proof Hid as Hid'. apply in_map_iff in Hid'. destruct Hid' as [[i x] [Ei Hx]]. cbn [fst] in Ei. subst i.
    rewrite (hd_lookup_in20 _ _ _ NDH Hx). exact Hx. }
  destruct BK as (KE & KN & KC & KCAP).
  unfold ZtRepP.trep_ranges, ZtLawsP.put_sync in *. cbn [zt_set_ibufs zt_set_heads zt_ibufs zt_heads] in Hr.
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [apply in_or_app; left; exact Hr|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr].
  - (* a view range *) apply in_or_app. right.
    apply in_flat_map in Hr. destruct Hr as [[i b] [Hib Hr]].
    (* where the field's range lands, given an old view b0 for id *)
    assert (OLD : forall b0, In (id, b0) (zt_ibufs t) ->
              forall r0, In r0 (ZtRepP.obuf_range HA (ZtRepP.hkey id 1) (ZtRepP.cleared (gzh_extra g') (ib_extra b0))
                               ++ ZtRepP.obuf_range HA (ZtRepP.hkey id 2) (ZtRepP.cleared (gzh_name g') (ib_name b0))
                               ++ ZtRepP.obuf_range HA (ZtRepP.hkey id 3) (ZtRepP.cleared (gzh_comment g') (ib_comm b0))) ->
              In r0 (flat_map (ZtRepP.view_ranges HA t) (zt_ibufs t) ++ flat_map (ZtRepP.head_ranges HA) (zt_heads t))).
    { intros b0 Hb0 r0 Hr0. pose proof (SY id b0 Hb0) as (SE & SN & SC). cbv zeta in SE, SN, SC.
      assert (VIEW : forall r1, In r1 (ZtRepP.view_ranges HA t (id, b0)) -> In r1 (flat_map (ZtRepP.view_ranges HA t) (zt_ibufs t))).
      { intros r1 H1. apply in_flat_map. exists (id, b0). split; [exact Hb0| exact H1]. }
      assert (HEAD : forall r1, In r1 (ZtRepP.head_ranges HA (id, hd_lookup (zt_heads t) id)) -> In r1 (flat_map (ZtRepP.head_ranges HA) (zt_heads t))).
      { intros r1 H1. apply in_flat_map. exists (id, hd_lookup (zt_heads t) id). split; [exact GIN| exact H1]. }
      unfold ZtRepP.view_ranges in VIEW. unfold ZtRepP.head_ranges in HEAD.
      apply in_app_or in Hr0. destruct Hr0 as [Hr0|Hr0]; [| apply in_app_or in Hr0; destruct Hr0 as [Hr0|Hr0]].
      - destruct (field_range_sub _ _ _ _ _ _ KE SE Hr0) as [X|X];
          [apply in_or_app; left; apply VIEW; apply in_or_app; left; exact X
          | apply in_or_app; right; apply HEAD; apply in_or_app; right; apply in_or_app; left; exact X].
      - destruct (field_range_sub _ _ _ _ _ _ KN SN Hr0) as [X|X];
          [apply in_or_app; left; apply VIEW; apply in_or_app; right; apply in_or_app; left; exact X
          | apply in_or_app; right; apply HEAD; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact X].
      - destruct (field_range_sub _ _ _ _ _ _ KC SC Hr0) as [X|X];
          [apply in_or_app; left; apply VIEW; apply in_or_app; right; apply in_or_app; right; exact X
          | apply in_or_app; right; apply HEAD; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact X]. }
    destruct (Z.eq_dec i id) as [->|NE].
    + unfold ZtRepP.view_ranges in Hr. rewrite hd_lookup_update_same20 in Hr.
      destruct (ib_update_in20 _ _ _ _ _ Hib) as [[_ ->]|Hb0].
      * (* the synchronised view: its None fields are the old lookup's *)
        destruct (in_dec Z.eq_dec id (map fst (zt_ibufs t))) as [HV|HV].
        -- apply in_map_iff in HV. destruct HV as [[i0 b0] [Ei0 Hb0]]. cbn [fst] in Ei0. subst i0.
           rewrite (ib_lookup_in20 _ _ _ NDV Hb0) in Hr.
           apply OLD with (b0 := b0); [exact Hb0|]. unfold ib_sync in Hr. cbn [ib_extra ib_name ib_comm] in Hr.
           destruct (gzh_extra g'), (gzh_name g'), (gzh_comment g'); cbn [ZtRepP.cleared] in Hr |- *; exact Hr.
        -- rewrite (ib_lookup_none _ _ HV) in Hr. unfold ib_sync, ib_empty in Hr. cbn [ib_extra ib_name ib_comm] in Hr.
           exfalso. destruct (gzh_extra g'), (gzh_name g'), (gzh_comment g'); cbn in Hr; destruct Hr.
      * exact (OLD _ Hb0 r Hr).
    + destruct (ib_update_in20 _ _ _ _ _ Hib) as [[E _]|Hb]; [exfalso; exact (NE E)|].
      apply in_or_app. left. apply in_flat_map. exists (i, b). split; [exact Hb|].
      unfold ZtRepP.view_ranges in Hr |- *. rewrite (hd_lookup_update_other20 _ _ _ _ NE) in Hr. exact Hr.
  - (* a head range *)
    apply in_or_app. right. apply in_or_app. right.
    eapply flat_map_hd_update20; [exact Hid| | exact Hr].
    intros r0 H0. unfold ZtRepP.head_ranges in H0 |- *.
    destruct (HA id); apply in_app_or in H0; (destruct H0 as [H0|H0]; [apply in_or_app; left; exact H0|]); apply in_or_app; right;
      apply in_app_or in H0; (destruct H0 as [H0|H0]; [apply in_or_app; left; exact (obuf_range_kept _ _ _ _ _ KE H0)|]); apply in_or_app; right;
      apply in_app_or in H0; (destruct H0 as [H0|H0]; [apply in_or_app; left; exact (obuf_range_kept _ _ _ _ _ KN H0)| apply in_or_app; right; exact (obuf_range_kept _ _ _ _ _ KC H0)]).
Qed.

(** the call's result is the zmodel function's: zliftD_leaf20 restated over DP's RDriver_facts (DP imports no DU arm
    file; the leaf predicate is DP's own constant) *)

(* ==== 11-15 D17b/DP/Sp/P_infpushO.v l.457-534 ==== *)
Lemma tleaf_bind20 : forall {A B} (t : itree node A) (f : A -> itree node B) r,
  RDriver_facts.tleaf (ITree.bind node t f) r -> exists x, RDriver_facts.tleaf t x /\ RDriver_facts.tleaf (f x) r.
Proof.
  intros A B t. induction t as [x|n k IH]; intros f r H; cbn [ITree.bind RDriver_facts.tleaf] in H.
  - exists x. split; [reflexivity| exact H].
  - destruct H as (rsp & H). destruct (IH rsp f r H) as (x & H1 & H2). exists x. split; [| exact H2]. exists rsp. exact H1.
Qed.
Lemma tleaf_ebind20 : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) y,
  RDriver_facts.tleaf (ebind t f) (Ok y) -> exists x, RDriver_facts.tleaf t (Ok x) /\ RDriver_facts.tleaf (f x) (Ok y).
Proof.
  intros A B t f y H. unfold ebind in H. destruct (tleaf_bind20 _ _ _ H) as ([|x] & H1 & H2); cbn in H2; [discriminate H2|].
  exists x. split; assumption.
Qed.
Lemma zliftD_leaf20 : forall {A} (req garb : Z -> Z -> Z) (mz : zhooks ZHooksD.zghost -> SM ZHooksD.zghost A) (d : DS) s r s',
  RDriver_facts.tleaf (ZHooksD.zliftD raw_malloc raw_free req garb mz d s) (Ok (r, s')) ->
  exists g, mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (fst r, g).
Proof.
  intros A req garb mz d s r s' H. unfold ZHooksD.zliftD, bindD, getD, mbind, mret in H. cbn [ebind ITree.bind fst snd] in H.
  destruct (mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[a g]| | | ] eqn:E;
    try (unfold unrD, munr in H; cbn in H; discriminate H).
  exists g. unfold bindD, mbind in H.
  destruct (tleaf_ebind20 _ _ _ H) as ([[u1 d1] s1] & _ & H2). cbn [fst snd] in H2.
  destruct (tleaf_ebind20 _ _ _ H2) as ([[u2 d2] s2] & _ & H3). cbn [fst snd] in H3.
  unfold retD, mret in H3. cbn in H3. injection H3 as <- _. reflexivity.
Qed.

(** P_setdict's helpers (U_reset / U_reset2's on P), restated: an arm file is not Required *)
Lemma mod64_mod32S : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma dinv_hookS : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma mf_hookS : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma hs_rel_sameS : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.
(** the representation reads only d_h, d_blocks, d_t of its D-state *)
Lemma librepPx_ext : forall srep_def srep_inf trep tfp m (d d' : DS) ps LA LBL HA,
  d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_t d' = d_t d ->
  librepPx srep_def srep_inf trep tfp m d ps LA LBL HA -> librepPx srep_def srep_inf trep tfp m d' ps LA LBL HA.
Proof.
  intros srep_def srep_inf trep tfp m d d' ps LA LBL HA EH EB ET H.
  exact (LibRepP.lrx_vm srep_def srep_inf trep tfp m d d' ps LA LBL HA H EH ET EB).   (* LibRepP's own law (P revision 3) *)
Qed.

Section SlotFpP.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  (** a slot's footprint lies in the library's domain (P_setdict.slot_fp_domP, restated) *)
  Lemma slot_fp_domP : forall m (d : DS) ps LA LBL HA j a,
    librepPx srep_def srep_inf trep tfp m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. pose proof (zlength_nonneg' bs). zlen. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. pose proof (zlength_nonneg' bs). zlen. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.
End SlotFpP.

(* ==== 11-15 D17b/DP/Sp/P_infpushO.v l.557-650 ==== *)
Lemma rw_cells_C8_eq20 : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

(** an arena block's chain header: the next pointer and its size, in its first 16 bytes *)
Lemma arena_chain_cell20 {rc : runConstT} : forall m head ar LA b A sz, arena_chain psegs m head ar LA -> In (b, A, sz) LA ->
  exists nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
Proof.
  intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin; cbn in CH, Hin;
    try contradiction.
  destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
  - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
  - exact (IH nx LA b A sz CH' Hin).
Qed.


(** a represented header record has short buffers (hrep's [length < 2^16]): ZiHdKept's [hshort] *)
Lemma hshort_of_hrep20 : forall m HA id g, ZtHrepP.hrep m HA id g -> ZiHdKept.hshort g.
Proof.
  intros m HA id g (_ & _ & OE & ON & OC). unfold ZiHdKept.hshort, ZiHdKept.bshort.
  assert (B : forall key o, ZtHrepP.obuf_cells0 m HA key o -> match o with None => True | Some l => Z.of_nat (length l) < 2^31 end).
  { intros key [l|] H; [| exact I]. destruct H as (p & _ & _ & _ & _ & L16 & _). lia. }
  split; [exact (B _ _ OE)| split; [exact (B _ _ ON)| exact (B _ _ OC)]].
Qed.

(** a listed header id's lookup is its entry *)
Lemma hd_lookup_In20 : forall (l : list (Z * GzHeader.gz_header)) id, In id (map fst l) -> In (id, hd_lookup l id) l.
Proof.
  induction l as [|[i h] l IH]; intros id Hin; [destruct Hin|].
  cbn [map fst] in Hin. cbn [hd_lookup]. destruct (Z.eqb_spec i id) as [->|NE].
  - left. reflexivity.
  - right. apply IH. destruct Hin as [E|Hin]; [exfalso; exact (NE E)| exact Hin].
Qed.

(** the model's hd_put_sync: no change for id 0, else ZtLawsU's put_sync on the table *)
Lemma implMD_hd_put_sync20 : forall {B} (id : Z) (h : GzHeader.gz_header) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k tt (if id =? 0 then d else sd_t d (ZtLawsP.put_sync (d_t d) id h))) st Q ms ->
  implM psegs (bindD (ZArmsGen.hd_put_sync id h) k d) st Q ms.
Proof.
  intros B id h k d st Q ms H. unfold ZArmsGen.hd_put_sync.
  destruct (id =? 0).
  - eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, d) /\ s' = st /\ ms' = ms).
    + apply implMD_ret. apply evt_done. auto.
    + intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
  - eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (ZtLawsP.put_sync (d_t d) id h)) /\ s' = st /\ ms' = ms).
    + unfold ZArmsGen.hd_put.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h))) /\ s' = st /\ ms' = ms).
      * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
      * intros [] d' s' ms' (E & -> & ->). injection E as ->. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput.
        apply implMD_modify. apply evt_done. split; [reflexivity| auto].
    + intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
Qed.

(** the grants join the D-state's table with fresh ids (U_setdict's ids_ok_grantR / nodup_app_introR, restated) *)
Lemma nodup_app_intro20 : forall {A} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|]. inversion N1 as [|x' l' NI N1']; subst. constructor.
  - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (NI H)| exact (D x (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros y Hy; apply D; right; exact Hy].
Qed.
Lemma ids_ok_grant20 : forall (nb bl : list (N * (bptr * Z))) n0 n, ids_ok bl n0 -> n0 <= n ->
  (forall b, In b (map fst nb) -> n0 <= Z.of_N b < n) -> List.NoDup (map fst nb) -> ids_ok (nb ++ bl) n.
Proof.
  intros nb bl n0 n [FA ND] Hn HB NDb. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (HB (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FA]. cbn. intros x Hx. lia.
  - rewrite map_app. apply nodup_app_intro20; [exact NDb| exact ND|].
    intros x Hx Hy. pose proof (HB x Hx) as B1. apply in_map_iff in Hy. destruct Hy as (y & <- & Hy).
    rewrite Forall_forall in FA. pose proof (FA y Hy). lia.
Qed.

(** one CB cell's bytes (A7_getdict's rw_cells_CB_bytes, restated) *)
Lemma rw_cells_CB_bytes20 : forall m A n bs, rw_cells psegs m A [CB n bs] -> bytes_at psegs m A bs.
Proof. intros m A n bs [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. Qed.


(** the table write keeps dinv and the D-state's counters (SpineGlueU's dinv_sd_t / ArmGrowP's hstore_mf0, for sd_t) *)
Lemma dinv_sd_t20 : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
Lemma mf_sd_t20 : forall k (d0 d : DS) t, mf k d0 d -> mf 0 d (sd_t d t).
Proof.
  intros k d0 d t F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.


(* ===================================================================== *)
(** ** the Section part (11-15 P_infpushO.v Section Arm20O, l.962-1016: only what the five lemmas below use) *)
(* ===================================================================== *)
Section InfpushLib.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  #[local] Notation trep := ZtRepP.trep (only parsing).
  #[local] Notation tfp := ZtRepP.tfp (only parsing).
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
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  Let LUX_APART_BLKS := lux_apart_blks srep_def srep_inf trep tfp trep_fp.
  Let LUX_APART_STRM := lux_apart_strm srep_def srep_inf trep tfp.
  (** ZtLawsP's write-back law (           's Tr2/Sp/ZtLawsP; no proof yet: a premise of the lemmas that use it) *)
  Hypothesis HEAD_PUT_SYNC : ZtLawsP.TREP_HEAD_PUT_SYNC.

(* ==== SECTION PART: 11-15 l.1201-1371 (hfit_bufs_kept20 .. inf_slot_low20) ==== *)
  (* ----        's P_infpush l.735-896, verbatim: hfit_bufs_kept20, lu_replace_sync, slot_not_tfp20,
     lu_replace_hd, inf_slot_low20 ---- *)
  (** LibRepP revision 3b (          ): inflate's write-back keeps the record fitting its caps (bufs_kept: each buffer
      kept at its length or cleared, the caps unchanged), so ZtInvU.INF_HEAD_FIT survives LibRepP.ztinv_head_put *)
  Lemma hfit_bufs_kept20 : forall g g', ZiHdKept.hfit g -> ZtLawsP.bufs_kept g g' -> ZiHdKept.hfit g'.
  Proof.
    intros g g' (F1 & F2 & F3) (K1 & K2 & K3 & C1 & C2 & C3). unfold ZiHdKept.hfit, ZiHdKept.bfit in *. unfold ZtLawsP.buf_kept in *.
    rewrite C1, C2, C3.
    split; [| split].
    - destruct (gzh_extra g') as [l'|]; [| exact I]. destruct K1 as (l & E & L). rewrite E in F1. rewrite L. exact F1.
    - destruct (gzh_name g') as [l'|]; [| exact I]. destruct K2 as (l & E & L). rewrite E in F2. rewrite L. exact F2.
    - destruct (gzh_comment g') as [l'|]; [| exact I]. destruct K3 as (l & E & L). rewrite E in F3. rewrite L. exact F3.
  Qed.

  (** LibRepP.lu_replace for inflate's call: the slot re-filed over the grant AND the header record written back by
      hd_put_sync (ZtLawsP.TREP_HEAD_PUT_SYNC for the tables; the footprint only shrinks, tfp_put_sync_sub) *)
  Lemma lu_replace_sync : forall m m' (d : DS) ps LA LBL HA i e' pv' (nb : list (N * (bptr * Z))) (NL : list block) id g',
      LIBX m d ps LA LBL HA -> (i < 16)%nat -> ZtLawsP.ihdr_apart LA ->
      In id (map fst (zt_heads (d_t d))) -> (zt_ihdr (d_t d) = id -> In id (map fst (zt_ibufs (d_t d)))) ->
      ZtLawsP.bufs_kept (hd_lookup (zt_heads (d_t d)) id) g' -> ZtRepP.head_rep m' LA HA (id, g') ->
      lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blks (h_p (nth i (d_h d) h_empty))) (obj_blks (h_p e')) ->
      (forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40)
                 \/ (ZtRepP.tfp (d_t d) LA HA a /\ (forall r, In r (ZtRepP.head_ranges HA (id, g')) -> ~ (fst r <= a < fst r + snd r)))
                 \/ (exists j, (j < 16)%nat /\ j <> i /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                 m' (wa a) = m (wa a)) ->
      slot_rep srep_def srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strm pv' a -> ZtRepP.tfp (d_t d) LA HA a -> False) ->
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      (* LibRepP revision 3 (          ) / 3b: ztinv — the rewritten header has a view (so no deflate stream names it,
         ZtInvU.HEAD_ROLES) and still fits its caps; the slot agrees *)
      In id (map fst (zt_ibufs (d_t d))) -> ZiHdKept.hfit g' ->
      zt_slot_ok (ZtLawsP.put_sync (d_t d) id g') e' ->
      bytes_tfp_new (ZtRepP.tfp (d_t d) LA HA) pv' e' ->   (* route X on P (          ): as for LibRepP.lu_replace *)
      slot_blk e' ->   (* o15 LibRepP (           Orig r2, route (c2)): as for LibRepP.lu_replace; I for an inflate slot *)
      LIBX m' (sd_blocks (sd_h (sd_t d (ZtLawsP.put_sync (d_t d) id g')) (set_nth i (d_h d) e')) (nb ++ d_blocks d))
        (set_nth i ps pv') LA (NL ++ LBL) HA.
  Proof.
    intros m m' d ps LA LBL HA i e' pv' nb NL id g' LXq Hi IAP Hid IV BK HR Hnb Hfresh Hperm AG SR' APn NW Hv FG ZOK BTn SBn.
    pose proof (lux_def_blk LXq) as DB.
    pose proof (lux_bytes_tfp LXq) as BT.
    pose proof (lux_statics LXq) as ST. pose proof (lux_trep LXq) as TR. pose proof (lux_slot_rep LXq) as SL. pose proof (lux_lbl_rel LXq) as LR. pose proof (lux_perm LXq) as PM. pose proof (lux_strm_tfp LXq) as AP. pose proof (lux_la4 LXq) as HL. pose proof (lux_h16 LXq) as H16. pose proof (lux_ps16 LXq) as P16. pose proof (lux_words_apart srep_def srep_inf ZtRepP.trep ZtRepP.tfp _ _ _ _ _ _ LXq) as DW. pose proof (lux_ztinv srep_def srep_inf ZtRepP.trep ZtRepP.tfp _ _ _ _ _ _ LXq) as ZIq. clear LXq.
    set (t1 := zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id g')).
    assert (NDF : forall e z ds, In e (d_h (sd_t d t1)) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id).
    { intros e z ds Hin Hp E. pose proof ZIq as (_ & _ & _ & _ & _ & _ & _ & (RD & _) & _). apply (RD e z ds Hin Hp). rewrite E. exact Hv. }
    pose proof (ztinv_ibuf_put (sd_t d t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) g') (ztinv_head_put d id g' ZIq Hv FG)
                  (zi_hd_update_ids_in _ _ _ _ Hid) NDF) as ZI1.
    assert (ZI2 : ZtInvU.ztinv (sd_t d (ZtLawsP.put_sync (d_t d) id g'))) by (eapply ztinv_ext; [| | exact ZI1]; reflexivity).
    pose proof (ztinv_set _ i e' ZI2 ZOK) as ZI'. clearbody t1.
    unfold librepPx. cbn [d_t d_blocks d_h sd_h sd_blocks sd_t].
    refine (conj _ (conj (conj _ _) (conj _ (conj _ (conj _ (conj HL (conj _ (conj _ _)))))))).
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; left; try rewrite Hsz in Ha; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply HEAD_PUT_SYNC; [exact TR| exact IAP| exact Hid| exact IV| exact BK| exact HR|].
      intros a Ha Hn. apply AG. right; left. split; [exact Ha| exact Hn].
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. eapply (slot_rep_map srep_def srep_inf srep_def_map srep_inf_map).
        * eapply (slot_rep_frame srep_def srep_inf srep_def_frame srep_inf_frame); [apply SL; exact Hj|].
          intros a Ha. apply AG. right; right. exists j. auto.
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
    - intros j a Hj HLj Hs Ht. apply (tfp_put_sync_sub m (d_t d) LA HA id g' a TR Hid BK) in Ht.
      destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. rewrite nth_set_nth_same in Hs by lia. exact (APn HLj a Hs Ht).
      + rewrite nth_set_nth_other in HLj by exact NE. rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs Ht).
    - rewrite length_set_nth. exact H16.
    - rewrite length_set_nth. exact P16.
    - split; [apply words_apart_set; [exact DW| exact H16| exact P16| exact NW]|].
      split; [eapply ztinv_ext; [| | exact ZI']; reflexivity|].
      split.
      + (* route X on P (          ): the byte payloads, apart from the footprint, which only shrinks *)
        intros j a bs Hj HBj Hs Ht. apply (tfp_put_sync_sub m (d_t d) LA HA id g' a TR Hid BK) in Ht.
        destruct (Nat.eq_dec j i) as [->|NE].
        * rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. unfold bytes_tfp_new in BTn.
          destruct HBj as [E|E]; rewrite E in BTn; exact (BTn a Hs Ht).
        * rewrite nth_set_nth_other in HBj by exact NE. rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs Ht).
      + (* o15 LibRepP (           Orig r2, route (c2)): the re-filed slot's block fact, the others' kept *)
        unfold DEF_BLK. cbn [d_h sd_h sd_blocks sd_t]. intros e He.
        destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact SBn| exact (DB e He')].
  Qed.

  (** every slot's footprint lies apart from the tables' (streams: LibRepP's lux_apart_strm / lux_apart_blks; bytes:
      LibRepP.lux_slot_tfp, route X) *)
  Lemma slot_not_tfp20 : forall m d ps LA LBL HA s LB j a, LIBX m d ps LA LBL HA -> RHEAP s (LB ++ LA ++ LBL) m ->
      List.NoDup (map fst (d_blocks d)) -> (j < 16)%nat ->
      slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a -> ZtRepP.tfp (d_t d) LA HA a -> False.
  Proof.
    intros m d ps LA LBL HA s LB j a LR HP ND Hj Hs Ht.
    assert (Hk : exists k, (k < 16)%nat /\ k <> j) by (destruct j as [|j']; [exists 1%nat| exists 0%nat]; lia).
    destruct Hk as (k & Hk & NEk).
    unfold slot_fp in Hs. destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st]|] eqn:EP; try contradiction.
    - exact (LibRepP.lux_slot_tfp LR j a bs Hj (or_introl EP) Hs Ht).
    - exact (LibRepP.lux_slot_tfp LR j a bs Hj (or_intror EP) Hs Ht).
    - destruct Hs as [Hs|Hs].
      + exact (proj1 (proj2 (LUX_APART_STRM m d ps LA LBL HA s LB j a LR HP ND Hj ltac:(rewrite EP; reflexivity) Hs)) Ht).
      + refine (proj2 (proj2 (LUX_APART_BLKS m d ps LA LBL HA s LB j k a LR HP ND Hj Hk ltac:(lia) _)) Ht). rewrite EP. exact Hs.
    - destruct Hs as [Hs|Hs].
      + exact (proj1 (proj2 (LUX_APART_STRM m d ps LA LBL HA s LB j a LR HP ND Hj ltac:(rewrite EP; reflexivity) Hs)) Ht).
      + refine (proj2 (proj2 (LUX_APART_BLKS m d ps LA LBL HA s LB j k a LR HP ND Hj Hk ltac:(lia) _)) Ht). rewrite EP. exact Hs.
  Qed.

  (** lu_replace_sync, or LibRepP.lu_replace when the stream names no header (id 0: hd_put_sync changes nothing) *)
  Lemma lu_replace_hd : forall m m' (d : DS) ps LA LBL HA i e' pv' (nb : list (N * (bptr * Z))) (NL : list block) id g',
      LIBX m d ps LA LBL HA -> (i < 16)%nat -> ZtLawsP.ihdr_apart LA ->
      (id <> 0 -> In id (map fst (zt_heads (d_t d))) /\ (zt_ihdr (d_t d) = id -> In id (map fst (zt_ibufs (d_t d))))
                  /\ ZtLawsP.bufs_kept (hd_lookup (zt_heads (d_t d)) id) g' /\ ZtRepP.head_rep m' LA HA (id, g')) ->
      lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blks (h_p (nth i (d_h d) h_empty))) (obj_blks (h_p e')) ->
      (forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40)
                 \/ (ZtRepP.tfp (d_t d) LA HA a /\ (id <> 0 -> forall r, In r (ZtRepP.head_ranges HA (id, g')) -> ~ (fst r <= a < fst r + snd r)))
                 \/ (exists j, (j < 16)%nat /\ j <> i /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                 m' (wa a) = m (wa a)) ->
      slot_rep srep_def srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strm pv' a -> ZtRepP.tfp (d_t d) LA HA a -> False) ->
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      (* LibRepP revision 3 (          ): ztinv, as for lu_replace_sync *)
      (id <> 0 -> In id (map fst (zt_ibufs (d_t d))) /\ ZiHdKept.hfit g') ->
      zt_slot_ok (if id =? 0 then d_t d else ZtLawsP.put_sync (d_t d) id g') e' ->
      bytes_tfp_new (ZtRepP.tfp (d_t d) LA HA) pv' e' ->   (* route X on P (          ): as for LibRepP.lu_replace *)
      slot_blk e' ->   (* o15 LibRepP (           Orig r2): as for LibRepP.lu_replace; I for an inflate slot *)
      LIBX m' (sd_blocks (sd_h (sd_t d (if id =? 0 then d_t d else ZtLawsP.put_sync (d_t d) id g')) (set_nth i (d_h d) e')) (nb ++ d_blocks d))
        (set_nth i ps pv') LA (NL ++ LBL) HA.
  Proof.
    intros m m' d ps LA LBL HA i e' pv' nb NL id g' LR Hi IAP HD Hnb Hfresh Hperm AG SR' APn NW ND ZOK BTn SBn.
    destruct (Z.eqb_spec id 0) as [E0|N0].
    - assert (AG0 : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ ZtRepP.tfp (d_t d) LA HA a
                     \/ (exists j, (j < 16)%nat /\ j <> i /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                     m' (wa a) = m (wa a)).
      { intros a Ha. apply AG. destruct Ha as [X|[X|X]]; [left; exact X| right; left; split; [exact X| intros NZ; exfalso; exact (NZ E0)]| right; right; exact X]. }
      pose proof (lu_replace srep_def srep_inf ZtRepP.trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map ZtRepP.tfp trep_frame
                    m m' d ps LA LBL HA i e' pv' nb NL LR Hi Hnb Hfresh Hperm AG0 SR' APn NW ZOK BTn SBn) as LS.
      eapply librepPx_ext; [| | | exact LS]; reflexivity.
    - destruct (HD N0) as (Hid & IV & BK & HR).
      refine (lu_replace_sync m m' d ps LA LBL HA i e' pv' nb NL id g' LR Hi IAP Hid IV BK HR Hnb Hfresh Hperm _ SR' APn NW (proj1 (ND N0)) (proj2 (ND N0)) ZOK BTn SBn).
      intros a Ha. apply AG. destruct Ha as [X|[(X & Y)|X]]; [left; exact X| right; left; split; [exact X| intros _; exact Y]| right; right; exact X].
  Qed.
  (** a slot holding an inflate stream: its representation, and its footprint inside the heap (       's def_slot_low10) *)
  Lemma inf_slot_low20 : forall F (d : DS) st m c LA LBL HA slot z ist hn pv,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} -> nth (N.to_nat slot) (pws c) 0 = pv ->
    srep_inf m (bmap (d_blocks d) LBL) HA pv z ist
    /\ (forall a, fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a -> 0 <= a < ATOP /\ (a < AddrP.img_lo \/ AddrP.img_hi <= a))
    /\ (exists sblk, In sblk (ac_lb F ++ LA ++ LBL) /\ blk_addr sblk + 16 = pv /\ pv + 112 <= blk_addr sblk + blk_size sblk).
  Proof.
    intros F d st m c LA LBL HA slot z ist hn pv HP LRX SLT NTH PWSL.
    pose proof (lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold slot_rep in SR.
    rewrite NTH, PWSL in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & _ & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|]. split.
    - intros a [Ha|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. clear -Ha EPV SBSZ SB1 SB3 SB4 SB5. lia.
      + assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). clear -R0 R1 R3 R4 R5. lia.
    - exists sblk. split; [exact INsblkL| clear - EPV SBSZ; lia].
  Qed.
End InfpushLib.
