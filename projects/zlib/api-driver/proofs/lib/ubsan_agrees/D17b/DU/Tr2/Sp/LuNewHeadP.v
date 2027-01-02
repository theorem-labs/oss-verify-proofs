(*                               (                              ; the split agreed with           /                 ;       
       /     ):                             = the UBSan twin of          's                             (        ; itself the
   11-15 w2 D17b/DP/LuNewHeadP.v over the r2 vocabulary; the 11-15 D17b layer has no UBSan text over LibRepP). ONLY its
   imports moved to the DU vocabulary (DPImg -> DUImg; D17b/DP/Tr2 ArmStmtP, LibRepP -> D17b/DU/Tr2; D17b/DP/Tr2/Sp ZtRepP,
   ZtLawsP ->       's D17b/DU/Tr2/Sp/ZtRepU,              's ZtLawsU, also in the qualified names); statements, proofs and
   names unchanged. Tool                      Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.LuNewHeadP. *)
(*        (seat of             )           , A TRIAL EDITION "b4t1" in my own tree F/trial/tf4 of mmap-port's text
            (round o14: RED at l.255, `exact BT'`): r2b's LibRepP.librepPx (        ) has one more conjunct at its
   end, `DEF_BLK d` (          's Orig r2, route (c2)). TWO CHANGES IN THE PROOF OF lu_new_head, none in a statement:
   the projection LibRepP.lux_def_blk of the framed relation is taken beside the others (DB), and the last conjunct
   is closed by `split; [exact BT'| exact DB]` (hd_new changes the table, not the slots). Its owner issues the
   edition of record. *)
(* mmap-port             the PLAIN twin of        's                 (md5         ): lu_new_head over LibRepP.librepPx and
   DP/ZtRepP, for plain arm 18's new header. librepPx has no ztinv conjunct: the law keeps the ZtInvU.ztinv premise
   (the arm takes it from its interim) and gives no ztinv back; payloads sit in lib_arena (no pay_arena on P).
   Ported by                        NEW. *)
(*         (Part D,           ): [lu_new_head], the librepUx law for a NEW gz_header (team              a separate small
   file, outside unit-d's LibRepU revision). Arms 8 (def_header: dsl_zalloc 80 + the dup'd buffers, hd_new) and 18
   (inf_header: dsl_zalloc 80 + the zeroed *_max buffers, hd_new, then ib_put) file a header under the fresh id
   zt_next_hid: HA grows at that id and its three hkeys, the table gains (id, g), the new blocks [pre] join the HEAD of
   the arena chain. The law turns the arm's facts about the NEW header (its head_rep, its ranges inside the new blocks)
   into librepUx for the whole library, from:
   - ZtLawsU.TREP_NEW_HEAD (the table; unit-d proves it);
   - the stream representations' HA laws [srep_def_HA] / [srep_inf_HA] (owners              / pc-inflate; Section
     hypotheses here in exactly the shape below): a stream's representation reads HA only at its own header id;
   - the model invariants: ZtInvU.ztinv (ids fresh, ibufs ids known, deflate gzhead known, ZtInvU.INF_HEAD_IDS: every
     inflate stream's is_head is 0 or a known header id).
   STATEMENT FIRST: [LU_NEW_HEAD] (filed before its proof); the proof [lu_new_head] follows.
   r2 (                 , the M4 freeze): against ZtRepU r3 / ZtLawsU r2 / ZtInvU r2b. trep_ranges has the driver views
   before the headers (trep_ranges_new gains the views part); INF_HEAD_IDS moved into ztinv, so LU_NEW_HEAD drops its
   separate premise. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZtLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the new header's ranges each lie in one block of [pre], past its 16-byte header *)
Definition ranges_in_blocks (rs : list (Z * Z)) (pre : list block) : Prop :=
  forall r, In r rs -> exists b, In b pre /\ blk_addr b + 16 <= fst r /\ fst r + snd r <= blk_addr b + blk_size b.
(** two block lists apart, interval-wise *)
Definition blocks_apart (B1 B2 : list block) : Prop :=
  forall b1 b2, In b1 B1 -> In b2 B2 -> blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.

(* ===================================================================== *)
(** ** small facts about the tables' ranges                             *)
(* ===================================================================== *)
Lemma in_lib_arena_app : forall (pre LA : list block) pv n, (3 <= length LA)%nat -> in_lib_arena LA pv n -> in_lib_arena (pre ++ LA) pv n.
Proof.
  induction pre as [|b pre IH]; intros LA pv n HL H; [exact H|]. cbn [app].
  apply in_lib_arena_cons; [rewrite length_app; lia| apply IH; assumption].
Qed.

Lemma hd_update_fresh : forall (l : list (Z * gz_header)) id h, ~ In id (map fst l) -> hd_update l id h = l ++ [(id, h)].
Proof.
  induction l as [|[i x] l IH]; intros id h NI; [reflexivity|]. cbn [hd_update map fst In] in *.
  destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|]. rewrite IH by tauto. reflexivity.
Qed.

Lemma sc_win_blk_app : forall (pre LA : list block), (4 <= length LA)%nat -> ZtRepU.sc_win_blk (pre ++ LA) = ZtRepU.sc_win_blk LA.
Proof. intros pre LA HL. unfold ZtRepU.sc_win_blk. rewrite length_app, nth_error_app2 by lia. f_equal. lia. Qed.

(** the four keys of header [k] agree *)
Definition keys_agree (HA HA' : Z -> option Z) (k : Z) : Prop :=
  HA' k = HA k /\ HA' (ZtRepU.hkey k 1) = HA (ZtRepU.hkey k 1) /\ HA' (ZtRepU.hkey k 2) = HA (ZtRepU.hkey k 2)
  /\ HA' (ZtRepU.hkey k 3) = HA (ZtRepU.hkey k 3).

Lemma head_ranges_agree : forall HA HA' k g, keys_agree HA HA' k -> ZtRepU.head_ranges HA' (k, g) = ZtRepU.head_ranges HA (k, g).
Proof. intros HA HA' k g (A0 & A1 & A2 & A3). unfold ZtRepU.head_ranges, ZtRepU.obuf_range. rewrite A0, A1, A2, A3. reflexivity. Qed.

Lemma flat_map_head_ranges_agree : forall HA HA' (l : list (Z * gz_header)), (forall k, In k (map fst l) -> keys_agree HA HA' k) ->
  flat_map (ZtRepU.head_ranges HA') l = flat_map (ZtRepU.head_ranges HA) l.
Proof.
  intros HA HA'. induction l as [|[k g] l IH]; intros AG; [reflexivity|]. cbn [flat_map].
  rewrite (head_ranges_agree HA HA' k g (AG k (or_introl eq_refl))). f_equal. apply IH. intros k' Hk. apply AG. right. exact Hk.
Qed.

Lemma hd_lookup_snoc_other : forall (l : list (Z * gz_header)) id g k, k <> id -> hd_lookup (l ++ [(id, g)]) k = hd_lookup l k.
Proof.
  induction l as [|[i x] l IH]; intros id g k NE; cbn [app hd_lookup].
  - rewrite (proj2 (Z.eqb_neq id k)) by congruence. reflexivity.
  - destruct (i =? k); [reflexivity| apply IH; exact NE].
Qed.

(** ZtRepP r3's driver views: their ranges do not move when a new header joins (their ids are not the new one) *)
Lemma flat_map_view_ranges_agree : forall HA HA' t t' (l : list (Z * ibufs)),
  (forall k, In k (map fst l) -> keys_agree HA HA' k /\ hd_lookup (zt_heads t') k = hd_lookup (zt_heads t) k) ->
  flat_map (ZtRepU.view_ranges HA' t') l = flat_map (ZtRepU.view_ranges HA t) l.
Proof.
  intros HA HA' t t'. induction l as [|[k b] l IH]; intros AG; [reflexivity|]. cbn [flat_map].
  destruct (AG k (or_introl eq_refl)) as ((A0 & A1 & A2 & A3) & EL). f_equal.
  - unfold ZtRepU.view_ranges, ZtRepU.obuf_range. rewrite EL, A1, A2, A3. reflexivity.
  - apply IH. intros k' Hk. apply AG. right. exact Hk.
Qed.

(** the new table's ranges: the old ones, then the new header's *)
Lemma trep_ranges_new : forall t g (pre LA0 : list block) HA HA', (4 <= length LA0)%nat ->
  ~ In (zt_next_hid t) (map fst (zt_heads t)) -> ~ In (zt_next_hid t) (map fst (zt_ibufs t)) ->
  (forall k, In k (map fst (zt_heads t)) \/ In k (map fst (zt_ibufs t)) -> keys_agree HA HA' k) ->
  ZtRepU.trep_ranges (snd (zt_new_head t g)) (pre ++ LA0) HA'
  = ZtRepU.trep_ranges t LA0 HA ++ ZtRepU.head_ranges HA' (zt_next_hid t, g).
Proof.
  intros t g pre LA0 HA HA' L4 NI NIB AG. unfold ZtRepU.trep_ranges.
  rewrite (flat_map_view_ranges_agree HA HA' t (snd (zt_new_head t g)) (zt_ibufs t)).
  2:{ intros k Hk. split; [apply AG; right; exact Hk|]. unfold zt_new_head. cbn [snd zt_heads].
      rewrite hd_update_fresh by exact NI. apply hd_lookup_snoc_other. intros E. subst k. exact (NIB Hk). }
  unfold zt_new_head. cbn [snd zt_heads zt_ibufs].
  rewrite sc_win_blk_app by exact L4. rewrite hd_update_fresh by exact NI. rewrite flat_map_app.
  rewrite (flat_map_head_ranges_agree HA HA' (zt_heads t) (fun k Hk => AG k (or_introl Hk))). cbn [flat_map].
  rewrite app_nil_r, !app_assoc. reflexivity.
Qed.

Lemma ranges_apart_app : forall A B, ZtRepU.ranges_apart A -> ZtRepU.ranges_apart B ->
  (forall a b, In a A -> In b B -> fst a + snd a <= fst b \/ fst b + snd b <= fst a) -> ZtRepU.ranges_apart (A ++ B).
Proof.
  intros A B RA RB X i j a b NE Ha Hb.
  destruct (Nat.lt_ge_cases i (length A)) as [Li|Li]; destruct (Nat.lt_ge_cases j (length A)) as [Lj|Lj].
  - rewrite nth_error_app1 in Ha by exact Li. rewrite nth_error_app1 in Hb by exact Lj. exact (RA i j a b NE Ha Hb).
  - rewrite nth_error_app1 in Ha by exact Li. rewrite nth_error_app2 in Hb by exact Lj.
    exact (X a b (nth_error_In _ _ Ha) (nth_error_In _ _ Hb)).
  - rewrite nth_error_app2 in Ha by exact Li. rewrite nth_error_app1 in Hb by exact Lj.
    destruct (X b a (nth_error_In _ _ Hb) (nth_error_In _ _ Ha)); [right|left]; assumption.
  - rewrite nth_error_app2 in Ha by exact Li. rewrite nth_error_app2 in Hb by exact Lj.
    apply (RB (i - length A) (j - length A))%nat; [lia| exact Ha| exact Hb].
Qed.

(** every range of a represented table lies in one arena block, past its header *)
Lemma obuf_range_in : forall m LA HA key o r, ZtRepU.obuf_cells m LA HA key o -> In r (ZtRepU.obuf_range HA key o) ->
  exists b, In b LA /\ blk_addr b + 16 <= fst r /\ fst r + snd r <= blk_addr b + blk_size b.
Proof.
  intros m LA HA key [l|] r OC Hr; [| cbn in Hr; destruct Hr].
  destruct OC as (p & Hp & (b & Hb & -> & Rb) & _). unfold ZtRepU.obuf_range in Hr. rewrite Hp in Hr.
  destruct Hr as [<-|[]]. exists b. split; [apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ Hb)|]. cbn [fst snd]. lia.
Qed.

Lemma trep_ranges_in : forall m t LA HA r, ZtRepU.trep m t LA HA -> In r (ZtRepU.trep_ranges t LA HA) ->
  exists b, In b LA /\ blk_addr b + 16 <= fst r /\ fst r + snd r <= blk_addr b + blk_size b.
Proof.
  intros m t LA HA r (IHR & WR & FH & _ & _ & _ & _ & FV & _) Hr. unfold ZtRepU.trep_ranges in Hr. apply in_app_or in Hr. destruct Hr as [Hr|Hr].
  - destruct WR as (L4 & b & Hb & Sz & _). rewrite Hb in Hr. destruct Hr as [<-|[]].
    exists b. split; [unfold ZtRepU.sc_win_blk in Hb; eapply nth_error_In; exact Hb|]. cbn [fst snd]. lia.
  - apply in_app_or in Hr. destruct Hr as [Hr|Hr].
    { apply in_flat_map in Hr. destruct Hr as ([k b] & He & Hr). rewrite Forall_forall in FV.
      destruct (FV _ He) as (OE & ON & OC). unfold ZtRepU.view_ranges in Hr.
      apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_in _ _ _ _ _ _ OE Hr)|].
      apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_in _ _ _ _ _ _ ON Hr)| exact (obuf_range_in _ _ _ _ _ _ OC Hr)]. }
    apply in_flat_map in Hr. destruct Hr as ([k g] & He & Hr). rewrite Forall_forall in FH.
    destruct (FH _ He) as (Kp & (s & Hs & IA & _) & OE & ON & OC). unfold ZtRepU.head_ranges in Hr. rewrite Hs in Hr.
    apply in_app_or in Hr. destruct Hr as [Hr|Hr].
    + destruct Hr as [<-|[]]. destruct IA as (b & Hb & -> & Rb). exists b. split; [apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ Hb)|]. cbn [fst snd]. lia.
    + apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_in _ _ _ _ _ _ OE Hr)|].
      apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_in _ _ _ _ _ _ ON Hr)| exact (obuf_range_in _ _ _ _ _ _ OC Hr)].
Qed.

Section LuNewHead.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  (** LibRepU's frame laws (verbatim) *)
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  (** the HA laws (             / pc-inflate prove them for ZRepU's representations) *)
  Hypothesis srep_def_HA : forall m L HA HA' pv z ds, srep_def m L HA pv z ds ->
      HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def m L HA' pv z ds.
  Hypothesis srep_inf_HA : forall m L HA HA' pv z st, srep_inf m L HA pv z st ->
      HA' (is_head st) = HA (is_head st) -> srep_inf m L HA' pv z st.
  (** M4's tables (ZtRepP) with LibRepU's frame law and ZtLawsU's new-header law (unit-d proves both) *)
  Hypothesis trep_frame : forall m m' t LA HA, ZtRepU.trep m t LA HA ->
      (forall a, ZtRepU.tfp t LA HA a -> m' (wa a) = m (wa a)) -> ZtRepU.trep m' t LA HA.
  Hypothesis NEW_HEAD : ZtLawsU.TREP_NEW_HEAD.

  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf ZtRepU.trep ZtRepU.tfp).

  (** THE LAW. [m] -> [m']: the arm wrote only outside the old library footprint (the new blocks, its stack, V);
      [HA'] = HA plus the new id's keys; the new header [g] is represented at [m'] over the grown arena [pre ++ LA0];
      its ranges are pairwise apart and lie in the new blocks, which are apart from the old arena's *)
  Definition LU_NEW_HEAD : Prop :=
    forall (m m' : mem) (d : DS) (ps : list Z) (LA0 LBL pre : list block) (HA HA' : Z -> option Z) (g : gz_header),
      LIBX m d ps LA0 LBL HA ->
      ZtInvU.ztinv d ->
      (let id := zt_next_hid (d_t d) in
       forall k, k <> id -> k <> ZtRepU.hkey id 1 -> k <> ZtRepU.hkey id 2 -> k <> ZtRepU.hkey id 3 -> HA' k = HA k) ->
      ZtRepU.head_rep m' (pre ++ LA0) HA' (zt_next_hid (d_t d), g) ->
      ZtRepU.ranges_apart (ZtRepU.head_ranges HA' (zt_next_hid (d_t d), g)) ->
      ranges_in_blocks (ZtRepU.head_ranges HA' (zt_next_hid (d_t d), g)) pre ->
      blocks_apart pre LA0 ->
      (forall a, lib_fp ZtRepU.tfp d ps LA0 LBL HA a -> m' (wa a) = m (wa a)) ->
      LIBX m' (sd_t d (snd (zt_new_head (d_t d) g))) ps (pre ++ LA0) LBL HA'.

  Theorem lu_new_head : LU_NEW_HEAD.
  Proof.
    intros m m' d ps LA0 LBL pre HA HA' g LX ZI AG HR RN RIB BA FR.
    pose proof (lrx_frame_fine srep_def srep_inf ZtRepU.trep srep_def_frame srep_inf_frame ZtRepU.tfp trep_frame
                  m m' d ps LA0 LBL HA LX FR) as LX'.
    pose proof (LibRepP.lux_statics LX') as ST. pose proof (LibRepP.lux_trep LX') as TR. pose proof (LibRepP.lux_slot_rep LX') as SL. pose proof (LibRepP.lux_lbl_rel LX') as LR.
    pose proof (LibRepP.lux_perm LX') as PM. pose proof (LibRepP.lux_strm_tfp LX') as AP. pose proof (LibRepP.lux_la3 LX') as HL. pose proof (LibRepP.lux_h16 LX') as H16.
    pose proof (LibRepP.lux_ps16 LX') as P16. pose proof (LibRepP.lux_words_apart _ _ _ _ _ _ _ _ _ _ LX') as DW.
    pose proof (LibRepP.lux_ztinv _ _ _ _ _ _ _ _ _ _ LX') as ZIl.   (* P revision 3 (unit-d): the ztinv part *)
    pose proof (LibRepP.lux_bytes_tfp LX') as BT. pose proof (LibRepP.lux_def_blk LX') as DB. clear LX'.   (* route X on P (          ); b4t1: DB *)
    destruct ZI as ((HF & H1) & IB & DG & IHD & _). cbv zeta in AG.
    (* the new id is fresh: every old header id and every driver view's id is below it *)
    assert (FRESH : forall k, In k (map fst (zt_heads (d_t d))) -> 0 < k < zt_next_hid (d_t d)).
    { intros k Hk. apply in_map_iff in Hk. destruct Hk as ([k' g'] & <- & He). rewrite Forall_forall in HF. exact (HF _ He). }
    assert (NI : ~ In (zt_next_hid (d_t d)) (map fst (zt_heads (d_t d)))) by (intros Hk; specialize (FRESH _ Hk); lia).
    assert (NIB : ~ In (zt_next_hid (d_t d)) (map fst (zt_ibufs (d_t d)))).
    { intros Hk. apply in_map_iff in Hk. destruct Hk as ([k' b'] & E & He). cbn [fst] in E. subst k'. exact (NI (IB _ _ He)). }
    (* HA' agrees with HA at every key of an id below the new one (0 included) *)
    assert (AGK : forall k, 0 <= k < zt_next_hid (d_t d) -> keys_agree HA HA' k).
    { intros k Hk. unfold keys_agree, ZtRepU.hkey in *. split; [|split; [|split]]; apply AG; lia. }
    assert (AGH : forall k, In k (map fst (zt_heads (d_t d))) -> keys_agree HA HA' k).
    { intros k Hk. apply AGK. specialize (FRESH _ Hk). lia. }
    assert (L4 : (4 <= length LA0)%nat) by (destruct TR as (_ & (L4 & _) & _); exact L4).
    assert (AGHV : forall k, In k (map fst (zt_heads (d_t d))) \/ In k (map fst (zt_ibufs (d_t d))) -> keys_agree HA HA' k).
    { intros k [Hk|Hk]; [exact (AGH k Hk)|]. apply in_map_iff in Hk. destruct Hk as ([k' b'] & Ek & He). cbn [fst] in Ek. subst k'.
      exact (AGH k (IB _ _ He)). }
    pose proof (trep_ranges_new (d_t d) g pre LA0 HA HA' L4 NI NIB AGHV) as TRN.
    (* the new table's ranges are apart: old ones in LA0's blocks, new ones in pre's *)
    assert (RAll : ZtRepU.ranges_apart (ZtRepU.trep_ranges (snd (zt_new_head (d_t d) g)) (pre ++ LA0) HA')).
    { rewrite TRN. apply ranges_apart_app; [destruct TR as (_ & _ & _ & _ & _ & RA & _); exact RA| exact RN|].
      intros a b Ha Hb. destruct (trep_ranges_in _ _ _ _ _ TR Ha) as (b1 & Hb1 & R1). destruct (RIB b Hb) as (b2 & Hb2 & R2).
      destruct (BA b2 b1 Hb2 Hb1); lia. }
    assert (TR' : ZtRepU.trep m' (snd (zt_new_head (d_t d) g)) (pre ++ LA0) HA').
    { refine (NEW_HEAD m' m' (d_t d) LA0 (pre ++ LA0) HA HA' g pre TR _ NI NIB eq_refl AG HR RAll (fun a _ => eq_refl)).
      cbn [fst zt_new_head]. lia. }
    (* route X on P (          ): no byte payload meets the new table's footprint (old ranges: the old conjunct; new ones: in
       pre) *)
    assert (BT' : bytes_tfp_apart (d_h d) ps (ZtRepU.tfp (snd (zt_new_head (d_t d) g)) (pre ++ LA0) HA')).
    { intros i a bs Hi HBi Hs Ht. unfold ZtRepU.tfp in Ht. destruct Ht as [Ht|(r & Hr & Ha)]; [exact (BT i a bs Hi HBi Hs (or_introl Ht))|].
      rewrite TRN in Hr. apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (BT i a bs Hi HBi Hs (or_intror (ex_intro _ r (conj Hr Ha))))|].
      destruct (RIB r Hr) as (b2 & Hb2 & R2). destruct (SL i Hi) as (_ & _ & R).
      destruct HBi as [E|E]; rewrite E in R; destruct R as (_ & _ & IA);
        destruct (in_lib_arena_bytes _ _ _ _ IA Hs) as (b1 & Hb1 & R1); apply lib_arena_sub in Hb1; destruct (BA b2 b1 Hb2 Hb1); lia. }
    unfold librepPx. cbn [d_t d_h d_blocks sd_t].
    split; [exact ST|]. split; [split; [exact TR'|]|].
    - (* the slots: the same contents over the grown arena and HA' *)
      intros i Hi. destruct (SL i Hi) as (K & HP & R). split; [exact K|]. split; [exact HP|].
      assert (INE : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|] eqn:EP; try exact I.
      + destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arena_app; [lia| exact IA]]].
      + destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arena_app; [lia| exact IA]]].
      + destruct R as [IA SR]. split; [apply in_lib_arena_app; [lia| exact IA]|]. eapply srep_def_HA; [exact SR|].
        destruct (DG _ z ds INE EP) as [G0|[Gin _]].
        * rewrite G0. exact (proj1 (AGK 0 ltac:(lia))).
        * exact (proj1 (AGH _ Gin)).
      + destruct R as [IA SR]. split; [apply in_lib_arena_app; [lia| exact IA]|]. eapply srep_inf_HA; [exact SR|].
        destruct (IHD _ z st INE EP) as [G0|Gin].
        * rewrite G0. exact (proj1 (AGK 0 ltac:(lia))).
        * exact (proj1 (AGH _ Gin)).
    - split; [exact LR|]. split; [exact PM|].
      split; [| split; [rewrite length_app; lia| split; [exact H16| split; [exact P16| split; [exact DW| split; [exact (ztinv_new_head d g ZIl)| split; [exact BT'| exact DB]]]]]]].
      (* no live z_stream meets the new table's footprint *)
      intros i a Hi HLi Hs Ht. unfold ZtRepU.tfp in Ht. destruct Ht as [Ht|(r & Hr & Ha)]; [exact (AP i a Hi HLi Hs (or_introl Ht))|].
      rewrite TRN in Hr. apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (AP i a Hi HLi Hs (or_intror (ex_intro _ r (conj Hr Ha))))|].
      destruct (RIB r Hr) as (b2 & Hb2 & R2). destruct (SL i Hi) as (_ & _ & R).
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; cbn [lib_payload] in HLi; try discriminate HLi.
      + destruct R as [IA _]. destruct (in_lib_arena_strm _ _ _ IA Hs) as (b1 & Hb1 & R1). apply lib_arena_sub in Hb1.
        destruct (BA b2 b1 Hb2 Hb1); lia.
      + destruct R as [IA _]. destruct (in_lib_arena_strm _ _ _ IA Hs) as (b1 & Hb1 & R1). apply lib_arena_sub in Hb1.
        destruct (BA b2 b1 Hb2 Hb1); lia.
  Qed.
End LuNewHead.
