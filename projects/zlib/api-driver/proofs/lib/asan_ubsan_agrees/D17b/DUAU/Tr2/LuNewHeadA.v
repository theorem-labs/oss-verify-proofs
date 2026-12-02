(*                      (                        ,            's YES          ): the AU KIT D17b/DUAU/Tr2/LuNewHeadA.v =
   the RELABEL (                                                , TOOLS         ; paths only) of the placed ASan r2
   D17b/DUA/Tr2/LuNewHeadA.v (0 replay lines; walk-free: no AddrA name, no psegs; AddrA / DAImg only by import, now
   AddrAU / DAUImg). `      `: only REVIEW-VOCAB (3 lines: the ArmStmtA import and ArmStmtA.mem in the two Section
   variables' types; AU ArmStmtA.mem is the same `word -> option byte`). Same names and statements. At the AU instance
   its three Section hypotheses are proved: NEW_HEAD = ZtLawsPfA.trepA_new_head_ok, SDHA = ZdRepLawsA.srep_defA_ha,
   SIHA = ZiRepLawsA.srep_infA_ha. User: sites/au/igethdr_siteA_r2_proof.v (its NEW_HEAD hypothesis). The ASan header
   follows. *)
(* mmap-port (ASan arms 8 / 18's hd_new, r0           ): THE PROOF of ZtLawsA.LU_NEW_HEAD_A at the concrete tables
   (DUA/ZtRepA's trepA / tfpA), the ASan port of        's DU/LuNewHeadU.lu_new_head (          item 6: pc-inflate fits,
   mmap-port proves; pc-inflate        rider). Section hypotheses:
   - [NEW_HEAD] : ZtLawsA.TREP_NEW_HEAD_A, the table law (its own owner; cited, not proved here);
   - [SDHA] / [SIHA] : LibRepA.SREP_DEF_HA_A / SREP_INF_HA_A, a stream's representation reads HA only at its own header
     id (proved at the instance as ZdRepLawsA.srep_defA_ha / ZiRepLawsA.srep_infA_ha). They are NOT in rep_lawsA.
   hd_new is a model step (one memory), so the table law is used with m' = m and the trivial keepsA; LU_NEW_HEAD_A's
   rep_lawsA premise is not needed. [ztinvA_new_head] is DslSpec/LibRepP.ztinv_new_head's text at the ASan state. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ZtRepA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(* ===================================================================== *)
(** ** the model invariant at a new header (LibRepP.ztinv_new_head)     *)
(* ===================================================================== *)
Lemma zi_hd_update_idsA : forall l id h x, In x (map fst (hd_update l id h)) -> x = id \/ In x (map fst l).
Proof.
  induction l as [|[i g] l IH]; intros id h x H; cbn [hd_update map fst In] in *.
  - destruct H as [<-|[]]; left; reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In] in H.
    + destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
    + destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH id h x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Lemma zi_hd_update_ids_inA : forall l id h x, In x (map fst l) -> In x (map fst (hd_update l id h)).
Proof.
  induction l as [|[i g] l IH]; intros id h x H; cbn [hd_update map fst In] in *; [destruct H|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In]; destruct H as [E|H]; auto.
Qed.
Lemma zi_hd_lookup_otherA : forall l id h x, x <> id -> hd_lookup (hd_update l id h) x = hd_lookup l x.
Proof.
  induction l as [|[i g] l IH]; intros id h x NE; cbn [hd_update hd_lookup].
  - destruct (Z.eqb_spec id x) as [E|_]; [congruence| reflexivity].
  - destruct (Z.eqb_spec i id) as [->|NE2]; cbn [hd_lookup].
    + destruct (Z.eqb_spec id x) as [E|_]; [congruence| reflexivity].
    + destruct (Z.eqb_spec i x); [reflexivity| apply IH; exact NE].
Qed.
Lemma ztinvA_new_head : forall (d : DS) g, ZtInvU.ztinv d -> ZtInvU.ztinv (sd_t d (snd (zt_new_head (d_t d) g))).
Proof.
  intros d g H. pose proof H as ((HF & N1) & IB & DG & IH & IV & FT & XL & RD & RI & WB & DH).
  assert (BEL : forall x, In x (map fst (zt_heads (d_t d))) -> 0 < x < zt_next_hid (d_t d)).
  { intros x Hx. apply in_map_iff in Hx. destruct Hx as (e & <- & He). exact (proj1 (Forall_forall _ _) HF e He). }
  unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS,
    ZtInvU.IHDR_VIEW, ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES,
    ZtInvU.DEF_HDRP in *.
  cbn [sd_t d_t d_h zt_new_head snd zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [split; [| lia]|].
  { apply Forall_forall. intros e He. assert (Hx : In (fst e) (map fst (hd_update (zt_heads (d_t d)) (zt_next_hid (d_t d)) g)))
      by (apply in_map; exact He).
    destruct (zi_hd_update_idsA _ _ _ _ Hx) as [E|E]; [rewrite E; lia| specialize (BEL _ E); lia]. }
  split; [intros id b Hb; apply zi_hd_update_ids_inA; exact (IB id b Hb)|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [exact RD| split; [exact RI| split; [exact WB|]]]]]]]].
  5: { intros e z ds Hin Hp. pose proof (DH e z ds Hin Hp) as D.
       assert (NE : ds_gzhead ds <> zt_next_hid (d_t d))
         by (destruct (DG e z ds Hin Hp) as [G0|[Gin _]]; [rewrite G0; lia| specialize (BEL _ Gin); lia]).
       unfold ZtInvU.def_hdr_ok in *. cbn [zt_heads]. rewrite zi_hd_lookup_otherA by exact NE. exact D. }
  - intros e z ds Hin Hp. destruct (DG e z ds Hin Hp) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [apply zi_hd_update_ids_inA; exact Gin|].
    rewrite zi_hd_lookup_otherA by (specialize (BEL _ Gin); lia). exact GN.
  - intros e z st Hin Hp. destruct (IH e z st Hin Hp) as [G0|Gin]; [left; exact G0| right]. apply zi_hd_update_ids_inA. exact Gin.
  - intros e z st Hin Hp NZ. destruct (IH e z st Hin Hp) as [G0|Gin]; [contradiction|].
    rewrite zi_hd_lookup_otherA by (specialize (BEL _ Gin); lia). exact (FT e z st Hin Hp NZ).
  - intros e z ds Hin Hp NZ. destruct (DG e z ds Hin Hp) as [G0|[Gin _]]; [contradiction|].
    rewrite zi_hd_lookup_otherA by (specialize (BEL _ Gin); lia). exact (XL e z ds Hin Hp NZ).
Qed.

(* ===================================================================== *)
(** ** the arena and the tables' ranges (DU/LuNewHeadU's, at ZtRepA)     *)
(* ===================================================================== *)
Lemma pay_arena_InLA : forall (b : ablk3) LA, In b (A_hsiteS.pay_arenaA LA) -> In b LA.
Proof. intros b LA H. unfold A_hsiteS.pay_arenaA in H. rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H. Qed.
Lemma lib_arena_InLA : forall (b : ablk3) LA, In b (lib_arenaA LA) -> In b LA.
Proof. intros b LA H. unfold lib_arenaA in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

Lemma in_lib_arenaA_app : forall (pre LA : list ablk3) pv n, (4 <= length LA)%nat -> in_lib_arenaA LA pv n ->
  in_lib_arenaA (pre ++ LA) pv n.
Proof.
  induction pre as [|b pre IH]; intros LA pv n HL H; [exact H|]. cbn [app].
  apply LibRepAP.in_lib_arenaA_cons; [rewrite length_app; lia| apply IH; assumption].
Qed.

Lemma hd_update_freshLA : forall (l : list (Z * gz_header)) id h, ~ In id (map fst l) -> hd_update l id h = l ++ [(id, h)].
Proof.
  induction l as [|[i x] l IH]; intros id h NI; [reflexivity|]. cbn [hd_update map fst In] in *.
  destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|]. rewrite IH by tauto. reflexivity.
Qed.

Lemma sc_win_blkA_app : forall (pre LA : list ablk3), (4 <= length LA)%nat -> sc_win_blkA (pre ++ LA) = sc_win_blkA LA.
Proof. intros pre LA HL. unfold sc_win_blkA. rewrite length_app, nth_error_app2 by lia. f_equal. lia. Qed.

(** the four keys of header [k] agree *)
Definition keys_agreeA (HA HA' : Z -> option Z) (k : Z) : Prop :=
  HA' k = HA k /\ HA' (hkeyA k 1) = HA (hkeyA k 1) /\ HA' (hkeyA k 2) = HA (hkeyA k 2) /\ HA' (hkeyA k 3) = HA (hkeyA k 3).

Lemma head_rangesA_agree : forall HA HA' k g, keys_agreeA HA HA' k -> head_rangesA HA' (k, g) = head_rangesA HA (k, g).
Proof. intros HA HA' k g (A0 & A1 & A2 & A3). unfold head_rangesA, obuf_rangeA. rewrite A0, A1, A2, A3. reflexivity. Qed.

Lemma flat_map_head_rangesA_agree : forall HA HA' (l : list (Z * gz_header)), (forall k, In k (map fst l) -> keys_agreeA HA HA' k) ->
  flat_map (head_rangesA HA') l = flat_map (head_rangesA HA) l.
Proof.
  intros HA HA'. induction l as [|[k g] l IH]; intros AG; [reflexivity|]. cbn [flat_map].
  rewrite (head_rangesA_agree HA HA' k g (AG k (or_introl eq_refl))). f_equal. apply IH. intros k' Hk. apply AG. right. exact Hk.
Qed.

Lemma hd_lookup_snoc_otherLA : forall (l : list (Z * gz_header)) id g k, k <> id -> hd_lookup (l ++ [(id, g)]) k = hd_lookup l k.
Proof.
  induction l as [|[i x] l IH]; intros id g k NE; cbn [app hd_lookup].
  - rewrite (proj2 (Z.eqb_neq id k)) by congruence. reflexivity.
  - destruct (i =? k); [reflexivity| apply IH; exact NE].
Qed.

(** the driver views' ranges do not move when a new header joins (their ids are not the new one) *)
Lemma flat_map_view_rangesA_agree : forall HA HA' t t' (l : list (Z * ibufs)),
  (forall k, In k (map fst l) -> keys_agreeA HA HA' k /\ hd_lookup (zt_heads t') k = hd_lookup (zt_heads t) k) ->
  flat_map (view_rangesA HA' t') l = flat_map (view_rangesA HA t) l.
Proof.
  intros HA HA' t t'. induction l as [|[k b] l IH]; intros AG; [reflexivity|]. cbn [flat_map].
  destruct (AG k (or_introl eq_refl)) as ((A0 & A1 & A2 & A3) & EL). f_equal.
  - unfold view_rangesA, obuf_rangeA. rewrite EL, A1, A2, A3. reflexivity.
  - apply IH. intros k' Hk. apply AG. right. exact Hk.
Qed.

(** the new table's ranges: the old ones, then the new header's *)
Lemma trep_rangesA_new : forall t g (pre LA0 : list ablk3) HA HA', (4 <= length LA0)%nat ->
  ~ In (zt_next_hid t) (map fst (zt_heads t)) -> ~ In (zt_next_hid t) (map fst (zt_ibufs t)) ->
  (forall k, In k (map fst (zt_heads t)) \/ In k (map fst (zt_ibufs t)) -> keys_agreeA HA HA' k) ->
  trep_rangesA (snd (zt_new_head t g)) (pre ++ LA0) HA' = trep_rangesA t LA0 HA ++ head_rangesA HA' (zt_next_hid t, g).
Proof.
  intros t g pre LA0 HA HA' L4 NI NIB AG. unfold trep_rangesA.
  rewrite (flat_map_view_rangesA_agree HA HA' t (snd (zt_new_head t g)) (zt_ibufs t)).
  2:{ intros k Hk. split; [apply AG; right; exact Hk|]. unfold zt_new_head. cbn [snd zt_heads].
      rewrite hd_update_freshLA by exact NI. apply hd_lookup_snoc_otherLA. intros E. subst k. exact (NIB Hk). }
  unfold zt_new_head. cbn [snd zt_heads zt_ibufs].
  rewrite sc_win_blkA_app by exact L4. rewrite hd_update_freshLA by exact NI. rewrite flat_map_app.
  rewrite (flat_map_head_rangesA_agree HA HA' (zt_heads t) (fun k Hk => AG k (or_introl Hk))). cbn [flat_map].
  rewrite app_nil_r, !app_assoc. reflexivity.
Qed.

Lemma ranges_apartA_app : forall A B, ranges_apartA A -> ranges_apartA B ->
  (forall a b, In a A -> In b B -> fst a + snd a <= fst b \/ fst b + snd b <= fst a) -> ranges_apartA (A ++ B).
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

Section Ranges.
  Context {rc : runConstT}.
  (** every range of a represented table lies in one arena block, past its header *)
  Lemma obuf_rangeA_in : forall m LA HA key o r, obuf_cellsA m LA HA key o -> In r (obuf_rangeA HA key o) ->
    exists b, In b LA /\ ab3_addr b + 16 <= fst r /\ fst r + snd r <= ab3_addr b + ab3_size b.
  Proof.
    intros m LA HA key [l|] r OC Hr; [| cbn in Hr; destruct Hr].
    destruct OC as (p & Hp & (b & Hb & -> & Rb) & _). unfold obuf_rangeA in Hr. rewrite Hp in Hr.
    destruct Hr as [<-|[]]. exists b. split; [apply pay_arena_InLA; exact Hb|]. cbn [fst snd]. lia.
  Qed.

  Lemma trep_rangesA_in : forall m t LA HA r, trepA m t LA HA -> In r (trep_rangesA t LA HA) ->
    exists b, In b LA /\ ab3_addr b + 16 <= fst r /\ fst r + snd r <= ab3_addr b + ab3_size b.
  Proof.
    intros m t LA HA r (IHR & WR & FH & _ & _ & _ & _ & FV & _) Hr. unfold trep_rangesA in Hr.
    apply in_app_or in Hr. destruct Hr as [Hr|Hr].
    - destruct WR as (L4 & b & Hb & Sz & _). rewrite Hb in Hr. destruct Hr as [<-|[]].
      exists b. split; [unfold sc_win_blkA in Hb; eapply nth_error_In; exact Hb|]. cbn [fst snd]. lia.
    - apply in_app_or in Hr. destruct Hr as [Hr|Hr].
      { apply in_flat_map in Hr. destruct Hr as ([k b] & He & Hr). rewrite Forall_forall in FV.
        destruct (FV _ He) as (OE & ON & OC). unfold view_rangesA in Hr.
        apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_rangeA_in _ _ _ _ _ _ OE Hr)|].
        apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_rangeA_in _ _ _ _ _ _ ON Hr)| exact (obuf_rangeA_in _ _ _ _ _ _ OC Hr)]. }
      apply in_flat_map in Hr. destruct Hr as ([k g] & He & Hr). rewrite Forall_forall in FH.
      destruct (FH _ He) as (Kp & (s & Hs & IA & _) & OE & ON & OC). unfold head_rangesA in Hr. rewrite Hs in Hr.
      apply in_app_or in Hr. destruct Hr as [Hr|Hr].
      + destruct Hr as [<-|[]]. destruct IA as (b & Hb & -> & Rb). exists b. split; [apply pay_arena_InLA; exact Hb|].
        cbn [fst snd]. lia.
      + apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_rangeA_in _ _ _ _ _ _ OE Hr)|].
        apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_rangeA_in _ _ _ _ _ _ ON Hr)| exact (obuf_rangeA_in _ _ _ _ _ _ OC Hr)].
  Qed.
End Ranges.

(* ===================================================================== *)
(** ** THE LAW                                                           *)
(* ===================================================================== *)
Section LuNewHeadA.
  Context {rc : runConstT}.
  Variable srep_defA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis NEW_HEAD : ZtLawsA.TREP_NEW_HEAD_A.
  Hypothesis SDHA : SREP_DEF_HA_A srep_defA.
  Hypothesis SIHA : SREP_INF_HA_A srep_infA.

  Theorem lu_new_headA : ZtLawsA.LU_NEW_HEAD_A srep_defA srep_infA.
  Proof.
    intros _ m d ps LA0 LBL pre HA HA' g LX AG HR RN RIB BA.
    pose proof LX as ((ST & FA) & (TR & SL) & LR & PM & AP & L4 & H16 & P16 & SW & ZI & BT).
    pose proof ZI as ((HF & H1) & IB & DG & IHD & _).
    cbv zeta in AG.
    (* the new id is fresh: every old header id and every driver view's id is below it *)
    assert (FRESH : forall k, In k (map fst (zt_heads (d_t d))) -> 0 < k < zt_next_hid (d_t d)).
    { intros k Hk. apply in_map_iff in Hk. destruct Hk as ([k' g'] & <- & He). rewrite Forall_forall in HF. exact (HF _ He). }
    assert (NI : ~ In (zt_next_hid (d_t d)) (map fst (zt_heads (d_t d)))) by (intros Hk; specialize (FRESH _ Hk); lia).
    assert (NIB : ~ In (zt_next_hid (d_t d)) (map fst (zt_ibufs (d_t d)))).
    { intros Hk. apply in_map_iff in Hk. destruct Hk as ([k' b'] & E & He). cbn [fst] in E. subst k'. exact (NI (IB _ _ He)). }
    (* HA' agrees with HA at every key of an id below the new one (0 included) *)
    assert (AGK : forall k, 0 <= k < zt_next_hid (d_t d) -> keys_agreeA HA HA' k).
    { intros k Hk. unfold keys_agreeA, hkeyA in *. split; [|split; [|split]]; apply AG; lia. }
    assert (AGH : forall k, In k (map fst (zt_heads (d_t d))) -> keys_agreeA HA HA' k).
    { intros k Hk. apply AGK. specialize (FRESH _ Hk). lia. }
    assert (AGHV : forall k, In k (map fst (zt_heads (d_t d))) \/ In k (map fst (zt_ibufs (d_t d))) -> keys_agreeA HA HA' k).
    { intros k [Hk|Hk]; [exact (AGH k Hk)|]. apply in_map_iff in Hk. destruct Hk as ([k' b'] & Ek & He). cbn [fst] in Ek.
      subst k'. exact (AGH k (IB _ _ He)). }
    pose proof (trep_rangesA_new (d_t d) g pre LA0 HA HA' L4 NI NIB AGHV) as TRN.
    (* the new table's ranges are apart: old ones in LA0's blocks, new ones in pre's *)
    assert (RAll : ranges_apartA (trep_rangesA (snd (zt_new_head (d_t d) g)) (pre ++ LA0) HA')).
    { rewrite TRN. apply ranges_apartA_app; [destruct TR as (_ & _ & _ & _ & _ & RA & _); exact RA| exact RN|].
      intros a b Ha Hb. destruct (trep_rangesA_in _ _ _ _ _ TR Ha) as (b1 & Hb1 & R1). destruct (RIB b Hb) as (b2 & Hb2 & R2).
      destruct (BA b2 b1 Hb2 Hb1); lia. }
    assert (TR' : trepA m (snd (zt_new_head (d_t d) g)) (pre ++ LA0) HA').
    { refine (NEW_HEAD m m (d_t d) LA0 (pre ++ LA0) HA HA' g pre TR _ NI NIB eq_refl AG HR RAll
                (fun a _ _ => conj eq_refl (fun X => X))).
      cbn [fst zt_new_head]. lia. }
    (* no byte payload meets the new table's footprint (old ranges: the old conjunct; new ones: in pre) *)
    assert (BT' : bytes_tfp_apartA (d_h d) ps (tfpA (snd (zt_new_head (d_t d) g)) (pre ++ LA0) HA')).
    { intros i a bs Hi HBi Hs Ht. unfold tfpA in Ht.
      destruct Ht as [Ht|(r & Hr & Ha)]; [exact (BT i a bs Hi HBi Hs (or_introl Ht))|].
      rewrite TRN in Hr. apply in_app_or in Hr.
      destruct Hr as [Hr|Hr]; [exact (BT i a bs Hi HBi Hs (or_intror (ex_intro _ r (conj Hr Ha))))|].
      destruct (RIB r Hr) as (b2 & Hb2 & R2). destruct (SL i Hi) as (_ & _ & R).
      destruct HBi as [E|E]; rewrite E in R; destruct R as (_ & _ & IA);
        destruct (LibRepAP.in_lib_arenaA_bytes _ _ _ _ IA Hs) as (b1 & Hb1 & R1); apply lib_arena_InLA in Hb1;
        destruct (BA b2 b1 Hb2 Hb1); lia. }
    unfold librepAx. cbn [d_t d_h d_blocks sd_t].
    split; [split; [exact ST| exact FA]|]. split; [split; [exact TR'|]|].
    - (* the slots: the same contents over the grown arena and HA' *)
      intros i Hi. destruct (SL i Hi) as (K & HP & R). split; [exact K|]. split; [exact HP|].
      assert (INE : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|] eqn:EP; try exact I.
      + destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arenaA_app; [exact L4| exact IA]]].
      + destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arenaA_app; [exact L4| exact IA]]].
      + destruct R as [IA SR]. split; [apply in_lib_arenaA_app; [exact L4| exact IA]|]. eapply SDHA; [exact SR|].
        destruct (DG _ z ds INE EP) as [G0|[Gin _]].
        * rewrite G0. exact (proj1 (AGK 0 ltac:(lia))).
        * exact (proj1 (AGH _ Gin)).
      + destruct R as [IA SR]. split; [apply in_lib_arenaA_app; [exact L4| exact IA]|]. eapply SIHA; [exact SR|].
        destruct (IHD _ z st INE EP) as [G0|Gin].
        * rewrite G0. exact (proj1 (AGK 0 ltac:(lia))).
        * exact (proj1 (AGH _ Gin)).
    - split; [exact LR|]. split; [exact PM|].
      split; [| split; [rewrite length_app; lia| split; [exact H16| split; [exact P16| split; [exact SW|
                                                          split; [exact (ztinvA_new_head d g ZI)| exact BT']]]]]].
      (* no live z_stream meets the new table's footprint *)
      intros i a Hi HLi Hs Ht. unfold tfpA in Ht.
      destruct Ht as [Ht|(r & Hr & Ha)]; [exact (AP i a Hi HLi Hs (or_introl Ht))|].
      rewrite TRN in Hr. apply in_app_or in Hr.
      destruct Hr as [Hr|Hr]; [exact (AP i a Hi HLi Hs (or_intror (ex_intro _ r (conj Hr Ha))))|].
      destruct (RIB r Hr) as (b2 & Hb2 & R2). destruct (SL i Hi) as (_ & _ & R).
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; cbn [lib_payload] in HLi; try discriminate HLi.
      + destruct R as [IA _]. destruct (LibRepAP.in_lib_arenaA_strm _ _ _ IA Hs) as (b1 & Hb1 & R1).
        apply lib_arena_InLA in Hb1. destruct (BA b2 b1 Hb2 Hb1); lia.
      + destruct R as [IA _]. destruct (LibRepAP.in_lib_arenaA_strm _ _ _ IA Hs) as (b1 & Hb1 & R1).
        apply lib_arena_InLA in Hb1. destruct (BA b2 b1 Hb2 Hb1); lia.
  Qed.
End LuNewHeadA.
