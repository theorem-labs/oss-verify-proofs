(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_supd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import HdNewTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2 HdNew_r2 dsethdr_siteOSU.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.
Module LibInvDS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.
Module LibBlkMapS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.
Module ZtInvUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
Module ZdRdiBlkDefUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.
Module BlkDefS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma unsigned_lit_dtS : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small. exact Hz.
Qed.
Lemma In_set_nthS {A} : forall (l : list A) i v x, In x (set_nth i l v) -> x = v \/ In x l.
Proof.
  induction l as [|y l IH]; intros [|i] v x H; cbn in H.
  - contradiction.
  - contradiction.
  - destruct H as [H|H]; [left; congruence| right; right; exact H].
  - destruct H as [H|H]; [right; left; exact H|]. destruct (IH i v x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Lemma NoDup_map_eqS {A B} (f : A -> B) : forall l x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|]. cbn in ND. inversion ND as [|a' l' NI ND']; subst.
  destruct Hx as [<-|Hx], Hy as [<-|Hy]; [reflexivity| | |].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.
Lemma ztinv_def_keepS : forall (d : DS) (i : N) z ds ds' n,
  ZtInvUS.ztinv d -> nthN i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
  (N.to_nat i < length (d_h d))%nat ->
  ds_gzhead ds' = ds_gzhead ds -> ds_wrap ds' = ds_wrap ds -> ds_status ds' = ds_status ds -> ds_gzindex ds' = ds_gzindex ds ->
  ZtInvUS.ztinv (def_slot_set d i z ds' n).
Proof.
  intros d i z ds ds' n ZT NTH LEN EG EW ES EI.
  assert (IN0 : In {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} (d_h d))
    by (rewrite <- NTH, nthN_nth; apply nth_In; exact LEN).
  assert (INV : forall x, In x (d_h (def_slot_set d i z ds' n)) ->
                  x = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := n |} \/ In x (d_h d)).
  { intros x Hx. unfold def_slot_set in Hx. cbn in Hx. rewrite set_nthN_set_nth in Hx. exact (In_set_nthS _ _ _ _ Hx). }
  destruct ZT as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13).
  unfold ZtInvUS.ztinv, ZtInvUS.HDR_IDS_FRESH, ZtInvUS.IBUF_IDS, ZtInvUS.DEF_GZHEAD_NUL, ZtInvUS.INF_HEAD_IDS, ZtInvUS.IHDR_VIEW,
    ZtInvUS.INF_HEAD_FIT, ZtInvUS.DEF_GZHEAD_XLEN, ZtInvUS.HEAD_ROLES, ZtInvUS.INF_CAR, ZtInvUS.WIN_BYTES, ZtInvUS.DEF_HDRP,
    ZtInvUS.GZ_SLOT_MODE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE in *.
  assert (ET : DState.d_t (def_slot_set d i z ds' n) = DState.d_t d) by reflexivity. rewrite ET.
  split; [exact Z1|]. split; [exact Z2|].
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp. injection Hp as <- <-. rewrite EG. exact (Z3 _ z ds IN0 eq_refl).
    - exact (Z3 x z0 ds0 Hx' Hp). }
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z4 x z0 st0 Hx' Hp)]. }
  split; [exact Z5|].
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z6 x z0 st0 Hx' Hp)]. }
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp. injection Hp as <- <-. rewrite EG. intros NZ. exact (Z7 _ z ds IN0 eq_refl NZ).
    - exact (Z7 x z0 ds0 Hx' Hp). }
  split.
  { destruct Z8 as [Z8a Z8b]. split.
    - intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
      + cbn in Hp. injection Hp as <- <-. rewrite EG. exact (Z8a _ z ds IN0 eq_refl).
      + exact (Z8a x z0 ds0 Hx' Hp).
    - intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z8b x z0 st0 Hx' Hp)]. }
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z9 x z0 st0 Hx' Hp)]. }
  split; [exact Z10|].
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp |- *. injection Hp as <- <-. pose proof (Z11 _ z ds IN0 eq_refl) as H. cbn in H.
      unfold ZtInvUS.def_hdr_ok, DeflateHdrpDef.HDRP in *. rewrite EG, EW, ES, EI. exact H.
    - exact (Z11 x z0 ds0 Hx' Hp). }
  split.
  { intros x g Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z12 x g Hx' Hp)]. }
  exact Z13.    
Qed.
Lemma dinv_def_keepS : forall (d : DS) (i : N) z ds' n,
  dinv d -> 0 <= n < 2^64 -> dinv (def_slot_set d i z ds' n).
Proof.
  intros d i z ds' n D Hn. pose proof (vw_h_len _ (di_wf _ D)) as Hlen. unfold def_slot_set.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply LibInvDS.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; unfold K_DEF; lia].
  - rewrite set_nthN_set_nth. apply LibInvDS.Forall_set_nth; [exact (di_h0 _ D)| cbn; unfold K_DEF; intros H; lia].
  - rewrite set_nthN_set_nth. apply LibInvDS.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; discriminate E].
Qed.
Lemma hs_rel_set_hpS : forall (hp : option DslZlibS.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> 0 <= pv < 2^64 -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *.
    destruct R1 as (R1a & R1b & R1c & R1d). rewrite EK, EN. split; [exact R1a|]. split; [exact (EP p R1b R1c)|].
    split; [exact R1c| exact R1d].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.
Lemma vm_rel_sd_hS : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c hs,
  vm_rel hp PAY CFG d c -> hs_rel hp hs (mv_h c) -> vm_rel hp PAY CFG (sd_h d hs) c.
Proof.
  intros hp PAY CFG d c hs R H.
  pose proof R as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20
                   & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
  unfold vm_rel. cbn -[zlength]. tauto.
Qed.
Lemma slots_blks_set_sameS : forall (hs : list (handle DslZlibS.zobj)) i e',
  (i < length hs)%nat -> LibInvDS.obj_blks (h_p e') = LibInvDS.obj_blks (h_p (nth i hs h_empty)) ->
  LibInvDS.slots_blks (set_nth i hs e') = LibInvDS.slots_blks hs.
Proof.
  induction hs as [|x hs IH]; intros [|i] e' Hi E; cbn in Hi |- *; try lia.
  - unfold LibInvDS.slots_blks in *. cbn. rewrite E. reflexivity.
  - unfold LibInvDS.slots_blks in *. cbn. f_equal. apply IH; [lia| exact E].
Qed.
Lemma blk_ivls_forallS : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (ZdStmt2DU.blk_ivls L ids).
Proof.
  intros L ids P. unfold ZdStmt2DU.blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.
Lemma outside_blk_ivlsS : forall L ids (W : list ivl) a,
  (forall b blk, In b ids -> L b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)) -> outside W a ->
  outside (ZdStmt2DU.blk_ivls L ids ++ W) a.
Proof.
  intros L ids. unfold ZdStmt2DU.blk_ivls. induction ids as [|b ids IH]; intros W a H O; cbn [flat_map]; [exact O|].
  rewrite <- app_assoc. destruct (L b) as [blk|] eqn:E; cbn [app].
  - cbn [outside]. split; [exact (H b blk (or_introl eq_refl) E)|].
    apply IH; [intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E')| exact O].
  - apply IH; [intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E')| exact O].
Qed.
Lemma disjoint_blk_ivlsS : forall L ids (W : list ivl) A n,
  (forall b blk, In b ids -> L b = Some blk -> A + n <= blk_addr blk \/ blk_addr blk + blk_size blk <= A) ->
  disjoint_from W A n -> disjoint_from (ZdStmt2DU.blk_ivls L ids ++ W) A n.
Proof.
  intros L ids. unfold ZdStmt2DU.blk_ivls. induction ids as [|b ids IH]; intros W A n H O; cbn [flat_map]; [exact O|].
  rewrite <- app_assoc. destruct (L b) as [blk|] eqn:E; cbn [app].
  - cbn [disjoint_from]. split; [exact (H b blk (or_introl eq_refl) E)|].
    apply IH; [intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E')| exact O].
  - apply IH; [intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E')| exact O].
Qed.
Lemma lrem_subS : forall b bl LBL x, LibBlkMapS.lbl_rel bl LBL -> In x (LibBlkMapS.lrem b bl LBL) -> In x LBL.
Proof.
  intros b bl LBL x Hr Hx. destruct (LibBlkMapS.bmap bl LBL b) as [blk|] eqn:E.
  - eapply Permutation_in; [exact (LibBlkMapS.lrem_perm b bl LBL blk Hr E)| right; exact Hx].
  - rewrite (LibBlkMapS.lrem_none b bl LBL Hr E) in Hx. exact Hx.
Qed.
Lemma lrems_subS : forall F bl LBL x, LibBlkMapS.lbl_rel bl LBL -> In x (LibBlkMapS.lrems F bl LBL) -> In x LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL x Hr Hx; cbn in Hx; [exact Hx|].
  apply (lrem_subS b bl LBL x Hr). eapply IH; [apply LibBlkMapS.lrem_brem_rel; exact Hr| exact Hx].
Qed.
Lemma lrem_NoDupS : forall b bl LBL, LibBlkMapS.lbl_rel bl LBL -> List.NoDup LBL -> List.NoDup (LibBlkMapS.lrem b bl LBL).
Proof.
  intros b bl LBL Hr ND. destruct (LibBlkMapS.bmap bl LBL b) as [blk|] eqn:E.
  - pose proof (Permutation_NoDup (Permutation_sym (LibBlkMapS.lrem_perm b bl LBL blk Hr E)) ND) as N2.
    inversion N2; assumption.
  - rewrite (LibBlkMapS.lrem_none b bl LBL Hr E). exact ND.
Qed.
Lemma lrems_notinS : forall F bl LBL b blk, LibBlkMapS.lbl_rel bl LBL -> List.NoDup (map fst bl) -> List.NoDup LBL ->
  In b F -> LibBlkMapS.bmap bl LBL b = Some blk -> ~ In blk (LibBlkMapS.lrems F bl LBL).
Proof.
  induction F as [|b0 F IH]; intros bl LBL b blk Hr ND NL Hb E Hin; [destruct Hb|]. cbn in Hin.
  destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (Permutation_NoDup (Permutation_sym (LibBlkMapS.lrem_perm b0 bl LBL blk Hr E)) NL) as N2.
    inversion N2 as [|? ? NI _]; subst. apply NI.
    eapply lrems_subS; [apply LibBlkMapS.lrem_brem_rel; exact Hr| exact Hin].
  - destruct Hb as [Hb|Hb]; [exfalso; exact (NE (eq_sym Hb))|].
    eapply (IH (LibBlkMapS.brem b0 bl) (LibBlkMapS.lrem b0 bl LBL) b blk);
      [apply LibBlkMapS.lrem_brem_rel; exact Hr| apply LibBlkMapS.NoDup_brem; exact ND| apply lrem_NoDupS; [exact Hr| exact NL]
      | exact Hb| | exact Hin].
    rewrite LibBlkMapS.brem_remove. rewrite (LibBlkMapS.bmap_rem b0 bl LBL b ND NE Hr). exact E.
Qed.
Lemma rauxv_ok_frameS {rc : runConstT} : forall (m m' : mem) B,
  rauxv_ok m B ->
  (forall a, (B <= a < 2^64 \/ RAUXV_CELL <= a < RAUXV_CELL + 8) ->
     m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None)) ->
  rauxv_ok m' B.
Proof.
  intros m m' B (av & vs & r & rnd & C & BA & BS & R1 & R2 & R3 & R4 & R5 & R6) AG.
  exists av, vs, r, rnd. split; [| split; [| split]].
  - eapply rw_cells_agree'; [exact C|]. intros a Ha. apply AG. right. cbn in Ha. lia.
  - eapply bytes_at_agree'; [exact BA|]. intros a Ha. apply AG. left.
    rewrite u64s_length in Ha. lia.
  - eapply bytes_at_agree'; [exact BS|]. intros a Ha. apply AG. left. rewrite length_le8 in Ha. cbn in Ha. lia.
  - exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))).
Qed.

Lemma hd_update_freshS : forall l id (h : gz_header), Forall (fun e : Z * gz_header => fst e < id) l -> hd_update l id h = l ++ [(id, h)].
Proof.
  induction l as [|[i x] l IH]; intros id h F; cbn; [reflexivity|].
  inversion F as [|? ? F1 F2]; subst. cbn in F1. destruct (Z.eqb_spec i id) as [E|E]; [lia|]. f_equal. apply IH. exact F2.
Qed.
Lemma hd_lookup_app_neS : forall l id (h : gz_header) x, x <> id -> hd_lookup (l ++ [(id, h)]) x = hd_lookup l x.
Proof.
  induction l as [|[i y] l IH]; intros id h x NE; cbn.
  - destruct (Z.eqb_spec id x) as [E|E]; [congruence| reflexivity].
  - destruct (i =? x); [reflexivity| apply IH; exact NE].
Qed.
Lemma hd_lookup_app_newS : forall l id (h : gz_header), ~ In id (map fst l) -> hd_lookup (l ++ [(id, h)]) id = h.
Proof.
  induction l as [|[i y] l IH]; intros id h NI; cbn.
  - rewrite Z.eqb_refl. reflexivity.
  - cbn in NI. destruct (Z.eqb_spec i id) as [E|E]; [exfalso; apply NI; left; exact E|].
    apply IH. intros H. apply NI. right. exact H.
Qed.

Lemma dsh_factsS : forall ds hid,
  LibInvDS.def_blks (fst (deflateSetHeader_m ds hid)) = LibInvDS.def_blks ds
  /\ (fst (deflateSetHeader_m ds hid) = ds \/ (fst (deflateSetHeader_m ds hid) = set_gzhead ds hid /\ ds_wrap ds = 2)).
Proof.
  intros ds hid. unfold deflateSetHeader_m.
  destruct (Deflate.deflateStateCheck ds || negb (ds_wrap ds =? 2))%bool eqn:E; cbn [fst].
  - split; [reflexivity| left; reflexivity].
  - apply orb_false_iff in E. destruct E as [_ E]. apply negb_false_iff, Z.eqb_eq in E.
    split; [reflexivity| right; split; [reflexivity| exact E]].
Qed.

Lemma blk_sethdrS : forall ds hid, ZdRdiBlkDefUS.dsk_blk ds -> ZdRdiBlkDefUS.dsk_blk (fst (deflateSetHeader_m ds hid)).
Proof.
  intros ds hid B. unfold deflateSetHeader_m.
  destruct (Deflate.deflateStateCheck ds || negb (ds_wrap ds =? 2))%bool; cbn [fst]; exact B.
Qed.

Lemma vm_wf_sd_tS : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct W. constructor; assumption. Qed.
Lemma dinv_sd_tS : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t D. destruct D. constructor; try assumption. apply vm_wf_sd_tS. assumption. Qed.

Lemma hbufO_inclS : forall (m : mem) (L L' : list block) o b p, (forall x, In x L -> In x L') -> hbufO m L o b p -> hbufO m L' o b p.
Proof. intros m L L' [l|] b p I H; cbn in *; [destruct H as (H1 & H2); split; [apply I; exact H1| exact H2]| exact H]. Qed.

Lemma lib_arena_lenS : forall (LA : list block) x, In x (lib_arena LA) -> (3 <= length LA)%nat.
Proof.
  intros LA x H. unfold lib_arena in H. destruct (Nat.le_gt_cases 3 (length LA)) as [L|L]; [exact L|].
  replace (length LA - 3)%nat with 0%nat in H by lia. cbn in H. contradiction.
Qed.
Lemma lib_arena_preS : forall (pre LA0 : list block) x, (3 <= length LA0)%nat -> In x pre -> In x (lib_arena (pre ++ LA0)).
Proof.
  intros pre LA0 x L3 H. unfold lib_arena. rewrite length_app.
  replace (length pre + length LA0 - 3)%nat with (length pre + (length LA0 - 3))%nat by lia.
  rewrite firstn_app_2. apply in_or_app. left. exact H.
Qed.

Lemma arena_liftS : forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop), LR_ARENA_lawSU librep ->
  forall pre x m (d b : DS) ps LA0 LBL, d_arena d = pin_names (x :: pre) ++ d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA0 LBL -> librep m d ps ((x :: pre) ++ LA0) LBL.
Proof.
  intros librep LAR. induction pre as [|y pre IH]; intros [[p A] n] m d b ps LA0 LBL E1 E2 E3 E4 LR.
  - cbn [app]. exact (LAR m d ps LA0 LBL b p A n E1 E2 E3 E4 LR).
  - cbn [app]. apply (LAR m d ps ((y :: pre) ++ LA0) LBL (sd_arena d (pin_names (y :: pre) ++ d_arena b)) p A n).
    + rewrite E1. reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + apply (IH y m (sd_arena d (pin_names (y :: pre) ++ d_arena b)) b ps LA0 LBL);
        [reflexivity| exact E2| exact E3| exact E4| exact LR].
Qed.

Lemma ztinv_sethdrS : forall (d : DS) (i : N) z ds ds' n g,
  ZtInvUS.ztinv d -> nthN i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
  (N.to_nat i < length (d_h d))%nat -> ZtInvUS.hdr_nul g -> ZtInvUS.hdr_xlen g ->
  (Z.land n DEF_USED = 0 \/ WB_OF n <= 15) ->
  (ds' = ds \/ (ds' = set_gzhead ds (DslZlibS.zt_next_hid (d_t d)) /\ ds_wrap ds = 2)) ->
  ZtInvUS.ztinv (def_slot_set (sd_t d (snd (zt_new_head (d_t d) g))) i z ds' n).
Proof.
  intros d i z ds ds' n g ZT NTH LEN HN HX USED NEWC.
  assert (IN0 : In {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} (d_h d))
    by (rewrite <- NTH, nthN_nth; apply nth_In; exact LEN).
  assert (INV : forall x, In x (d_h (def_slot_set (sd_t d (snd (zt_new_head (d_t d) g))) i z ds' n)) ->
                  x = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := n |} \/ In x (d_h d)).
  { intros x Hx. unfold def_slot_set in Hx. cbn in Hx. rewrite set_nthN_set_nth in Hx.
    exact (In_set_nthS _ _ _ _ Hx). }
  assert (EH' : DslZlibS.zt_heads (snd (zt_new_head (d_t d) g))
                = DslZlibS.zt_heads (d_t d) ++ [(DslZlibS.zt_next_hid (d_t d), g)]).
  { change (DslZlibS.zt_heads (snd (zt_new_head (d_t d) g))) with (hd_update (DslZlibS.zt_heads (d_t d)) (DslZlibS.zt_next_hid (d_t d)) g).
    apply hd_update_freshS. destruct ZT as ((F1 & _) & _). eapply Forall_impl; [| exact F1]. intros e He. cbn in He. lia. }
  assert (ENH : DslZlibS.zt_next_hid (snd (zt_new_head (d_t d) g)) = DslZlibS.zt_next_hid (d_t d) + 1) by reflexivity.
  assert (EIB : DslZlibS.zt_ibufs (snd (zt_new_head (d_t d) g)) = DslZlibS.zt_ibufs (d_t d)) by reflexivity.
  assert (EIH : DslZlibS.zt_ihdr (snd (zt_new_head (d_t d) g)) = DslZlibS.zt_ihdr (d_t d)) by reflexivity.
  assert (EWI : DslZlibS.zt_win (snd (zt_new_head (d_t d) g)) = DslZlibS.zt_win (d_t d)) by reflexivity.
  assert (ET : DState.d_t (def_slot_set (sd_t d (snd (zt_new_head (d_t d) g))) i z ds' n) = snd (zt_new_head (d_t d) g))
    by reflexivity.
  destruct ZT as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13).
  unfold ZtInvUS.ztinv, ZtInvUS.HDR_IDS_FRESH, ZtInvUS.IBUF_IDS, ZtInvUS.DEF_GZHEAD_NUL, ZtInvUS.INF_HEAD_IDS, ZtInvUS.IHDR_VIEW,
    ZtInvUS.INF_HEAD_FIT, ZtInvUS.DEF_GZHEAD_XLEN, ZtInvUS.HEAD_ROLES, ZtInvUS.INF_CAR, ZtInvUS.WIN_BYTES, ZtInvUS.DEF_HDRP,
    ZtInvUS.GZ_SLOT_MODE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE, ZtInvUS.def_hdr_ok in *.
  rewrite ET, EH', ENH, EIB, EIH, EWI.
  set (hs := DslZlibS.zt_heads (DState.d_t d)) in *.
  set (hid := DslZlibS.zt_next_hid (DState.d_t d)) in *.
  destruct Z1 as [HFR HID1].
  assert (NOTIN : ~ In hid (map fst hs)).
  { intros Hin. apply in_map_iff in Hin. destruct Hin as (e & Ee & He). rewrite Forall_forall in HFR. pose proof (HFR e He). lia. }
  assert (INOLD : forall x, In x (map fst hs) -> x <> hid) by (intros x Hx E; subst x; exact (NOTIN Hx)).
  assert (MAPA : forall x, In x (map fst hs) -> In x (map fst (hs ++ [(hid, g)])))
    by (intros x Hx; rewrite map_app; apply in_or_app; left; exact Hx).
  assert (LKO : forall x, x <> hid -> hd_lookup (hs ++ [(hid, g)]) x = hd_lookup hs x)
    by (intros x Hx; apply hd_lookup_app_neS; exact Hx).
  assert (LKN : hd_lookup (hs ++ [(hid, g)]) hid = g) by (apply hd_lookup_app_newS; exact NOTIN).
  assert (OLDNE : forall x z0 ds0, In x (d_h d) -> h_p x = Some (ZO_def z0 ds0) -> ds_gzhead ds0 <> hid).
  { intros x z0 ds0 Hx Hp. destruct (Z3 x z0 ds0 Hx Hp) as [E|[E _]]; [lia| exact (INOLD _ E)]. }
  split.
  { split; [| lia]. apply Forall_app. split.
    - eapply Forall_impl; [| exact HFR]. intros e He. cbv beta in He |- *. lia.
    - constructor; [cbv beta; cbn [fst]; lia| constructor]. }
  split. { intros id0 b0 Hin. apply MAPA. exact (Z2 id0 b0 Hin). }
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp. injection Hp as <- <-. destruct NEWC as [E|[E W]].
      + subst ds'. destruct (Z3 _ z ds IN0 eq_refl) as [G|[G1 G2]]; [left; exact G|].
        right. split; [apply MAPA; exact G1| rewrite (LKO _ (INOLD _ G1)); exact G2].
      + subst ds'. right. change (ds_gzhead (set_gzhead ds hid)) with hid.
        split; [rewrite map_app; apply in_or_app; right; left; reflexivity| rewrite LKN; exact HN].
    - destruct (Z3 x z0 ds0 Hx' Hp) as [G|[G1 G2]]; [left; exact G|].
      right. split; [apply MAPA; exact G1| rewrite (LKO _ (INOLD _ G1)); exact G2]. }
  split.
  { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp|].
    destruct (Z4 x z0 st0 Hx' Hp) as [G|G]; [left; exact G| right; apply MAPA; exact G]. }
  split; [exact Z5|].
  split.
  { intros x z0 st0 Hx Hp NZ. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp|].
    destruct (Z4 x z0 st0 Hx' Hp) as [G|G]; [contradiction|].
    rewrite (LKO _ (INOLD _ G)). exact (Z6 x z0 st0 Hx' Hp NZ). }
  split.
  { intros x z0 ds0 Hx Hp NZ. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp. injection Hp as <- <-. destruct NEWC as [E|[E W]].
      + subst ds'. rewrite (LKO _ (OLDNE _ z ds IN0 eq_refl)). exact (Z7 _ z ds IN0 eq_refl NZ).
      + subst ds'. change (ds_gzhead (set_gzhead ds hid)) with hid. rewrite LKN. exact HX.
    - rewrite (LKO _ (OLDNE x z0 ds0 Hx' Hp)). exact (Z7 x z0 ds0 Hx' Hp NZ). }
  split.
  { destruct Z8 as [Z8a Z8b]. split.
    - intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
      + cbn in Hp. injection Hp as <- <-. destruct NEWC as [E|[E W]].
        * subst ds'. exact (Z8a _ z ds IN0 eq_refl).
        * subst ds'. change (ds_gzhead (set_gzhead ds hid)) with hid. intros Hin. apply in_map_iff in Hin.
          destruct Hin as ([id0 b0] & E0 & H0). cbn in E0. subst id0. exact (NOTIN (Z2 hid b0 H0)).
      + exact (Z8a x z0 ds0 Hx' Hp).
    - intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z8b x z0 st0 Hx' Hp)]. }
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z9 x z0 st0 Hx' Hp)]. }
  split; [exact Z10|].
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp |- *. injection Hp as <- <-. pose proof (Z11 _ z ds IN0 eq_refl) as H. cbn in H. destruct NEWC as [E|[E W]].
      + subst ds'. rewrite (LKO _ (OLDNE _ z ds IN0 eq_refl)). exact H.
      + subst ds'. change (ds_gzhead (set_gzhead ds hid)) with hid. rewrite LKN. destruct H as (H1 & H2 & H3).
        assert (WB : 15 < WB_OF n) by (apply H2; rewrite W; reflexivity).
        assert (LU : Z.land n DEF_USED = 0) by (destruct USED as [U|U]; [exact U| lia]).
        destruct (H3 LU) as [S|S].
        * split; [apply DeflateHdrpDef.HDRP_init; exact S|]. split; [intros _; exact WB| intros _; left; exact S].
        * split; [apply DeflateHdrpDef.HDRP_gzip; [exact S| exact W]|]. split; [intros _; exact WB| intros _; right; exact S].
    - rewrite (LKO _ (OLDNE x z0 ds0 Hx' Hp)). exact (Z11 x z0 ds0 Hx' Hp). }
  split.
  { intros x g0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z12 x g0 Hx' Hp)]. }
  exact Z13.    
Qed.

Section DsethdrSiteProofSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  Hypothesis ZD2 : ZdStmt2DU.zd_lib2DU srep_def trep.
  Hypothesis HDNEW : HDNEW_T trep tfp hfp.
  Hypothesis SHAX : SREP_HAX_T srep_def srep_inf.

  Theorem dsethdr_siteOSU_proof : dsethdr_siteOSU_stmt librep hp srep_def trep tfp.

  Proof using rc librep hp srep_def trep tfp srep_inf hfp ZD2 HDNEW SHAX.
    unfold dsethdr_siteOSU_stmt, dsethdr_postOSU, dsethdr_d, dsethdr_rc, dsethdr_hid.
    intros LSD LBK LZT LHS LHN LZS LAR TFP SLW F d b st m c LA0 pre LBL g hb eb nb cb pe pn pcm slot z1 ds1 hn1 sp frame
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK V REL WF CH SCR HP CB EAR EH ET EB LRb AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX G23 DI DBLK
           FRC FSZ S16 SPLE ROOM SLT NTH USED INhb HBS HCELLS HFITS EXM ENM ECM EDN HNUL HXLEN HBE HBN HBC DE DN DC X1E FRM.
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold DSETHDR_DEPTH_SU in ROOM.
    assert (SDF : SU_DS_FRAME = 352) by reflexivity.
    assert (LOSP : ac_lo F <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU in ALO; lia).
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z1 ds1)) by (rewrite NTH; reflexivity).
    assert (HPSb : h_p (nthN slot (d_h b) h_empty) = Some (ZO_def z1 ds1)) by (rewrite <- EH; exact HPS).

    destruct (LZS m b (pws c) LA0 LBL slot (ZO_def z1 ds1) LRb SLT HPSb ltac:(left; exists z1, ds1; reflexivity))
      as (p & A & t & INA & ZA1 & ZA2).
    pose proof (lib_arena_lenS LA0 _ INA) as LEN3.

    assert (LRd : librep m d (pws c) (pre ++ LA0) LBL).
    { destruct pre as [|x pre']; [destruct INhb|]. exact (arena_liftS librep LAR pre' x m d b (pws c) LA0 LBL EAR EH ET EB LRb). }
    assert (HP2 : RHEAP st ((ac_lb F ++ pre) ++ LA0 ++ LBL) m).
    { replace ((ac_lb F ++ pre) ++ LA0 ++ LBL) with (ac_lb F ++ (pre ++ LA0) ++ LBL) by (rewrite !app_assoc; reflexivity). exact HP. }
    set (pv := nthN slot (pws c) 0) in *.

    destruct (LSD m b (pws c) LA0 LBL slot z1 ds1 LRb SLT HPSb (ex_intro _ st (ex_intro _ (ac_lb F ++ pre) HP2)))
      as (HA & SREP & TREP & CLOSE).
    rewrite <- EB in SREP. rewrite <- ET in TREP. rewrite <- EH, <- ET, <- EB in CLOSE.
    set (L3 := LibBlkMapS.bmap (d_blocks d) LBL) in *.
    set (Lall := ac_lb F ++ (pre ++ LA0) ++ LBL) in *.
    assert (INL : In (p, A, t) Lall).
    { unfold Lall. apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; apply In_lib_arena; exact INA. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    assert (INB3 : forall b0 blk, L3 b0 = Some blk -> In blk LBL) by (intros b0 blk E; eapply LibBlkMapS.bmap_In; exact E).
    assert (INB3L : forall b0 blk, L3 b0 = Some blk -> In blk Lall)
      by (intros b0 blk E; unfold Lall; apply in_or_app; right; apply in_or_app; right; exact (INB3 b0 blk E)).
    assert (RNG : forall b0, In b0 Lall -> 0 < blk_addr b0 /\ 0 <= blk_size b0 /\ blk_addr b0 + blk_size b0 <= ATOP
                                          /\ (blk_addr b0 + blk_size b0 <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr b0)).
    { intros b0 Hb. destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & _ & R3 & R4 & R5).
      exact (conj R1 (conj R3 (conj R4 R5))). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDL.
    assert (NDV : List.NoDup Lall) by exact (NoDup_map_inv _ _ NDL).
    assert (APART : forall b1 b2 a, In b1 Lall -> In b2 Lall -> b1 <> b2 ->
                      blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> ~ (blk_addr b2 <= a < blk_addr b2 + blk_size b2)).
    { intros b1 b2 a H1 H2 NE R1 R2.
      assert (NI : blk_id b1 <> blk_id b2)
        by (intros EI; exact (NE (NoDup_map_eqS blk_id _ b1 b2 NDL H1 H2 EI))).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b1 b2 HP H1 H2 NI) as [D|D]; lia. }
    assert (NDLBL : List.NoDup LBL) by (unfold Lall in NDV; apply NoDup_app_remove_l in NDV; apply NoDup_app_remove_l in NDV; exact NDV).
    assert (NOTLB : forall blk, In blk LBL -> ~ In blk (ac_lb F)).
    { intros blk H1 H2. apply (nodup_app_both (ac_lb F) ((pre ++ LA0) ++ LBL) blk NDV H2). apply in_or_app; right; exact H1. }
    assert (NOTLA : forall blk, In blk LBL -> ~ In blk (pre ++ LA0)).
    { intros blk H1 H2. unfold Lall in NDV. apply NoDup_app_remove_l in NDV. exact (nodup_app_both (pre ++ LA0) LBL blk NDV H2 H1). }
    assert (NOTP0 : forall blk, In blk pre -> ~ In blk LA0).
    { intros blk H1 H2. unfold Lall in NDV. apply NoDup_app_remove_l in NDV. apply NoDup_app_remove_r in NDV.
      exact (nodup_app_both pre LA0 blk NDV H1 H2). }
    assert (INPRE : forall blk, In blk pre -> In blk Lall)
      by (intros blk H; unfold Lall; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact H).
    pose proof (LBK m d (pws c) (pre ++ LA0) LBL LRd) as (PERM & LREL).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    pose proof (LZT m d (pws c) (pre ++ LA0) LBL LRd) as ZT.

    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INPRE hb INhb)) as RRH.
    pose proof RRH as (HB1 & HB2 & HB3 & HB4 & HB5).
    assert (PREA : forall x, In x pre -> In x (lib_arena (pre ++ LA0))) by (intros x Hx; exact (lib_arena_preS pre LA0 x LEN3 Hx)).
    assert (DISJ : forall b1 b2, In b1 Lall -> In b2 Lall -> b1 <> b2 ->
                     blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1).
    { intros b1 b2 H1 H2 NE.
      assert (NI : blk_id b1 <> blk_id b2)
        by (intros EI; exact (NE (NoDup_map_eqS blk_id _ b1 b2 NDL H1 H2 EI))).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b1 b2 HP H1 H2 NI) as [D|D]; lia. }
    assert (HBIN : forall o b0 p0, hbufO m pre o b0 p0 -> o <> None -> In b0 pre).
    { intros [l|] b0 p0 Hb Hn; [| contradiction]. cbn in Hb. destruct Hb as (Hin & _). exact Hin. }
    assert (RRB : forall o b0 p0, hbufO m pre o b0 p0 -> o <> None -> RMalloc_iface.rblock_range (blk_addr b0) (blk_size b0))
      by (intros o b0 p0 Hb Hn; exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INPRE b0 (HBIN o b0 p0 Hb Hn)))).
    assert (LA0L : forall b0, In b0 LA0 -> In b0 Lall)
      by (intros b0 H; unfold Lall; apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact H).
    assert (N2B : forall bn, In bn pre -> forall b0, In b0 LA0 ->
                    blk_addr b0 + blk_size b0 <= blk_addr bn \/ blk_addr bn + blk_size bn <= blk_addr b0).
    { intros bn Hbn b0 Hb0. apply DISJ; [exact (LA0L b0 Hb0)| exact (INPRE bn Hbn)|].
      intros E. subst b0. exact (NOTP0 bn Hbn Hb0). }
    assert (HIDP0 : 0 < DslZlibS.zt_next_hid (d_t d))
      by (destruct ZT as ((_ & H1) & _); unfold ZtInvUS.HDR_IDS_FRESH in H1; lia).
    assert (NIH : ~ In (DslZlibS.zt_next_hid (d_t d)) (map fst (DslZlibS.zt_heads (d_t d)))).
    { pose proof ZT as ZT1. unfold ZtInvUS.ztinv, ZtInvUS.HDR_IDS_FRESH in ZT1. destruct ZT1 as ((HFR & _) & _).
      intros Hin. apply in_map_iff in Hin. destruct Hin as (e & Ee & He). rewrite Forall_forall in HFR.
      pose proof (HFR e He) as X. cbv beta in X. lia. }
    assert (NIB : ~ In (DslZlibS.zt_next_hid (d_t d)) (map fst (DslZlibS.zt_ibufs (d_t d)))).
    { pose proof ZT as ZT2. unfold ZtInvUS.ztinv, ZtInvUS.IBUF_IDS in ZT2. destruct ZT2 as (_ & ZIB & _).
      intros Hin. apply in_map_iff in Hin. destruct Hin as ([id0 b0] & Ee & He). cbn [fst] in Ee. subst id0.
      exact (NIH (ZIB _ b0 He)). }
    pose proof (@HDNEW rc m (d_t d) LA0 pre HA g hb eb nb cb pe pn pcm TREP INhb HBS HCELLS HFITS HBE HBN HBC DE DN DC
                  HIDP0 NIH NIB RRH (RRB _ _ _ HBE) (RRB _ _ _ HBN) (RRB _ _ _ HBC)
                  (N2B hb INhb) (fun Hn => N2B eb (HBIN _ _ _ HBE Hn)) (fun Hn => N2B nb (HBIN _ _ _ HBN Hn))
                  (fun Hn => N2B cb (HBIN _ _ _ HBC Hn))
                  (fun Hn => DISJ eb hb (INPRE eb (HBIN _ _ _ HBE Hn)) (INPRE hb INhb) (DE Hn))
                  (fun Hn => conj (DISJ nb hb (INPRE nb (HBIN _ _ _ HBN Hn)) (INPRE hb INhb) (proj1 (DN Hn)))
                                  (fun He => DISJ nb eb (INPRE nb (HBIN _ _ _ HBN Hn)) (INPRE eb (HBIN _ _ _ HBE He))
                                               (proj2 (DN Hn) He)))
                  (fun Hn => conj (DISJ cb hb (INPRE cb (HBIN _ _ _ HBC Hn)) (INPRE hb INhb) (proj1 (DC Hn)))
                                  (conj (fun He => DISJ cb eb (INPRE cb (HBIN _ _ _ HBC Hn)) (INPRE eb (HBIN _ _ _ HBE He))
                                                     (proj1 (proj2 (DC Hn)) He))
                                        (fun Hm => DISJ cb nb (INPRE cb (HBIN _ _ _ HBC Hn)) (INPRE nb (HBIN _ _ _ HBN Hm))
                                                     (proj2 (proj2 (DC Hn)) Hm)))))
      as HN.
    cbv zeta in HN. destruct HN as (HA' & HAX & HAH & TR' & TFP1 & HFP1 & TRF).
    set (hid := fst (zt_new_head (d_t d) g)) in *.
    set (t' := snd (zt_new_head (d_t d) g)) in *.
    assert (EHID : hid = DslZlibS.zt_next_hid (d_t d)) by reflexivity.
    assert (HIDP : 0 < hid) by (rewrite EHID; exact HIDP0).
    assert (SREP' : srep_def m L3 HA' pv z1 ds1) by exact (proj1 SHAX _ _ _ _ _ _ _ SREP HAX).

    pose proof (dsh_factsS ds1 hid) as (EBLK & CASES).
    pose proof (blk_sethdrS ds1 hid (BlkDefS.dblk_slot d slot z1 ds1 DBLK HPS)) as BK2.
    destruct (deflateSetHeader_m ds1 hid) as [ds2 rcv] eqn:ESH. cbn [fst snd] in EBLK, CASES, BK2 |- *.
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL STH].
    assert (SPR : 0 <= sp < 2^64) by (unfold SU_TR_FRAME in AAB; lia).
    assert (ATR : ac_sp F < ac_ab F) by (unfold SU_TR_FRAME in AAB; lia).

    eapply evt_cut.
    { eapply (ZdStmt2DU.zd2_setheader _ _ ZD2 L3 HA' m FR fc x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                (ac_lo F) pv (blk_addr hb + 16) hid z1 ds1);
        [ exact SREP' | | | exact HIDP | exact HAH | lia ].
      - unfold ZdStmt2DU.zd_pre. unfold wz. rewrite unsigned_lit_dtS by exact SPR.
        split; [exact MEMI|]. split; [exact STL|]. split; [unfold ZdStmtDU.ZD_STACK_U; lia|].
        split; [exact S16|]. split; [exact X1E| exact FRM].
      - unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls. unfold wz. rewrite unsigned_lit_dtS by exact SPR.
        constructor.
        + right. cbn [fst snd]. unfold ZdStmtDU.ZSTRM_SIZE. lia.
        + apply blk_ivls_forallS. intros b0 blk Hb E. destruct (RNG blk (INB3L b0 blk E)) as (R1 & R2 & R4 & R5).
          right. cbn [fst snd]. lia. }
    intros ms' PO. rewrite ESH in PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & RCR
                    & MU & WM & MI' & ST' & SREP2).
    unfold wz in MU, ST'. rewrite unsigned_lit_dtS in MU, ST' by exact SPR.
    apply evt_done. cbv beta iota.

    set (XL := fun a => exists b0 blk, In b0 (LibInvDS.def_blks ds1) /\ L3 b0 = Some blk /\ blk_addr blk <= a < blk_addr blk + blk_size blk).
    assert (OUTW : forall a, 0 <= a < 2^64 ->
                     (forall b0 blk, In b0 (LibInvDS.def_blks ds1) -> L3 b0 = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)) ->
                     (a < ac_lo F \/ sp <= a) -> m' (wa a) = m (wa a)).
    { intros a Ha HB HS. apply MU. rewrite wa_unsigned by exact Ha. apply outside_blk_ivlsS; [exact HB|].
      cbn. split; [lia| exact I]. }
    assert (LOWB : forall b0, In b0 Lall -> forall a, blk_addr b0 <= a < blk_addr b0 + blk_size b0 ->
                     0 <= a < 2^64 /\ a < ac_lo F /\ (forall b' blk, In b' (LibInvDS.def_blks ds1) -> L3 b' = Some blk -> b0 <> blk ->
                                                          ~ (blk_addr blk <= a < blk_addr blk + blk_size blk))).
    { intros b0 Hb a Ha. destruct (RNG b0 Hb) as (R1 & R2 & R4 & R5). split; [lia|]. split; [lia|].
      intros b' blk Hb' E NE. exact (APART b0 blk a Hb (INB3L b' blk E) NE Ha). }
    assert (IMG_OFF : forall a, AddrUS.img_lo <= a < AddrUS.img_hi ->
                        forall b0 blk, In b0 (LibInvDS.def_blks ds1) -> L3 b0 = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
    { intros a Ha b0 blk Hb E R. destruct (RNG blk (INB3L b0 blk E)) as (R1 & R2 & R4 & R5). lia. }
    assert (IMG_LO : AddrUS.img_hi <= ac_lo F) by (lia).

    assert (KEEPA : forall b', In b' (pre ++ LA0) -> forall a, blk_addr b' <= a < blk_addr b' + blk_size b' -> m' (wa a) = m (wa a)).
    { intros b' Hb' a Ra.
      assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb').
      destruct (LOWB b' Hb'A a Ra) as (Ra1 & Ra2 & Ra3). apply OUTW; [exact Ra1| | left; exact Ra2].
      intros b0 blk Hb E. apply (Ra3 b0 blk Hb E). intros <-. exact (NOTLA b' (INB3 b0 b' E) Hb'). }

    assert (HNR : 0 <= hn1 < 2^64).
    { pose proof (vw_h _ (di_wf _ DI)) as VH. rewrite Forall_forall in VH.
      assert (INs : In (nthN slot (d_h d) h_empty) (d_h d)) by (rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ (di_wf _ DI)); lia).
      rewrite NTH in INs. pose proof (VH _ INs) as X. cbn in X. lia. }
    assert (SLTn : (N.to_nat slot < length (d_h d))%nat) by (rewrite (vw_h_len _ (di_wf _ DI)); lia).
    assert (ZT' : ZtInvUS.ztinv (def_slot_set (sd_t d t') slot z1 ds2 hn1)).
    { apply (ztinv_sethdrS d slot z1 ds1 ds2 hn1 g ZT NTH SLTn HNUL HXLEN USED). rewrite <- EHID. exact CASES. }

    assert (FRESHB : forall blk a, In blk pre -> blk_addr blk + 16 <= a < blk_addr blk + blk_size blk ->
              (exists blk0, In blk0 (lib_arena (pre ++ LA0)) /\ blk_addr blk0 <= a < blk_addr blk0 + blk_size blk0
                            /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> blk_addr blk0 + 16)
              /\ ~ (pv <= a < pv + 112)
              /\ ~ in_block (LibBlkMapS.lrems (LibInvDS.def_blks ds1) (d_blocks d) LBL) a).
    { intros blk a Hb Ra16. assert (Ra : blk_addr blk <= a < blk_addr blk + blk_size blk) by lia. split; [| split].
      - exists blk. split; [exact (PREA blk Hb)|]. split; [exact Ra|].
        intros j Hj Hpj. rewrite EH in Hpj.
        destruct (in_split blk pre Hb) as (l1 & l2 & Epre).
        assert (PM : Permutation (ac_lb F ++ (pre ++ LA0) ++ LBL) ((ac_lb F ++ l1 ++ l2) ++ (blk :: LA0) ++ LBL)).
        { rewrite Epre. repeat rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_head. cbn [app].
          apply Permutation_middle. }
        pose proof (RHEAP_perm st _ _ m HP PM) as HPx.
        rewrite (nthN_nth j (d_h b) h_empty) in Hpj. rewrite (nthN_nth j (pws c) 0).
        exact (SLW m b (pws c) LA0 LBL st (ac_lb F ++ l1 ++ l2) blk m LRb HPx ltac:(lia) ltac:(lia) (N.to_nat j) ltac:(lia) Hpj).
      - intros Rz.
        assert (NE : blk <> (p, A, t)) by (intros E; subst blk; exact (NOTP0 _ Hb (In_lib_arena _ _ INA))).
        apply (APART blk (p, A, t) a (INPRE blk Hb) INL NE Ra). cbn [blk_addr blk_size fst snd]. lia.
      - intros (b' & Hb' & Rb'). pose proof (lrems_subS _ _ _ b' LREL Hb') as Hb'L.
        assert (NE : blk <> b') by (intros <-; exact (NOTLA blk Hb'L ltac:(apply in_or_app; left; exact Hb))).
        apply (APART blk b' a (INPRE blk Hb) ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb'L) NE Ra).
        exact Rb'. }

    assert (LR' : librep m' (def_slot_set (sd_t d t') slot z1 ds2 hn1) (pws c) (pre ++ LA0) LBL).
    { eapply (CLOSE pre m' (def_slot_set (sd_t d t') slot z1 ds2 hn1) LBL z1 ds2 [] [] [] HA').
      - exact (ex_intro _ st (ex_intro _ (ac_lb F) HP)).
      - unfold def_slot_set. cbn. rewrite NTH. reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - intros k h0 E. change (DslZlibS.zt_heads (d_t (def_slot_set (sd_t d t') slot z1 ds2 hn1)))
                         with (hd_update (DslZlibS.zt_heads (d_t d)) (DslZlibS.zt_next_hid (d_t d)) g).
        rewrite hd_update_freshS.
        + rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence.
        + destruct ZT as ((F1 & _) & _). eapply Forall_impl; [| exact F1]. intros e He. cbn in He. lia.
      - intros x [].
      - reflexivity.
      - reflexivity.
      - exact I.
      - exact NDB.
      - exact NDB.
      - unfold def_slot_set. cbn [sd_h sd_t d_h d_blocks]. rewrite set_nthN_set_nth.
        rewrite slots_blks_set_sameS; [exact PERM| exact SLTn|].
        rewrite <- nthN_nth, NTH. cbn. exact EBLK.
      - exact ZT'.
      - exact BK2.
      - exact HAX.
      - change (trep m' t' (pre ++ LA0) HA'). apply TRF. intros a Ha.
        destruct (TFP _ _ _ _ _ TR' Ha) as [Hi|Hi].
        + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ihdr_range in Hi.
          apply OUTW; [unfold PDSL_STATICS in Hi; lia| | left; unfold PDSL_STATICS in Hi; lia].
          apply IMG_OFF. unfold PDSL_STATICS in *. lia.
        + destruct Hi as (b' & Hb' & Ra). exact (KEEPA b' (In_lib_arena _ _ Hb') a Ra).
      - exact SREP2.
      - intros a Ha. destruct (TFP1 a Ha) as [Ho|Hn]; [left; exact Ho| right].
        destruct (HFP1 a Hn) as [Ra|[(Ge & Ra)|[(Gn & Ra)|(Gc & Ra)]]].
        + apply (FRESHB hb a INhb). rewrite HBS. lia.
        + destruct (gzh_extra g) as [l|] eqn:Eg; [| contradiction]. cbn in HBE. destruct HBE as (Hin & _ & HS & _).
          apply (FRESHB eb a Hin). lia.
        + destruct (gzh_name g) as [l|] eqn:Eg; [| contradiction]. cbn in HBN. destruct HBN as (Hin & _ & HS & _).
          apply (FRESHB nb a Hin). lia.
        + destruct (gzh_comment g) as [l|] eqn:Eg; [| contradiction]. cbn in HBC. destruct HBC as (Hin & _ & HS & _).
          apply (FRESHB cb a Hin). lia.
      - intros a [Ha|[[Ha _]|Ha]].
        + destruct Ha as (b' & Hb' & Ra). pose proof (lrems_subS _ _ _ b' LREL Hb') as Hb'L.
          assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb'L).
          destruct (LOWB b' Hb'A a Ra) as (Ra1 & Ra2 & Ra3). apply OUTW; [exact Ra1| | left; exact Ra2].
          intros b0 blk Hb E. apply (Ra3 b0 blk Hb E). intros <-.
          exact (lrems_notinS _ _ _ b0 b' LREL NDB NDLBL Hb E Hb').
        + destruct Ha as (b' & Hb' & Ra). exact (KEEPA b' (In_lib_arena _ _ Hb') a Ra).
        + apply OUTW; [unfold PDSL_STATICS in Ha; lia| | left; unfold PDSL_STATICS in Ha; lia].
          apply IMG_OFF. unfold PDSL_STATICS in *. lia.
      - intros a b0 k Hb E Ra. rewrite EBLK in Hb. change (LibBlkMapS.bmap (d_blocks d) LBL b0 = Some k) in E. fold L3 in E.
        destruct (RNG k (INB3L b0 k E)) as (R1 & R2 & R4 & R5).
        split; [| split].
        + intros (b' & Hb' & Rb'). pose proof (lrems_subS _ _ _ b' LREL Hb') as Hb'L.
          assert (NE : k <> b') by (intros <-; exact (lrems_notinS _ _ _ b0 k LREL NDB NDLBL Hb E Hb')).
          apply (APART k b' a (INB3L b0 k E) ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb'L) NE Ra).
          exact Rb'.
        + intros (b' & Hb' & Rb'). pose proof (In_lib_arena _ _ Hb') as Hb'LA.
          assert (NE : k <> b') by (intros <-; exact (NOTLA k (INB3 b0 k E) Hb'LA)).
          apply (APART k b' a (INB3L b0 k E) ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb'LA) NE Ra).
          exact Rb'.
        + intros Hs. unfold PDSL_STATICS in *. lia. }

    assert (XDOM : libdom (pre ++ LA0) LBL XL).
    { intros a (b0 & blk & Hb & E & R). left. exists blk. split; [exact (INB3 b0 blk E)| exact R]. }
    assert (PR : rpres Lall (ac_sp F - SU_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m').
    { eapply (rpres_of_munch st Lall (ac_sp F - SU_DS_FRAME) (ac_lo F) _ _ m m' HP MU WM); [| exact CE| exact IMG_LO].
      apply Forall_app. split.
      - apply blk_ivls_forallS. intros b0 blk Hb E. left. intros a Ha. right.
        exists b0, blk. split; [exact Hb| split; [exact E| exact Ha]].
      - constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (ST2 : stk psegsUS m' (ac_lo F) (ac_sp F)).
    { eapply (stk_merge psegsUS m' (ac_lo F) sp (ac_sp F)); [exact ST'| | lia].
      eapply stk_transport_disjoint; [exact STH| exact MU| exact WM|].
      apply disjoint_blk_ivlsS; [| cbn; split; [right; lia| exact I]].
      intros b0 blk Hb E. destruct (RNG blk (INB3L b0 blk E)) as (R1 & R2 & R4 & R5). right. lia. }
    assert (HP' : RHEAP st Lall m').
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st Lall m m' _ HP MU WM). apply Forall_app. split.
      - apply blk_ivls_forallS. intros b0 blk Hb E. right. right. exists blk. cbn [fst snd].
        split; [exact (INB3L b0 blk E)| lia].
      - constructor; [left; cbn [fst]; exact CE| constructor]. }
    assert (ERR' : rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. cbn [cells_size]. apply disjoint_blk_ivlsS.
      - intros b0 blk Hb E. destruct (RNG blk (INB3L b0 blk E)) as (R1 & R2 & R4 & R5).
        unfold RERRNO in *. cbn. lia.
      - cbn. split; [left; unfold RERRNO in *; lia| exact I]. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { apply (rauxv_ok_frameS m m' (ac_ab F) AUX). intros a Ha. split; [| intros X; apply WM; exact X].
      destruct Ha as [Ha|Ha].
      - apply OUTW; [lia| | right; unfold SU_TR_FRAME in AAB; lia].
        intros b0 blk Hb E R. destruct (RNG blk (INB3L b0 blk E)) as (R1 & R2 & R4 & R5). unfold SU_TR_FRAME in AAB. lia.
      - apply OUTW; [unfold RAUXV_CELL in Ha; lia| | left; unfold RAUXV_CELL in *; lia].
        apply IMG_OFF. unfold RAUXV_CELL in *. lia. }
    assert (SCR0 : scratch_ok m (sd_t d t') (pre ++ LA0)) by exact SCR.
    assert (SCR' : scratch_ok m' (sd_t d t') (pre ++ LA0))
      by exact (scratch_ok_L (ac_lo F) (ac_sp F) XL st (ac_lb F) (pre ++ LA0) LBL m m' HP XDOM CE LOSP PR (sd_t d t') (sd_t d t') SCR0 eq_refl).
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      apply disjoint_blk_ivlsS.
      - intros b0 blk Hb E. destruct (RNG blk (INB3L b0 blk E)) as (R1 & R2 & R4 & R5). unfold SU_V_OFF. right. lia.
      - cbn. split; [right; unfold SU_V_OFF; lia| exact I]. }
    assert (REL0 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_t d t') c) by exact REL.
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) (def_slot_set (sd_t d t') slot z1 ds2 hn1) c).
    { unfold def_slot_set. apply vm_rel_sd_hS; [exact REL0|].
      pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20
                         & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      rewrite set_nthN_set_nth. eapply hs_rel_set_hpS;
        [exact HSR| exact SLTn| rewrite <- nthN_nth; exact NTH| reflexivity| reflexivity|].
      intros pv0 Hp Hr. cbn in Hp |- *. apply LHS. split; [exact (LHN _ _ Hp)| lia]. }
    pose proof (dinv_def_keepS (sd_t d t') slot z1 ds2 hn1 (dinv_sd_tS d t' DI) HNR) as DI'.

    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|].
    split.
    { assert (GZ' : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (def_slot_set (sd_t d t') slot z1 ds2 hn1)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (def_slot_set (sd_t d t') slot z1 ds2 hn1)) g0).
      { intros i g0 Hi Hg. pose proof (vw_h_len _ (di_wf _ DI)) as HLEN. unfold def_slot_set in Hg |- *.
        cbn [sd_h sd_t d_h d_steps] in Hg |- *. rewrite !nthN_nth, set_nthN_set_nth in Hg.
        destruct (N.eq_dec i slot) as [->|NE].
        - rewrite nth_set_nth_same in Hg by (rewrite HLEN; lia). cbn [h_p] in Hg. discriminate Hg.
        - rewrite nth_set_nth_other in Hg by lia. apply (G23 i g0 Hi). rewrite nthN_nth. exact Hg. }
      eapply (minvc_close_supd librep hp F (sd_t d t') (def_slot_set (sd_t d t') slot z1 ds2 hn1) st m m' XL c c (pre ++ LA0) LBL);
        [ exact V | exact REL0 | exact (vm_wf_sd_tS d t' WF) | exact CH | exact SCR0 | exact HP | exact AEF | exact PAY | exact CFG
        | exact IB1 | exact IB2 | exact IB3 | exact UP | exact UR | exact SO | exact SYS | exact SB | exact AOK | exact PR
        | exact XDOM | exact MI' | exact ST2 | exact HP' | exact CB | exact ERR' | exact AUX' | exact LR'
        | exact V' | exact REL' | exact (di_wf _ DI') | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity | first [exact GZ' | exact (conj GZ' ASTRm)] ]. }
    split; [exact DI'|].
    split.
    { intros a Ha HC. split; [| intros X; apply WM; exact X].
      unfold pclientSU, GLOBALS_TOP, PRELRO_LO in HC. destruct HC as [[HC NW]|[HC|[HC _]]].
      - apply OUTW; [exact Ha| | right; lia].
        intros b0 blk Hb E R. destruct (RNG blk (INB3L b0 blk E)) as (R1 & R2 & R4 & R5). lia.
      - destruct HC as (b' & Hb' & Ra).
        assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; left; exact Hb').
        destruct (LOWB b' Hb'A a Ra) as (Ra1 & Ra2 & Ra3). apply OUTW; [exact Ra1| | left; exact Ra2].
        intros b0 blk Hb E. apply (Ra3 b0 blk Hb E). intros <-. exact (NOTLB b' (INB3 b0 b' E) Hb').
      - apply OUTW; [exact Ha| | left; lia].
        apply IMG_OFF. lia. }
    split.
    { intros a (x & Hx & Rx). exact (KEEPA x ltac:(apply in_or_app; left; exact Hx) a Rx). }
    eapply rw_cells_transport; [exact FRC| exact MU| exact WM|]. apply disjoint_blk_ivlsS.
    - intros b0 blk Hb E. destruct (RNG blk (INB3L b0 blk E)) as (R1 & R2 & R4 & R5). right. lia.
    - cbn. split; [right; lia| exact I].
  Qed.
End DsethdrSiteProofSU.
