(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_infpush_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ZtLawsPfA ZtSyncPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateTune_siteSA_proof_agree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepA ZtRepLawsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AciCellsStatSAU AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_hsiteS LibRepA LibRepAP ArmKeepKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushSeparateA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation inside b a := (ab3_addr b <= a < ab3_addr b + ab3_size b).

Local Definition record_byte (o:option zobj) p x :=
  match o with
  | Some (ZO_raw bs) | Some (ZO_zbuf bs) => p<=x<p+zlength bs
  | Some (ZO_def _ _) | Some (ZO_inf _ _) => LibRepA.fp_strmA p x
  | _ => False
  end.

Local Lemma slot_byte BM p e a : LibRepA.slot_fpA BM p e a ->
  exists x, (record_byte (h_p e) p x \/ LibRepA.fp_blksA BM (LibRepA.obj_blksA (h_p e)) x) /\
    (a=x \/ a=ShadowA.shadow_of x).
Proof.
  unfold LibRepA.slot_fpA. destruct (h_p e) as [[bs|bs|z ds|z ist|gz|fd]|]; try contradiction.
  1-2: intros hit;exists a;split;now left.
  all: intros [hit|(x & hit & ->)];[exists a|exists x];
    cbn [record_byte LibRepA.obj_blksA];tauto.
Qed.

Local Lemma record_owner m d ps la lbl ha j x :
  LibRepFullA.librepFullAH ha m d ps la lbl -> (j<16)%nat ->
  record_byte (h_p (nth j (d_h d) h_empty)) (nth j ps 0) x ->
  exists b, In b (A_minvA.lib_arenaA la) /\ nth j ps 0=ab3_addr b+16 /\ inside b x /\
    ~ZtRepA.tfpA (d_t d) la ha x.
Proof.
  intros (_ & [_ slots] & _ & _ & streams & _ & _ & _ & _ & _ & bytes) small hit.
  pose proof (slots j small) as (_ & _ & payload). unfold record_byte in hit.
  destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist|g|fd]|] eqn:kind;try contradiction.
  1-2: destruct payload as (_ & _ & b & member & addr & size).
  3-4: destruct payload as [(b & member & addr & size) _].
  all: exists b;split;[exact (LibRepAP.pay_arenaA_sub la b member)|];split;[exact addr|];
    split;[unfold LibRepA.fp_strmA in hit;lia|].
  1-2: intro covered;apply (bytes j x bs small);[first [left;exact kind|right;exact kind]|exact hit|exact covered].
  all: intro covered;apply (streams j x small);[first [left;now exists z,ds|right;now exists z,ist]|exact hit|exact covered].
Qed.

Theorem from_post {rc:runConstT} F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d s la lbl ha ps i z lo pv inp outp cap hp input ist m ist' zr hd' d' s' R' ms' :
  let hd:=DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist) in
  A_infwStmt.infw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d s (ac_lb F++la) lbl (ac_fk F) ha lo pv inp outp cap hp input ist hd m (((ist',zr),hd'),d') s' R' ms' ->
  AMalloc_iface.AHEAP AI L R (ModelA.psa_m s) (A_minvA.LBa F la lbl) m ->
  LibRepFullA.librepFullAH ha m d ps la lbl -> List.NoDup (map fst (d_blocks d)) ->
  (i<16)%nat -> h_p (nth i (d_h d) h_empty)=Some (ZO_inf z ist) -> nth i ps 0=pv ->
  scratch_okA m d la -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (Z_to_bv 64 outp)] ->
  0<=outp<2^64 -> cap<=16384 -> A_infwStmt.head_atA ha ist hp ->
  LibRepA.keepsA m (ms_mem ms') (fun a=>LibRepA.statics_rngA a \/ exists j,(j<16)%nat /\ j<>i /\
    LibRepA.slot_fpA (LibRepA.bmapA (d_blocks d) lbl) (nth j ps 0) (nth j (d_h d) h_empty) a).
Proof.
  intros hd native heap library old_ids small selected word scratch output bounded capacity pointer.
  destruct (InflatePushSeparateA.output_owner F la lbl L R _ m heap d outp cap scratch output bounded capacity)
    as (out & out_tail & out_range).
  pose proof library as (_ & [table slots] & _ & perm & _ & _ & count & _ & words & inv & _).
  pose proof (slots i small) as selected_rep. unfold LibRepA.slot_repA in selected_rep.
  rewrite selected,word in selected_rep. destruct selected_rep as (_ & _ & (bi & pay & addr & size) & _).
  pose proof (LibRepAP.pay_arenaA_sub _ _ pay) as arena_i.
  assert (in_stream:forall a,LibRepA.fp_strmA pv a -> inside bi a) by
    (intros a hit;unfold LibRepA.fp_strmA in hit;lia).
  destruct native as (_ & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
    & fr & fc & mx & nb & nl & state & _ & _ & _ & _ & _ & _ & heap' & _ & _ & _ & _ & _ & _ &
    frame & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & kept).
  assert (header:forall x,hp<>0 -> A_infwStmt.hfpA ha (is_head ist) hd' x ->
    ZtRepA.tfpA (d_t d) la ha x /\ exists b, In b (A_minvA.lib_arenaA la) /\ inside b x).
  { intros x live (r & range & hit). destruct inv as (_ & _ & _ & head_ids & _).
    destruct (head_ids _ z ist (nth_In _ _ ltac:(rewrite count;exact small)) selected) as [zero|present].
    { unfold A_infwStmt.head_atA in pointer. rewrite zero,Z.eqb_refl in pointer. contradiction. }
    pose proof (P_infpush_lib.hd_lookup_In20 _ _ present) as member. fold hd in member.
    pose proof (ZtLawsPfA.sublA_incl _ _ r (ZtSyncPfA.head_ranges_keptSA ha _ hd hd' kept) range) as prior.
    split;[eapply ZtRepLawsA.tfpA_of_range;[eapply ZtRepLawsA.head_rangeA_in;eassumption|exact hit]|].
    destruct table as (_ & _ & heads & _).
    exact (ZtRepLawsA.head_rangeA_arena _ _ _ _ r x (proj1 (Forall_forall _ _) heads _ member) prior hit). }
  assert (arena_in:forall b,In b (A_minvA.lib_arenaA la) -> In b (la++lbl)) by
    (intros b member;apply in_or_app;left;exact (A_minvA.In_lib_arenaA _ _ member)).
  assert (lbl_in:forall b,In b lbl -> In b (la++lbl)) by (intros b member;apply in_or_app;now right).
  assert (out_in:In out (la++lbl)) by (apply in_or_app;left;exact (A_minvA.In_scr_tailA _ _ out_tail)).
  assert (apart:forall b c x,In b (la++lbl) -> In c (la++lbl) -> to_ablock b<>to_ablock c ->
    inside b x -> ~inside c x).
  { intros b c x ib ic different hit both.
    pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap
      (InflatePushSeparateA.listed F la lbl b ib) (InflatePushSeparateA.listed F la lbl c ic) different) as order.
    destruct b as [[p y] n], c as [[q w] k]. change (y+n<=w \/ w+k<=y) in order.
    change (y<=x<y+n) in hit. change (w<=x<w+k) in both. lia. }
  assert (distinct:=InflatePushSeparateA.distinct F la lbl L R _ m heap).
  assert (lower:=InflatePushSeparateA.lower F la lbl L R _ m heap).
  assert (ndlbl:List.NoDup lbl).
  { pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ heap) as nd.
    unfold A_minvA.LBa in nd. apply NoDup_app_remove_r in nd. rewrite !map_app in nd.
    apply LibRepAP.nodup_app_lA in nd. apply LibRepAP.nodup_app_lA in nd.
    exact (NoDup_map_inv _ _ nd). }
  set (bm:=LibRepA.bmapA (d_blocks d) lbl).
  assert (label:forall id b,bm id=Some b -> In b lbl) by
    (intros id b mapped;exact (LibBlkMapA.bmapA_In _ _ _ _ mapped)).
  assert (updated:forall b,In b (la++lbl) -> In (to_ablock b) (map to_ablock ((ac_lb F++la)++nl++lbl)++ac_fk F)).
  { intros b mem. apply in_or_app;left;apply in_map. apply in_app_or in mem as [arena_member|lib_member];
    apply in_or_app;[left;apply in_or_app;now right|right;apply in_or_app;now right]. }
  rewrite state. intros a bounds [static|(j & short & other & foot)].
  - apply frame;[exact bounds| |].
    + right;left. destruct AciCellsStatSAU.cell_dslcSAU as (iv & member & lo' & hi').
      exists iv. split.
      * rewrite AInstanceFSAU.AI_SA_aci. apply in_or_app;left. exact (AciLocaleSAU.drv_img_rangesL_incl iv member).
      * unfold A_DSLC_LO,A_DSLC_HI,LibRepA.statics_rngA in *. intuition lia.
    + assert (below:a<ABase.AIMG_HI) by (unfold LibRepA.statics_rngA,ABase.AIMG_HI in *;intuition lia).
      assert (miss:forall b,In b (la++lbl) -> ~inside b a) by
        (intros b listed hit;pose proof (lower b listed);lia).
      intros [strm|[(id & b & _ & mapped & hit)|[output_hit|[[nonnull field]|hook]]]].
      * exact (miss bi (arena_in bi arena_i) (in_stream a strm)).
      * exact (miss b (lbl_in b (label id b mapped)) hit).
      * exact (miss out out_in (out_range a output_hit)).
      * destruct (header a nonnull field) as [_ (b & listed & hit)]. exact (miss b (arena_in b listed) hit).
      * unfold LibRepA.statics_rngA,A_hookStmt.hook_XA,PAEF_BLOCK in *. intuition lia.
  - destruct (slot_byte _ _ _ _ foot) as (x & source & address). fold bm in source.
    assert (preserved:forall b,In b (la++lbl) -> inside b x ->
      ~A_infwStmt.infXA bm ha pv ist outp cap hp hd' x ->
      mx (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS mx (Mem.wa a)<>None)).
    { intros b member hit outside. destruct address as [same_addr | same_addr];rewrite same_addr in bounds |- *.
      - apply frame;[exact bounds| |exact outside]. right;right;left. exists (to_ablock b).
        split;[rewrite <- app_assoc;exact (InflatePushSeparateA.listed F la lbl b member)|].
        destruct b as [[p y] n];exact hit.
      - pose proof (InflatePushSeparateA.listed F la lbl b member) as prior. pose proof (updated b member) as post.
        destruct b as [[p y] n]. destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p y n x
          heap prior heap' post hit) as [same write]. auto. }
    destruct source as [record|(id & b & owned & mapped & hit)].
    + destruct (record_owner m d ps la lbl ha j x library short record) as (b & arena & base & hit & no_table).
      apply (preserved b (arena_in b arena) hit). intros [strm|[(k & c & _ & find & used)|[out_hit|[[nonnull field]|hook]]]].
      * assert (live:h_p (nth j (d_h d) h_empty)<>None) by
          (intro none;unfold record_byte in record;rewrite none in record;exact record).
        pose proof (words i j small short (not_eq_sym other) ltac:(rewrite selected;discriminate) live
          ltac:(intros [(fd & eq) _];rewrite selected in eq;discriminate)) as different.
        apply (apart b bi x (arena_in b arena) (arena_in bi arena_i));[|exact hit|exact (in_stream x strm)].
        intro eq. apply deflateTune_siteSA_proof_agree.to_ablock_injA in eq. subst b. lia.
      * apply (distinct b c x arena (in_or_app _ _ _ (or_intror (label k c find))) hit used).
      * apply (distinct b out x arena (in_or_app _ _ _ (or_introl out_tail)) hit (out_range x out_hit)).
      * exact (no_table (proj1 (header x nonnull field))).
      * apply (InflatePushSeparateA.hook_outside x);[right;pose proof (lower b (arena_in b arena));lia|exact hook].
    + pose proof (label id b mapped) as member. apply (preserved b (lbl_in b member) hit).
      intros [strm|[(k & c & theirs & find & used)|[out_hit|[[nonnull field]|hook]]]].
      * exact (distinct bi b x arena_i (in_or_app _ _ _ (or_intror member)) (in_stream x strm) hit).
      * apply (apart b c x (lbl_in b member) (lbl_in c (label k c find)));[|exact hit|exact used].
        intro eq. apply deflateTune_siteSA_proof_agree.to_ablock_injA in eq;subst c.
        pose proof (deflateTune_siteSA_proof_agree.bmapA_injA _ _ id k b ndlbl mapped find) as ->.
        apply (LibRepAP.slots_disjointA _ i j k (Permutation_NoDup perm old_ids) (not_eq_sym other));
          [now rewrite count|now rewrite count|now rewrite selected|exact owned].
      * apply (apart out b x out_in (lbl_in b member));[|exact (out_range x out_hit)|exact hit].
        eapply A_minvA.scr_neqA;[exact heap|exact out_tail|]. apply in_or_app;left;apply in_map.
        apply in_or_app;right;apply in_or_app;now right.
      * destruct (header x nonnull field) as [_ (c & arena & within)].
        exact (distinct c b x arena (in_or_app _ _ _ (or_intror member)) within hit).
      * apply (InflatePushSeparateA.hook_outside x);[right;pose proof (lower b (lbl_in b member));lia|exact hook].
Qed.
