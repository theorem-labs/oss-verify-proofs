(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetRegionA InflateResetTableA
  InflateResetPreserveA InflatePushSeparateA SyncAreaA ZlibCallerBytesA CallerHeapFrameA ZlibCallerInvariantA DeflateParamsScratchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP LibLawsSlotSetA A_hinsPfA A_hclearA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
Import ListNotations.
Local Open Scope Z_scope.

Definition writes pv := [(pv,pv+12);(pv+24,pv+36)].
Local Lemma outside_fields pv x : ~cur_ivlA pv x -> outside (writes pv) x.
Proof.
  unfold cur_ivlA. change (~ (pv+0<=x<pv+0+8 \/ pv+8<=x<pv+8+4 \/ pv+24<=x<pv+24+8 \/ pv+32<=x<pv+32+4) -> outside (writes pv) x).
  cbn [writes outside]. lia || (intros;split;[lia|split;[lia|exact I]]).
Qed.

Lemma fields m pv inp n outp cap :
  rw_cells psegsAUS m pv [C8 (wz inp);C4 (wz n)] ->
  rw_cells psegsAUS m (pv+24) [C8 (wz outp);C4 (wz cap)] ->
  A_infwStmt.zi_cursorsA m pv inp n outp cap.
Proof.
  intros in_pair out_pair.
  destruct (proj1 (ABytes.rw_cells_app _ _ pv [C8 (wz inp)] [C4 (wz n)]) in_pair) as [ni ai].
  destruct (proj1 (ABytes.rw_cells_app _ _ (pv+24) [C8 (wz outp)] [C4 (wz cap)]) out_pair) as [no ao].
  split;[change (rw_cells psegsAUS m (pv+0) [C8 (wz inp)]);now rewrite Z.add_0_r|]. split;[exact ai|].
  split;[exact no|]. change (rw_cells psegsAUS m (pv+24+8) [C4 (wz cap)]) in ao.
  replace (pv+24+8) with (pv+32) in ao by lia. exact ao.
Qed.



Definition window (field:Z*cell) := (fst field,fst field+Z.of_nat (csize (snd field))).
Inductive stores : list (Z*cell) -> mem -> mem -> Prop :=
| no_stores m : stores [] m m
| one_store field rest m next last :
    munch [window field] m next -> wmono psegsAUS m next ->
    rw_cells psegsAUS next (fst field) [snd field] -> stores rest next last ->
    stores (field::rest) m last.

Local Lemma effects fs m last : stores fs m last -> munch (map window fs) m last /\ wmono psegsAUS m last.
Proof.
  intro trace;induction trace as [m|field rest m next last written mono cell_store tail [writes_tail mono_tail]].
  - split;[apply munch_refl|intros a;tauto].
  - split;[|intros a at_a;apply mono_tail,mono,at_a]. intros a [not_field not_rest].
    rewrite (writes_tail a not_rest). apply written;split;[exact not_field|exact I].
Qed.

Lemma stored fs m last field : stores fs m last ->
  (In field fs \/ rw_cells psegsAUS m (fst field) [snd field]) ->
  (forall f,In f fs -> f=field \/ snd (window f)<=fst field \/ snd (window field)<=fst f) ->
  rw_cells psegsAUS last (fst field) [snd field].
Proof.
  intros trace. induction trace as [m|f fs m next last written mono cell_store tail ih];intros hit apart;[now destruct hit|].
  apply ih;[|intros k member;apply apart;now right].
  destruct hit as [[same|later]|prior];[subst f;now right|now left|].
  destruct (apart f ltac:(now left)) as [->|range];right;[exact cell_store|].
  eapply rw_cells_transport;[exact prior|exact written|exact mono|].
  split;[|exact I]. unfold window in range;cbn [fst snd] in range.
  cbn [window fst snd cells_size];rewrite Nat.add_0_r;intuition lia.
Qed.

Definition cursor_fields pv inp n outp cap :=
  [(pv,C8 (wz inp));(pv+8,C4 (wz n));(pv+24,C8 (wz outp));(pv+32,C4 (wz cap))].

Definition writable (m:mem) (field:Z*cell) :=
  cell_wf (snd field) /\ wr_at psegsAUS m (fst field) (Z.of_nat (csize (snd field))).

Fixpoint write_fields (fields:list (Z*cell)) (m:mem) : mem :=
  match fields with
  | []=>m
  | (a,value)::rest=>write_fields rest (write_to_mem m (Mem.wa a) (cbytes value))
  end.

Lemma execute fs m : Forall (writable m) fs -> mem_inv psegsAUS m ->
  stores fs m (write_fields fs m) /\ mem_inv psegsAUS (write_fields fs m).
Proof.
  revert m;induction fs as [|[a value] fs ih];intros m ready valid.
  - split;[constructor|exact valid].
  - inversion ready as [|field tail one rest];subst.
    destruct one as (wf & access);cbn [fst snd] in wf,access.
    pose proof access as (nonnegative & upper & _).
    pose proof (cbytes_length value wf) as size.
    set (mx:=write_to_mem m (Mem.wa a) (cbytes value)).
    assert (ok:store_ok psegsAUS m (Mem.wa a) (length (cbytes value))=true).
    { replace a with (a+0) at 1 by lia. eapply Mem.wr_at_store_ok;[exact access|lia|lia]. }
    assert (next:Forall (writable mx) fs).
    { eapply Forall_impl;[|exact rest]. intros [addr v] [fit write]. split;[exact fit|].
      apply Mem.wr_at_write;exact write. }
    destruct (ih mx next (Mem.mem_inv_store _ _ _ _ valid ok)) as [run safe].
    cbn [write_fields]. fold mx. split;[|exact safe].
    eapply one_store with (next:=mx);[|now apply wmono_write,wmono_refl| |exact run].
    + apply munch_write;[apply munch_refl|exact nonnegative|lia|]. cbn [inside window fst snd];lia.
    + cbn [fst snd]. split.
      * split;[exact (conj wf I)|]. cbn [cells_bytes];rewrite app_nil_r.
        apply Mem.bytes_at_write_same;lia.
      * cbn [cells_size];rewrite Nat.add_0_r;apply Mem.wr_at_write;exact access.
Qed.

Local Lemma paired pv inp n outp cap m
    (known:forall f,In f (cursor_fields pv inp n outp cap) -> rw_cells psegsAUS m (fst f) [snd f]) :
  rw_cells psegsAUS m pv [C8 (wz inp);C4 (wz n)] /\ rw_cells psegsAUS m (pv+24) [C8 (wz outp);C4 (wz cap)].
Proof.
  split;apply (proj2 (ABytes.rw_cells_app psegsAUS m _ [_] [_]));split;
    [apply (known (pv,C8 (wz inp)));now left
    |apply (known (pv+8,C4 (wz n)));now right;left
    |apply (known (pv+24,C8 (wz outp)));now right;right;left
    |change (rw_cells psegsAUS m (pv+24+8) [C4 (wz cap)]);replace (pv+24+8) with (pv+32) by lia;
     apply (known (pv+32,C4 (wz cap)));now right;right;right;left].
Qed.



Theorem mixed fs m pv inp n outp cap sp ceiling :
  pv+36<=sp -> incl (cursor_fields pv inp n outp cap) fs ->
  (forall f,In f fs -> In f (cursor_fields pv inp n outp cap) \/ sp<=fst (window f) /\ snd (window f)<=ceiling) ->
  Forall (writable m) fs -> mem_inv psegsAUS m ->
  let last:=write_fields fs m in
  munch (writes pv++[(sp,ceiling)]) m last /\ wmono psegsAUS m last /\ mem_inv psegsAUS last /\
  rw_cells psegsAUS last pv [C8 (wz inp);C4 (wz n)] /\ rw_cells psegsAUS last (pv+24) [C8 (wz outp);C4 (wz cap)].
Proof.
  intros below complete layout writable_ valid last. destruct (execute fs m writable_ valid) as [trace safe];fold last in trace,safe.
  destruct (effects fs m last trace) as [changed mono].
  split.
  - apply munch_weaken with (W:=map window fs);[|exact changed].
    intros x away. clear -layout away. induction fs as [|f fs ih];[exact I|].
    split;[|apply ih;intros v member;apply layout;now right].
    destruct (layout f ltac:(now left)) as [member|range].
    + destruct member as [<-|[<-|[<-|[<-|[]]]]];cbn [window fst snd csize];
      cbn [writes app outside] in away;lia.
    + destruct f as [a v];cbn [window fst snd] in *;cbn [writes app outside] in away;lia.
  - split;[exact mono|]. split;[exact safe|]. apply paired.
    intros field in_cursor. eapply stored;[exact trace|left;now apply complete|].
    intros f present;destruct (layout f present) as [cursor|stack].
    + destruct in_cursor as [<-|[<-|[<-|[<-|[]]]]], cursor as [<-|[<-|[<-|[<-|[]]]]];
      first [now left|right;cbn [window fst snd csize];lia].
    + right;right. destruct field as [p v]. destruct in_cursor as [e|[e|[e|[e|[]]]]];
      injection e;intros;subst;cbn [window snd fst csize];change (sp<=fst f /\ snd (window f)<=ceiling) in stack;lia.
Qed.

Theorem four_stores fs m last pv inp n outp cap :
  Permutation fs (cursor_fields pv inp n outp cap) -> stores fs m last ->
  munch (writes pv) m last /\ wmono psegsAUS m last /\
  rw_cells psegsAUS last pv [C8 (wz inp);C4 (wz n)] /\
  rw_cells psegsAUS last (pv+24) [C8 (wz outp);C4 (wz cap)].
Proof.
  intros order trace. destruct (effects fs m last trace) as [changes mono].
  assert (known:forall f,In f fs -> In f (cursor_fields pv inp n outp cap))
    by (intros f hit;eapply Permutation_in;[exact order|exact hit]).
  assert (cell_at:forall f,In f (cursor_fields pv inp n outp cap) -> rw_cells psegsAUS last (fst f) [snd f]).
  { intros f member. eapply stored;[exact trace|left;eapply Permutation_in;[exact (Permutation_sym order)|exact member]|].
    intros k hit. apply known in hit. destruct member as [<-|[<-|[<-|[<-|[]]]]];
      destruct hit as [<-|[<-|[<-|[<-|[]]]]]; first [now left|right;cbn [window fst snd csize];lia]. }
  split.
  - intros a outside_pairs;apply changes. clear -known outside_pairs. revert known;induction fs as [|f fs ih];intros all;[exact I|].
    split;[|apply ih;intros k member;apply all;now right]. destruct (all f ltac:(now left)) as [<-|[<-|[<-|[<-|[]]]]];
      cbn [window fst snd csize];cbn [writes outside] in outside_pairs;lia.
  - split;[exact mono|]. now apply paired.
Qed.

Section Write.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m m':mem) (c:vmc)
  (la lbl:list (aptrA*Z*Z)) (err:word) (ha:Z->option Z) (slot:N) (z:zstrm) (ist:inflate_state)
  (hn pv inp outp:Z) (input:list Z) (cap:Z).
Let e := {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|}.
Let X a := fp_strmA pv a \/ fp_blksA (bmapA (d_blocks d) lbl) (inf_blksA ist) a.

Theorem restore_with next_in avail_in next_out avail_out :
  actx_siteA F -> MemInvAo LR HP AI F R d s m c la lbl err -> dinv d ->
  LibRepFullA.librepFullAH ha m d (pws c) la lbl -> (slot<16)%N ->
  nthN slot (d_h d) h_empty=e -> nthN slot (pws c) 0=pv ->
  0<=inp<2^64 -> zlength input<=8192 ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz inp)] ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] ->
  bytes_at psegsAUS m inp (to_bytes input) ->
  munch (writes pv) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  rw_cells psegsAUS m' pv [C8 (wz next_in);C4 (wz avail_in)] ->
  rw_cells psegsAUS m' (pv+24) [C8 (wz next_out);C4 (wz avail_out)] ->
  MemInvAo LR HP AI F R d s m' c la lbl err /\ LibRepFullA.librepFullAH ha m' d (pws c) la lbl /\
  presFA AI F (winVA F) m m' /\ rw_cells psegsAUS m' AddrAUS.d_sc_in [C8 (wz inp)] /\
  rw_cells psegsAUS m' AddrAUS.d_sc_out [C8 (wz outp)] /\ bytes_at psegsAUS m' inp (to_bytes input) /\
  A_infwStmt.zi_cursorsA m' pv next_in avail_in next_out avail_out.
Proof.
  intros site opened valid library small slot_at word bounded size in_cell out_cell bytes changed writable memory in_pair out_pair.
  pose proof (fields _ _ _ _ _ _ in_pair out_pair) as cursors.
  pose proof opened as (_ & rel & wf & _ & scratch & heap & _ & ef & _ & _ & _ & _ & _ & _ & errno & _ &
    _ & stack & _ & runtime & _ & _ & _ & _ & _ & _ & errno_value & _).
  pose proof library as (_ & [_ slots] & labels & _ & _ & _ & count & _ & _ & zt & _).
  pose proof (slots (N.to_nat slot) ltac:(lia)) as stream;rewrite <-!nthN_nth,slot_at,word in stream.
  destruct stream as (_ & _ & (b & pay & base & extent) & sr).
  assert (arena:In b (lib_arenaA la)) by now apply LibRepAP.pay_arenaA_sub.
  assert (inla:In b la) by now apply In_lib_arenaA.
  assert (live:In b (ac_lb F++la++lbl)) by (apply in_or_app;right;apply in_or_app;now left).
  destruct (blkA_range AI _ _ _ F la lbl m b heap live) as (block & _ & ceiling).
  pose proof (ABase.ablk_lin _ _ block) as (image & low & _ & high).
  pose proof site as (_ & floor & depth & _). pose proof (@ATOP_hi rc).
  assert (below:ac_lo F<=ac_sp F) by (unfold ARM_STACK_A in depth;lia).
  assert (same:forall a,0<=a<2^64 -> ~cur_ivlA pv a ->
      m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
  { intros a range safe;split;[|apply writable]. apply changed;rewrite Mem.wa_unsigned by lia;now apply outside_fields. }
  assert (sub:forall a,cur_ivlA pv a -> pv<=a<pv+36) by (unfold cur_ivlA;intros;lia).
  assert (outside_stream:forall a,0<=a<2^64 -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (LBa F la lbl) (ac_sp F) a ->
      ~X a -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
  { intros a range _ away. apply same;[exact range|]. intros inside;apply away;left;unfold fp_strmA;pose proof (sub a inside);lia. }
  assert (keep:keepsA m m' (fun a=>(fp_strmA pv a /\ ~cur_ivlA pv a) \/
      fp_blksA (bmapA (d_blocks d) lbl) (inf_blksA ist) a \/ exists x,X x /\ a=shadow_of x)).
  { intros a range [noncursor|[(id & k & _ & mapped & used)|(x & owner & ->)]];apply same;try exact range.
    - exact (proj2 noncursor).
    - intros hit. eapply (InflatePushSeparateA.distinct F la lbl (ac_L F) R (psa_m s) m heap b k a arena);
        [apply in_or_app;right;eapply LibRepAP.bmapA_In;exact mapped|pose proof (sub a hit);lia|exact used].
    - destruct (InflateResetRegionA.footprint_source la lbl d pv (inf_blksA ist) b pay base extent x owner)
        as (k & member & bounds).
      destruct (blkA_range AI _ _ _ F la lbl m k heap (in_or_app _ _ _ (or_intror member))) as [bk _].
      pose proof (ABase.ablk_lin _ _ bk) as (_ & klow & _ & khigh).
      intros hit;pose proof (sub _ hit) as inside. unfold shadow_of,SHB in inside.
      rewrite Z.shiftr_div_pow2 in inside by lia. change (2^3) with 8 in inside.
      unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI in block. Z.div_mod_to_equations;lia. }
  pose proof (ZiRepLawsA.srep_infA_cur_frame _ _ _ _ _ _ _ sr keep ltac:(do 4 eexists;exact cursors)) as newstream.
  assert (heap':AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F la lbl) m').
  { eapply AMalloc_iface.AI_frame;[exact heap|exact changed|exact writable|].
    apply Forall_forall. intros iv member. right;left;exists (to_ablock b);split;[apply In_LBa_l;exact live|].
    destruct b as [[p a] k]. change (pv=a+16) in base. change (16+112<=k) in extent.
    destruct member as [<-|[<-|[]]];cbn;lia. }
  pose proof (proj2 (di_ids _ valid)) as ids.
  pose proof (InflateResetRegionA.kept F R R s s m m' la lbl d pv (ac_sp F) [] (inf_blksA ist) b heap heap'
    labels ids pay base extent (fun _ i=>False_rect _ i) outside_stream) as table_keep.
  pose proof (LibLawsSlotSetA.ztinv_slotA d (N.to_nat slot) zt ltac:(lia)) as valid_entry.
  rewrite <-nthN_nth,slot_at in valid_entry.
  pose proof (InflateResetTableA.refile_valid F R d s m m' (pws c) la lbl ha slot z z ist ist hn pv []
    library heap small slot_at word (fun _ i=>False_rect _ i) (Permutation_refl _) ids newstream table_keep valid_entry) as filed.
  assert (handles:set_nthN slot (d_h d) e=d_h d).
  { rewrite set_nthN_set_nth. apply A_hinsPfA.set_nth_nth_errorA;rewrite <-slot_at,nthN_nth;
    apply nth_error_nth';rewrite count;lia. }
  cbn [bremsA lremsA] in filed;change (LibRepFullA.librepFullAH ha m' (sd_h (sd_blocks d (d_blocks d))
    (set_nthN slot (d_h d) e)) (pws c) la lbl) in filed. rewrite handles in filed.
  assert (unchanged:sd_h (sd_blocks d (d_blocks d)) (d_h d)=d) by (destruct d;reflexivity). rewrite unchanged in filed.
  assert (image_cell:forall a cs,a+Z.of_nat (cells_size cs)<=AddrAUS.img_hi ->
      rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs).
  { intros a cs hi cell. eapply rw_cells_transport;[exact cell|exact changed|exact writable|].
    change (AddrAUS.img_hi<=ab3_addr b) in image. cbn [writes disjoint_from];split;[lia|split;[lia|exact I]]. }
  assert (ef':aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d).
  { destruct ef as (q1 & q2 & q3 & rest & length & q4);split;[|split;[|split;[|exists rest;split;[exact length|]]]];
      eapply rw_cells_transport;first [exact q1|exact q2|exact q3|exact q4|exact changed|exact writable|unfold PAEF_BLOCK,PAEF_EXT,ABase.AIMG_HI in *;cbn [writes disjoint_from cells_size csize];split;[lia|split;[lia|exact I]]]. }
  assert (runtime':RtCellsA.rt_cellsA m').
  { eapply A_hclearA.rt_cellsA_munch;[exact runtime|exact changed|exact writable|]. intros a zone.
    try lazymatch type of zone with ?region a => unfold region in zone end. unfold ABase.AIMG_HI in image.
    cbn [writes outside];split;[lia|split;[lia|exact I]]. }
  assert (stack':stk psegsAUS m' (ac_lo F) (ac_sp F)).
  { eapply stk_transport_disjoint;[exact stack|exact changed|exact writable|].
    cbn [writes disjoint_from];split;[lia|split;[lia|exact I]]. }
  assert (located:forall a,cur_ivlA pv a -> (exists k,In k la /\ ab3_addr k+16<=a<ab3_addr k+ab3_size k) \/
       exists k,In k lbl /\ ab3_addr k<=a<ab3_addr k+ab3_size k)
    by (intros a hit;left;exists b;split;[exact inla|pose proof (sub a hit);lia]).
  destruct (CallerHeapFrameA.regions_of F R s m la lbl (ac_sp F) (cur_ivlA pv) _ site below heap located
    (fun a r _ safe=>same a r safe)) as (stack_keep & image_keep & shadow_keep & vm_keep & buffer_keep & header_keep).
  split.
  - eapply (ZlibCallerInvariantA.opened F R R d d s s m m' c la lbl err err (ac_sp F));
      first [exact site|exact opened|exact below|exact (AFpZone.fpk_refl _ _)|exact stack_keep|exact image_keep|
        exact shadow_keep|exact vm_keep|exact buffer_keep|exact header_keep|exact heap'|exact ef'|exact memory|
        exact runtime'|exact stack'|exact rel|exact wf|exact errno_value|reflexivity|idtac].
    + eapply (DeflateParamsScratchA.scratch F R s m m' d d la lbl);[exact heap'|exact scratch|reflexivity|exact image_cell].
    + exists ha;exact filed.
    + eapply image_cell;[vm_compute;easy|exact errno].
  - split;[exact filed|]. split.
    + eapply (InflateResetPreserveA.presFA_refileIFA F R s la lbl lbl (ac_sp F) m m' (ac_L F) R (psa_m s) X);
        first [exact site|exact heap|exact below|lia|exact outside_stream|exact heap'|
        exact (InflateResetRegionA.footprint_source la lbl d pv (inf_blksA ist) b pay base extent)].
    + split;[eapply image_cell;[vm_compute;easy|exact in_cell]|].
      split;[eapply image_cell;[vm_compute;easy|exact out_cell]|]. split;[|exact cursors].
      destruct (SyncAreaA.area F R d s m c la lbl err ha slot z ist hn pv inp (zlength input)
        opened library small slot_at word in_cell bounded ltac:(unfold zlength in *;lia)) as (carrier & away & _).
      destruct carrier as (ib & present & ilo & ihi).
      rewrite <- app_assoc in present. destruct (blkA_range AI _ _ _ F la lbl m ib heap present) as [iblock _].
      pose proof (ABase.ablk_lin _ _ iblock) as (_ & ib_low & _ & ib_high).
      eapply A_zallocA.bytes_at_keep;[exact bytes|]. intros i used.
      unfold to_bytes in used;rewrite length_map in used. set (x:=inp+Z.of_nat i).
      assert (hit:inp<=x<inp+zlength input) by (unfold x,zlength;lia).
      apply (proj1 (ZlibCallerBytesA.read m m' x (same x ltac:(lia) ltac:(intro inside;apply (proj1 (away x hit));unfold fp_strmA;pose proof (sub x inside);lia)))).
Qed.
Theorem restore :
  actx_siteA F -> MemInvAo LR HP AI F R d s m c la lbl err -> dinv d ->
  LibRepFullA.librepFullAH ha m d (pws c) la lbl -> (slot<16)%N ->
  nthN slot (d_h d) h_empty=e -> nthN slot (pws c) 0=pv ->
  0<=inp<2^64 -> zlength input<=8192 ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz inp)] ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] ->
  bytes_at psegsAUS m inp (to_bytes input) ->
  munch (writes pv) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  rw_cells psegsAUS m' pv [C8 (wz inp);C4 (wz (zlength input))] ->
  rw_cells psegsAUS m' (pv+24) [C8 (wz outp);C4 (wz cap)] ->
  MemInvAo LR HP AI F R d s m' c la lbl err /\ LibRepFullA.librepFullAH ha m' d (pws c) la lbl /\
  presFA AI F (winVA F) m m' /\ rw_cells psegsAUS m' AddrAUS.d_sc_in [C8 (wz inp)] /\
  rw_cells psegsAUS m' AddrAUS.d_sc_out [C8 (wz outp)] /\ bytes_at psegsAUS m' inp (to_bytes input) /\
  A_infwStmt.zi_cursorsA m' pv inp (zlength input) outp cap.
Proof. exact (restore_with inp (zlength input) outp cap). Qed.
End Write.
