(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk Frame Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzLeafStateAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcBufferedFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcHandleA GzipUngetcInputsA GzUngetcFrameA GzUngetcCellsA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Definition alloc lib self obj p n :=
  In self lib /\ ab3_addr self=p /\ 248<=ab3_size self /\ In obj lib /\ n<=ab3_size obj /\
  AddrAUS.img_hi<=p /\ AddrAUS.img_hi<=ab3_addr obj /\ (p+248<=ab3_addr obj \/ ab3_addr obj+n<=p).

Lemma field m p cs n c : rw_cells psegsAUS m p cs -> cell_at cs n=Some c ->
  rw_cells psegsAUS m (p+Z.of_nat n) [c].
Proof.
  intros cells selected. destruct (cell_at_split _ _ _ c selected) as (before & after & -> & size & _).
  rewrite <- size. apply GzUngetcFrameA.gzua_cells_take with (cs2:=after).
  exact (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ cells).
Qed.
Local Notation out := ab3_addr.
Local Notation count bytes := (Z.of_nat (length bytes)).

Theorem inputs {rc:runConstT} L R st d lb lib fk m p g :
  let map:=bmapA (DState.d_blocks d) lib in let n:=2*gz_size g in
  gz_mode g=GZ_READ -> 0<n -> handle m d lib p g ->
  H.AHEAP AI L R (ModelA.psa_m st) (GzCallAU.gz_blocksA lb lib fk) m ->
  exists self obj bo oo original oldnext,
    alloc lib self obj p n /\ gz_out g=Some (bo,oo) /\ map bo=Some obj /\ count oo=n /\ n<=2^30 /\
    p+248<=ATOP /\ out obj+n<=ATOP /\ (forall a,out obj<=a<out obj+n -> gzfpA map p g a) /\
    (forall id k a,In id (gz_ownedA (gz_set_out None g)) -> map id=Some k ->
      ab3_addr k<=a<ab3_addr k+ab3_size k -> a<out obj \/ out obj+n<=a) /\
    (forall id k,In id (gz_ownedA g) -> map id=Some k ->
      AddrAUS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) /\
    GzLeafStateAU.blk_shA m (out obj) n /\ rw_cells psegsAUS m (out obj) [CB (Z.to_nat n) original] /\
    rw_cells psegsAUS m (p+8) [C8 oldnext] /\ rw_cells psegsAUS m (p+56) [C8 (wz (out obj))] /\
    rw_cells psegsAUS m (p+120) [C4 (wz (gz_err g))] /\ gz_s32 (gz_err g) /\ gz_s32 (gz_again g).
Proof.
  intros map n mode capacity hand heap. destruct (GzipGetcBufferedFrameAU.block m d lib p g hand) as (self & member & selfaddr & selfsize).
  destruct hand as [[represented [reading _]] live]. specialize (reading mode). pose proof (proj1 reading) as rh.
  destruct rh as (_ & _ & [zero|(pos & bi & ii & bo & oo & inlet & insz & output & size)] & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & bounds).
  { destruct zero as [z _];unfold n in capacity;lia. }
  fold n in size. pose proof represented as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    selfblock & cells & _ & _ & _ & _ & ranges & (_ & _ & _ & _ & buffers & _) & _ & _ & apart & _).
  assert (active:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia));reflexivity).
  pose proof (proj2 (buffers active)) as storage. rewrite output in storage.
  destruct storage as ((obj & found & address & extent) & limits & fits & (head & tail & mem) & sh).
  fold map in found;subst oa.
  assert (inobj:In bo (gz_ownedA g)) by (eapply GzStateP.in_owned_out;exact output).
  assert (member_of:forall id k, In id (gz_blks g) -> map id=Some k -> In k lib)
    by (intros id k listed known;exact (GzLeafStateAU.gz_in_heapA_blk map g lib id k live listed known)).
  assert (listed:forall k,In k lib -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
    by (intros;eapply in_or_app;left;apply in_map,in_or_app;now right).
  assert (heap_bounds:forall k,In k lib -> AddrAUS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP)
    by (intros k inlib;exact (H.AI_block_bounds AI _ _ _ _ _ _ heap (listed _ inlib))).
  assert (all:forall id,In id (gz_ownedA g) -> In id (gz_blks g))
    by (intros id inside;change (gz_blks g) with (gz_self g::gz_ownedA g);now right).
  pose proof (member_of bo obj (all _ inobj) found) as out_member.
  pose proof (heap_bounds self member) as sb;rewrite selfaddr in sb. pose proof (heap_bounds obj out_member) as ob.
  pose proof (apart _ _ inobj found) as separate. rewrite size in extent,sh.
  pose proof (GzUngetcCellsA.gzua_cells_flat _ _ _ _ mem) as flat.
  let K:=type of flat in lazymatch K with rw_cells _ _ _ [CB ?k _] => assert (len:k=Z.to_nat n) by (cbn [cells_size csize];lia) end.
  rewrite len in flat.
  exists self,obj,bo,oo. eexists;eexists;split.
  - unfold alloc. repeat split;first [assumption|lia].
  - split;[exact output|]. split;[exact found|]. split;[exact size|]. split;[unfold n in *;lia|].
    split;[lia|]. split;[lia|]. split.
    + intros a hit. right. exists bo,obj. split;[now apply all|]. split;[|auto with zarith].
      exact (GzLeafStateAU.owned_not_selfA _ _ _ _ apart selfblock inobj).
    + split.
      * intros id k a owned known hit. pose proof (GzipUngetcHandleA.other_blocks g id owned) as included.
        destruct (Z_lt_ge_dec a (out obj));[now left|right]. destruct (Z_le_gt_dec (out obj+n) a);[assumption|exfalso].
        assert (ident:obj=k) by (eapply C.gzc_aheap_blk_eqA with (a:=a);[exact heap|exact (listed _ out_member)|
          exact (listed _ (member_of _ _ (all _ included) known))|lia|exact hit]).
        apply (GzipUngetcInputsA.outside_output g bo oo id output (proj1 live) owned).
        eapply (proj2 (proj2 live)) with (k1:=k)(k2:=obj);first [now apply all|exact known|exact found|now rewrite ident].
      * split;[intros id k h hk;apply heap_bounds;exact (member_of _ _ (all _ h) hk)|].
        split;[exact sh|]. split;[exact flat|]. split;[exact (field m p _ 8%nat _ cells eq_refl)|].
        split;[exact (field m p _ 56%nat _ cells eq_refl)|].
        split;[exact (field m p _ 120%nat _ cells eq_refl)|]. unfold gz_ranges in ranges;tauto.
Qed.
