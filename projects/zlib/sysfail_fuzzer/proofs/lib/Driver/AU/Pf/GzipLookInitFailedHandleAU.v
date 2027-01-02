(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Frame Mem Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompLiveAU GzipLookInitCellsAU GzipLookInitFailedCellsAU LookMallocReturnAU.
Import ListNotations. Local Open Scope Z_scope.
Module Cells:=GzipLookInitCellsAU. Module Live:=GzipDecompLiveAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation heap:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Theorem rebuild {rc:runConstT} L R st m mf old oldblocks bl lb lib fk p g chosen raw_next i o :
  let table:=bmapA bl lib in let h:=gz_set_next_in chosen g in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) mf -> rep m old p g -> gz_in_heapA old g oldblocks ->
  gz_size g=0 -> gz_strm g=GzNoStrm -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_avail_in g=0 ->
  (forall id obj,old id=Some obj -> table id=Some obj) ->
  DrvAgree.magree image (Cells.kept p) m mf ->
  (forall id obj,In id (gz_ownedA g) -> old id=Some obj ->
     DrvAgree.magree image (fun a=>ab3_addr obj<=a<ab3_addr obj+ab3_size obj) m mf) ->
  rw_cells image mf (p+40) [C4 (wz 0)] -> rw_cells image mf (p+48) [C8 (wz i)] -> rw_cells image mf (p+56) [C8 (wz o)] ->
  rw_cells image mf (p+136) [C8 (wz raw_next)] -> rw_cells image mf (p+144) [C4 (wz 0)] -> wr_at image mf (p+136) 112 -> rep mf table p h.
Proof.
  intros table h hp (pa & ma & ia & oa & nx & stow & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & before & l1 & l2 & _ & _ & ranges & (path & pathbytes & _ & msg & _) & emptybuf & modes & apart & (align & _ & region))
    owned zero empty mode have avail grow fields keep sz iptr optr next cnt wr.
  assert (lift:forall id a n,blk_isA old id a n -> blk_isA table id a n).
  { intros id a n (obj & hit & addr & capacity);exists obj;auto. }
  pose proof (lift _ _ _ self) as self'.
  destruct (Live.bytes L R st bl lb lib fk mf hp _ _ _ self' ltac:(lia)) as (_ & (_ & band) & above).
  destruct (GzipLookInitFailedCellsAU.update m mf p g chosen raw_next pa ma ia oa i o nx stow jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2
    zero empty mode have avail above before fields sz iptr optr next cnt wr) as (u & no' & ao' & v & lu & lv & cell).
  assert (immutable:forall id a n cs,In id (gz_ownedA g) -> blk_isA old id a n -> 0<n -> rw_cells image m a cs ->
      Z.of_nat (cells_size cs)=n -> rw_cells image mf a cs /\ GzLeafStateAU.blk_shA mf a n).
  { intros id a n cs inside placed pos data length_. pose proof placed as (obj & mapped & addr & extent).
    split.
    - eapply DrvAgree.rw_cells_magree;[exact (keep id obj inside mapped)|exact data|];intros x window;change (ab3_addr obj<=x<ab3_addr obj+ab3_size obj);cbv beta in window;lia.
    - exact (proj1 (proj2 (Live.bytes L R st bl lb lib fk mf hp _ _ _ (lift _ _ _ placed) pos))). }
  destruct (immutable _ _ _ _ (GzStateP.in_owned_path g) path ltac:(lia) pathbytes ltac:(cbn [cells_size csize];lia)) as [pathdata pathshadow].
  assert (msg':GzLeafStateAU.msg_okA mf table h ma).
  { change (GzLeafStateAU.msg_okA mf table g ma). unfold GzLeafStateAU.msg_okA in msg |- *.
    destruct (gz_msg g) as [|id bytes] eqn:M;[exact msg|].
    destruct msg as (err & placed & data & _).
    destruct (immutable _ _ _ _ (GzStateP.in_owned_msg g id bytes M) placed ltac:(lia) data ltac:(cbn [cells_size csize];lia)) as [data' shadow].
    exact (conj err (conj (lift _ _ _ placed) (conj data' shadow))). }
  assert (block:gz_blkA mf p).
  { destruct self' as (obj & hit & addr & extent).
    assert (listed:In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA lb lib fk)) by
      (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit).
    exact (proj1 (LookMallocReturnAU.block L R st _ mf obj p hp listed addr extent region align)). }
  assert (apart':gz_apartA table h p).
  { intros id obj belongs mapped. change (In id (gz_ownedA g)) in belongs.
    destruct (proj1 (proj2 owned) id (or_intror belongs)) as (object & initial & _).
    rewrite (grow _ _ initial) in mapped;injection mapped as <-;exact (apart id object belongs initial). }
  assert (inactive:GzStateP.gz_bufs h=false) by (unfold GzStateP.gz_bufs;change (gz_size h) with (gz_size g);now rewrite zero).
  exists pa,ma,i,o,nx,stow,jk,hw,ef,rs,fn,raw_next,no',ao',pd1,pd2,u,v.
  split;[exact self'|]. split;[exact cell|]. do 4 (split;[assumption|]). split;[exact ranges|]. split.
  - split;[exact (lift _ _ _ path)|]. split;[exact pathdata|]. split;[exact pathshadow|]. split;[exact msg'|].
    split;[intros impossible;congruence|]. unfold GzLeafStateAU.gz_strm_okA;change (gz_strm h) with (gz_strm g);rewrite empty;exact I.
  - exact (conj emptybuf (conj modes (conj apart' block))).
Qed.
