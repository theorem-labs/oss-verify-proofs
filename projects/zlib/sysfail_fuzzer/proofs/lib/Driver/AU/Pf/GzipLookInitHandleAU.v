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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcUwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompLiveAU GzipDecompApartAU GzipLookInitCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Module Cells:=GzipLookInitCellsAU. Module Live:=GzipDecompLiveAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation heap:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Theorem rebuild {rc:runConstT} L R st m mf old bl lb lib fk p g z ist bi fi bo fo i o :
  let table:=bmapA bl lib in let h:=Cells.state g bi fi bo fo (GzInf z ist) in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) mf -> rep m old p g ->
  gz_mode g=GZ_READ -> gz_strm g=GzNoStrm -> gz_have g=0 -> gz_avail_in g=0 -> 8<=gz_want g<=65536 ->
  (forall x,0<=fi x<256) -> (forall x,0<=fo x<256) ->
  (forall id obj,old id=Some obj -> table id=Some obj) -> gz_in_heapA table h (lb++lib) ->
  DrvAgree.magree image (Cells.kept p) m mf ->
  (forall id obj, In id (gz_ownedA g) -> old id=Some obj ->
     DrvAgree.magree image (fun a=>ab3_addr obj<=a<ab3_addr obj+ab3_size obj) m mf) ->
  rw_cells image mf (p+40) [C4 (wz (gz_want g))] -> rw_cells image mf (p+48) [C8 (wz i)] ->
  rw_cells image mf (p+56) [C8 (wz o)] -> rw_cells image mf (p+136) [C8 (wz 0)] ->
  rw_cells image mf (p+144) [C4 (wz 0)] -> wr_at image mf (p+136) 112 ->
  blk_isA table bi i (gz_want g) -> blk_isA table bo o (2*gz_want g) ->
  GzRepsCAU.gz_infrepCA mf table (p+136) z ist -> rep mf table p h.
Proof.
  intros table h hp (pa & ma & ia & oa & nx & stow & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & before & l1 & l2 & _ & _ & ranges & (path & pathbytes & _ & msg & _) & _ & modes & _ & (align & _)) mode empty have ai want fiok fook grow own fields keep sz iptr optr next cnt wr input output stream.
  assert (lift:forall id a n,blk_isA old id a n -> blk_isA table id a n).
  { intros id a n (obj & hit & addr & capacity);exists obj;auto. }
  pose proof (lift _ _ _ self) as self'.
  destruct (Live.bytes L R st bl lb lib fk mf hp _ _ _ self' ltac:(lia)) as (_ & (_ & band) & above).
  destruct (Cells.update m mf p g bi fi bo fo ist z pa ma ia oa i o nx stow jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2
    empty mode have ai above before fields sz iptr optr next cnt wr) as (u & no' & ao' & v & lu & lv & cell).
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
  { split;[exact align|]. split;[|exact band]. destruct self' as ([[pid base] n] & mapped & addr & nw).
    change (base=p) in addr;subst base;change (248<=n) in nw.
    assert (listed:In (GzCallAU.to_ablockS (pid,p,n)) (GzCallAU.gz_blocksA lb lib fk)) by
       (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact mapped).
    eapply (ZcUwhookA.shz0_blkU AI L R st _ mf pid p n p 248 hp listed);first [exact align|reflexivity|lia]. }
  assert (apart:gz_apartA table h p).
  { destruct self' as (obj & found & start & room). intros id k inside hit.
    assert (neq:id<>gz_self h).
    { pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 own)) as nd. inversion nd as [|name names forbidden tail].
      intros ->;apply forbidden;exact inside. }
    pose proof (GzipDecompApartAU.gap L R st lb lib fk mf hp bl h id (gz_self h) k obj own
      (or_intror inside) (or_introl eq_refl) neq hit found);lia. }
  exists pa,ma,i,o,nx,stow,jk,hw,ef,rs,fn,0,no',ao',pd1,pd2,u,v.
  split;[exact self'|]. split;[exact cell|]. do 4 (split;[assumption|]). split;[apply GzLookAllocU.ranges_la_g1;assumption|]. split.
  - split;[exact (lift _ _ _ path)|]. split;[exact pathdata|]. split;[exact pathshadow|]. split;[exact msg'|]. split;[|exact stream].
    intros _. assert (inwin:gz_in_live h=(0,0)) by reflexivity.
    assert (outwin:gz_out_live h=(0,0)) by (unfold gz_out_live;change (gz_mode h) with (gz_mode g);change (gz_have h) with (gz_have g);rewrite have,mode;reflexivity).
    rewrite inwin,outwin;cbn [fst snd].
    change (gz_in h) with (Some (bi,GzReadM.init_bytes fi (gz_want g))).
    change (gz_out h) with (Some (bo,GzReadM.init_bytes fo ((2*gz_want g) mod 4294967296))).
    rewrite Z.mod_small by lia. split;eapply Live.inactive;[exact hp| | |exact hp| |].
    all:unfold GzReadM.init_bytes;rewrite length_map,length_seq;try rewrite Z2Nat.id by lia;first [exact input|exact output|lia].
  - split.
    + intros none;unfold GzStateP.gz_bufs in none. change (gz_size h) with (gz_want g) in none.
      rewrite (proj2 (Z.eqb_neq _ _) ltac:(lia)) in none;discriminate.
    + exact (conj modes (conj apart block)).
Qed.
