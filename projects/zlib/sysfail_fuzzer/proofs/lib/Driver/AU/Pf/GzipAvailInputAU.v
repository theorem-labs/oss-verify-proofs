(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Walk Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzHandleSAU GzRepsCAU GzLeafStateAU
  GzCallAU GzCallInstSAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzAvailLoadWalkPfAU GzAvailIdlePfAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module W:=GzAvailLoadWalkPfAU.
Local Notation mem := (word -> option byte).
Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation tbl d lib := (bmapA (DState.d_blocks d) lib).

Record input (m:mem) (table:N->option (AsanCtrl.aptr*Z*Z)) (p:Z) (g:gzst) (bi:N) (ii:list Z)
    (obj:AsanCtrl.aptr*Z*Z) (nin off:Z) (bs:list byte) : Prop := {
  input_model : gz_in g=Some (bi,ii);
  input_block : table bi=Some obj;
  input_extent : Z.of_nat (length ii)=gz_size g;
  input_capacity : gz_size g<=ab3_size obj;
  input_pending : 0<=gz_avail_in g<=gz_size g;
  input_range : 0<=off /\ off+gz_avail_in g<=gz_size g;
  input_cursor : 0<gz_avail_in g -> gz_next_in g=GpBuf off /\ nin=ab3_addr obj+off;
  input_cell : rw_cells psegsAUS m (ab3_addr obj) [CB (length bs) bs];
  input_length : Z.of_nat (length bs)=gz_size g;
  input_live : firstn (Z.to_nat (gz_avail_in g)) (skipn (Z.to_nat off) bs)
    = GzStateP.zbytes (gz_slice ii off (off+gz_avail_in g));
  input_shadow : shz psegsAUS m (ab3_addr obj) (gz_size g) /\ amem_rng (ab3_addr obj) (gz_size g);
  input_fd : gz_s32 (gz_fd g);
  input_fd_cell : rw_cells psegsAUS m (p+28) [C4 (wz (gz_fd g))];
  input_size_cell : rw_cells psegsAUS m (p+40) [C4 (wz (gz_size g))];
  input_again_cell : rw_cells psegsAUS m (p+76) [C4 (wz (gz_again g))]
}.

Lemma flatten m base n l k mid tail j :
  rw_cells psegsAUS m base [CB n l;CB k mid;CB tail j] ->
  rw_cells psegsAUS m base [CB (length (l++mid++j)) (l++mid++j)] /\
  length l=n /\ length mid=k /\ length j=tail.
Proof.
  intros cells. destruct (proj1 (proj1 cells)) as (left_len & middle_len & right_len & _).
  cbn [cell_wf] in left_len,middle_len,right_len. split;[|auto].
  eapply rw_cells_recast;[exact cells|now split| |].
  - cbn [cells_bytes cbytes]. now rewrite !app_nil_r.
  - cbn [cells_size csize]. rewrite !length_app;lia.
Qed.

Section Entry.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi
  (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA
  C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv)).
Theorem entry D T L R m st d lb lib fk ra sp tp fc lo B a0 p g :
  80<=D -> bv_unsigned a0=p -> gz_size g<>0 -> (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 ->
  pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  exists bi ii obj nin off bs, input m (tbl d lib) p g bi ii obj nin off bs /\ In obj lib /\
    AddrAUS.img_hi<=ab3_addr obj /\ ab3_addr obj+ab3_size obj<=ATOP /\
    W.gav_load_preAU a0 sp p (gz_err g) (gz_avail_in g) nin (ab3_addr obj) m R lo.
Proof.
  intros depth address allocated errors eof call handle owned read.
  destruct (GzAvailIdlePfAU.fr_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _ C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI)
    (C.gzc_aheap_fp_lawA AI) C.gzc_rt_shbase_lawA D T 80 L R m st d lb lib fk ra sp tp fc lo B p g
    ltac:(lia) call handle owned) as (inv & stack & geo & foot & apart & shadow & cover & _ & _ & _ & bounds).
  destruct (GzAvailIdlePfAU.gzrepA_avail_cellsA _ _ m _ p g handle (proj1 read)) as (err_cell & eof_cell & block).
  rewrite eof in eof_cell. destruct (GzReadM.gz_rhinv_want g read) as [_ size_bound].
  destruct read as (mode & _ & alloc & _ & _ & ain_bound & active & _).
  destruct alloc as [(zero & _)|(positive & bi & ii & bo & oo & model & len & _)];[contradiction|].
  destruct handle as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & fields & _ & _ & _ & _ & range & (_ & _ & _ & _ & bufs & _) & _).
  assert (has:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;rewrite (proj2 (Z.eqb_neq _ _) allocated);reflexivity).
  destruct (bufs has) as [buffer _]. unfold GzLeafStateAU.buf_okA in buffer. rewrite model in buffer.
  set (off:=fst (gz_in_live g)).
  assert (live:gz_in_live g=(off,off+gz_avail_in g) /\ (0<gz_avail_in g->gz_next_in g=GpBuf off)).
  { destruct (Z.eq_dec (gz_avail_in g) 0) as [empty|pending].
    - unfold off,gz_in_live;rewrite empty,Z.eqb_refl;destruct (gz_next_in g);cbn;split;[reflexivity|lia|reflexivity|lia].
    - destruct (active ltac:(lia)) as (q & next & _). unfold off,gz_in_live;
      rewrite next,(proj2 (Z.eqb_neq _ _) pending);auto. }
  destruct live as [live cursor]. rewrite live in buffer. cbn [fst snd] in buffer.
  destruct buffer as ((obj & hit & base & fits) & interval & end_bound & (j1 & j2 & data) & clean).
  subst ia. replace (off+gz_avail_in g-off) with (gz_avail_in g) in data by lia.
  destruct (flatten _ _ _ _ _ _ _ _ data) as (flat & prefix_len & live_len & suffix_len).
  set (bs:=j1++GzStateP.zbytes (gz_slice ii off (off+gz_avail_in g))++j2).
  set (nin:=if gz_avail_in g=?0 then ni else GzStateP.gz_ptr_val (ab3_addr obj) (gz_next_in g)).
  assert (member:In obj lib) by (eapply bmapA_In;exact hit).
  assert (member_all:In obj (lb++lib)) by (apply in_or_app;auto).
  destruct (bounds obj member_all) as (_ & _ & ceiling).
  destruct call as [(heap & _) _].
  assert (listed:In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA lb lib fk))
    by (apply in_or_app;left;now apply in_map).
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap listed) as above.
  change (AddrAUS.img_hi<=ab3_addr obj) in above.
  exists bi,ii,obj,nin,off,bs. split.
  - constructor.
    + exact model.
    + exact hit.
    + exact len.
    + lia.
    + exact ain_bound.
    + lia.
    + intros pending. specialize (cursor pending). split;[exact cursor|].
      unfold nin. rewrite cursor,(proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia));reflexivity.
    + exact flat.
    + unfold bs. rewrite !length_app,prefix_len,live_len,suffix_len. lia.
    + unfold bs. rewrite <-prefix_len,skipn_app,skipn_all,Nat.sub_diag. cbn [skipn app].
      rewrite <-live_len,firstn_app,firstn_all,Nat.sub_diag. cbn [firstn]. now rewrite app_nil_r.
    + now rewrite <-len.
    + exact (proj1 (proj2 (proj2 (proj2 range)))).
    + exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 5 1 fields).
    + exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 7 1 fields).
    + exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 14 1 fields).
  - split;[exact member|]. split;[exact above|]. split;[exact ceiling|].
    unfold W.gav_load_preAU. split;[exact address|]. split;[exact errors|]. split;[lia|].
    split;[exact err_cell|]. split;[exact eof_cell|]. split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 27 1 fields)|].
    split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 26 1 fields)|].
    split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 9 1 fields)|].
    exact (conj block (conj inv (conj stack (conj geo (conj foot (conj apart (conj shadow cover))))))).
Qed.
End Entry.
