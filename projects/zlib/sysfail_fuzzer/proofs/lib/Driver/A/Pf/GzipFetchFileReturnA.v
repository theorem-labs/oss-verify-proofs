(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk Frame Arr ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzStateA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShzBandSA ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipFetchFileA GzipFetchFileStartA
  GzipFetchFileCallA GzipFetchFileTurnsA GzipFetchFileFrameA GzipReadFileFrameA GzipUngetcCallA
  GzRdOpsNrLeafPfA WriterCommitA GzipOpenSystemA GzipReadFileEntryA.
Import ListNotations. Local Open Scope Z_scope.
Module Turns := GzipFetchFileTurnsA.
Module W := GzipFetchFileA.
Module F := GzipReadFrameA.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Module N := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation octets bs := (map (Z_to_bv 8) bs).
Local Notation low := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation high := (P.SYS_END AddrAS.d_fabsent).
Local Notation ablk3 := (AsanCtrl.aptr*Z*Z)%type.
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Definition saved := GzipFetchFileCallA.saved.
Definition flag_word (retry:bool) := if retry then (76,80) else (88,92).
Definition writes_at retry q tp p out n :=
  let '(lo,hi):=flag_word retry in GzipFetchFileFrameA.writes (wz q) tp p out n ++ [(p+lo,p+hi)].
Definition writes := writes_at false.
Definition status_with_eof incoming (retry:bool) p m r :=
  let eof:=rw_cells psegsAS m (p+88) [C4 (wz (if r=?0 then 1 else incoming))] in
  if retry then eof /\ rw_cells psegsAS m (p+76) [C4 (wz 1)] else eof.

Definition status := Eval cbv beta iota delta [status_with_eof] in (status_with_eof 0).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileFramesA.
Module FC := GzipFetchFileFramesA.
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)) (T:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
  (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib:list ablk3) (fk:list ABase.ablock)
  (lo B p fd:Z) (obj:ablk3) (n SP len:Z) (dest total gp tp:word) (fr:bvmap 5 word) (fc:bv 32)
  (before:word->option byte).
Local Notation out := (ab3_addr obj).
Local Notation top := (SP + -272).
Local Notation q := (top + -208).
Local Notation E := (C.gzc_errno_addrA tp).
Local Notation link := (wz (AddrAS.f_gz_read+1176)).

Local Notation saved_inner j := (GzipFetchFileStartA.slots p j ++ saved p len dest total).

Definition returned_at retry original outer r (bytes:list Z) sy er ms :=
  exists mf t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=F.grd_ms2A (AddrAS.f_gz_read+848) p (wz len) dest (wz len) (wz len) total (wz 0) link gp tp
        t0 t1 t2 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf SP /\
    F.grd_st_preA p mf R SP lo outer /\ C.gzc_sys_cellsA mf sy /\ rw_cells psegsAS mf E [C4 (wz er)] /\
    rw_cells psegsAS mf p [C4 (wz (count bytes))] /\ rw_cells psegsAS mf (p+8) [C8 (wz out)] /\
    status retry p mf r /\
    rw_cells psegsAS mf out [CB (length bytes) (octets bytes)] /\
    rw_cells psegsAS mf (out+count bytes) [CB (Z.to_nat (n-count bytes)) (skipn (length bytes) original)] /\
    GzStateA.blk_shA mf out n /\ count bytes<=n /\ (0<r -> count bytes=n) /\ munch (writes_at retry q tp p out n) before mf /\ wmono psegsAS before mf.

Definition returned := returned_at false.

Local Notation fetch_top kind := (SP + -FC.size kind).
Local Notation fetch_sp kind := (fetch_top kind + -208).
Definition live_for kind regs original outer j (bytes:list Z) sy er m :=
  FC.saved kind p m R SP lo outer /\ rw_cells psegsAS m (fetch_sp kind) (GzipFetchFileStartA.slots p j++regs) /\ stk psegsAS m lo (fetch_sp kind) /\
  C.gzc_sys_cellsA m sy /\ rw_cells psegsAS m E [C4 (wz er)] /\
  rw_cells psegsAS m p [C4 (wz (count bytes))] /\ rw_cells psegsAS m (p+8) [C8 (wz out)] /\
  rw_cells psegsAS m out [CB (length bytes) (octets bytes)] /\
  rw_cells psegsAS m (out+count bytes) [CB (Z.to_nat (n-count bytes)) (skipn (length bytes) original)] /\
  GzStateA.blk_shA m out n.

Definition live_with := live_for FC.gz_read.
Definition live := live_with (saved p len dest total).

Lemma from_syscall_eof incoming kind regs original outer j bytes sy er m :
  0<n -> AddrAS.img_hi<=p -> AddrAS.img_hi<=out -> p+248<=ATOP -> out+n<=ATOP -> (p+248<=out \/ out+n<=p) ->
  N.nrl_geoA 208 (fetch_top kind) lo -> FC.saved kind p before R SP lo outer -> Z.of_nat (cells_size outer)=FC.size kind ->
  rw_cells psegsAS before (fetch_sp kind) (GzipFetchFileStartA.slots p j++regs) -> rw_cells psegsAS before (p+8) [C8 (wz out)] -> rw_cells psegsAS before (p+88) [C4 (wz incoming)] ->
  Turns.memory_with resv T L R st d lb lib fk lo B p fd obj n (wz (fetch_sp kind)) tp fc before (Some original) bytes sy er m ->
  live_for kind regs original outer j bytes sy er m /\ rw_cells psegsAS m (p+88) [C4 (wz incoming)] /\
  (rw_cells psegsAS before (p+76) [C4 (wz 0)] -> rw_cells psegsAS m (p+76) [C4 (wz 0)]) /\ GzipReadFileEntryA.grd_errnoA p E m R (fetch_top kind+64).
Proof.
  intros cap hhigh ohigh hlow olow apart geo (b0 & (outer0 & free0 & _ & geo0 & fp0) & away & fp) outer_size inner0 ptr0 eof0
      (pre & pin & block & sh & have & descriptor & used & errno & prefix & suffix & changed & wm).
  pose proof pre as [(_ & _ & _ & _ & _ & sys & err & _ & floor & inv & _ & glob & _ & _ & (_ & _ & _ & shade) & _) (thread & _)].
  pose proof geo as (lower & _ & upper & stack_band & img0).
  unfold HIGHMEM_LO in stack_band.
  assert (qq:bv_unsigned (wz (fetch_sp kind))=fetch_sp kind) by (apply unsigned_lit;lia).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (sys_cells & free & room);rewrite qq in free,room.
  pose proof (C.gzc_errno_cell_lawA _ _ _ _ _ err) as errno_cell.
  change (rw_cells psegsAS m E [C4 (wz er)]) in errno_cell.
  assert (fixed:high<=AddrAS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi /\ AddrAS.img_hi<=fetch_sp kind).
  { repeat split;first [num|lia]. }
  change (ATOP+4096<=lo) in floor.
  assert (keep:forall a cs, (a+Z.of_nat (cells_size cs)<=p \/ p+4<=a) ->
    (a+Z.of_nat (cells_size cs)<=out \/ out+n<=a) -> AddrAS.img_hi<=a ->
    (fetch_sp kind<=a \/ a+Z.of_nat (cells_size cs)<=fetch_sp kind-TrampSysStmt2SA.READ_DEPTH_A) ->
    rw_cells psegsAS before a cs -> rw_cells psegsAS m a cs).
  { intros a cs h o img stack cell. eapply rw_cells_transport;[exact cell|exact changed|exact wm|].
    unfold GzipFetchFileFrameA.writes,P.errno_ivl;rewrite qq,thread;clear -h o img stack fixed;cbn [disjoint_from];intuition lia. }
  assert (inner:rw_cells psegsAS m (fetch_sp kind) (GzipFetchFileStartA.slots p j++regs)).
  { eapply keep;[right;lia|right;lia|lia|left;lia|exact inner0]. }
  assert (caller:rw_cells psegsAS m (fetch_top kind) outer).
  { eapply keep;[right;lia|right;lia|lia|left;lia|exact outer0]. }
  assert (heap_limit:p+248<=fetch_sp kind-TrampSysStmt2SA.READ_DEPTH_A /\ out+n<=fetch_sp kind-TrampSysStmt2SA.READ_DEPTH_A).
  { lia. }
  assert (ptr:rw_cells psegsAS m (p+8) [C8 (wz out)]).
  { apply keep;[right;lia|cbn;intuition lia|lia|right;cbn;lia|exact ptr0]. }
  assert (eof:rw_cells psegsAS m (p+88) [C4 (wz incoming)]).
  { apply keep;[right;lia|cbn;intuition lia|lia|right;cbn;lia|exact eof0]. }
  assert (ep:GzipReadFileEntryA.grd_errnoA p E m R (fetch_top kind+64)).
  { destruct (GzipOpenSystemA.interceptor resv TrampSysStmt2SA.READ_DEPTH_A T L R st _ lb lib fk lo B _ _ tp fc m
      ltac:(change (0<4144);lia) pre) as (_ & _ & _ & errfp & errmem).
    change (C.gzc_errno_addrA tp) with (errno_addr tp) in *. rewrite thread in *.
    split;[exact (C.gzc_errno_shzA m glob)|]. split;[reflexivity|]. split;[exact errmem|].
    split;[left;change (errno_addr (wz C.gzc_RATPA)+4<=fetch_top kind+64-272);lia|].
    split;[left;change (errno_addr (wz C.gzc_RATPA)+4<=p);lia|]. split;[exact errfp|].
    eapply rng_sub;[exact shade|num|num]. }
  assert (free_top:stk psegsAS m lo (fetch_top kind)) by (eapply WriterCommitA.stack_up;[exact free0|exact wm|pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia]).
  split;[|split;[exact eof|split;[intro old;apply keep;[right;lia|cbn;intuition lia|lia|right;cbn;lia|exact old]|exact ep]]].
  split;[exact (conj block (conj (conj caller (conj free_top (conj inv (conj geo0 fp0)))) (conj away fp)))|].
  exact (conj inner (conj free (conj sys_cells (conj errno_cell (conj have (conj ptr (conj prefix (conj suffix sh)))))))).
Qed.

Definition from_syscall_for := from_syscall_eof 0.

Definition from_syscall_with := from_syscall_for FC.gz_read.
Definition from_syscall := from_syscall_with (saved p len dest total).

Lemma after_flag_for kind regs retry original outer j bytes sy er m mf :
  0<n -> AddrAS.img_hi<=p -> p+248<=ATOP -> out+n<=ATOP -> (p+248<=out \/ out+n<=p) -> ATOP<=fetch_sp kind ->
  tp=wz C.gzc_RATPA -> count bytes<=n ->
  live_for kind regs original outer j bytes sy er m ->
  munch [(p+fst (flag_word retry),p+snd (flag_word retry))] m mf -> wmono psegsAS m mf -> mem_inv psegsAS mf ->
  live_for kind regs original outer j bytes sy er mf.
Proof.
  clear before. intros cap hhigh hlow olow apart limit thread used
    ((block & (caller & outer_free & _ & geo0 & fp0) & away & fp) & inner & free & sys_cells & errno_cell & have & ptr & prefix & suffix & sh)
    store mw valid. pose proof geo0 as (_ & _ & _ & _ & below_stack).
  assert (fixed:high<=AddrAS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi) by (split;num).
  assert (kept:forall a cs, (a+Z.of_nat (cells_size cs)<=p+76 \/ p+92<=a) -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs).
  { intros a cs sep c;eapply rw_cells_transport;[exact c|exact store|exact mw|destruct retry;cbn [disjoint_from flag_word fst snd];intuition lia]. }
  split.
  - split;[eapply gz_blkA_munch with (W:=[(p+fst (flag_word retry),p+snd (flag_word retry))]);[pose proof block as (_ & _ & bound);unfold amem_rng,HIGHMEM_LO in *;lia|
        intros x band;destruct retry;cbn [flag_word fst snd];pose proof block as (_ & _ & bound);clear -band bound;unfold amem_rng in *;cbn [outside];intuition lia|exact block|exact store]|].
    assert (caller':rw_cells psegsAS mf (fetch_top kind) outer) by (apply kept;[right;lia|exact caller]).
    assert (restored:stk psegsAS mf lo (fetch_top kind)) by (eapply WriterCommitA.stack_up;[exact outer_free|exact mw|exact below_stack]).
    exact (conj (conj caller' (conj restored (conj valid (conj geo0 fp0)))) (conj away fp)).
  - split;[apply kept;[right;lia|exact inner]|]. split;[eapply WriterCommitA.stack_up;[exact free|exact mw|exact below_stack]|].
    split;[eapply SysCellsP.sys_cells_magree;[exact (DrvAgree.magree_of_munch psegsAS _ _ _ store mw)|
      intros x hit;change (low<=x<high) in hit;destruct retry;cbn [flag_word fst snd];cbn [outside];intuition lia|exact sys_cells]|].
    split;[apply kept;[rewrite thread;cbn;intuition lia|exact errno_cell]|].
    split;[apply kept;[cbn;intuition lia|exact have]|]. split;[apply kept;[cbn;intuition lia|exact ptr]|].
    split;[apply kept;[cbn [cells_size csize];rewrite Nat.add_0_r;intuition lia|exact prefix]|].
    split;[apply kept;[cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;intuition lia|exact suffix]|].
    destruct sh as (shzero & outregion). split;[|exact outregion].
    eapply ShzBandSA.shz_munch_bandSA;[exact shzero|exact store| | |lia|].
    + constructor;[destruct retry;cbn [flag_word fst snd];pose proof block as (_ & _ & rng);unfold amem_rng in *;intuition lia|constructor].
    + unfold amem_rng,HIGHMEM_LO in outregion;lia.
    + pose proof (@ATOP_hi rc);lia.
Qed.

Lemma after_flag_with regs retry original outer j bytes sy er m mf :
  0<n -> AddrAS.img_hi<=p -> p+248<=ATOP -> out+n<=ATOP -> (p+248<=out \/ out+n<=p) -> ATOP<=q ->
  tp=wz C.gzc_RATPA -> count bytes<=n ->
  live_with regs original outer j bytes sy er m ->
  munch [(p+fst (flag_word retry),p+snd (flag_word retry))] m mf -> wmono psegsAS m mf -> mem_inv psegsAS mf ->
  live_with regs original outer j bytes sy er mf.
Proof. apply (after_flag_for FC.gz_read). Qed.
Definition after_flag := after_flag_with (saved p len dest total).

Lemma collect_for kind retry m mf :
  munch (GzipFetchFileFrameA.writes (wz (fetch_sp kind)) tp p out n) before m ->
  munch [(p+fst (flag_word retry),p+snd (flag_word retry))] m mf -> munch (writes_at retry (fetch_sp kind) tp p out n) before mf.
Proof.
  intros changed store x off;transitivity (m x);[apply store|apply changed];clear -off;
    destruct retry;unfold writes_at,flag_word,GzipFetchFileFrameA.writes,P.errno_ivl in *;cbn [app fst snd outside] in *;tauto.
Qed.

Definition collect := collect_for FC.gz_read.

Definition epilogue_with_eof incoming kind regs retry original outer j r bytes sy er ms :=
  exists mf t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=W.load_state (AddrAS.f_gz_fetch+1008) p out 0 (wz (AddrAS.f_gz_fetch+808)) (wz (fetch_sp kind))
      gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf /\
    live_for kind regs original outer j bytes sy er mf /\ status_with_eof incoming retry p mf r /\ count bytes<=n /\
    (0<r -> count bytes=n) /\ munch (writes_at retry (fetch_sp kind) tp p out n) before mf /\ wmono psegsAS before mf.

Definition epilogue_for := epilogue_with_eof 0.

Theorem run_epilogue_with_eof incoming kind regs (retry:bool) original outer j r bytes sy er ms :
  0<n ->
  (if retry then r<0 /\ er=11 /\ 0<count bytes<2^31 /\ rw_cells psegsAS before (p+76) [C4 (wz 0)] else 0<=r) ->
  AddrAS.img_hi<=p -> AddrAS.img_hi<=out ->
  p+248<=ATOP -> out+n<=ATOP -> (p+248<=out \/ out+n<=p) ->
  N.nrl_geoA 208 (fetch_top kind) lo -> N.nrl_fpA R 208 (fetch_top kind) ->
  FC.saved kind p before R SP lo outer -> Z.of_nat (cells_size outer)=FC.size kind ->
  rw_cells psegsAS before (fetch_sp kind) (GzipFetchFileStartA.slots p j++regs) ->
  rw_cells psegsAS before (p+8) [C8 (wz out)] -> rw_cells psegsAS before (p+88) [C4 (wz incoming)] ->
  Turns.exit_with resv T L R st d lb lib fk lo B p fd obj n (wz (fetch_sp kind)) gp tp fr fc before (Some original) r bytes sy er ms ->
  evtF psegsAS R (epilogue_with_eof incoming kind regs retry original outer j r bytes sy er) ms.
Proof.
  intros cap outcome hhigh ohigh hlow olow apart geo footprint frame0 outer_size inner0 ptr0 eof0
    (m & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & -> & memory & signed & full).
  destruct (from_syscall_eof incoming kind regs original outer j bytes sy er m cap hhigh ohigh hlow olow apart geo frame0 outer_size inner0 ptr0 eof0 memory)
    as (live0 & eof & zero & ep).
  pose proof memory as (pre & pin & block & sh & have & _ & used & errno & prefix & suffix & changed & wm).
  pose proof pre as [(_ & _ & _ & _ & _ & sys & _ & _ & above & inv & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  pose proof geo as (_ & _ & limit0 & highmem & _);assert (word:bv_unsigned (wz (fetch_sp kind))=fetch_sp kind) by (apply unsigned_lit;unfold HIGHMEM_LO in highmem;lia).
  change (ATOP+4096<=lo) in above;rewrite word in room. change (lo<=fetch_sp kind-4144) in room.
  pose proof live0 as ((block0 & _ & _ & fp) & inner & _ & _ & errno_cell & _).
  assert (finish:forall mf t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    status_with_eof incoming retry p mf r ->
    munch [(p+fst (flag_word retry),p+snd (flag_word retry))] m mf -> wmono psegsAS m mf -> mem_inv psegsAS mf ->
    evtF psegsAS R (epilogue_with_eof incoming kind regs retry original outer j r bytes sy er)
      (W.load_state (AddrAS.f_gz_fetch+1008) p out 0 (wz (AddrAS.f_gz_fetch+808)) (wz (fetch_sp kind)) gp tp t0 t1 t2 E
         a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf)).
  { intros mf t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 flag store mw valid.
    pose proof (after_flag_for kind regs retry original outer j bytes sy er m mf cap hhigh hlow olow apart ltac:(lia)
      thread used live0 store mw valid) as kept. apply evtF_done.
    exists mf,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6.
    exact (conj eq_refl (conj kept (conj flag (conj used (conj full (conj (collect_for kind retry m mf changed store)
      (wmono_trans _ _ _ _ wm mw))))))). }
  destruct retry.
  - destruct outcome as (neg & -> & amount & old).
    rewrite (proj2 (Z.leb_le r 0) ltac:(lia)).
    pose proof (zero old) as again.
    eapply evtF_cut;[eapply W.retry with (got:=count bytes);first [eassumption|lia]|].
    intros ms (mf & -> & marked & _ & delta & mono & valid).
    apply finish;[|exact delta|exact mono|exact valid]. unfold status_with_eof.
    rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia)). split;[|exact marked].
    eapply rw_cells_transport;[exact eof|exact delta|exact mono|cbn [disjoint_from cells_size csize];intuition lia].
  - destruct (r<=?0) eqn:test.
    + apply Z.leb_le in test. assert (r=0) as -> by lia.
      eapply evtF_cut;[eapply W.eof;first [eassumption|left;lia|
        exact (GzipUngetcCallA.field m (fetch_sp kind) _ 88%nat _ inner eq_refl)|
        exact (GzipUngetcCallA.field m (fetch_sp kind) _ 96%nat _ inner eq_refl)]|].
      intros ms (mf & -> & flag & store & mono & valid);eapply finish;first [exact flag|exact store|assumption].
    + apply Z.leb_gt in test. eapply evtF_cut;[apply W.full;exact (proj1 footprint)|].
      intros ms ->. apply finish;[unfold status_with_eof;rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia));exact eof|apply munch_refl|apply wmono_refl|exact inv].
Qed.

Definition run_epilogue := run_epilogue_with_eof 0.

Definition at_epilogue := epilogue_for FC.gz_read.
Definition epilogue := run_epilogue FC.gz_read.

Theorem finish_at (retry:bool) original outer j r bytes sy er ms :
  0<len<2^31 -> 0<n ->
  (if retry then r<0 /\ er=11 /\ 0<count bytes<2^31 /\ rw_cells psegsAS before (p+76) [C4 (wz 0)] else 0<=r) ->
  AddrAS.img_hi<=p -> AddrAS.img_hi<=out ->
  p+248<=ATOP -> out+n<=ATOP -> (p+248<=out \/ out+n<=p) ->
  N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top ->
  F.grd_st_preA p before R SP lo outer -> Z.of_nat (cells_size outer)=272 ->
  rw_cells psegsAS before q (saved_inner j) ->
  rw_cells psegsAS before (p+8) [C8 (wz out)] -> rw_cells psegsAS before (p+88) [C4 (wz 0)] ->
  Turns.exit_with resv T L R st d lb lib fk lo B p fd obj n (wz q) gp tp fr fc before (Some original) r bytes sy er ms ->
  evtF psegsAS R (returned_at retry original outer r bytes sy er) ms.
Proof.
  intros width cap outcome hhigh ohigh hlow olow apart geo footprint frame0 outer_size inner0 ptr0 eof0 exited.
  eapply evtF_cut;[exact (epilogue (saved p len dest total) retry original outer j r bytes sy er ms
    cap outcome hhigh ohigh hlow olow apart geo footprint frame0 outer_size inner0 ptr0 eof0 exited)|].
  intros cut (mf & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & -> &
    (frame' & inner' & free' & sys' & err' & have' & ptr' & prefix' & suffix' & sh') & flag & used & full & writes & mono).
  pose proof frame' as (_ & (_ & _ & valid & _ & outerfp) & _).
  eapply evtF_mono;[eapply GzipFetchFileCallA.resume_read;first [eassumption]|]. intros ret (-> & _).
  exists mf,t0,t1,t2,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6. split;[reflexivity|].
  exact (conj frame' (conj sys' (conj err' (conj have' (conj ptr' (conj flag (conj prefix' (conj suffix'
    (conj sh' (conj used (conj full (conj writes mono)))))))))))).
Qed.

Theorem finish original outer j r bytes sy er ms :
  0<len<2^31 -> 0<n -> 0<=r -> AddrAS.img_hi<=p -> AddrAS.img_hi<=out ->
  p+248<=ATOP -> out+n<=ATOP -> (p+248<=out \/ out+n<=p) ->
  N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top ->
  F.grd_st_preA p before R SP lo outer -> Z.of_nat (cells_size outer)=272 ->
  rw_cells psegsAS before q (saved_inner j) ->
  rw_cells psegsAS before (p+8) [C8 (wz out)] -> rw_cells psegsAS before (p+88) [C4 (wz 0)] ->
  Turns.exit_with resv T L R st d lb lib fk lo B p fd obj n (wz q) gp tp fr fc before (Some original) r bytes sy er ms ->
  evtF psegsAS R (returned original outer r bytes sy er) ms.
Proof. apply (finish_at false). Qed.
End Return.
