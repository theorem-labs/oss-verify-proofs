(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadFileEofModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzRepsCA GzStateA TrampSysStmt2SA GzReadSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileEntryA GzipReadFileSuccessA
  GzipReadFileFailureA GzipReadFileStartFrameA GzipReadFileTurnsA GzipReadFileCallerFrameA GzipUngetcCallA
  GzipRuntimePinA GzipPrintShadowA GzipPrintfTailPinA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module F := GzipReadFrameA.
Module Fail := GzipReadFileFailureA.
Module P := TrampSysStmt.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation tab := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (P.SYS_END AddrAS.d_fabsent).
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS loc).
Local Ltac number := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
Definition writes sp tp n p := [(io,io+n);(sp-4416,sp);(tab,fin);P.errno_ivl tp;(p+76,p+80)].

Lemma pinned sp tp n p m mf : tp=wz C.gzc_RATPA -> HIGHMEM_LO<=sp-4416 ->
  AddrAS.img_hi<=p -> amem_rng p 248 -> n<=32768 -> pin m tp ->
  munch (writes sp tp n p) m mf -> wmono psegsAS m mf -> pin mf tp.
Proof.
  intros -> floor low app width old changed wm.
  assert (fixed:io+32768<=tab /\ tab<=fin /\ fin<=errno_addr (wz C.gzc_RATPA) /\
    errno_addr (wz C.gzc_RATPA)+4<=C.gzc_RATPA-48 /\ C.gzc_RATPA<=loc /\ loc+48<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB)
      by (repeat split;number).
  eapply GzipPrintfTailPinA.keep;[exact old|exact changed|exact wm|].
  intros a [locale|prefix]. unfold writes,P.errno_ivl;cbn [outside].
  - change (C.gzc_RATPA-48<=a<C.gzc_RATPA-40 \/ loc+40<=a<loc+48) in locale.
    unfold SHB,HIGHMEM_LO in *;intuition lia.
  - pose proof (GzipPrintShadowA.prefix_bounds _ prefix) as (_ & _ & band).
    unfold writes,P.errno_ivl;cbn [outside]. unfold amem_rng in app;intuition lia.
Qed.

Definition writes_at sp tp offset len p := [(io+offset,io+offset+len);(sp-4416,sp);(tab,fin);P.errno_ivl tp;(p+76,p+80)].

Lemma from_exit_at {rc:runConstT} resv T L R st d lb lib fk lo B p fd prior len r bytes sy err j0 ra (sp:word)
    gp tp fr fc mid s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms :
  let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in let offset:=Z.of_nat (length prior) in
  let got:=Z.of_nat (length bytes) in let report:=Fail.reports err got in
  let saved:=GzipReadFileEntryA.grd_spill3A j0 p E++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  0<len -> offset+len<=32768 -> AddrAS.img_hi<=p -> p+248<=ATOP -> r<0 ->
  F.grd_st_preA p mid R top lo saved -> GzReadSA.buf_bytesA io prior mid -> rw_cells psegsAS mid (p+76) [C4 (wz 0)] ->
  GzipReadFileTurnsA.exit_at resv T L R st d lb lib fk lo B p fd offset len top (wz len) (wz offset) gp tp fr fc mid r bytes sy err ms ->
  evtF psegsAS R (fun next=>exists i0 i1 i2 v1 v4 v5 v6 v7 i3 i4 i5 i6 mf,
    next=F.grd_ms2A (if report then AddrAS.f___interceptor_trampoline_strerror else AddrAS.f_gz_read+1000) p
      (wz len) (wz (io+offset)) (wz len) (wz len) (wz offset) (wz got) (wz (AddrAS.f_gz_read+if report then 1556 else 1308))
      gp tp i0 i1 i2 (wz (if report then err else 0)) v1 (wz E) (wz (shadow_of E)) v4 v5 v6 v7 i3 i4 i5 i6 fr fc mf top /\
    F.grd_st_preA p mf R top lo saved /\ rw_cells psegsAS mf (p+76) [C4 (wz (if err=?11 then 1 else 0))] /\
    GzReadSA.buf_bytesA io (prior++bytes) mf /\ (exists suffix,rw_cells psegsAS mf (io+offset+got) [CB (Z.to_nat (len-got)) suffix]) /\
    C.gzc_sys_cellsA mf sy /\ rw_cells psegsAS mf E [C4 (wz err)] /\
    munch (writes_at top tp offset len p) mid mf /\ wmono psegsAS mid mf /\ 0<=err<2^31) ms.
Proof.
  intros top E offset got report saved positive width low upper negative frame earlier flag0
    (mx & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & -> & memory & signed & _).
  rewrite (proj2 (Z.leb_le r 0) ltac:(lia)).
  destruct (GzipReadFileCallerFrameA.after_at resv T L R st d lb lib fk lo B p fd offset len top tp fc mid bytes sy err mx saved
     ltac:(unfold offset;lia) ltac:(lia) low upper eq_refl frame memory) as (ready & area & errno & erange & count & fields).
  assert (flag:rw_cells psegsAS mx (p+76) [C4 (wz 0)]) by (apply fields;[lia|cbn;lia|exact flag0]).
  eapply evtF_mono;[eapply (Fail.route p E err r got top lo R j0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);first [eassumption|lia|unfold got,offset in *;lia]|].
  intros next (v1 & mf & -> & retry & readyf & delta & wm3).
  destruct memory as (before & _ & _ & _ & prefix & (suffix & tail) & previous & wm2).
  pose proof before as [(_ & _ & _ & _ & _ & syst & _ & _ & _ ) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ syst) as (sys & _ & room).
  change (C.gzc_sys_cellsA mx sy) in sys.
  pose proof frame as (_ & (_ & _ & _ & (_ & _ & ceiling & high & image) & _) & _).
  assert (word:bv_unsigned (wz (top-272))=top-272) by (apply unsigned_lit;unfold HIGHMEM_LO in high;lia).
  assert (one:munch [(p+76,p+80)] mx mf) by (destruct (err=?11);[exact delta|intros a _;apply delta;exact I]).
  assert (fixed:io+32768<=AddrAS.img_hi /\ fin<=AddrAS.img_hi /\ E+4<=AddrAS.img_hi)
    by (unfold E;rewrite thread;repeat split;number).
  assert (data:GzReadSA.buf_bytesA io (prior++bytes) mx).
  { eapply (GzipReadFileCallerFrameA.join_prefix (wz (top-272)) tp len prior bytes mid mx);
      [exact thread| |lia|exact width|exact previous|exact wm2|exact earlier|exact prefix].
    clear -fixed image room;lia. }
  unfold GzipReadFileTurnsA.writes_at in previous;rewrite word in previous;change TrampSysStmt2SA.READ_DEPTH_A with 4144 in previous.
  exists i0,i1,i2,v1,y4,y5,y6,y7,i3,i4,i5,i6,mf. split;[unfold report,got;destruct (Fail.reports _ _);reflexivity|].
  split;[exact readyf|]. split;[exact retry|]. split.
  - eapply rw_cells_transport;[exact data|exact one|exact wm3|]. cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,length_app,Nat2Z.inj_add.
    fold got offset;intuition lia.
  - split.
    + exists suffix. eapply rw_cells_transport;[exact tail|exact one|exact wm3|].
      cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by (unfold got in *;lia);fold got;intuition lia.
    + split.
      * eapply SysCellsP.sys_cells_magree;[apply (DrvAgree.magree_of_munch psegsAS _ _ _ one wm3)| |exact sys].
        intros a range. change (tab<=a<fin) in range. change (~(p+76<=a<p+80) /\ True);intuition lia.
      * split;[eapply rw_cells_transport;[exact errno|exact one|exact wm3|cbn [disjoint_from cells_size csize];intuition lia]|]. split.
        -- intros a off;transitivity (mx a);[apply one|apply previous];unfold writes_at,P.errno_ivl in *;cbn [outside] in off |- *;clear -off;intuition lia.
        -- exact (conj (wmono_trans _ _ _ _ wm2 wm3) erange).
Qed.

Theorem read {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
  ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy err :
  let SP:=bv_unsigned sp in let lm:=bmapA (DState.d_blocks d) lib in let E:=C.gzc_errno_addrA tp in
  let got:=Z.of_nat (length bytes) in let report:=Fail.reports err got in
  4416<=D -> 0<n<=32768 -> 2*gz_size g<=n -> gz_mode g=GZ_READ -> gz_how g=COPY ->
  gz_skip g=0 -> gz_have g=0 -> gz_again g=0 -> gz_eof g=0 -> bv_unsigned a0=p ->
  GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m lm p g -> gz_in_heapA lm g (lb++lib) -> rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> r<0 ->
  evtF psegsAS R (fun ms=>exists i0 i1 i2 y1 y4 y5 y6 y7 i3 i4 i5 i6 mf j0,
    ms=F.grd_ms2A (if report then AddrAS.f___interceptor_trampoline_strerror else AddrAS.f_gz_read+1000)
      p (wz n) (wz io) (wz n) (wz n) (wz 0) (wz got) (wz (AddrAS.f_gz_read+if report then 1556 else 1308))
      gp tp i0 i1 i2 (wz (if report then err else 0)) y1 (wz E) (wz (shadow_of E)) y4 y5 y6 y7 i3 i4 i5 i6 fr fc mf SP /\
    F.grd_st_preA p mf R SP lo (GzipReadFileEntryA.grd_spill3A j0 p E ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    pin mf tp /\ rw_cells psegsAS mf (p+76) [C4 (wz (if err=?11 then 1 else 0))] /\
    rw_cells psegsAS mf io [CB (length bytes) (map (Z_to_bv 8) bytes)] /\
    (exists suffix,rw_cells psegsAS mf (io+got) [CB (Z.to_nat (n-got)) suffix]) /\
    C.gzc_sys_cellsA mf sy /\ rw_cells psegsAS mf E [C4 (wz err)] /\
    munch (writes SP tp n p) m mf /\ wmono psegsAS m mf /\ 0<=err<2^31 /\ AddrAS.img_hi<=p /\ got<n)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP lm E got report deep width large mode copy skip empty again eof file entry runtime represented owned dst model wf negative.
  eapply (GzipReadFileSuccessA.from_entry resv D T L R m st d lb lib fk lo B p g n ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy err _ deep width large mode copy skip empty again eof file entry
    (proj1 runtime) represented owned dst model).
  intros mid j0 ms low upper rep1 frame _ ended buf first wm1.
  destruct rep1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & cells & _).
  assert (flag:rw_cells psegsAS mid (p+76) [C4 (wz 0)]) by
    (rewrite <-again;exact (GzipUngetcCallA.field mid p _ 76%nat _ cells eq_refl)).
  eapply evtF_mono;[exact (from_exit_at resv T L R st d lb lib fk lo B p (gz_fd g) [] n r bytes sy err j0 ra sp
    gp tp fr fc mid s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms (proj1 width) ltac:(cbn;lia) low upper negative frame
    (stage_siteSA_io_proof.rw_cells_CB_prefixA mid io 0 (Z.to_nat n) junk buf) flag ended)|].
  intros next (i0 & i1 & i2 & v1 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> & readyf & retry & data &
    tail & sys & errno & last & wm2 & erange).
  assert (out:munch (writes SP tp n p) m mf).
  { eapply munch_trans;[|exact last]. intros a off;apply first;unfold writes,P.errno_ivl in *;cbn [outside] in off |- *;clear -off;intuition lia. }
  pose proof (wmono_trans _ _ _ _ wm1 wm2) as wm.
  pose proof entry as [(_ & _ & _ & _ & _ & syspre & _ & _ & floor & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ syspre) as (_ & _ & room). fold SP in room.
  change (ATOP+4096<=lo) in floor. pose proof frame as ((_ & _ & app) & _).
  exists i0,i1,i2,v1,y4,y5,y6,y7,i3,i4,i5,i6,mf,j0. split;[reflexivity|]. split;[exact readyf|].
  split;[eapply (pinned SP tp n p m mf);[exact thread|pose proof (@ATOP_lo rc);unfold ATOP_MIN,HIGHMEM_LO in *;lia|exact low|exact app|lia|exact runtime|exact out|exact wm]|].
  do 2 (split;[assumption|]). split;[exact tail|]. do 5 (split;[assumption|]). split;[exact low|].
  exact (GzipReadFileEofModel.short_result (S (Z.to_nat n)) (gz_fd g) n [] _ 0 r bytes sy err ltac:(cbn;lia) wf ltac:(lia) model).
Qed.
