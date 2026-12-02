(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA RTlsA ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzOpenSA GzCallInstSA GzCallA TrampSysStmt2SA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadStaticStoreA GzipReadBufferPostA GzHeapWriteA GzipOpenSystemA GzipOpenAfterA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module K := DriverRuntimeKitA.
Module Sys := TrampSysStmt2SA.
Module P := TrampSysStmt.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)).
#[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma buffer D T L R m m' st d lb lib fk ra sp tp fc lo B n :
  0<D -> 0<=n<=32769 -> pre D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  munch [(io,io+n)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
  pre D T L R m' st d lb lib fk ra sp tp fc lo B /\ pin m' tp.
Proof.
  intros depth width [entry extra] locale writes wm valid.
  pose proof extra as (-> & sp16 & ra2 & frm & B47 & _ & more). pose proof entry as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rt & _).
  pose proof (GzipReadStaticStoreA.preserve D L R m m' st d lb lib fk sp lo B n width depth B47)
    as preserve. assert (weak:GzHeapWriteA.call_pre D L R m st d lb lib fk sp thread lo B).
  { unfold GzHeapWriteA.call_pre. destruct entry as (hp & bl & ids & aux & cap & sys & errno & sched & floor & mi & _ & rest).
    do 10 (split;[assumption|]). split;[exact (proj1 rt)|exact rest]. }
  specialize (preserve weak writes wm valid).
  destruct preserve as (hp & bl & ids & aux & cap & sys & errno & sched & floor & mi & rt' & rest).
  assert (agree:DrvAgree.magree psegsAS GzipReadStaticStoreA.outside_io m m').
  { intros a range outside. split;[apply writes;rewrite (wa_unsigned a range);change (~(io<=a<io+n) /\ True);unfold GzipReadStaticStoreA.outside_io in outside;intuition lia|apply wm]. }
  assert (locale':pin m' thread).
  { eapply (C.gzc_locpin_magree AciLocaleSA.LOCP_SA _ _ _ agree);[|exact locale].
    intros a [tls|loc];unfold GzipReadStaticStoreA.outside_io.
    - assert (io+32769<=bv_unsigned thread-48) by (apply Z.leb_le;reflexivity). lia.
    - assert (AciLocaleSA.LOCP_SA+48<=io \/ io+32769<=AciLocaleSA.LOCP_SA+40)
        by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]). lia. }
  assert (pointer:K.pointer m').
  { destruct rt as [_ [count [ptr _]]]. eapply rw_cells_transport;[exact ptr|exact writes|exact wm|].
    cbn [disjoint_from cells_size csize]. split;[|exact I].
    assert (AddrAS.d__ZN14__interception13real_strerrorE+8<=io \/ io+32769<=AddrAS.d__ZN14__interception13real_strerrorE)
      by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]). lia. }
  split;[split|exact locale'].
  - do 10 (split;[assumption|]). split;[eapply K.runtime;eassumption|exact rest].
  - do 5 (split;[first [reflexivity|assumption]|]). split;[eapply GzCallA.gz_locale_pin_okA;exact locale'|exact more].
Qed.

Lemma buffer_at D T L R m m' st d lb lib fk ra sp tp fc lo B offset n :
  0<D -> 0<=offset -> 0<=n -> offset+n<=32769 -> pre D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  munch [(io+offset,io+offset+n)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
  pre D T L R m' st d lb lib fk ra sp tp fc lo B /\ pin m' tp.
Proof.
  intros deep start len width entry pinned writes mono valid.
  eapply (buffer D T L R m m' st d lb lib fk ra sp tp fc lo B (offset+n) deep ltac:(lia) entry pinned);[|exact mono|exact valid].
  eapply munch_weaken;[|exact writes]. intros x out;cbn [outside] in *;intuition lia.
Qed.

Definition state {ptr obj:Type} (d:DState.dstate ptr DslZlibS.zt obj) sy err := DState.sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy) err).
Local Notation low := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation high := (P.SYS_END AddrAS.d_fabsent).
Local Notation depth := Sys.READ_DEPTH_A.
Theorem next_at T L R m final st d lb lib fk ra sp tp fc lo B offset n got sy err :
  let top:=bv_unsigned sp in let area:= (top-depth,top) in
  0<=offset -> 0<=got<n -> offset+n<=32768 -> pre depth T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  munch [area;(low,high);(io+offset+got,io+offset+got+(n-got));P.errno_ivl tp;Sys.stk_shadow_ivlA sp depth] m final ->
  wmono psegsAS m final -> mem_inv psegsAS final -> stk psegsAS final lo top ->
  stk_shz0 psegsAS final top depth -> C.gzc_sys_cellsA final sy -> rw_cells psegsAS final (C.gzc_errno_addrA tp) [C4 (wz err)] ->
  pre depth T L R final st (state d sy err) lb lib fk ra sp tp fc lo B /\ pin final tp /\
  munch [area;(low,high);(io+offset,io+offset+n);P.errno_ivl tp] m final.
Proof.
  intros top area start part length entry pinned writes mono valid stack clean cells errno.
  pose proof entry as [(_ & _ & _ & _ & cap & sys & _ & _ & floor & mi & _ & _ & zero & _)
                       (_ & _ & even & _ & B47 & _ & _ & _ & ticks & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc). fold top in cap,room.
  assert (split_write:munch ((io+offset,io+offset+n)::[area;(low,high);Sys.stk_shadow_ivlA sp depth;P.errno_ivl tp]) m final).
  { intros x away;apply writes;unfold area,P.errno_ivl,Sys.stk_shadow_ivlA in *;cbn [outside] in *;intuition lia. }
  destruct (GzipReadBufferPostA.split_writes_at (io+offset) n m final _ split_write mono) as (copied & rest & wm & wm').
  set (mp:=GzipReadBufferPostA.copied_at (io+offset) n m final) in *.
  assert (valid':mem_inv psegsAS mp) by (apply stage_siteSA_io_proof.split_mem_invA;assumption).
  destruct (buffer_at depth T L R m mp st d lb lib fk ra sp tp fc lo B offset n ltac:(change (0<4144);lia)
    start ltac:(lia) ltac:(lia) entry pinned copied wm valid') as (entry' & pinned').
  pose proof entry' as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & zero' & _) _].
  assert (rest':munch [area;(low,high);P.errno_ivl tp] mp final).
  { eapply (GzipOpenSystemA.strip_shadow sp depth tp);first [exact rest|exact zero'|exact clean|change (0<4144);lia|unfold top in *;lia]. }
  pose proof (GzipOpenSystemA.restore resv depth T depth L R st d lb lib fk lo B ra sp tp fc mp final top sy err
    ltac:(change (0<4144);lia) room ltac:(lia) entry' rest' wm' valid stack cells errno) as post'.
  destruct (GzipOpenAfterA.next resv depth T depth T L R R mp st d lb lib fk ra sp tp fc lo B st (state d sy err)
    final lib fc ra entry' pinned' post' ltac:(change (0<4144<=4144);lia) even eq_refl eq_refl (Z.le_refl _) ticks) as [ready pin'].
  split;[exact ready|]. split;[exact pin'|].
  intros x away. transitivity (mp x);[apply rest'|apply copied];unfold area,P.errno_ivl in *;cbn [outside] in *;tauto.
Qed.

Theorem next T L R m final st d lb lib fk ra sp tp fc lo B n got sy err :
  let top:=bv_unsigned sp in let area:= (top-depth,top) in
  0<=got<n -> n<=32768 -> pre depth T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  munch [area;(low,high);(io+got,io+got+(n-got));P.errno_ivl tp;Sys.stk_shadow_ivlA sp depth] m final ->
  wmono psegsAS m final -> mem_inv psegsAS final -> stk psegsAS final lo top ->
  stk_shz0 psegsAS final top depth -> C.gzc_sys_cellsA final sy -> rw_cells psegsAS final (C.gzc_errno_addrA tp) [C4 (wz err)] ->
  pre depth T L R final st (state d sy err) lb lib fk ra sp tp fc lo B /\ pin final tp /\
  munch [area;(low,high);(io,io+n);P.errno_ivl tp] m final.
Proof.
  intros top area part width. exact (next_at T L R m final st d lb lib fk ra sp tp fc lo B 0 n got sy err
    (Z.le_refl 0) part width).
Qed.
End Frame.
