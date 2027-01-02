(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk FP Frame Arr ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzStateA GzWriteSA GzRepsCA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileA GzipFetchFileStartA GzipFetchFileCallA GzipFetchFileFrameA GzipFetchFileTurnsA GzipFetchFileReturnA
  GzipFetchFileHeadA GzipFetchFileObjectA GzipReadFileStartFrameA GzipReadFileFrameA GzipReadFileStartA
  GzipReadFileEntryA GzipReadFilePostA GzipReadRetryReportA GzipReadFrameA GzipReadSmallCopyA GzRdOpsNrLeafPfA GzipOpenSystemA GzipRuntimePinA WriterCommitA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileFramesA.
Module FC := GzipFetchFileFramesA.
Module C := GzCallInstSA.
Module F := GzipReadFrameA.
Module H := AMalloc_iface.
Module N := GzRdOpsNrLeafPfA.
Module P := TrampSysStmt.
Module Start := GzipReadFileStartFrameA.
Module Ret := GzipFetchFileReturnA.
Local Notation wz := (Z_to_bv 64).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation octets bs := (map (Z_to_bv 8) bs).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation err d := (DslZlibS.zt_errno (DState.d_t d)).
Local Notation low := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation high := (P.SYS_END AddrAS.d_fabsent).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation newstate := GzipReadFileFrameA.state.
Local Notation back := (wz (AddrAS.f_gz_read+1176)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation post := (GzCallA.gz_call_postA psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAS.d_sc_io n a).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostMonoA.

Definition fields p out cap := [(out,out+cap);(p,p+4);(p+8,p+16);(p+76,p+80);(p+88,p+92)].
Definition writes SP tp p out cap := [(SP-4624,SP-272);(low,high);P.errno_ivl tp]++fields p out cap.

Definition writes_for kind SP tp p out cap :=
  [(SP-FC.fetch_depth kind,SP-FC.size kind);(low,high);P.errno_ivl tp]++fields p out cap.

Definition loaded_with_eof {rc:runConstT} incoming kind resv T L R st d lb lib fk lo B p g m SP outer saved gp tp fr fc r bytes next errno ms :=
  let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in
  exists self obj bo oo original mid j,
    let out:=ab3_addr obj in let top:=SP + -FC.size kind in let q:=top + -208 in
    GzipFetchFileFrameA.allocations lib self obj p cap /\ gz_out g=Some (bo,oo) /\ map bo=Some obj /\ count oo=cap /\ cap<=2^30 /\
    p+248<=ATOP /\ out+cap<=ATOP /\ (forall x,out<=x<out+cap -> gzfpA map p g x) /\
    rw_cells psegsAS m out [CB (Z.to_nat cap) original] /\
    N.nrl_geoA 208 top lo /\ N.nrl_fpA R 208 top /\ FC.saved kind p mid R SP lo outer /\
    GzipFetchFileCallA.first_memory p out top q (C.gzc_errno_addrA tp) m mid saved j /\
    rw_cells psegsAS mid (p+88) [C4 (wz incoming)] /\
    GzipFetchFileTurnsA.exit_with resv T L R st d lb lib fk lo B p (gz_fd g) obj cap (wz q) gp tp fr fc mid (Some original) r bytes next errno ms.

Definition loaded_for {rc:runConstT} := @loaded_with_eof rc 0.

 
Theorem load_callee_with_eof {rc:runConstT} incoming kind resv D T L R m st d lb lib fk lo B p g n outer
  ra sp ret c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
  t3 t4 t5 t6 fr fc r bytes next errno :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in
  let saved:=F.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 ret in
  FC.fetch_depth kind<=D -> 0<n<=32768 -> 0<cap -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=incoming ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (sy d) 0=(r,bytes,next,errno) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  FC.saved kind p m R SP lo outer -> Z.of_nat (cells_size outer)=FC.size kind ->
  evtF psegsAS R (loaded_with_eof incoming kind resv T L R st d lb lib fk lo B p g m SP outer saved gp tp fr fc r bytes next errno)
   (MS (mkR ret (wz (SP + -FC.size kind)) gp tp t0 t1 t2 c0 c1 (wz p) a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
     t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  intros SP cap map saved deep width capacity mode how empty eof allowed trace ready pinned hand caller outer_size.
  pose proof (FC.size_ok kind) as (outer_width & alignment & _ & minimum). unfold FC.fetch_depth in deep.
  pose proof ready as [(heap & _ & _ & _ & _ & syscall & _ & _ & floor & _ & rt & _)
    (thread & alg & even & _ & _ & _ & _ & _ & ticks & _)].
  set (top:=SP + -FC.size kind). set (q:=top + -208).
  destruct (GzipFetchFileObjectA.inputs L R st d lb lib fk m p g mode ltac:(fold cap;lia) hand heap)
    as (self & obj & bo & oo & original & oldnext & allocation & output & mapped & osize & size_bound & hlow & olow & window & other & block_bounds &
        object_shadow & old_output & ptr & outptr & error & signed & again_signed). fold cap map in allocation,mapped,osize,size_bound,olow,window,other,block_bounds,object_shadow,old_output.
  set (out:=ab3_addr obj) in *. pose proof allocation as (selfin & self_addr & self_size & objin & extent & above & out_high & apart).
  change (AddrAS.img_hi<=out) in out_high;change (p+248<=out \/ out+cap<=p) in apart.
  pose proof caller as (block & (outermem & stack & inv & geo & foot) & _ & fp).
  destruct (GzipReadFileStartA.fields_with_eof incoming m map p g (proj1 (proj1 hand)) mode how empty eof)
    as (howcell & eofcell & have & again & _ & size & descriptor & fd32 & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ syscall) as (system & stack0 & room).
  fold SP in stack0,room,alg. change (ATOP+4096<=lo) in floor.
  assert (errno_geo:N.nrl_geoA 272 SP lo).
  { pose proof (@ATOP_lo rc) as heap_floor. clear -room floor deep outer_width geo heap_floor.
    unfold N.nrl_geoA,ATOP_MIN,HIGHMEM_LO in *;intuition lia. }
  destruct (GzipReadFileStartA.errno_ready resv D T L R st d lb lib fk lo B ra sp tp fc m p ltac:(lia) ready above errno_geo)
    as (errcell & (esh & ealg & erng & eframe & ehandle & erf & ersf) & ebounds).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  pose proof geo as (_ & _ & ceiling & high_stack & image_lo).
  assert (innergeo:N.nrl_geoA 208 top lo).
  { unfold N.nrl_geoA,top. pose proof (@ATOP_lo rc);unfold ATOP_MIN,HIGHMEM_LO in *;repeat split;lia. }
  destruct (GzipOpenSystemA.interceptor resv D T L R st d lb lib fk lo B ra sp tp fc m ltac:(lia) ready)
    as (_ & image & stackfp & _).
  assert (innerfp:N.nrl_fpA R 208 top) by (split;[exact image|eapply rng_sub;[exact stackfp|unfold top;lia|unfold top;lia]]).
  assert (eg:GzipReadFileEntryA.grd_errnoA p (C.gzc_errno_addrA tp) m R (top+64)).
  { split;[exact esh|]. split;[exact ealg|]. split;[exact erng|]. split;[left;unfold top;lia|exact (conj ehandle (conj erf ersf))]. }
  eapply evtF_cut;[eapply GzipFetchFileCallA.first_at with (at_head:=true)(sz:=gz_size g)(fd:=gz_fd g)
    (err:=gz_err g)(retry:=gz_again g)(out:=out)(ev:=err d)(lo:=lo);
    first [eassumption|apply C.gzc_rt_shbase_lawA;exact rt|left;unfold top,q;lia|unfold cap in *;lia]|].
  intros ms (j & b3 & b4 & b5 & b6 & b7 & mid & (b0 & b1 & b2 & ->) & initial).
  fold top q out in initial |- *.
  change (GzipFetchFileCallA.first_memory p out top q (C.gzc_errno_addrA tp) m mid saved j) in initial.
  pose proof (GzipFetchFileHeadA.prepare_with_eof incoming kind resv D T L R st d lb lib fk p g n cap (gz_fd g) out ra sp tp fc lo B outer _ j m mid original
    deep ltac:(lia) ltac:(lia) above hlow out_high olow apart ready pinned hand caller outer_size object_shadow old_output descriptor eofcell initial)
    as (child & strong & frame_mid & shadow_mid & data_mid & fd_mid & eof_mid).
  pose proof initial as (local_frame & ptr_mid & flag & _ & have_mid & entered & mono & _).
  fold q in local_frame,child.
  assert (enough:0<cap<=GzReadM.GZ_LOAD_MAX) by (change GzReadM.GZ_LOAD_MAX with (2^30);lia).
  eapply evtF_mono;[exact (GzipFetchFileTurnsA.run_exact resv T L R st d lb lib fk lo B p (gz_fd g) self obj cap
    (wz q) gp tp fr fc mid (sy d) 0 original (wz (AddrAS.f_gz_fetch+700)) t0 t1 t2 b0 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6
    enough fd32 fp allocation wf ltac:(lia) child strong (proj1 frame_mid) shadow_mid have_mid fd_mid data_mid)|].
  intros ms exited. rewrite trace in exited.
  exists self,obj,bo,oo,original,mid,j.
  exact (conj allocation (conj output (conj mapped (conj osize (conj size_bound (conj hlow (conj olow
    (conj window (conj old_output (conj innergeo (conj innerfp (conj frame_mid (conj initial (conj eof_mid exited)))))))))))))).
Qed.

Definition load_callee_for {rc:runConstT} := @load_callee_with_eof rc 0.

Definition loaded {rc:runConstT} := Eval cbv beta iota delta [loaded_for loaded_with_eof FC.size FC.gz_read FC.Nested.size] in (@loaded_for rc FC.gz_read).
Theorem load_callee {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n outer
  ra sp ret c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
  t3 t4 t5 t6 fr fc r bytes next errno :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in
  let saved:=F.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 ret in
  4624<=D -> 0<n<=32768 -> 0<cap -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (sy d) 0=(r,bytes,next,errno) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.grd_st_preA p m R SP lo outer -> Z.of_nat (cells_size outer)=272 ->
  evtF psegsAS R (loaded resv T L R st d lb lib fk lo B p g m SP outer saved gp tp fr fc r bytes next errno)
   (MS (mkR ret (wz (SP + -272)) gp tp t0 t1 t2 c0 c1 (wz p) a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
     t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof. apply (load_callee_for FC.gz_read). Qed.

Theorem load {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n len dest total
  ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56
  v2 v4 v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in
  let outer:=F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4624<=D -> 0<len<=n -> n<=32768 -> len<cap -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (sy d) 0=(r,bytes,next,errno) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g -> F.grd_st_preA p m R SP lo outer ->
  evtF psegsAS R (loaded resv T L R st d lb lib fk lo B p g m SP outer (Ret.saved p len dest total) gp tp fr fc r bytes next errno)
    (F.grd_ms2A (AddrAS.f_gz_read+848) p v2 dest v4 (wz len) total v9 link gp tp
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP cap map outer deep width max small mode how empty eof allowed trace ready pinned hand caller.
  destruct (GzipReadFileStartA.fields m map p g (proj1 (proj1 hand)) mode how empty eof)
    as (howcell & eofcell & have & again & _ & size & descriptor & fd32 & _).
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  pose proof (proj2 (GzReadM.gz_rhinv_want g rh)) as bound.
  eapply evtF_cut;[eapply GzipReadSmallCopyA.call with (sz:=gz_size g);
    first [exact caller|exact have|left;exact eofcell|exact howcell|exact size|unfold cap in *;lia]|].
  intros ms (b1 & ->). unfold F.grd_ms2A,F.grd_ms0A.
  eapply (load_callee resv D T L R m st d lb lib fk lo B p g n outer ra sp);
    first [eassumption|reflexivity|lia].
Qed.

Lemma restore_for {rc:runConstT} kind resv D T L R st d lb lib fk m mf lo B p g n cap self obj ra sp tp fc next errno :
  let out:=ab3_addr obj in let SP:=bv_unsigned sp in let map:=bmapA (DState.d_blocks d) lib in
  FC.fetch_depth kind<=D -> 0<=n<=32768 -> GzipFetchFileFrameA.allocations lib self obj p cap -> p+248<=ATOP ->
  (forall x,out<=x<out+cap -> gzfpA map p g x) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  munch (writes_for kind SP tp p out cap) m mf -> wmono psegsAS m mf -> mem_inv psegsAS mf ->
  C.gzc_sys_cellsA mf next -> rw_cells psegsAS mf (C.gzc_errno_addrA tp) [C4 (wz errno)] ->
  Start.pre resv D T L R mf st (newstate d next errno) lb lib fk ra sp tp fc lo B /\ pin mf tp /\
  post D sp tp L R lb lib fk (X d lib p g n) lo m st (newstate d next errno) mf lib fc B R /\
  (forall a cs,AddrAS.d_sc_io<=a -> a+Z.of_nat (cells_size cs)<=AddrAS.d_sc_io+32768 -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs).
Proof.
  intros out SP map deep width allocation hlow window ready pinned hand changes wm valid sys_final err_final.
  pose proof (FC.size_ok kind) as (outer_width & _ & _ & minimum).
  pose proof allocation as (selfin & self_addr & self_size & objin & extent & above & out_high & apart);fold out in out_high,apart.
  pose proof ready as [(_ & _ & _ & _ & _ & syscall & _ & _ & floor & _) (thread & _ & even & _ & _ & _ & _ & _ & ticks & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ syscall) as (_ & stack0 & room). fold SP in stack0,room. change (ATOP+4096<=lo) in floor.
  assert (restored:stk psegsAS mf lo SP) by (eapply WriterCommitA.stack_up;[exact stack0|exact wm|pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia]).
  assert (fields_ok:Forall (GzipReadFilePostA.owned map lib p g) (fields p out cap)).
  { constructor;[split;[exists obj;split;[exact objin|cbn [fst snd];unfold out;lia]|exact window]|].
    clear -selfin self_addr self_size.
    assert (inside:forall a b,p<=a -> b<=p+248 -> GzipReadFilePostA.owned map lib p g (a,b)).
    { intros a b first end_. split;[exists self;split;[exact selfin|cbn [fst snd];lia]|].
      intros x at_cell;left;cbn [fst snd] in at_cell;lia. }
    repeat (constructor;[apply inside;lia|]);constructor. }
  assert (wider:munch ((AddrAS.d_sc_io,AddrAS.d_sc_io+n)::(SP-FC.fetch_depth kind,SP)::(low,high)::P.errno_ivl tp::fields p out cap) m mf).
  { intros x off;apply changes;clear -off outer_width;unfold writes_for,fields,P.errno_ivl in *;cbn [app outside] in *;intuition lia. }
  pose proof (GzipReadFilePostA.restore_blocks resv D T L R m mf st d lb lib fk ra sp tp fc lo B n p g (FC.fetch_depth kind)
    (fields p out cap) next errno ltac:(lia) ltac:(lia) ready (proj1 pinned) hand fields_ok wider wm valid restored sys_final err_final) as after.
  subst tp. destruct (GzipReadRetryReportA.next_budget resv D T T L R R m mf st st d _ lb lib lib fk ra sp fc fc lo B p g n ra
    even ltac:(lia) ltac:(lia) ready pinned hand after eq_refl eq_refl (Z.le_refl _) ticks) as (parent & runtime).
  assert (public:forall a cs,AddrAS.d_sc_io<=a -> a+Z.of_nat (cells_size cs)<=AddrAS.d_sc_io+32768 ->
        rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs).
  { intros a cs io_start top_bound previous;eapply rw_cells_transport;[exact previous|exact changes|exact wm|].
    assert (static:AddrAS.d_sc_io+32768<=low /\ AddrAS.d_sc_io+32768<=errno_addr (wz C.gzc_RATPA) /\
      AddrAS.d_sc_io+32768<=AddrAS.img_hi) by (repeat split;apply Z.leb_le;reflexivity).
    clear -static above out_high floor room deep io_start top_bound hlow outer_width;unfold writes_for,fields,P.errno_ivl;cbn [app disjoint_from];intuition lia. }
  exact (conj parent (conj runtime (conj after public))).
Qed.

Lemma join_for kind retry m mid mf SP tp p out cap saved j :
  let top:=SP + -FC.size kind in let q:=top + -208 in
  bv_unsigned (wz q)=q -> GzipFetchFileCallA.first_memory p out top q (C.gzc_errno_addrA tp) m mid saved j ->
  munch (Ret.writes_at retry q tp p out cap) mid mf -> munch (writes_for kind SP tp p out cap) m mf.
Proof.
  intros top q unsigned (_ & _ & _ & _ & _ & entered & _) steps x off.
  transitivity (mid x);[apply steps|apply entered];clear -off unsigned retry;destruct retry;
    unfold Ret.writes_at,Ret.flag_word,writes_for,fields,GzipFetchFileFrameA.writes,P.errno_ivl in *;rewrite ?unsigned;
    unfold q,top,FC.fetch_depth in *;cbn [app outside] in *;change TrampSysStmt2SA.READ_DEPTH_A with 4144;intuition lia.
Qed.

Definition filled_frame {rc:runConstT} incoming kind resv D T L R m st d lb lib fk lo B p g n outer ra sp tp fc r bytes next errno bo oo obj mf original :=
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in let out:=ab3_addr obj in
    gz_out g=Some (bo,oo) /\ map bo=Some obj /\ count oo=cap /\
    FC.saved kind p mf R SP lo outer /\ Start.pre resv D T L R mf st (newstate d next errno) lb lib fk ra sp tp fc lo B /\ pin mf tp /\
    post D sp tp L R lb lib fk (X d lib p g n) lo m st (newstate d next errno) mf lib fc B R /\
    rw_cells psegsAS mf p [C4 (wz (count bytes))] /\ rw_cells psegsAS mf (p+8) [C8 (wz out)] /\
    rw_cells psegsAS mf (p+76) [C4 (wz (if r<?0 then 1 else 0))] /\ rw_cells psegsAS mf (p+88) [C4 (wz (if r=?0 then 1 else incoming))] /\
    rw_cells psegsAS mf out [CB (length bytes) (octets bytes)] /\
    rw_cells psegsAS mf (out+count bytes) [CB (Z.to_nat (cap-count bytes)) (skipn (length bytes) original)] /\ GzStateA.blk_shA mf out cap /\
    count bytes<=cap /\ (0<r -> count bytes=cap) /\ munch (writes_for kind SP tp p out cap) m mf /\ wmono psegsAS m mf /\
    rw_cells psegsAS m out [CB (Z.to_nat cap) original] /\
    (forall a cs,AddrAS.d_sc_io<=a -> a+Z.of_nat (cells_size cs)<=AddrAS.d_sc_io+32768 -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs).

Definition filled_with_eof {rc:runConstT} incoming kind :=
  @filled_frame rc incoming (FC.nested kind).

Definition filled_for {rc:runConstT} := @filled_frame rc 0.

 
Theorem ordinary_epilogue_window {rc:runConstT} incoming kind resv D T L R m st d lb lib fk lo B p g n outer regs
    ra sp gp tp fr fc r bytes next errno ms :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let top:=SP + -FC.size kind in let q:=top + -208 in
  FC.fetch_depth kind<=D -> 0<=n<=32768 -> 0<cap -> (0<=r \/ (errno=11 /\ bytes<>[])) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  FC.saved kind p m R SP lo outer -> Z.of_nat (cells_size outer)=FC.size kind ->
  loaded_with_eof incoming kind resv T L R st d lb lib fk lo B p g m SP outer regs gp tp fr fc r bytes next errno ms ->
  evtF psegsAS R (fun cut=>exists bo oo obj mf j i0 i1 i2 y0 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 original,
    cut=GzipFetchFileA.load_state (AddrAS.f_gz_fetch+1008) p (ab3_addr obj) 0 (wz (AddrAS.f_gz_fetch+808))
      (wz q) gp tp i0 i1 i2 (C.gzc_errno_addrA tp) y0 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc mf /\
    N.nrl_geoA 208 top lo /\ N.nrl_fpA R 208 top /\ stk psegsAS mf lo q /\
    rw_cells psegsAS mf q (GzipFetchFileStartA.slots p j++regs) /\
    filled_frame incoming kind resv D T L R m st d lb lib fk lo B p g n outer ra sp tp fc r bytes next errno bo oo obj mf original) ms.
Proof.
  intros SP cap top q deep width cappos ordinary ready pinned hand caller outer_size.
  pose proof (FC.size_ok kind) as (outer_width & _ & _ & minimum). unfold FC.fetch_depth in deep.
  set (map:=bmapA (DState.d_blocks d) lib).
  pose proof ready as [(_ & _ & _ & _ & _ & syscall & _ & _ & floor & _) (thread & _ & even & _ & _ & _ & _ & _ & ticks & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ syscall) as (_ & stack0 & room). fold SP in stack0,room. change (ATOP+4096<=lo) in floor.
  pose proof caller as (_ & (_ & _ & _ & (_ & _ & ceiling & high_stack & _) & _) & _).
  intros (self & obj & bo & oo & original & mid & j & allocation & output & mapped & osize & size_bound & hlow & olow & window &
    old_output & innergeo & innerfp & frame_mid & initial & eof_mid & exited).
  fold cap map in allocation,mapped,osize,size_bound,olow,window,old_output,exited.
  set (out:=ab3_addr obj) in *. fold top q in innergeo,innerfp,initial,exited.
  pose proof allocation as (selfin & self_addr & self_size & objin & extent & above & out_high & apart).
  fold out in out_high,apart. pose proof initial as (local_frame & ptr_mid & flag & _ & _ & entered & mono & _).
  assert (used0:count bytes<=cap).
  { destruct exited as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & (_ & _ & _ & _ & _ & _ & bound & _) & _);exact bound. }
  assert (outcome:if r<?0 then r<0 /\ errno=11 /\ 0<count bytes<2^31 /\ rw_cells psegsAS mid (p+76) [C4 (wz 0)] else 0<=r).
  { destruct (r<?0) eqn:neg;[apply Z.ltb_lt in neg;destruct ordinary as [bad|[retry_code blocked]];[lia|]|now apply Z.ltb_ge in neg].
    split;[exact neg|]. split;[exact retry_code|]. split;[destruct bytes;[contradiction|cbn [length] in *;lia]|exact flag]. }
  eapply evtF_mono;[eapply (Ret.run_epilogue_with_eof resv T L R st d lb lib fk lo B p (gz_fd g) obj cap SP gp tp fr fc mid incoming kind regs
    (r<?0) original outer j r bytes next errno ms);first [eassumption|lia]|].
  intros cut (mf & i0 & i1 & i2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & -> &
    (frame & regs' & short & sys_final & err_final & have_final & ptr_final & bytes_final & rest & sh) &
    status & used & full & steps & mono2).
  assert (unsigned:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,top,HIGHMEM_LO in *;lia).
  pose proof (join_for kind (r<?0) m mid mf SP tp p out cap _ j unsigned initial steps) as changes.
  pose proof (wmono_trans _ _ _ _ mono mono2) as wm.
  pose proof frame as (_ & (outerfinal & free & valid & _ & _) & _).
  assert (both:rw_cells psegsAS mf (p+76) [C4 (wz (if r<?0 then 1 else 0))] /\ rw_cells psegsAS mf (p+88) [C4 (wz (if r=?0 then 1 else incoming))]).
  { unfold Ret.status_with_eof in status. destruct (r<?0);[exact (conj (proj2 status) (proj1 status))|]. split;[|exact status].
    eapply rw_cells_transport;[exact flag|exact steps|exact mono2|]. unfold Ret.writes_at,Ret.flag_word,GzipFetchFileFrameA.writes,P.errno_ivl;rewrite unsigned,thread.
    assert (high<=AddrAS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi) by (split;apply Z.leb_le;reflexivity).
    clear -H apart above room floor deep hlow outer_width;cbn [app disjoint_from cells_size csize];unfold q,top in *;change TrampSysStmt2SA.READ_DEPTH_A with 4144;intuition lia. }
  destruct both as [flag_final eof_final].
  destruct (restore_for kind resv D T L R st d lb lib fk m mf lo B p g n cap self obj ra sp tp fc next errno
    deep ltac:(lia) allocation hlow window ready pinned hand changes wm valid sys_final err_final) as (parent & runtime & after & public).
  exists bo,oo,obj,mf,j,i0,i1,i2,y0,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,original.
  split;[reflexivity|]. split;[exact innergeo|]. split;[exact innerfp|]. split;[exact short|]. split;[exact regs'|].
  exact (conj output (conj mapped (conj osize (conj frame (conj parent (conj runtime (conj after
    (conj have_final (conj ptr_final (conj flag_final (conj eof_final (conj bytes_final (conj rest (conj sh
      (conj used (conj full (conj changes (conj wm (conj old_output public))))))))))))))))))).
Qed.

Theorem ordinary_epilogue_with_eof {rc:runConstT} incoming kind resv D T L R m st d lb lib fk lo B p g n outer regs
    ra sp gp tp fr fc r bytes next errno ms :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let top:=SP + -FC.size kind in let q:=top + -208 in
  FC.fetch_depth kind<=D -> 0<n<=32768 -> 0<cap -> (0<=r \/ (errno=11 /\ bytes<>[])) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  FC.saved kind p m R SP lo outer -> Z.of_nat (cells_size outer)=FC.size kind ->
  loaded_with_eof incoming kind resv T L R st d lb lib fk lo B p g m SP outer regs gp tp fr fc r bytes next errno ms ->
  evtF psegsAS R (fun cut=>exists bo oo obj mf j i0 i1 i2 y0 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 original,
    cut=GzipFetchFileA.load_state (AddrAS.f_gz_fetch+1008) p (ab3_addr obj) 0 (wz (AddrAS.f_gz_fetch+808))
      (wz q) gp tp i0 i1 i2 (C.gzc_errno_addrA tp) y0 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc mf /\
    N.nrl_geoA 208 top lo /\ N.nrl_fpA R 208 top /\ stk psegsAS mf lo q /\
    rw_cells psegsAS mf q (GzipFetchFileStartA.slots p j++regs) /\
    filled_frame incoming kind resv D T L R m st d lb lib fk lo B p g n outer ra sp tp fc r bytes next errno bo oo obj mf original) ms.
Proof.
  intros SP cap top q deep width. apply ordinary_epilogue_window;[exact deep|lia].
Qed.

Definition ordinary_epilogue_for {rc:runConstT} := @ordinary_epilogue_with_eof rc 0.

Lemma restore {rc:runConstT} resv D T L R st d lb lib fk m mf lo B p g n cap self obj ra sp tp fc next errno :
  let out:=ab3_addr obj in let SP:=bv_unsigned sp in let map:=bmapA (DState.d_blocks d) lib in
  4624<=D -> 0<=n<=32768 -> GzipFetchFileFrameA.allocations lib self obj p cap -> p+248<=ATOP ->
  (forall x,out<=x<out+cap -> gzfpA map p g x) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  munch (writes SP tp p out cap) m mf -> wmono psegsAS m mf -> mem_inv psegsAS mf ->
  C.gzc_sys_cellsA mf next -> rw_cells psegsAS mf (C.gzc_errno_addrA tp) [C4 (wz errno)] ->
  Start.pre resv D T L R mf st (newstate d next errno) lb lib fk ra sp tp fc lo B /\ pin mf tp /\
  post D sp tp L R lb lib fk (X d lib p g n) lo m st (newstate d next errno) mf lib fc B R /\
  (forall a cs,AddrAS.d_sc_io<=a -> a+Z.of_nat (cells_size cs)<=AddrAS.d_sc_io+32768 -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs).
Proof. apply (restore_for FC.gz_read). Qed.
Definition join := join_for FC.gz_read.
Definition filled {rc:runConstT} := @filled_for rc FC.gz_read.
Definition ordinary_epilogue {rc:runConstT} := @ordinary_epilogue_for rc FC.gz_read.



Theorem run_at {rc:runConstT} base resv D T L R m st d lb lib fk lo B p g n len dest total
  ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56
  v2 v4 v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in
  let outer:=F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4624<=D -> 0<len<=n -> n<=32768 -> len<cap -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> (0<=r \/ (errno=11 /\ bytes<>[])) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (sy d) 0=(r,bytes,next,errno) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g -> F.grd_st_preA p m R SP lo outer ->
  evtF psegsAS R (fun ms=>exists bo oo obj mf i0 i1 i2 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 original,
    let out:=ab3_addr obj in
    ms=F.grd_ms2A (AddrAS.f_gz_read+848) p (wz len) dest (wz len) (wz len) total (wz 0) back gp tp
      i0 i1 i2 (wz 0) (wz (-1)) y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc mf SP /\
    gz_out g=Some (bo,oo) /\ map bo=Some obj /\ count oo=cap /\
    F.grd_st_preA p mf R SP lo outer /\ Start.pre resv D T L R mf st (newstate d next errno) lb lib fk ra sp tp fc lo B /\ pin mf tp /\
    post D sp tp L R lb lib fk (fun a=>gzfpA map p g a \/ GzReadP.in_buf base n a) lo m st (newstate d next errno) mf lib fc B R /\
    rw_cells psegsAS mf p [C4 (wz (count bytes))] /\ rw_cells psegsAS mf (p+8) [C8 (wz out)] /\
    rw_cells psegsAS mf (p+76) [C4 (wz (if r<?0 then 1 else 0))] /\ rw_cells psegsAS mf (p+88) [C4 (wz (if r=?0 then 1 else 0))] /\
    rw_cells psegsAS mf out [CB (length bytes) (octets bytes)] /\
    rw_cells psegsAS mf (out+count bytes) [CB (Z.to_nat (cap-count bytes)) (skipn (length bytes) original)] /\ GzStateA.blk_shA mf out cap /\
    count bytes<=cap /\ (0<r -> count bytes=cap) /\ munch (writes SP tp p out cap) m mf /\ wmono psegsAS m mf /\
    rw_cells psegsAS m out [CB (Z.to_nat cap) original] /\
    (forall a cs,AddrAS.d_sc_io<=a -> a+Z.of_nat (cells_size cs)<=AddrAS.d_sc_io+32768 -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs))
    (F.grd_ms2A (AddrAS.f_gz_read+848) p v2 dest v4 (wz len) total v9 link gp tp
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP cap map outer deep width max small mode how empty eof allowed ordinary trace ready pinned hand caller.
  eapply evtF_cut;[exact (load resv D T L R m st d lb lib fk lo B p g n len dest total ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    j0 j8 j56 v2 v4 v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno
    deep width max small mode how empty eof allowed trace ready pinned hand caller)|].
  intros ms loaded0. eapply evtF_cut;[exact (ordinary_epilogue_window 0 FC.gz_read resv D T L R m st d lb lib fk lo B p g 0 outer
    (Ret.saved p len dest total) ra sp gp tp fr fc r bytes next errno ms deep ltac:(lia) ltac:(lia) ordinary ready pinned hand
    caller eq_refl loaded0)|].
  intros cut (bo & oo & obj & mf & j & i0 & i1 & i2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & original
    & -> & geo & fp & free & slots & done).
  pose proof done as (_ & _ & _ & (_ & (_ & _ & valid & _ & outerfp) & _) & _).
  eapply evtF_mono;[eapply GzipFetchFileCallA.resume_read with (SP:=SP)(lo:=lo)(len:=len)(dest:=dest)(total:=total)(junk:=j);first [eassumption|lia]|].
  intros ret (-> & stack). exists bo,oo,obj,mf,i0,i1,i2,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,original.
  destruct done as (allocated & mapped & size & saved & parent & runtime & after & data).
  split;[reflexivity|]. do 6 (split;[assumption|]). split;[|exact data].
  eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact after|].
  intros a [owned|outside_dest];[now left|unfold GzReadP.in_buf in outside_dest;lia].
Qed.

Definition run {rc:runConstT} := @run_at rc AddrAS.d_sc_io.
