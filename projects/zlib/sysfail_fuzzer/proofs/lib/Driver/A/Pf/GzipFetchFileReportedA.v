(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk FP Frame Arr ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadSmallCopyModel GzipReadSmallCopyError GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzWriteSA GzRepsCA AddrAS TrampSysStmt2SA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileA GzipFetchFileStartA GzipFetchFileCallerA GzipFetchFileCallA
  GzipFetchFileTurnsA GzipFetchFileReturnA GzipFetchFileHandleA GzipFetchFileFiledA GzipReadFileStartFrameA
  GzipReadFileFrameA GzipReadFileHandleA GzipReadFrameA GzRdOpsNrLeafPfA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module W := GzipFetchFileA.
Module Ret := GzipFetchFileReturnA.
Module Call := GzipFetchFileCallerA. Module FC:=GzipFetchFileFramesA.
Module Turns := GzipFetchFileTurnsA.
Module F := GzipReadFrameA.
Module Start := GzipReadFileStartFrameA.
Module H := AMalloc_iface.
Module N := GzRdOpsNrLeafPfA.
Module Small := GzipReadSmallCopyModel.
Module Error := GzipReadSmallCopyError.
Local Notation wz := (Z_to_bv 64).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation octets bs := (map (Z_to_bv 8) bs).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation err d := (DslZlibS.zt_errno (DState.d_t d)).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation newstate := GzipReadFileFrameA.state.
Local Notation back := (wz (AddrAS.f_gz_fetch+1088)).
Local Notation site := AddrAS.f___interceptor_trampoline_strerror.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation post := (GzCallA.gz_call_postA psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAS.d_sc_io n a).
Local Notation slots p j len dest total := (GzipFetchFileStartA.slots p j++Ret.saved p len dest total).

Lemma reported_handle_eof g bo oo bytes e :
  GzipFetchFileFiledA.filed g bo oo bytes (if e=?11 then 1 else 0) (gz_eof g)=Small.stored bo oo bytes (Error.flagged g e).
Proof.
  unfold GzipFetchFileFiledA.filed,Small.stored,Error.flagged,GzipReadFileErrorModel.flagged.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EAGAIN with 11.
  destruct (e=?11);destruct g;reflexivity.
Qed.

Lemma reported_handle g bo oo bytes e : gz_eof g=0 ->
  GzipFetchFileFiledA.filed g bo oo bytes (if e=?11 then 1 else 0) 0=Small.stored bo oo bytes (Error.flagged g e).
Proof.
  unfold GzipFetchFileFiledA.filed,Small.stored,Error.flagged,GzipReadFileErrorModel.flagged.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.EAGAIN with 11.
  intros eof;destruct (e=?11);destruct g;cbn in eof;subst;reflexivity.
Qed.

Theorem from_exit_frame {rc:runConstT} incoming kind resv T L R st d lb lib fk lo B p fd obj cap SP regs gp tp fr fc before original outer j
    r bytes next errno ms :
  let out:=ab3_addr obj in let top:=SP + -GzipFetchFileFramesA.size kind in let q:=top + -208 in let E:=C.gzc_errno_addrA tp in
  0<cap<2^31 -> r<0 -> GzipReadFileErrorModel.report errno bytes -> AddrAS.img_hi<=p -> AddrAS.img_hi<=out ->
  p+248<=ATOP -> out+cap<=ATOP -> (p+248<=out \/ out+cap<=p) -> N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top ->
  GzipFetchFileFramesA.saved kind p before R SP lo outer -> Z.of_nat (cells_size outer)=GzipFetchFileFramesA.size kind ->
  rw_cells psegsAS before q (GzipFetchFileStartA.slots p j++regs) -> rw_cells psegsAS before (p+8) [C8 (wz out)] ->
  rw_cells psegsAS before (p+76) [C4 (wz 0)] -> rw_cells psegsAS before (p+88) [C4 (wz incoming)] ->
  Turns.exit_with resv T L R st d lb lib fk lo B p fd obj cap (wz q) gp tp fr fc before (Some original) r bytes next errno ms ->
  evtF psegsAS R (fun mx=>exists m i0 i1 i2 v1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6,
    mx=W.load_state site p out cap back (wz q) gp tp i0 i1 i2 E (wz errno) v1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc m /\
    Ret.live_for R lo p obj cap SP tp kind regs original outer j bytes next errno m /\
    rw_cells psegsAS m (p+76) [C4 (wz (if errno=?11 then 1 else 0))] /\ rw_cells psegsAS m (p+88) [C4 (wz incoming)] /\
    0<=errno<2^31 /\ count bytes<=cap /\ munch (Ret.writes_at true q tp p out cap) before m /\ wmono psegsAS before m) ms.
Proof.
  intros out top q E width neg reported hhi ohi hlo olo apart geo footprint frame size inner ptr zero eof
    (m & i0 & i1 & i2 & a1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & -> & memory & signed & full).
  rewrite (proj2 (Z.leb_le r 0) ltac:(lia)).
  destruct (Ret.from_syscall_eof resv T L R st d lb lib fk lo B p fd obj cap SP tp fc before incoming kind regs original outer j bytes next errno m
    ltac:(lia) hhi ohi hlo olo apart geo frame size inner ptr eof memory) as (live & eof0 & retry & area).
  pose proof live as ((block & _ & _ & fp) & _ & _ & _ & code & have & _).
  pose proof memory as (pre & _ & _ & _ & _ & _ & used & range & _ & _ & changed & wm).
  pose proof pre as [(_ & _ & _ & _ & _ & sc & _ & _ & above & inv & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sc) as (_ & _ & floor).
  pose proof geo as (_ & _ & max & high & _). assert (word:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,top,HIGHMEM_LO in *;lia).
  fold q in floor;rewrite word in floor. change (lo<=q-4144) in floor. change (ATOP+4096<=lo) in above.
  assert (reason:errno<>11 \/ count bytes=0) by (destruct reported as [other| ->];[left;exact other|right;reflexivity]).
  pose proof (retry zero) as initial.
  eapply evtF_mono;[exact (W.report p out cap (count bytes) r errno (wz (AddrAS.f_gz_fetch+808)) top lo gp tp i0 i1 i2 E a1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc m R
    block fp geo footprint inv ltac:(lia) ltac:(lia) ltac:(lia) reason area code have initial)|].
  intros cut (v1 & mf & -> & marked & stored & writes & mono & valid).
  pose proof (Ret.after_flag_for R lo p obj cap SP tp kind regs true original outer j bytes next errno m mf
     ltac:(lia) hhi hlo olo apart ltac:(lia) thread used live writes mono valid) as framed.
  assert (eof':rw_cells psegsAS mf (p+88) [C4 (wz incoming)])
    by (eapply rw_cells_transport;[exact eof0|exact writes|exact mono|cbn [disjoint_from cells_size csize];intuition lia]).
  exists mf,i0,i1,i2,v1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6.
  exact (conj eq_refl (conj framed (conj marked (conj eof' (conj range (conj used
    (conj (Ret.collect_for p obj cap SP tp before kind true m mf changed writes) (wmono_trans _ _ _ _ wm mono)))))))).
Qed.

Theorem from_exit_with {rc:runConstT} resv T L R st d lb lib fk lo B p fd obj cap SP regs gp tp fr fc before original outer j
    r bytes next errno ms :
  let out:=ab3_addr obj in let top:=SP + -272 in let q:=top + -208 in let E:=C.gzc_errno_addrA tp in
  0<cap<2^31 -> r<0 -> GzipReadFileErrorModel.report errno bytes -> AddrAS.img_hi<=p -> AddrAS.img_hi<=out ->
  p+248<=ATOP -> out+cap<=ATOP -> (p+248<=out \/ out+cap<=p) -> N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top ->
  F.grd_st_preA p before R SP lo outer -> Z.of_nat (cells_size outer)=272 ->
  rw_cells psegsAS before q (GzipFetchFileStartA.slots p j++regs) -> rw_cells psegsAS before (p+8) [C8 (wz out)] ->
  rw_cells psegsAS before (p+76) [C4 (wz 0)] -> rw_cells psegsAS before (p+88) [C4 (wz 0)] ->
  Turns.exit_with resv T L R st d lb lib fk lo B p fd obj cap (wz q) gp tp fr fc before (Some original) r bytes next errno ms ->
  evtF psegsAS R (fun mx=>exists m i0 i1 i2 v1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6,
    mx=W.load_state site p out cap back (wz q) gp tp i0 i1 i2 E (wz errno) v1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc m /\
    Ret.live_with R lo p obj cap SP tp regs original outer j bytes next errno m /\
    rw_cells psegsAS m (p+76) [C4 (wz (if errno=?11 then 1 else 0))] /\ rw_cells psegsAS m (p+88) [C4 (wz 0)] /\
    0<=errno<2^31 /\ count bytes<=cap /\ munch (Ret.writes_at true q tp p out cap) before m /\ wmono psegsAS before m) ms.
Proof. apply (from_exit_frame 0 GzipFetchFileFramesA.gz_read). Qed.

Definition reported_frame {rc:runConstT} kind resv D T L R m st d lb lib fk lo B p g n outer regs ra sp gp tp fr fc bytes next errno ms :=
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in
  let top:=SP + -FC.size kind in let q:=top + -208 in let E:=C.gzc_errno_addrA tp in
  exists bo oo obj original mf j i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6,
    let out:=ab3_addr obj in let dx:=newstate d next errno in
    ms=W.load_state site p out cap back (wz q) gp tp i0 i1 i2 E (wz errno) y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc mf /\
    gz_out g=Some (bo,oo) /\ map bo=Some obj /\ count oo=cap /\
    FC.saved kind p mf R SP lo outer /\ rw_cells psegsAS mf q (GzipFetchFileStartA.slots p j++regs) /\
    N.nrl_geoA 208 top lo /\ N.nrl_fpA R 208 top /\
    Start.pre resv D T L R mf st dx lb lib fk ra sp tp fc lo B /\ pin mf tp /\
    (forall depth ticks resume,0<depth<=D-(FC.size kind+208) -> ticks<=T -> bv_unsigned resume mod 2=0 ->
        Start.pre resv depth ticks L R mf st dx lb lib fk resume (wz q) tp fc lo B) /\
    handle mf dx lib p (Small.stored bo oo bytes (Error.flagged g errno)) /\
    post D sp tp L R lb lib fk (X d lib p g n) lo m st dx mf lib fc B R /\
    0<=errno<2^31 /\ count bytes<=cap /\ AddrAS.img_hi<=p /\ p+248<=ATOP /\
    rw_cells psegsAS m out [CB (Z.to_nat cap) original] /\ rw_cells psegsAS mf out [CB (length bytes) (octets bytes)] /\
    rw_cells psegsAS mf (out+count bytes) [CB (Z.to_nat (cap-count bytes)) (skipn (length bytes) original)] /\
    munch (Call.writes_for kind SP tp p out cap) m mf /\ wmono psegsAS m mf /\
    (forall a cs,AddrAS.d_sc_io<=a -> a+Z.of_nat (cells_size cs)<=AddrAS.d_sc_io+32768 -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs).

Definition reported_at {rc:runConstT}:=@reported_frame rc FC.gz_read.

Theorem from_loaded_frame {rc:runConstT} kind resv D T L R m st d lb lib fk lo B p g n outer regs ra sp gp tp fr fc r bytes next errno ms :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in
  let top:=SP + -FC.size kind in let q:=top + -208 in let E:=C.gzc_errno_addrA tp in
  FC.fetch_depth kind<=D -> 0<=n<=32768 -> 0<cap -> gz_mode g=GZ_READ -> gz_have g=0 ->
  r<0 -> GzipReadFileErrorModel.report errno bytes -> GzipReadFileHandleA.room g (count bytes) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (sy d) 0=(r,bytes,next,errno) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  Z.of_nat (cells_size outer)=FC.size kind ->
  Call.loaded_with_eof (gz_eof g) kind resv T L R st d lb lib fk lo B p g m SP outer regs gp tp fr fc r bytes next errno ms ->
  evtF psegsAS R (reported_frame kind resv D T L R m st d lb lib fk lo B p g n outer regs ra sp gp tp fr fc bytes next errno) ms.
Proof.
  intros SP cap map top q E deep width capacity mode empty neg reported room trace pre runtime hand outer_size.
  pose proof (FC.size_ok kind) as (width0 & aligned & aligned_inner & min_depth). unfold FC.fetch_depth in deep.
  intros (self & obj & bo & oo & original & mid & j & allocation & output & mapped & osize & size_bound & hlow & olow & window &
      old_output & geo & footprint & frame_mid & installed & old_eof & exited).
  fold cap map in allocation,mapped,osize,size_bound,olow,window,old_output,exited.
  set (out:=ab3_addr obj) in *. fold top q in geo,footprint,installed,exited.
  pose proof allocation as (_ & _ & _ & _ & _ & above & out_high & apart);fold out in out_high,apart.
  pose proof installed as (inner & ptr & zero & _ & _ & _ & mono0 & _).
  eapply evtF_mono;[exact (from_exit_frame (gz_eof g) kind resv T L R st d lb lib fk lo B p (gz_fd g) obj cap SP regs gp tp fr fc
     mid original outer j r bytes next errno ms ltac:(lia) neg reported above out_high hlow olow apart geo footprint frame_mid outer_size
     inner ptr zero old_eof exited)|].
  intros cut (mf & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & -> & live & marked & eof' & erange & used & changed & mono1).
  pose proof geo as (_ & _ & max & high & _);assert (word:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,top,HIGHMEM_LO in *;lia).
  pose proof (Call.join_for kind true m mid mf SP tp p out cap _ j word installed changed) as changes.
  pose proof (wmono_trans _ _ _ _ mono0 mono1) as wm.
  destruct live as (frame & slots' & _ & sys & code & have & pointer & filled & tail & shade).
  pose proof frame as (block & (_ & _ & valid & _ & _) & _ & _).
  destruct (Call.restore_for kind resv D T L R st d lb lib fk m mf lo B p g n cap self obj ra sp tp fc next errno
    deep ltac:(lia) allocation hlow window pre runtime hand changes wm valid sys code) as (parent & pin' & after & public).
  assert (child:forall depth ticks resume,0<depth<=D-(FC.size kind+208) -> ticks<=T -> bv_unsigned resume mod 2=0 ->
    Start.pre resv depth ticks L R mf st (newstate d next errno) lb lib fk resume (wz q) tp fc lo B).
  { intros depth ticks resume fits budget even.
    pose proof parent as [(_ & _ & _ & _ & _ & sc & _) _];destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sc) as (_ & free & _).
    replace q with (SP-(FC.size kind+208)) by (unfold q,top;ring).
    eapply Start.push_at with (D:=D)(T:=T)(ra:=ra);first [eassumption|reflexivity|lia]. }
  pose proof pre as [(heap & _ & _ & _ & _ & sc & _ & _ & above_stack & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sc) as (system & _ & floor). fold SP in floor.
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  pose proof (GzLdBytesU.load_pure_bytes_wf (S (Z.to_nat cap)) _ 0 (gz_fd g) cap wf) as bytes_ok.
  rewrite <-GzipFetchFileFiledA.load_bytes,trace in bytes_ok.
  set (origin:=SP+272-FC.size kind).
  assert (old_writes:munch (Call.writes origin (wz C.gzc_RATPA) p out cap) m mf).
  { rewrite <-thread. unfold Call.writes,origin.
    replace (SP+272-FC.size kind-4624) with (SP-FC.fetch_depth kind) by (unfold FC.fetch_depth;ring).
    replace (SP+272-FC.size kind-272) with (SP-FC.size kind) by ring;exact changes. }
  assert (flags:GzipFetchFileHandleA.end_flags g (if errno=?11 then 1 else 0) (gz_eof g)).
  { left;split;[destruct (errno=?11);auto|reflexivity]. }
  change (ATOP+4096<=lo) in above_stack.
  assert (state_handle:handle mf (newstate d next errno) lib p (Small.stored bo oo bytes (Error.flagged g errno))).
  { rewrite <-reported_handle_eof. eapply (GzipFetchFileHandleA.represented_end_flags L R st d lb lib fk m mf origin p g bo oo obj bytes _ _
      (skipn (length bytes) original));first [eassumption|unfold origin;lia]. }
  exists bo,oo,obj,original,mf,j,i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6.
  exact (conj eq_refl (conj output (conj mapped (conj osize (conj frame (conj slots' (conj geo (conj footprint
    (conj parent (conj pin' (conj child (conj state_handle (conj after (conj erange (conj used (conj above (conj hlow
      (conj old_output (conj filled (conj tail (conj changes (conj wm public)))))))))))))))))))))).
Qed.

Theorem from_loaded {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n len outer regs ra sp gp tp fr fc r bytes next errno ms :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in
  let top:=SP + -272 in let q:=top + -208 in let E:=C.gzc_errno_addrA tp in
  33248<=D -> 0<n<=32768 -> 0<len<cap -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_eof g=0 ->
  r<0 -> GzipReadFileErrorModel.report errno bytes -> GzipReadFileHandleA.room g (len+131072) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (sy d) 0=(r,bytes,next,errno) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  Z.of_nat (cells_size outer)=272 ->
  Call.loaded resv T L R st d lb lib fk lo B p g m SP outer regs gp tp fr fc r bytes next errno ms ->
  evtF psegsAS R (reported_at resv D T L R m st d lb lib fk lo B p g n outer regs ra sp gp tp fr fc bytes next errno) ms.
Proof.
  intros SP cap map top q E deep width small mode empty eof neg reported space trace pre runtime hand outer_size loaded.
  pose proof (proj2 (GzReadM.gz_rhinv_want g (proj1 ((proj1 (proj2 (proj1 hand))) mode)))) as sized.
  destruct loaded as (self & obj & bo & oo & original & mid & j & loaded).
  assert (copy_bound:count bytes<=cap).
  { destruct loaded as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & exited).
    destruct exited as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & (_ & _ & _ & _ & _ & _ & bound & _) & _);exact bound. }
  eapply (from_loaded_frame FC.gz_read resv D T L R m st d lb lib fk lo B p g n outer regs ra sp gp tp fr fc r bytes next errno ms);
     first [eassumption|change (4624<=D);lia|unfold GzipReadFileHandleA.room,cap in *;lia|rewrite eof;exists self,obj,bo,oo,original,mid,j;exact loaded].
Qed.

Theorem entry {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n len dest total
  ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56
  v2 v4 v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let map:=bmapA (DState.d_blocks d) lib in
  let top:=SP + -272 in let q:=top + -208 in let E:=C.gzc_errno_addrA tp in
  let outer:=F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  33248<=D -> 0<len<=n -> n<=32768 -> len<cap -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> r<0 -> GzipReadFileErrorModel.report errno bytes ->
  GzipReadFileHandleA.room g (len+131072) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (sy d) 0=(r,bytes,next,errno) ->
  Start.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.grd_st_preA p m R SP lo outer ->
  evtF psegsAS R (reported_at resv D T L R m st d lb lib fk lo B p g n outer (Ret.saved p len dest total) ra sp gp tp fr fc bytes next errno)
    (F.grd_ms2A (AddrAS.f_gz_read+848) p v2 dest v4 (wz len) total v9 link gp tp
       t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP cap map top q E outer deep width limit small mode how empty eof allowed neg reported room trace pre runtime hand initial.
  eapply evtF_cut;[exact (Call.load resv D T L R m st d lb lib fk lo B p g n len dest total ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    j0 j8 j56 v2 v4 v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno
    ltac:(lia) width limit small mode how empty eof allowed trace pre runtime hand initial)|].
  intros ms loaded. exact (from_loaded resv D T L R m st d lb lib fk lo B p g n len outer (Ret.saved p len dest total) ra sp gp tp fr fc
    r bytes next errno ms deep ltac:(lia) ltac:(lia) mode empty eof neg reported room trace pre runtime hand eq_refl loaded).
Qed.
