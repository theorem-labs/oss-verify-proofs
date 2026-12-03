(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Frame Walk SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadSmallCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileFramesA GzipFetchFileCallerA GzipFetchFileHandleA
  GzipFetchFileObjectA GzipFetchFileFiledA GzipFetchFileA GzipFetchFileStartA GzipReadFileStartFrameA GzipReadFileFrameA
  GzipReadFileHandleA GzipReadFrameA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module Call := GzipFetchFileCallerA.
Module FC := GzipFetchFileFramesA.
Module C := GzCallInstSA.
Local Notation wz := (Z_to_bv 64).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation count bs := (Z.of_nat (length bs)).

Theorem run {rc:runConstT} incoming kind back resv D T L R m st d lb lib fk lo B p g n outer ra sp gp tp
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno :
  let SP:=bv_unsigned sp in let top:=SP + -FC.size kind in let cap:=2*gz_size g in let dx:=GzipReadFileFrameA.state d next errno in
  FC.fetch_depth kind<=D -> 0<=n<=32768 -> 0<cap -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=incoming ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> GzipReadSmallCopyModel.ordinary r errno bytes -> GzipReadFileHandleA.room g (count bytes) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,next,errno) ->
  GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  FC.saved kind p m R SP lo outer -> Z.of_nat (cells_size outer)=FC.size kind ->
  evtF psegsAS R (fun ms=>exists bo oo obj final original u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6,
    ms=MS (mkR back (wz top) gp tp u0 u1 u2 c0 c1 (wz 0) y1 y2 y3 y4 y5 y6 y7
      c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 u3 u4 u5 u6) fr (ret_pc back) fc None final (seg_rom psegsAS) /\
    handle final dx lib p (GzipReadSmallCopyModel.fetched g bo oo r bytes) /\
    (forall old,rw_cells psegsAS m AddrAS.d_sc_io [CB 32769 old] -> rw_cells psegsAS final AddrAS.d_sc_io [CB 32769 old]) /\
    Call.filled_frame incoming kind resv D T L R m st d lb lib fk lo B p g n outer ra sp tp fc r bytes next errno bo oo obj final original)
    (MS (mkR back (wz top) gp tp t0 t1 t2 c0 c1 (wz p) a1 a2 a3 a4 a5 a6 a7
      c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  intros SP top cap dx depth width capacity mode how empty eof allowed ordinary space trace pre pinned hand caller size.
  set (saves:=GzipReadFrameA.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 back).
  eapply evtF_cut;[exact (Call.load_callee_with_eof incoming kind resv D T L R m st d lb lib fk lo B p g 1 outer
    ra sp back c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno
    depth ltac:(lia) capacity mode how empty eof allowed trace pre pinned hand caller size)|].
  intros ms entry. fold saves in entry.
  eapply evtF_cut;[exact (Call.ordinary_epilogue_window incoming kind resv D T L R m st d lb lib fk lo B p g n outer saves
    ra sp gp tp fr fc r bytes next errno ms depth width capacity ordinary pre pinned hand caller size entry)|].
  intros current (bo & oo & obj & final & junk & u0 & u1 & u2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 &
    u3 & u4 & u5 & u6 & original & -> & geo & fp & free & slots & filled).
  pose proof filled as (opened & mapped & osize & frame & _ & _ & _ & have & cursor & again & endfile & prefix &
      suffix & shadow & used & _ & writes & wm & _).
  pose proof frame as (blk & (_ & _ & inv & _) & _).
  pose proof pre as [(heap & _ & _ & _ & _ & sys & _ & _ & high & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (system & _ & floor). fold SP in floor.
  change (ATOP+4096<=lo) in high.
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  pose proof (GzLdBytesU.load_pure_bytes_wf (S (Z.to_nat cap)) _ 0 (gz_fd g) cap wf) as valid_bytes.
  rewrite <-GzipFetchFileFiledA.load_bytes,trace in valid_bytes.
  set (origin:=SP+272-FC.size kind).
  assert (ranges:Call.writes origin tp p (ab3_addr obj) cap=Call.writes_for kind SP tp p (ab3_addr obj) cap).
  { unfold Call.writes,Call.writes_for,FC.fetch_depth,origin.
    replace (SP+272-FC.size kind-4624) with (SP-(FC.size kind+208+4144)) by ring.
    replace (SP+272-FC.size kind-272) with (SP-FC.size kind) by ring;reflexivity. }
  assert (stable:forall old,rw_cells psegsAS m AddrAS.d_sc_io [CB 32769 old] ->
      rw_cells psegsAS final AddrAS.d_sc_io [CB 32769 old]).
  { destruct (GzipFetchFileObjectA.inputs L R st d lb lib fk m p g mode capacity hand heap)
      as (self & ob & b & data & original0 & nx & alloc & source & address & _).
    rewrite opened in source;injection source as <- <-. rewrite mapped in address;injection address as <-.
    destruct alloc as (_ & _ & _ & _ & _ & handle_low & output_low & _).
    intros old before. eapply rw_cells_transport;[exact before|exact writes|exact wm|].
    assert (limit:AddrAS.d_sc_io+32769<=TrampSysStmt.PLAN_TAB AddrAS.d_fabsent /\
      AddrAS.d_sc_io+32769<=errno_addr (wz C.gzc_RATPA) /\ AddrAS.d_sc_io+32769<=AddrAS.img_hi /\ AddrAS.img_hi<=ATOP_MIN)
      by (repeat split;apply Z.leb_le;reflexivity).
    pose proof (@ATOP_lo rc) as floor_min. rewrite thread. clear -limit floor_min handle_low output_low depth high floor cap.
    change (disjoint_from (Call.writes_for kind SP (wz C.gzc_RATPA) p (ab3_addr obj) cap) AddrAS.d_sc_io 32769).
    unfold Call.writes_for,Call.fields,TrampSysStmt.errno_ivl,FC.fetch_depth in *;cbn [app disjoint_from];intuition lia. }
  rewrite <-ranges,thread in writes.
  assert (above:ATOP<=origin-4624) by (unfold origin,FC.fetch_depth in *;lia).
  assert (represented:handle final dx lib p (GzipReadSmallCopyModel.fetched g bo oo r bytes)).
  { eapply (GzipFetchFileHandleA.represented_with_eof incoming L R st d lb lib fk m final origin p g bo oo obj bytes r
      (skipn (length bytes) original));first [eassumption|lia]. }
  destruct (GzipFetchFileStartA.merge_slots _ _ _ _ _ slots) as (padding & restored).
  unfold saves in restored. eapply evtF_mono;[eapply GzipFetchFileA.leave_with with (result:=0);eassumption|].
  intros resumed (-> & _).
  exists bo,oo,obj,final,original,u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6.
  exact (conj eq_refl (conj represented (conj stable filled))).
Qed.
