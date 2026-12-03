(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadSmallCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadSkipLoopA GzipReadSkipFetchA
  GzipFetchFileA GzipFetchFileStartA GzipFetchFileCallerA GzipFetchFileHandleA GzipReadFileFrameA GzipReadFileHandleA
  GzipReadAtSkipBufferFrameA GzipUngetcCallA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module S := GzipReadSkipLoopA.
Module C := GzipFetchFileCallerA.
Module N := GzRdOpsNrLeafPfA.
Module Frame := GzipReadAtSkipBufferFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation back := (wz (AddrAS.f_gz_read+436)).
Local Notation count bs := (Z.of_nat (length bs)).

Definition regs p n := F.grd_savedA (wz (shadow_of p+2)) (wz SHB) (wz (shadow_of p+11)) (wz (p+112))
  (wz (p+16)) (wz (shadow_of p+1)) (wz n) (wz (shadow_of p+14)) (wz io) (wz (shadow_of p))
  (wz (shadow_of p+18)) (wz p) back.

Lemma resume result p n out link SP lo gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m R j :
  let top:=SP + -272 in let q:=top + -208 in
  N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top -> mem_inv psegsAS m -> stk psegsAS m lo q ->
  rw_cells psegsAS m q (GzipFetchFileStartA.slots p j++regs p n) ->
  evtF psegsAS R (fun ms=>ms=F.grd_ms1A (AddrAS.f_gz_read+436) p (wz io) (wz n) back gp tp t0 t1 t2
      (wz result) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP)
    (GzipFetchFileA.load_state (AddrAS.f_gz_fetch+1008) p out result link (wz q) gp tp t0 t1 t2 E
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top q geo foot valid free slots.
  destruct (GzipFetchFileStartA.merge_slots _ _ _ _ _ slots) as (bytes & merged). unfold regs in merged.
  eapply evtF_mono;[eapply GzipFetchFileA.leave_with with (result:=result);eassumption|].
  intros ms (-> & _). rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
  reflexivity.
Qed.

Theorem ordinary {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms r bytes next errno :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let dx:=GzipReadFileFrameA.state d next errno in
  let regsave:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4624<=D -> 0<n<=32768 -> 0<gz_size g -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  0<gz_skip g -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> GzipReadFileHandleA.room g (n+131072) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,next,errno) ->
  (0<=r \/ (errno=11 /\ bytes<>[])) ->
  S.call resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  evtF psegsAS R (fun cut=>exists mf bo oo, gz_out g=Some (bo,oo) /\
    S.frame resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      mf dx (GzipReadSmallCopyModel.fetched g bo oo r bytes) junk fc cut /\
    Frame.post D sp tp L R lb lib fk (Frame.window d lib p g n) lo m st dx mf lib fc B R) ms.
Proof.
  intros SP cap dx regsave deep width size mode how empty eof pending allowed room trace ordinary
    (j & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & pre & pinned & hand & caller & dst).
  set (outer:=F.grd_spill1A j p++regsave) in *. unfold F.grd_ms1A,F.grd_ms0A.
  eapply evtF_cut;[eapply (C.load_callee resv D T L R m st d lb lib fk lo B p g n outer ra sp)
    with (r:=r)(bytes:=bytes)(next:=next)(errno:=errno);first [eassumption|reflexivity|unfold cap;lia]|].
  intros ms loaded.
  eapply evtF_cut;[exact (C.ordinary_epilogue resv D T L R m st d lb lib fk lo B p g n outer (regs p n) ra sp gp tp fr fc
    r bytes next errno ms deep width ltac:(unfold cap;lia) ordinary pre pinned hand caller eq_refl loaded)|].
  intros cut (bo & oo & obj & mf & k & i0 & i1 & i2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & original &
    -> & geo & fp & free & slots & opened & mapped & osize & spill & ready & strong & post & c0 & c8 & c76 & c88 & buffer & tail & sh &
    used & full & changes & wm & old & keep).
  pose proof spill as (blk & (_ & _ & valid & _ & footprint) & _ & self).
  assert (space:GzipReadFileHandleA.room g (1+131072)) by (unfold GzipReadFileHandleA.room in *;lia).
  pose proof (GzipFetchFileHandleA.from_return resv D T L R st d lb lib fk m mf p g bo oo obj bytes r next errno
    (skipn (length bytes) original) ra sp tp fc lo B 1 deep ltac:(lia) mode empty eof space trace pre hand
    opened mapped blk used c0 c8 c76 c88 buffer tail sh changes wm) as represented.
  set (h:=GzipReadSmallCopyModel.fetched g bo oo r bytes) in *. fold dx in ready,represented,post.
  pose proof (proj1 (proj1 represented)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & cells & _ & _ & _ & _ & ranges & _).
  pose proof (GzipUngetcCallA.field mf p _ 112%nat _ cells eq_refl) as sk.
  change (rw_cells psegsAS mf (p+112) [C8 (wz (gz_skip h))]) in sk.
  assert (skip:gz_skip h=gz_skip g) by (unfold h,GzipReadSmallCopyModel.fetched;destruct (r<?0),(r=?0);reflexivity).
  assert (bound:gz_s64 (gz_skip h)) by (unfold gz_ranges in ranges;tauto).
  eapply evtF_cut;[eapply (resume 0 p n) with (SP:=SP)(lo:=lo)(j:=k);eassumption|].
  intros cut ->. eapply evtF_mono;[eapply GzipReadSkipFetchA.gz_read_skip_fetch_ret_ok_walkA with
      (a0:=wz 0)(p:=p)(sk:=gz_skip h)(SP:=SP);first [eassumption|unfold gz_s64 in bound;lia]|].
  intros cut ->. exists mf,bo,oo. split;[exact opened|]. split;[|exact post].
  unfold S.frame,S.frame_at. exists j,back,i0,i1,i2,(wz (gz_skip h)),(wz (-1)),y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr.
  split;[reflexivity|]. unfold S.saved. do 4 (split;[assumption|]).
  apply keep;[lia|cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;lia|exact dst].
Qed.
