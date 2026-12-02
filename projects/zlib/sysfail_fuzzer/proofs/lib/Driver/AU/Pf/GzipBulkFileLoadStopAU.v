(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLoadWalkPfAU GzipBulkFileLoadRunAU
  GzipBulkFileTurnsAU GzipAvailStartAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLoadWalkPfAU. Module Reads:=GzipBulkFileLoadRunAU. Module Loop:=GzipBulkFileTurnsAU.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module Start:=GzipAvailStartAU.
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation E:=Start.E.
Definition retry r er := (r<?0) && (er=?11).
Definition reported r er (bytes:list Z) := (r<?0) && negb ((er=?11) && negb (length bytes=?0)%nat).
Definition address p r er:=if retry r er then p+76 else p+88.
Definition diagnostic p H base cap (inner:Z) gp tp fr fc m er ms:=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=W.gld_loop_msAU AddrAUS.f___interceptor_trampoline_strerror p H E base (wz cap) (wz (AddrAUS.f_gz_load+548))
      gp tp t0 t1 t2 (wz er) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m inner.

Section EndRead.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D T L R m st d lb lib fk lo B p fd offset (old:list byte) r got sy er ef
  parent sp link gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc ms :
  let cap:=count old in let base:=AddrAUS.d_sc_io+offset in let top:=bv_unsigned sp in let inner:=top-240 in let H:=top-108 in let q:=inner-128 in
  let sv:=W.gld_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 link in
  let frame:=W.gld_spillAU p H++sv in let a:=address p r er in
  Loop.area D R lo p fd 0 offset old sp ->
  F.pre resv D T L R m st (F.state d sy er) lb lib fk parent sp tp fc lo B ->
  gz_blkA m p -> rw_cells psegsAUS m H [C4 (wz (count got))] -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] ->
  rw_cells psegsAUS m (p+88) [C4 (wz ef)] -> rw_cells psegsAUS m q frame ->
  count got<=cap -> -1<=r -> 0<=er<2^31 ->
  (if r<=?0 then Reads.nonpositive p H base cap inner gp tp f fc m r ms else
        Reads.registers link inner gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc m lo ms) ->
  evtF psegsAUS R (fun last=>exists mx,
     (if reported r er got then diagnostic p H base cap inner gp tp f fc mx er last else
        Reads.registers link inner gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mx lo last) /\
     rw_cells psegsAUS mx (p+76) [C4 (wz (if retry r er then 1 else 0))] /\
     rw_cells psegsAUS mx (p+88) [C4 (wz (if r=?0 then 1 else ef))] /\
     (reported r er got=true -> rw_cells psegsAUS mx q frame) /\
     munch [(a,a+4)] m mx /\ wmono psegsAUS m mx /\ mem_inv psegsAUS mx) ms.
Proof.
  intros cap base top inner H q sv frame a region pre blk have again eof saved used neg err shape.
  destruct region as [from fits app width cursor hstart hend apart fd32 cover fp geo deep hr hs].
  pose proof pre as [(_ & _ & _ & _ & _ & system & _ & _ & floor & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & stack & space).
  change TrampSysStmt2SAU.READ_DEPTH_A with 4144 in deep. change (ATOP+4096<=lo) in floor.
  change (lo<=top-D) in space. pose proof (@ATOP_lo rc).
  assert (mid:W.gld_midAU m R inner lo frame).
  { split;[exact saved|]. split;[exact (proj1 (stk_split _ _ lo q top stack ltac:(unfold inner,q;lia)))|].
    exact (conj valid (conj geo fp)). }
  destruct (Z_lt_ge_dec 0 r) as [positive|not_pos].
  - replace (r<=?0) with false in shape by (symmetry;apply Z.leb_gt;lia).
    replace (r=?0) with false by (symmetry;apply Z.eqb_neq;lia).
    unfold a,address,reported,retry;rewrite (proj2 (Z.ltb_ge r 0) ltac:(lia)). cbn [andb].
    apply evtF_done;exists m;exact (conj shape (conj again (conj eof (conj (fun _=>saved) (conj (munch_refl _ _) (conj (wmono_refl _ _) valid)))))).
  - rewrite (proj2 (Z.leb_le r 0) ltac:(lia)) in shape.
    destruct shape as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->).
    destruct (Z.eq_dec r 0) as [->|failed].
    + unfold a,address,retry,reported;cbn [Z.ltb Z.eqb andb].
      pose proof (rw_cells_merge psegsAUS m q [] (W.gld_spillAU p H) sv saved) as merged.
      eapply evtF_mono;[eapply W.gz_load_read_eof_walkAU;[exact eof|exact blk| |left;unfold inner;lia|exact cover]|].
      * split;[exact merged|exact (proj2 mid)].
      * intros last (mx & returned & eof1 & writes & good & wm). exists mx. split;[do 14 eexists;exact returned|].
        split;[eapply rw_cells_transport;[exact again|exact writes|exact wm|cbn [disjoint_from cells_size csize];intuition lia]|].
        split;[exact eof1|]. split;[discriminate|]. replace (p+88+4) with (p+92) by ring;auto.
    + assert (r= -1) by lia. subst r.
      destruct (Start.facts resv D T L R m st (F.state d sy er) lb lib fk parent sp tp fc lo B pre)
        as (_ & (epos & ebound & ealign & eapp & eshadow & efp & esfp) & _ & _ & errno & _).
      eapply evtF_cut;[eapply W.gz_load_read_fail_walkAU;[exact fp|lia]|]. intros last ->.
      destruct (Z.eq_dec er 11) as [->|other].
      * destruct (Loop.count_shadow resv D T L R st d lb lib fk lo B parent sp tp fc sy 11 m ltac:(change TrampSysStmt2SAU.READ_DEPTH_A with 4144;lia) pre)
          as (hshadow & halign & happ).
        assert (ready:W.gld_again_preAU p E H (count got) 0 m R inner lo sv).
        { unfold W.gld_again_preAU. do 6 (split;[assumption|]). split;[exact have|]. do 5 (split;[assumption|]).
          split;[unfold cap in used;lia|]. split;[exact again|]. split;[exact blk|]. split;[exact mid|].
          split;[left;unfold inner,top;lia|]. split;[left;lia|]. split;[right;unfold H,top;lia|exact cover]. }
        unfold a,address,retry,reported;cbn [Z.ltb Z.eqb andb].
        destruct got as [|x xs].
        -- eapply evtF_mono;[eapply W.gz_load_err_again0_walkAU;exact ready|].
           intros final (b1 & mx & -> & saved1 & again1 & writes & good & _ & wm). exists mx.
           split;[do 14 eexists;reflexivity|]. split;[exact again1|].
           split;[eapply rw_cells_transport;[exact eof|exact writes|exact wm|cbn [disjoint_from cells_size csize];intuition lia]|].
           split;[auto|]. replace (p+76+4) with (p+80) by ring;auto.
        -- eapply evtF_mono;[eapply W.gz_load_err_again_walkAU;[exact ready|cbn;lia]|].
           intros final (mx & returned & again1 & writes & good & wm). exists mx. split;[do 14 eexists;exact returned|].
           split;[exact again1|]. split;[eapply rw_cells_transport;[exact eof|exact writes|exact wm|cbn [disjoint_from cells_size csize];intuition lia]|].
           split;[discriminate|]. replace (p+76+4) with (p+80) by ring;auto.
      * assert (ready:W.gld_err_preAU E er m R inner) by
          (unfold W.gld_err_preAU;repeat first [assumption|split;[assumption|]]).
        unfold a,address,retry,reported;rewrite (proj2 (Z.eqb_neq er 11) other);cbn [Z.ltb Z.eqb andb negb].
        eapply evtF_mono;[eapply W.gz_load_err_other_walkAU;[exact ready|exact other]|].
        intros final (b1 & ->);exists m. split;[do 14 eexists;reflexivity|].
        exact (conj again (conj eof (conj (fun _=>saved) (conj (munch_refl _ _) (conj (wmono_refl _ _) valid))))).
Qed.
End EndRead.
