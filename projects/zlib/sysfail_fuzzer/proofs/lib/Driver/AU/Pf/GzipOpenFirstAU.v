(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDescriptorWalkAU GzipOpenAllocateAU GzipOpenStateAU GzipInitHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Alloc := GzipOpenAllocateAU.
Module Desc := GzipDescriptorWalkAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section First.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (AMalloc_iface.AHEAP AI)
  C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).

Definition after n frame site saved (sp : word) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B
  result st' R' ms' : Prop :=
  exists m1, munch [(bv_unsigned sp-frame,bv_unsigned sp)] m m1 /\ wmono psegsAUS m m1
    /\ mem_inv psegsAUS m1 /\ stk psegsAUS m1 lo (bv_unsigned sp-frame) /\ saved m1
    /\ Alloc.outcome n (wz site) (wz (bv_unsigned sp-frame)) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
         L R m1 d lb lbl fk lo B result st' R' ms'.

Lemma state D T L R st d lb lbl fk lo B ra sp gp tp t0 t1 t2 s0 s1 path fd mode a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :
  176 + ABase.AMALLOC_STACK <= D -> 1 <= T -> bv_unsigned path <> 0 -> bv_unsigned mode <> 0 ->
  bv_unsigned s0 <> bv_unsigned sp-176+8 -> GzOpenSAU.gz_open_unwA L m sp s0 ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  ImplA.implMDA R (Alloc.model resv 248 d) st
    (after 248 176 (AddrAUS.f_gz_open+100) (fun m1 => exists bytes, rw_cells psegsAUS m1 (bv_unsigned sp-176)
      (GzipOpenStateAU.saved bytes ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)) sp gp tp s0 s1 s2 fd path mode s6 s7
      (wz SHB) s9 s10 s11 F fc L R m d lb lbl fk lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 path fd mode a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gz_open) fc None m (seg_rom psegsAUS)).
Proof.
  intros depth ticks path_ok mode_ok separate (tr & walk & count & row) entry.
  pose proof (Alloc.entry_frame resv 176 D T L R st d lb lbl fk lo B ra sp tp fc m ltac:(unfold ABase.AMALLOC_STACK in *;lia) entry)
    as (inv & stack & room & top & floor & image & memory & shadow).
  apply GzipInitHeadAU.gziA_implMDA_prefix. apply GzipInitHeadAU.gziA_evtF_sp.
  eapply GzipOpenStateAU.allocate; first [eassumption|idtac].
  intros m1 bytes changed mono inv1 stack1 saved. apply evtF_done. eapply ImplAKit.implMDA_mono.
  - eapply (Alloc.pushed resv 248 176 D T _ _ _ _ _ _ _ _ _ (AddrAUS.f_gz_open+100) ra); first [eassumption|idtac].
    all: first [solve [split; [apply Z.leb_le|apply Z.ltb_lt];reflexivity]
      |solve [split;apply Z.leb_le;reflexivity] |apply Z.leb_le;reflexivity |reflexivity |discriminate|idtac].
    exists tr. split; [apply walk|exact (conj count row)]. intros x above. apply changed. split; [lia|exact I].
  - intros result st' R' ms' done. exists m1.
    exact (conj changed (conj mono (conj inv1 (conj stack1 (conj (ex_intro _ bytes saved) done))))).
Qed.

Lemma descriptor D T L R st d lb lbl fk lo B ra sp gp tp t0 t1 t2 s0 s1 fd mode a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :
  32 + ABase.AMALLOC_STACK <= D -> 1 <= T -> bv_unsigned fd < 2^63 -> bv_unsigned mode <= bv_unsigned sp-32 ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  ImplA.implMDA R (Alloc.model resv 19 d) st
    (after 19 32 (AddrAUS.f_gzdopen+40) (fun m1 => Desc.gzd_frame m1 sp ra s0 s1 s2) sp gp tp mode fd
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 fd mode a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gzdopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros depth ticks nonneg below entry.
  pose proof (Alloc.entry_frame resv 32 D T L R st d lb lbl fk lo B ra sp tp fc m ltac:(unfold ABase.AMALLOC_STACK in *;lia) entry)
    as (inv & stack & room & top & floor & image & memory & shadow).
  apply GzipInitHeadAU.gziA_implMDA_prefix. eapply evtF_mono.
  { eapply Desc.gzd_entry_pos; first [eassumption|lia]. }
  intros ms' (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & m1 & -> & saved &
    stack1 & changed & mono & inv1).
  replace (bv_unsigned sp + -32) with (bv_unsigned sp-32) in * by ring.
  eapply ImplAKit.implMDA_mono.
  - eapply (Alloc.pushed resv 19 32 D T _ _ _ _ _ _ _ _ _ (AddrAUS.f_gzdopen+40) ra); first [eassumption|idtac].
    all: first [solve [split; [apply Z.leb_le|apply Z.ltb_lt];reflexivity]
      |solve [split;apply Z.leb_le;reflexivity] |apply Z.leb_le;reflexivity |reflexivity |discriminate|lia|idtac].
    exists []. split; [apply ABase.uc_stop;lia|]. split; [cbn;lia|].
    destruct entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows & _)].
    apply (ArmStmtSAU.atraces_inA L _ rows). unfold ArmStmtSAU.ATRACES_A. repeat first [left;reflexivity|right].
  - intros result st' R' ms' done. exists m1. exact (conj changed (conj mono (conj inv1 (conj stack1 (conj saved done))))).
Qed.
End First.
