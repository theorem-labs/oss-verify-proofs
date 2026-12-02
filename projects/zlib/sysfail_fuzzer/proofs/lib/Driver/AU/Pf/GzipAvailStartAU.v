(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipAvailOuterAU
  GzipAvailPrepareAU GzipRuntimePinAU GzRdOpsNrLeafPfAU WriterDirectAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module N:=GzRdOpsNrLeafPfAU. Module F:=GzipAvailFrameAU.
Module P:=GzipAvailPrepareAU. Module O:=GzipAvailOuterAU.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation mem:=(word->option byte).
Definition E:=errno_addr (wz C.gzc_RATPA).
Definition platform R m : Prop :=
  0<E /\ E+4<=AddrAUS.img_hi /\ E mod 4=0 /\ amem_rng E 4 /\ shz psegsAUS m E 4 /\ rng R E 4 /\ rng R (shadow_of E) 1.
Section Frames.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma facts D T L R m st d lb lib fk ra sp tp fc lo B :
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  (forall frame top,0<=frame -> bv_unsigned sp-D<=top-frame -> top<=bv_unsigned sp -> top mod 16=0 ->
      N.nrl_geoA frame top lo /\ N.nrl_fpA R frame top) /\
  platform R m /\ tp=wz C.gzc_RATPA /\ shbase_ok psegsAUS m /\
  rw_cells psegsAUS m E [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))] /\
  (forall x,lo<=x -> x+8<=bv_unsigned sp -> rng R x 4 /\ rng R (shadow_of x) 1).
Proof.
  intros [(_ & _ & _ & _ & bound & sys & saved & _ & bottom & _ & rt & global & _ & _ & cover & errno)
    (thread & aligned & _ & _ & topbound & _ & _ & _ & _ & _ & _ & ceiling & _)].
  destruct cover as (data & shadow & img & imgsh).
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & depth).
  change (ATOP+4096<=lo) in bottom. pose proof (@ATOP_lo rc). pose proof C.gzc_errno_placeA as (base & end_ & align).
  split.
  - intros frame top nf base' end' align'. split.
    + unfold N.nrl_geoA,HIGHMEM_LO. assert (AddrAUS.img_hi<2147450880) by (apply Z.ltb_lt;reflexivity);intuition lia.
    + split;[exact img|eapply rng_sub;[exact data|lia|lia]].
  - rewrite thread in saved,errno. split.
    + unfold platform. split;[apply Z.ltb_lt;reflexivity|]. split;[exact end_|]. split;[exact align|].
      split;[left;split;apply Z.leb_le;reflexivity|]. split;[exact (C.gzc_errno_shzA _ global)|]. split;[exact errno|].
      eapply rng_sub;[exact imgsh|apply Z.leb_le;reflexivity|apply Z.leb_le;reflexivity].
    + split;[exact thread|]. split;[exact (C.gzc_rt_shbase_lawA _ rt)|]. split;[exact (proj1 saved)|].
      intros x left right. split;[eapply rng_sub;[exact data|lia|lia]|]. eapply rng_sub;[exact shadow| |].
      all:unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia.
Qed.

Lemma after_retry D T L R m mf st d lb lib fk ra sp tp fc lo B low table p g bi obj self nin bytes er :
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp -> lo<=low ->
  P.blocks table lib p g bi obj self -> count bytes<=ab3_size obj -> P.fields m p g nin (ab3_addr obj) ->
  rw_cells psegsAUS m (ab3_addr obj) [CB (length bytes) bytes] ->
  shz psegsAUS m (ab3_addr obj) (count bytes) -> amem_rng (ab3_addr obj) (count bytes) ->
  munch [(low,bv_unsigned sp);(p+76,p+80);TrampSysStmt.errno_ivl tp] m mf ->
  wmono psegsAUS m mf -> mem_inv psegsAUS mf -> rw_cells psegsAUS mf (p+76) [C4 (wz 0)] ->
  rw_cells psegsAUS mf (C.gzc_errno_addrA tp) [C4 (wz er)] ->
  F.pre resv D T L R mf st (F.state d (DslZlibS.zt_sys (DState.d_t d)) er) lb lib fk ra sp tp fc lo B /\
  weak mf tp /\ (strong m tp->strong mf tp) /\ P.fields mf p (gz_set_again 0 g) nin (ab3_addr obj) /\
  rw_cells psegsAUS mf (ab3_addr obj) [CB (length bytes) bytes] /\ shz psegsAUS mf (ab3_addr obj) (count bytes).
Proof.
  intros deep call pin lowbound region fits fields data clean app mu wm valid zero errno.
  destruct region as [listed above below _ selfmem selfaddr selfsize start end_ apart _].
  pose proof call as [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) (thread & _)]. change (ATOP+4096<=lo) in floor.
  pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  assert (fixed:0<AddrAUS.img_hi /\ E+4<=AddrAUS.img_hi /\ E+4<=SHB)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  destruct (O.heap_store resv D T L R st d lb lib fk lo B ra sp tp fc m mf low (p+76) 4 self er
     deep call pin lowbound selfmem ltac:(lia) ltac:(lia) ltac:(lia) ltac:(replace (p+76+4) with (p+80) by ring;exact mu) wm valid errno) as (after & pin' & keep).
  split;[exact after|]. split;[exact pin'|]. split;[exact keep|].
  assert (off:forall y,SHB<=y<HIGHMEM_LO -> outside [(low,bv_unsigned sp);(p+76,p+80);TrampSysStmt.errno_ivl tp] y).
  { destruct fields as [[_ [_ hregion]] _ _ _ _ _ _ _]. intros y band. unfold TrampSysStmt.errno_ivl;rewrite thread.
    unfold E in fixed;cbn [outside];unfold amem_rng,SHB,HIGHMEM_LO in *;intuition lia. }
  assert (field:forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 -> (a+Z.of_nat (cells_size cs)<=p+76 \/ p+80<=a) ->
      rw_cells psegsAUS m a cs -> rw_cells psegsAUS mf a cs).
  { intros a cs left right away old. eapply rw_cells_transport;[exact old|exact mu|exact wm|].
    unfold TrampSysStmt.errno_ivl,E in *;rewrite thread;cbn [disjoint_from];intuition lia. }
  destruct fields as [handle fd capacity buf retry eof next avail]. split.
  - constructor;[eapply gz_blkA_munch;[lia|exact off|exact handle|exact mu]| | | |exact zero| | |].
    all:eapply field;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|eassumption].
  - split.
    + eapply rw_cells_transport;[exact data|exact mu|exact wm|]. unfold TrampSysStmt.errno_ivl,E in *.
      rewrite thread;cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r;intuition lia.
    + eapply GzLeafStateAU.shz_agreeA;[lia|exact clean| |].
      all:try (intros x bounds);apply mu;rewrite wa_unsigned;try apply off;
        match goal with |- context [shadow_of ?y]=>pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 y ltac:(lia)) end;
        unfold SHB,HIGHMEM_LO in *;intuition lia.
Qed.
End Frames.
