(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Tac Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailRefillAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module J:=GzipAvailRefillAU. Module F:=GzipAvailFrameAU.
Module K:=GzipAvailFinishAU. Module X:=GzipAvailEffectAU. Module I:=GzipAvailInputAU. Module P:=GzipAvailPrepareAU.
Local Notation mem:=(word->option byte). Local Notation wz:=(Z_to_bv 64).

Definition cursor p a := p+160<=a<p+172.
Definition cursor_bytes p (m before:mem) := forall a,cursor p a -> m (wa a)=before (wa a).
Lemma cursor_local p:local_to psegsAUS (cursor p) (cursor_bytes p).
Proof. intros m mf before agree held a inside. rewrite (proj1 (agree a inside));exact (held a inside). Qed.

Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma cursor_apart D T L R m st d lb lib fk ra sp tp fc lo B table p g bi obj self:
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> P.blocks table lib p g bi obj self -> gz_size g<=ab3_size obj ->
  forall a,cursor p a -> 0<=a<2^64 /\ outside (X.writes (bv_unsigned sp-D) (bv_unsigned sp) p (ab3_addr obj) (gz_size g) tp) a.
Proof.
  intros [(_ & _ & _ & _ & _ & sys & _ & _ & low & _) (thread & _)] region size a inside.
  destruct region as [_ above end_ _ _ addr cap begin limit apart _]. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
  change (ATOP+4096<=lo) in low;pose proof (@ATOP_hi rc). unfold cursor in inside.
  assert (fixed:0<AddrAUS.img_hi /\ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
    errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi) by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  split;[lia|]. unfold X.writes,K.stores,F.writes,TrampSysStmt.errno_ivl;rewrite thread;cbn [outside app fst snd];intuition lia.
Qed.

Theorem preserve_flag {Ghost:Type} (again:bool) D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc r got sy er
    (start:machine_state) (area:Z->Prop) (assertion:mem->Ghost->Prop) (ghost:Ghost):
  let table:=bmapA (DState.d_blocks d) lib in
  let post:=J.outcome_flag again D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc r got sy er in
  ms_mem start=m -> local_to psegsAUS area assertion ->
  (forall bi ii obj self nin off bs, I.input m table p g bi ii obj nin off bs -> P.blocks table lib p g bi obj self ->
     forall a,area a -> 0<=a<2^64 /\ outside (X.writes (bv_unsigned sp-D) (bv_unsigned sp) p (ab3_addr obj) (gz_size g) tp) a) ->
  assertion m ghost -> forall last,post last -> assertion (ms_mem last) ghost.
Proof.
  intros table post entry local apart held last reached.
  eapply (spatial_frame psegsAUS area assertion post start ghost local);[|exact reached|now rewrite entry].
  intros final (_ & _ & _ & _ & bi & ii & obj & self & nin & off & bs & input & blocks & _ & _ & _ & _ & _ & writes & mono).
  rewrite entry. apply (munch_agrees psegsAUS _ _ _ _ (apart _ _ _ _ _ _ _ input blocks) writes mono).
Qed.
Theorem preserve {Ghost:Type} D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc r got sy er
    (start:machine_state) (area:Z->Prop) (assertion:mem->Ghost->Prop) (ghost:Ghost):
  let table:=bmapA (DState.d_blocks d) lib in
  let post:=J.outcome D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc r got sy er in
  ms_mem start=m -> local_to psegsAUS area assertion ->
  (forall bi ii obj self nin off bs, I.input m table p g bi ii obj nin off bs -> P.blocks table lib p g bi obj self ->
     forall a,area a -> 0<=a<2^64 /\ outside (X.writes (bv_unsigned sp-D) (bv_unsigned sp) p (ab3_addr obj) (gz_size g) tp) a) ->
  assertion m ghost -> forall last,post last -> assertion (ms_mem last) ghost.
Proof. apply (preserve_flag false). Qed.
End Caller.
