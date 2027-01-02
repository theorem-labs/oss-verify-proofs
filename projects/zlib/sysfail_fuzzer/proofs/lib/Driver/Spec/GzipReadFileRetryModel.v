(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzipReadFileEofModel GzReadM ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation count bs := (Z.of_nat (length bs)).

Definition resumed g (bytes:list Z) := GzipReadFileModel.advance (gz_set_again 1 g) (count bytes).

Lemma residual n g sy r bytes next :
  0<n -> SysState.sys_wf sy -> r<0 -> bytes<>[] ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sy 0=(r,bytes,next,SysState.EAGAIN) ->
  0<n-count bytes<n.
Proof.
  intros positive wf failed nonempty trace.
  pose proof (GzipReadFileEofModel.short_result (S (Z.to_nat n)) (gz_fd g) n [] sy 0 r bytes next SysState.EAGAIN
    ltac:(cbn;lia) wf ltac:(lia) trace) as short.
  destruct bytes;[contradiction|]. cbn [length] in short |-*. rewrite Nat2Z.inj_succ in short |-*. lia.
Qed.

Lemma resumed_fields g bytes :
  gz_again (resumed g bytes)=1 /\ gz_pos (resumed g bytes)=SysState.s64 (gz_pos g+count bytes) /\
  gz_eof (resumed g bytes)=gz_eof g /\ gz_avail_in (resumed g bytes)=gz_avail_in g /\
  gz_have (resumed g bytes)=gz_have g /\ gz_skip (resumed g bytes)=gz_skip g /\
  gz_how (resumed g bytes)=gz_how g /\ gz_size (resumed g bytes)=gz_size g.
Proof. repeat split;reflexivity. Qed.

Lemma turn message fail look decomp garb fuel ff n acc g t sc cfg sy e log r bytes next :
  0<n<=32768 -> GzipReadFileModel.direct g n -> SysState.sys_wf sy -> r<0 -> bytes<>[] ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sy 0=(r,bytes,next,SysState.EAGAIN) ->
  GzReadM.gz_read_loop message fail look decomp (ZHooksS.hooksS garb) (S fuel) ff n acc g
    (ZHooksS.mkGS t sc cfg sy e log) =
  GzReadM.gz_read_loop message fail look decomp (ZHooksS.hooksS garb) fuel ff (n-count bytes)
    (acc++bytes) (resumed g bytes) (ZHooksS.mkGS t sc cfg next SysState.EAGAIN log).
Proof.
  intros width (skip & empty & pending & how & large) wf failed nonempty trace.
  pose proof (residual n g sy r bytes next ltac:(lia) wf failed nonempty trace) as smaller.
  pose proof (GzLoadKitP.gz_load_m_run_again message fail garb g n t sc cfg sy e log r bytes next SysState.EAGAIN
    trace failed eq_refl nonempty) as load.
  assert (can_read:((negb (gz_eof g=?0)) && (gz_avail_in g=?0))%bool=false).
  { destruct pending as [eof|avail];[now rewrite eof,Z.eqb_refl|rewrite (proj2 (Z.eqb_neq _ _) avail);apply Bool.andb_false_r]. }
  cbn [GzReadM.gz_read_loop].
  rewrite empty,Z.eqb_refl,can_read,how,(Z.min_l n 4294967295 ltac:(lia)).
  change (COPY =? LOOK) with false. rewrite (proj2 (Z.ltb_ge _ _) large),Z.eqb_refl.
  cbn [negb orb andb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  unfold ZIface.sbind. rewrite load. cbn [Prog.mbind fst snd app].
  rewrite (proj2 (Z.eqb_neq (n-count bytes) 0) ltac:(lia)). reflexivity.
Qed.

Definition returned n (bytes:list Z) h :=
  (bytes,if (negb (n-count bytes=?0) && negb (gz_eof h=?0))%bool then gz_set_past 1 h else h).

Definition finish {S:Type} n (out:list Z*gzst) : ZIface.SM S (list Z*gzst) :=
  let '(bytes,h):=out in ZIface.sret (returned n bytes h).

Theorem read message fail look decomp garb fuel sf ff n g t sc cfg sy e log r bytes next :
  0<n<=32768 -> GzipReadFileModel.direct g n -> SysState.sys_wf sy -> r<0 -> bytes<>[] ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sy 0=(r,bytes,next,SysState.EAGAIN) ->
  GzReadM.gz_read_m message fail look decomp (ZHooksS.hooksS garb) (S fuel) sf ff n g
    (ZHooksS.mkGS t sc cfg sy e log) =
  ZIface.sbind (GzReadM.gz_read_loop message fail look decomp (ZHooksS.hooksS garb) fuel ff
    (n-count bytes) bytes (resumed g bytes)) (finish n)
    (ZHooksS.mkGS t sc cfg next SysState.EAGAIN log).
Proof.
  intros width direct wf failed nonempty trace. pose proof (proj1 direct) as skip.
  unfold GzReadM.gz_read_m. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),skip,Z.eqb_refl.
  cbn [ZIface.sret ZIface.sbind Prog.mbind fst snd]. change (0 =? -1) with false.
  unfold ZIface.sbind. rewrite (turn message fail look decomp garb fuel ff n [] g t sc cfg sy e log r bytes next
    width direct wf failed nonempty trace). reflexivity.
Qed.
