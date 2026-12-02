(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState ZHooksS GzReadM
  GzipReadFileModel GzipReadFileEofModel GzipReadFileRetryModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzReadCopyDP.
Import ListNotations. Local Open Scope Z_scope.
Module File := GzipReadFileModel.
Module Retry := GzipReadFileRetryModel.
#[local] Abbreviation count bs := (Z.of_nat (length bs)).
#[local] Abbreviation ghost := ZHooksS.mkGS.

Definition load g n sy := GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sy 0.
Definition ready g r := let clear:=gz_set_again 0 g in if r=?0 then gz_set_eof 1 clear else clear.
Definition advanced g r (bytes:list Z) := File.advance (ready g r) (count bytes).
Definition returned g r bytes := let h:=advanced g r bytes in if r=?0 then gz_set_past 1 h else h.

 
Definition selected {ptr obj:Type} g n (d:DState.dstate ptr DslZlibS.zt obj) : Prop :=
  let '(r1,b1,sy1,e1):=load g n (DslZlibS.zt_sys (DState.d_t d)) in
  let k:=n-count b1 in
  let '(r2,_,_,_):=load g k sy1 in
  ((r1<?0) && (e1=?SysState.EAGAIN) && negb (length b1=?0)%nat && (2*gz_size g<=?k) &&
    (0<=?r2) && (negb (r2=?0) || (gz_avail_in g=?0)))%bool=true.

Lemma selected_dec {ptr obj:Type} g n (d:DState.dstate ptr DslZlibS.zt obj) : {selected g n d}+{~selected g n d}.
Proof.
  unfold selected. destruct (load g n _) as [[[r1 b1] sy1] e1].
  destruct (load g (n-count b1) sy1) as [[[r2 b2] sy2] e2]. apply Bool.bool_dec.
Qed.

Lemma selected_runs {ptr obj:Type} g n (d:DState.dstate ptr DslZlibS.zt obj) r1 b1 sy1 e1 r2 b2 sy2 e2 :
  load g n (DslZlibS.zt_sys (DState.d_t d))=(r1,b1,sy1,e1) ->
  load g (n-count b1) sy1=(r2,b2,sy2,e2) ->
  selected g n d <-> r1<0 /\ e1=SysState.EAGAIN /\ b1<>[] /\
    2*gz_size g<=n-count b1 /\ 0<=r2 /\ (r2=0 -> gz_avail_in g=0).
Proof.
  intros first second. unfold selected. rewrite first,second.
  rewrite !Bool.andb_true_iff,Bool.orb_true_iff,!Bool.negb_true_iff,Nat.eqb_neq,Z.eqb_neq,!Z.eqb_eq,Z.ltb_lt,!Z.leb_le.
  destruct b1, (Z.eq_dec r2 0);cbn [length];intuition discriminate.
Qed.

Lemma copy_turn message fail look decomp garb fuel ff n acc g :
  0<n<=32768 -> File.direct g n ->
  GzReadM.gz_read_loop message fail look decomp (ZHooksS.hooksS garb) (S fuel) ff n acc g =
  ZIface.sbind (GzReadM.gz_load_m message fail (ZHooksS.hooksS garb) g n)
    (fun out=>let '(rc,bytes,h):=out in let k:=count bytes in let moved:=File.advance h k in
      if ((n-k=?0) || (rc=? -1))%bool then ZIface.sret (acc++bytes,moved) else
        GzReadM.gz_read_loop message fail look decomp (ZHooksS.hooksS garb) fuel ff (n-k) (acc++bytes) moved).
Proof.
  intros width (skip & empty & pending & how & large).
  assert (can_read:((negb (gz_eof g=?0)) && (gz_avail_in g=?0))%bool=false).
  { destruct pending as [eof|input];[now rewrite eof,Z.eqb_refl|rewrite (proj2 (Z.eqb_neq _ _) input);apply Bool.andb_false_r]. }
  cbn [GzReadM.gz_read_loop]. rewrite empty,Z.eqb_refl,can_read,how,(Z.min_l n 4294967295 ltac:(lia)).
  change (COPY =? LOOK) with false. rewrite (proj2 (Z.ltb_ge _ _) large),Z.eqb_refl.
  reflexivity.
Qed.

Lemma eof_loop message fail look decomp garb fuel ff n acc g gs :
  gz_have g=0 -> gz_eof g=1 -> gz_avail_in g=0 -> gz_how g=COPY ->
  GzReadM.gz_read_loop message fail look decomp (ZHooksS.hooksS garb) fuel ff n acc g gs=Prog.MRet ((acc,g),gs).
Proof. intros empty eof avail how. destruct fuel;[reflexivity|]. cbn [GzReadM.gz_read_loop]. rewrite empty,eof,avail,how;reflexivity. Qed.

Lemma load_wf g n sy r bytes next err :
  0<n -> SysState.sys_wf sy -> load g n sy=(r,bytes,next,err) -> SysState.sys_wf next.
Proof.
  intros pos wf trace. destruct (GzReadCopyDP.load_run_keep (S (Z.to_nat n)) (gz_fd g) n [] sy 0 r bytes next err
    trace ltac:(cbn;lia)) as (_ & _ & keeps). exact (keeps wf).
Qed.

Lemma last_size g n sy r bytes next err :
  0<n -> SysState.sys_wf sy -> 0<=r -> load g n sy=(r,bytes,next,err) ->
  if r=?0 then count bytes<n else count bytes=n.
Proof.
  intros pos wf nonnegative trace. destruct (Z.eqb_spec r 0) as [->|positive].
  - exact (GzipReadFileEofModel.short_length (S (Z.to_nat n)) (gz_fd g) n [] sy 0 bytes next err ltac:(cbn;lia) wf trace).
  - exact (File.full_length (S (Z.to_nat n)) (gz_fd g) n [] sy 0 r bytes next err ltac:(cbn;lia) wf ltac:(lia) trace).
Qed.

Lemma last_turn message fail look decomp garb fuel ff n acc g t sc cfg sy e log r bytes next err :
  0<n<=32768 -> File.direct g n -> (r=0 -> gz_avail_in g=0) -> 0<=r ->
  (if r=?0 then count bytes<n else count bytes=n) -> load g n sy=(r,bytes,next,err) ->
  GzReadM.gz_read_loop message fail look decomp (ZHooksS.hooksS garb) (S fuel) ff n acc g (ghost t sc cfg sy e log) =
    Prog.MRet ((acc++bytes,advanced g r bytes),ghost t sc cfg next err log).
Proof.
  intros width direct avail nonnegative size trace.
  assert (loaded:GzReadM.gz_load_m message fail (ZHooksS.hooksS garb) g n (ghost t sc cfg sy e log)=
    Prog.MRet ((0,bytes,ready g r),ghost t sc cfg next err log)).
  { unfold ready. destruct (Z.eqb_spec r 0) as [zero|positive].
    - exact (GzLoadKitP.gz_load_m_run_eof message fail garb g n t sc cfg sy e log r bytes next err trace zero).
    - exact (GzLoadKitP.gz_load_m_run_ok message fail garb g n t sc cfg sy e log r bytes next err trace ltac:(lia)). }
  rewrite (copy_turn message fail look decomp garb fuel ff n acc g width direct).
  unfold ZIface.sbind. rewrite loaded. cbn [Prog.mbind fst snd].
  fold (advanced g r bytes).
  destruct (Z.eqb_spec r 0) as [->|positive].
  - rewrite (proj2 (Z.eqb_neq (n-count bytes) 0) ltac:(lia)). change (0 =? -1) with false. cbn [orb].
    apply eof_loop;[exact (proj1 (proj2 direct))|reflexivity|exact (avail eq_refl)|exact (proj1 (proj2 (proj2 (proj2 direct))))].
  - rewrite size,Z.sub_diag,Z.eqb_refl. reflexivity.
Qed.

Theorem read message fail look decomp garb fuel sf ff n g t sc cfg sy e log r1 b1 sy1 r2 b2 sy2 e2 :
  let k:=n-count b1 in let h:=Retry.resumed g b1 in
  (2<=fuel)%nat -> 0<n<=32768 -> File.direct g n -> SysState.sys_wf sy -> r1<0 -> b1<>[] ->
  load g n sy=(r1,b1,sy1,SysState.EAGAIN) -> 2*gz_size g<=k -> 0<=r2 -> (r2=0 -> gz_avail_in g=0) ->
  load g k sy1=(r2,b2,sy2,e2) ->
  GzReadM.gz_read_m message fail look decomp (ZHooksS.hooksS garb) fuel sf ff n g (ghost t sc cfg sy e log) =
  Prog.MRet ((b1++b2,returned h r2 b2),ghost t sc cfg sy2 e2 log).
Proof.
  intros k h enough width direct wf failed nonempty first large nonnegative avail second.
  destruct fuel as [|[|fuel]];[lia|lia|].
  rewrite (Retry.read message fail look decomp garb (S fuel) sf ff n g t sc cfg sy e log r1 b1 sy1
    width direct wf failed nonempty first). fold k h.
  pose proof (Retry.residual n g sy r1 b1 sy1 ltac:(lia) wf failed nonempty first) as smaller. fold k in smaller.
  pose proof (load_wf g n sy r1 b1 sy1 SysState.EAGAIN ltac:(lia) wf first) as wf1.
  assert (direct2:File.direct h k) by (unfold File.direct in *;unfold h;cbn;tauto).
  pose proof (last_size g k sy1 r2 b2 sy2 e2 ltac:(lia) wf1 nonnegative second) as size.
  unfold ZIface.sbind. rewrite (last_turn message fail look decomp garb fuel ff k b1 h t sc cfg sy1 SysState.EAGAIN log r2 b2 sy2 e2
    ltac:(lia) direct2 avail nonnegative size second).
  cbn [Prog.mbind Retry.finish fst snd]. unfold Retry.returned,returned. rewrite length_app,Nat2Z.inj_add.
  destruct (Z.eqb_spec r2 0) as [->|positive].
  - change (gz_eof (advanced h 0 b2)) with 1. rewrite (proj2 (Z.eqb_neq (n-(count b1+count b2)) 0) ltac:(unfold k in size;lia)). reflexivity.
  - rewrite (proj2 (Z.eqb_eq (n-(count b1+count b2)) 0) ltac:(unfold k in size;lia)). reflexivity.
Qed.
