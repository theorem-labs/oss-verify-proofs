(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipStackCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image := psegsAUS.
Local Notation bytes := GzStateP.zbytes.
Local Lemma rebytes : forall (m : word -> option byte) A cs cs', rw_cells psegsAUS m A cs -> cells_wf cs' ->
  cells_bytes cs' = cells_bytes cs -> rw_cells psegsAUS m A cs'.
Proof.
  intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

Definition cells m base data q count :=
  exists left right, rw_cells image m base
    [CB (Z.to_nat q) left; CB (Z.to_nat count) (bytes (gz_slice data q (q+count)));
     CB (length data-Z.to_nat (q+count)) right].

Lemma surround m base data q count : 0<=q -> 0<=count -> q+count<=Z.of_nat (length data) ->
  stk image m base (base+Z.of_nat (length data)) ->
  rw_cells image m (base+q) [CB (Z.to_nat count) (bytes (gz_slice data q (q+count)))] ->
  cells m base data q count.
Proof.
  intros q0 c0 room stack live.
  destruct (GzipStackCells.range_bytes image m _ _ base (Z.to_nat q) stack ltac:(lia) ltac:(lia)) as [l prefix].
  destruct (GzipStackCells.range_bytes image m _ _ (base+q+count) (length data-Z.to_nat(q+count)) stack ltac:(lia) ltac:(lia)) as [h suffix].
  exists l,h. change (rw_cells image m base ([CB (Z.to_nat q) l]++[CB (Z.to_nat count) (bytes (gz_slice data q (q+count)));CB (length data-Z.to_nat(q+count)) h])).
  apply Startup_kit.rw_cells_app;split;[exact prefix|].
  cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia.
  change (rw_cells image m (base+q) ([CB (Z.to_nat count) (bytes (gz_slice data q (q+count)))]++[CB (length data-Z.to_nat(q+count)) h])).
  apply Startup_kit.rw_cells_app;split;[exact live|]. cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia. exact suffix.
Qed.

Lemma restore m mf base table b data s q av r out :
  GzStateAU.buf_okA m table (Some(b,data)) base q (q+av) ->
  AddrAUS.img_hi<=base -> wmono image m mf -> 0<=q -> 0<=av -> 0<=r -> r=Z.of_nat(length out) ->
  (forall a,base+q<=a<base+q+av -> mf (wa a)=m (wa a)) ->
  length s=length data -> gz_slice s q (q+av)=gz_slice data q (q+av) ->
  GzStateAU.blk_shA mf base (Z.of_nat(length data)) ->
  GzStateAU.buf_okA mf table (Some(b,s)) base q (q+av) /\
  (q+av+r<=Z.of_nat (length data) -> gz_slice s q (q+av+r)=gz_slice data q (q+av)++firstn (Z.to_nat r) out ->
   rw_cells image mf (base+q+av) [CB (Z.to_nat r) (F_fmt_fp_lib.zb (firstn (Z.to_nat r) out))] ->
   cells mf base s q (av+r)).
Proof.
  intros (block & bounds & room & (l & h & original) & _) heap mono q0 av0 r0 amount agree length_s slice shadow.
  replace (q+av-q) with av in original by lia.
  pose proof (stk_of_rw_cells image m _ _ original) as stack. cbn [cells_size csize] in stack.
  replace (Z.to_nat q+(Z.to_nat av+(length data-Z.to_nat(q+av)+0)))%nat with (length data) in stack by lia.
  pose proof (A_dkitF.stk_wmonoA m mf _ _ stack heap mono) as space.
  change (rw_cells image m base ([CB (Z.to_nat q) l]++[CB (Z.to_nat av) (bytes (gz_slice data q (q+av)));CB (length data-Z.to_nat(q+av)) h])) in original.
  apply Startup_kit.rw_cells_app in original as [_ remain]. cbn [cells_size csize] in remain;rewrite Nat.add_0_r,Z2Nat.id in remain by lia.
  change (rw_cells image m (base+q) ([CB (Z.to_nat av) (bytes (gz_slice data q (q+av)))]++[CB (length data-Z.to_nat(q+av)) h])) in remain.
  apply Startup_kit.rw_cells_app in remain as [prior _].
  assert (live:rw_cells image mf (base+q) [CB (Z.to_nat av) (bytes (gz_slice data q (q+av)))]).
  { eapply GzStateP.rw_cells_agree;[exact prior|exact mono|]. intros a in_cell;apply agree.
    cbn [cells_size csize] in in_cell;rewrite Nat.add_0_r,Z2Nat.id in in_cell by lia;exact in_cell. }
  split.
  - split;[now rewrite length_s|]. split;[exact bounds|]. split;[now rewrite length_s|]. split;[|now rewrite length_s].
    replace (q+av-q) with av by lia. apply surround;[exact q0|exact av0|now rewrite length_s|now rewrite length_s|now rewrite slice].
  - intros limit extend written. apply surround;[exact q0|lia|rewrite length_s;lia|now rewrite length_s|].
    replace (q+(av+r)) with (q+av+r) by lia;rewrite extend.
    set (x:=bytes (gz_slice data q (q+av))) in *. set (y:=F_fmt_fp_lib.zb (firstn (Z.to_nat r) out)) in *.
    assert (pair:rw_cells image mf (base+q) ([CB (Z.to_nat av) x]++[CB (Z.to_nat r) y])).
    { apply Startup_kit.rw_cells_app;split;[exact live|]. cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;exact written. }
    refine (rebytes mf _ _ _ pair _ _).
    + cbn [cells_wf cell_wf]. split;[|exact I]. unfold bytes;rewrite map_app,length_app.
      change (length x + length y = Z.to_nat (av+r))%nat.
      pose proof (proj1 (proj1 (proj1 live))); pose proof (proj1 (proj1 (proj1 written))).
      change (length x=Z.to_nat av) in H;change (length y=Z.to_nat r) in H0;lia.
    + cbn [app cells_bytes cbytes];unfold bytes,x,y,F_fmt_fp_lib.zb;rewrite map_app,!app_nil_r;reflexivity.
Qed.
