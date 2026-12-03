(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZtHrepU.
Import ListNotations.
Open Scope Z_scope.

 
Definition obuf_blk (HA : Z -> option Z) (key : Z) (o : option (list Z)) : list block :=
  match o with
  | None => []
  | Some l => match HA key with
              | Some p => [(((0%N, 0), 0), p - 16, 16 + Z.of_nat (length l))]
              | None => []
              end
  end.

 
Definition pad_blk : block := (((0%N, 0), 0), 0, 0).

Lemma pay_arena_pad : forall X : list block,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.pay_arena (X ++ [pad_blk; pad_blk; pad_blk; pad_blk]) = X.
Proof.
  intros X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.pay_arena.
  rewrite length_app. cbn [length]. replace (length X + 4 - 4)%nat with (length X) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r.
Qed.

 
Lemma obuf_cells_of0 : forall m HA key o X Y,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtHrepU.obuf_cells0 m HA key o ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.obuf_cells m
    ((X ++ obuf_blk HA key o ++ Y) ++ [pad_blk; pad_blk; pad_blk; pad_blk]) HA key o.
Proof.
  intros m HA key [l|] X Y H; [|exact I].
  destruct H as (p & Hp & RW & B1 & B2 & B3 & BF).
  exists p. split; [exact Hp|]. split; [|auto 10].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.in_lib_arena. rewrite pay_arena_pad.
  exists (((0%N, 0), 0), p - 16, 16 + Z.of_nat (length l)).
  split; [| unfold blk_addr, blk_size; cbn; lia].
  apply in_or_app; right. apply in_or_app; left. cbn. rewrite Hp. left; reflexivity.
Qed.

 
Lemma asm_hrep_head_rep_ex : forall m HA id g,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtHrepU.hrep m HA id g ->
  exists LA', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.head_rep m LA' HA (id, g).
Proof.
  intros m HA id g (Hid & (s & Hs & GC) & OE & ON & OC).
  set (bS := (((0%N, 0), 0), s - 16, 16 + Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.SIZEOF_gz_header) : block).
  set (BE := obuf_blk HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.hkey id 1) (gzh_extra g)).
  set (BN := obuf_blk HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.hkey id 2) (gzh_name g)).
  set (BC := obuf_blk HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.hkey id 3) (gzh_comment g)).
  exists ((bS :: BE ++ BN ++ BC) ++ [pad_blk; pad_blk; pad_blk; pad_blk]).
  split; [exact Hid|]. split.
  - exists s. split; [exact Hs|]. split; [| exact GC].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.in_lib_arena. rewrite pay_arena_pad.
    exists bS. split; [left; reflexivity | unfold bS, blk_addr, blk_size; cbn; lia].
  - split; [| split].
    + exact (obuf_cells_of0 m HA _ _ [bS] (BN ++ BC) OE).
    + exact (obuf_cells_of0 m HA _ _ (bS :: BE) BC ON).
    + assert (EL : bS :: BE ++ BN ++ BC = (bS :: BE ++ BN) ++ BC ++ []).
      { rewrite app_nil_r. cbn [app]. rewrite app_assoc. reflexivity. }
      rewrite EL. exact (obuf_cells_of0 m HA _ _ (bS :: BE ++ BN) [] OC).
Qed.
