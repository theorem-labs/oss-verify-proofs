(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Frame Mem Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_proof.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation segs := psegsAUS.
Local Notation wz := (Z_to_bv 64).

Section Area.
  Context {rc:runConstT}.
  Lemma caller F fb : In (B.mkABlock (B.ABFake SAU_DS_FKC) fb 1024) (ac_fk (arm_ctxA F fb)).
  Proof. left;reflexivity. Qed.

  Lemma string R m fb j fe payload pc :
    let mode:=fst (fst (build_mode_siteSU.build_mode_funU fe payload pc)) in
    let base:=fb+8*j in let n:=Z.of_nat (length (mode++[0])) in
    fb mod 64=0 -> (j=96 \/ j=100) -> pc<=fe -> B.ablk fb (fb+1024) ->
    rng R base 16 -> rng R (shadow_of fb+j) 2 ->
    bytes_at segs m (shadow_of fb+j) [Z_to_bv 8 0] ->
    0<base<2^47 /\ fb<=base /\ base+n<=fb+1024 /\ Forall (fun x=>0<x<256) mode /\
      GzOpenSAU.str_shA R m base n n.
  Proof.
    intros mode base n aligned index limit block data shade zero.
    pose proof (SU_A35_proof.bm_fun35 fe payload pc limit) as (_ & size & chars). fold mode in size,chars.
    assert (count:1<=n<=8) by (unfold n;rewrite app_length;cbn;lia).
    pose proof (B.ablk_lin _ _ block) as (low & _ & top & _).
    pose proof (@ATOP_hi rc) as heap_top.
    assert (base_ok:0<base<2^47 /\ fb<=base /\ base+n<=fb+1024).
    { unfold B.AIMG_HI in low. unfold base. intuition lia. }
    assert (sh:shadow_of base=shadow_of fb+j) by (unfold base;rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
    assert (len:nshz base n=1%nat).
    { apply Nat2Z.inj;rewrite nshz_val by lia. cbn. unfold base. Z.div_mod_to_equations;lia. }
    split;[tauto|]. split;[tauto|]. split;[tauto|]. split;[exact chars|].
    split.
    - apply shz0_shz;[lia|lia|]. unfold shz0. rewrite sh,len. exact zero.
    - split.
      + destruct block as [[l h]|[l h]];[left|right];unfold B.KLS,SHB,HIGHMEM_LO in *;unfold base;intuition lia.
      + split;[eapply rng_sub';[exact data|lia]|]. rewrite sh,len. eapply rng_sub';[exact shade|cbn;lia].
  Qed.
End Area.
