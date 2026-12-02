(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapCloseAU GzHeapWriteAU
  GzipRestoreAU GzipCallAstrAU DriverAstrRepAU.
Local Open Scope Z_scope.

Section Gzip.
Context {rc : runConstT}.
Definition restore_law : Prop :=
  ltac:(let T := type of (@GzipRestoreAU.restore rc) in
        let wrapped := eval pattern OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA in T in
        lazymatch wrapped with ?body _ => exact (body DriverAstrRepAU.rep) end).

Lemma restore : restore_law.
Proof.
  intros F FB R R' d d' s s' m m' c LA LBL LBL' i g g' p D fc window n nw sv
    ctx top fake fp len frame locals state invariant slot kind found pointer self in_heap refiled exit_state
    ticks stdout errno mode bound handle kept writes io result_io depth space post.
  pose proof state as (_ & _ & _ & _ & _ & heap & [obj valid] & _).
  pose proof (GzHeapCloseAU.change_rep DriverAstrRepAU.rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA _ _ _ _ _ _ _ _ _ state obj) as old.
  destruct (GzipRestoreAU.restore F FB R R' d d' s s' m m' c LA LBL LBL' i g g' p D fc window n nw sv
    ctx top fake fp len frame locals old invariant slot kind found pointer self in_heap refiled exit_state
    ticks stdout errno mode bound handle kept writes io result_io depth space post) as (fp' & state' & rest).
  split; [exact fp'|]. split; [|exact rest]. apply DriverAstrRepAU.cells. split; [exact state'|].
  eapply SAU_fr_RK.astr_ok_keepSAU; [|exact valid].
  eapply GzipCallAstrAU.keep.
  - unfold GzHeapWriteAU.call_post, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_call_postA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xpostA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_dpostA in post.
    destruct post as ((_ & _ & _ & _ & _ & _ & covered & _) & _). exact covered.
  - intros x inside W. destruct (writes x W) as [[object|(blk & b & listed & _ & mapped & member)]|scratch].
    + destruct self as (b & mapped & address & size).
      eapply (GzipCallAstrAU.blocks_apart _ _ _ _ _ heap x inside).
      exists (to_ablock b). split.
      * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa. apply in_or_app;left. apply in_map. repeat (apply in_or_app;right).
        eapply LibBlkMapA.bmapA_In;eassumption.
      * change (LibBlkMapA.ab3_addr b<=x<LibBlkMapA.ab3_addr b+LibBlkMapA.ab3_size b). lia.
    + eapply (GzipCallAstrAU.blocks_apart _ _ _ _ _ heap x inside).
      exists (to_ablock b). split.
      * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa. apply in_or_app;left. apply in_map. repeat (apply in_or_app;right).
        eapply LibBlkMapA.bmapA_In;eassumption.
      * exact member.
    + assert (AddrAUS.d_sc_astr+40001<=AddrAUS.d_sc_io \/ AddrAUS.d_sc_io+32769<=AddrAUS.d_sc_astr)
        by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]). lia.
Qed.
End Gzip.
