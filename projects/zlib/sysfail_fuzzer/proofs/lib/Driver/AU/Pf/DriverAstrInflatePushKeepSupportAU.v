(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushKeepTrackerA InflatePushKeepA
  DriverAstrStreamLawsAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Import ListNotations. Local Open Scope Z_scope.
Module T := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepTrackerA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepA.
Module Static := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KeepDefsSAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Definition filed {rc:runConstT} pv m d ps la lbl := exists ha,
  DriverAstrStreamLawsAU.fixed ha m d ps la lbl /\ T.tracks pv d ps la ha.
Definition pending {rc:runConstT} pv bytes q m d ps la lbl := exists ha,
  DriverAstrStreamLawsAU.fixed ha m d ps la lbl /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA la q (zlength bytes) /\
  bytes_at psegsAUS m q (to_bytes bytes) /\ (forall a,q<=a<q+zlength bytes -> ~T.Tables.tfpA (d_t d) la ha a) /\
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferPendingAU.distinct d ps q /\ T.tracks pv d ps la ha.

Lemma opened {rc:runConstT} pv F R d s m c : MemInvAc (filed pv) HP AI F R d s m c ->
  MemInvAc (T.filed pv) HP AI F R d s m c /\ Static.astr_okSAU m.
Proof.
  intros (la & lbl & err & cells & rel & wf & chain & scratch & heap & (ha & [lib valid] & track) & rest).
  split;[|exact valid]. exists la,lbl,err. do 6 (split;[assumption|]);split;[|exact rest]. now exists ha.
Qed.

Lemma clear_string {rc:runConstT} R m pv : K.Access.ready R m pv -> mem_inv psegsAUS m -> Static.astr_okSAU m ->
  Static.astr_okSAU (K.cleared pv m).
Proof.
  intros (region & _ & _ & (ni & ai & no & ao & inw & inc & outw & outc) & _) memory.
  assert (writable:Forall (K.Frame.writable m) (K.Frame.cursor_fields pv 0 0 0 0)).
  { unfold K.Frame.cursor_fields. repeat (constructor;[split;[exact I|first [exact (proj2 inw)|exact (proj2 inc)|exact (proj2 outw)|exact (proj2 outc)]]|]).
    constructor. }
  destruct (K.Frame.execute _ _ writable memory) as [trace _].
  destruct (K.Frame.four_stores _ _ _ _ _ _ _ _ (Permutation.Permutation_refl _) trace) as (changed & mono & _).
  pose proof (Heap.ablk_lin _ _ region) as [high _].
  change (AddrAUS.img_hi<=pv) in high.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_fr_RK.astr_ok_keepSAU.
  intros a cell. change (AddrAUS.d_sc_astr<=a<AddrAUS.d_sc_astr+40001) in cell.
  assert (0<=AddrAUS.d_sc_astr /\ AddrAUS.d_sc_astr+40001<=AddrAUS.img_hi /\ AddrAUS.img_hi<2^64)
    by (repeat split;apply Zle_bool_imp_le||apply Z.ltb_lt;vm_compute;reflexivity).
  split;[|apply mono]. apply changed;rewrite Mem.wa_unsigned by lia;cbn [K.Frame.writes outside];intuition lia.
Qed.
