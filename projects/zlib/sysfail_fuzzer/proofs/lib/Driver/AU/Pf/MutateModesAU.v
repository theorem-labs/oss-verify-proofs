(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU MutateGrantedAU MutateCopiedAU
  MutateReturnFrameAU MutateCopySlotAU MutateCopyWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateAllocationModel.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Modes.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition remaining := forall F FB sv R d0 dy s m0 mz m c bit mode bs n off len mask raw Rz tab p A la lb er
      x5 x6 x7 x12 x14 x15 x16 x17 x28 x29 x30 x31 fr fc,
  let k:=MutateAllocationModel.requested mode off n in
  let bytes:=firstn (Z.to_nat k) bs in
  let dz:=FilingModel.grant dy p (16+k) in
  MutateGrantedAU.state resv F FB sv R d0 dy s m0 mz c bit mode bs n off len mask raw Rz tab p A la lb er ->
  MutateCopiedAU.restored F FB Rz dy s m0 m c p A k la lb er tab ->
  MutateReturnFrameAU.locals F FB sv m bit mode n ->
  rw_cells psegsAUS m (ac_s1 F+40) [C8 (wz (A+16))] ->
  rw_cells psegsAUS m (A+16) [CB (Z.to_nat k) (to_bytes bytes)] -> frm0 fc ->
  implMDA Rz (MutateGrantedAU.tree resv bit mode bs n off len mask dz) s (MutateAllocationAU.final F FB R d0 m0 sv)
    (MS (mkR (wz MutateCopyWalkAU.copy_return) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz (ac_sp F)) (wz (ac_s1 F))
       (wz 2) (wz (Z.of_N mode)) x12 (wz (len mod n)) x14 x15 x16 x17 (wz FB) (wz (shadow_of FB)) (wz FB)
       (wz (raw mod 255+1)) (wz (A+16)) (wz (off mod n)) (wz k) (wz (len mod n+1)) (wz SHB) (wz (off mod n)) x28 x29 x30 x31)
     fr (wz (if Z.of_N mode=?2 then MutateCopyWalkAU.fill_entry else if Z.of_N mode=?0 then MutateCopyWalkAU.flip_entry else MutateCopyWalkAU.restore_vm))
     fc None m (seg_rom psegsAUS)).
Theorem through : remaining -> MutateCopiedAU.remaining resv.
Proof.
  intros next F FB sv R d0 dy s m0 mz mx c bit mode bs n off len mask pv raw Rz tab p A la lb er fr fc ms dz
    _ granted saved round moved opened restored returned.
  unfold MutateCopiedAU.moved in moved. subst mx.
  set (k:=MutateAllocationModel.requested mode off n) in *.
  set (bytes:=firstn (Z.to_nat k) bs) in *.
  destruct returned as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & my & -> & writes & mono & mi & copied & shadow & stack).
  cbn [ms_mem MS] in restored.
  pose proof granted as (base & facts & raw_bound & mask_value & amount & eqlen & fp & growth & valid & budget & _ & _ & frm & _).
  pose proof base as (ctx & _). pose proof ctx as (ok & top & block & _).
  pose proof ok as (_ & low & depth & _ & _ & _ & _ & arena_top & _).
  pose proof facts as (_ & _ & _ & _ & _ & nr & off_bound & len_bound & mode_bound & _).
  pose proof restored as (_ & inv & _). pose proof inv as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & caller & _).
  change (stk psegsAUS my (ac_lo F) (ac_sp F)) in caller.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) Rz s my p A la lb k ltac:(clear -amount;lia) heap) as (_ & _ & _ & _ & _ & below & _).
  change (zlength bytes=k) in eqlen.
  change (munch [(A+16,A+16+zlength bytes);(ac_s1 F-4096,ac_s1 F)] mz my) in writes. rewrite eqlen in writes.
  assert (nbytes:length bytes=Z.to_nat k) by (unfold zlength in eqlen;rewrite <-eqlen,Nat2Z.id;reflexivity).
  rewrite nbytes in copied.
  pose proof (MutateReturnFrameAU.initial F FB sv mz bit mode pv n len mask frm saved) as before.
  pose proof (MutateReturnFrameAU.preserve F FB sv mz my bit mode n _ ok top before writes mono caller) as step.
  assert (locals:MutateReturnFrameAU.locals F FB sv my bit mode n).
  { apply step. intros a z bound. cbn [disjoint_from fst snd]. unfold SAU_DS_FRAME in top;unfold ARM_STACK_A in depth;intuition lia. }
  pose proof locals as (_ & _ & _ & modecell & _).
  destruct (FreeFrameBand.stack_bytes psegsAUS my _ _ (ac_s1 F+40) 8 caller
      ltac:(unfold SAU_DS_FRAME,ARM_STACK_A in top,depth;lia) ltac:(unfold SAU_DS_FRAME in top;lia)) as (bs40 & cell40).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.c8_of_CB _ _ _ cell40) as (old & oldcell & _).
  pose proof (MutateAllocationAU.C.hn_num23 resv F FB sv ctx) as (_ & endsp & _).
  pose proof (@ATOP_lo rc) as floor.
  assert (range:ExecF.rng Rz (ac_s1 F+40) 48).
  { eapply ExecF.rng_sub;[exact (proj1 fp)|unfold ARM_STACK_A,SAU_DS_FRAME in depth,top;lia|unfold SAU_DS_FRAME in top;lia]. }
  assert (physical:ret_pc (wz MutateCopyWalkAU.copy_return)=wz MutateCopyWalkAU.copy_return) by (apply bv_eq;vm_compute;reflexivity).
  rewrite physical. apply MutateAllocationAU.C.implMDA_prefix23.
  eapply MutateCopyWalkAU.after_copy with (mode:=Z.of_N mode)(length_minus_one:=len mod n)(mask_minus_one:=raw mod 255)(old:=old);
    [clear -mode_bound;lia| |apply Z.mod_pos_bound;lia|exact mi|exact modecell|exact oldcell|
      clear -depth top low floor;unfold ARM_STACK_A,SAU_DS_FRAME,HIGHMEM_LO in *;lia|clear -endsp;lia|exact range|].
  - split;[apply Z.mod_pos_bound;lia|]. clear -nr len_bound. pose proof (Z.mod_le len n ltac:(lia) ltac:(lia));lia.
  - intros m' valid' cell written wm.
    pose proof (MutateCopySlotAU.preserve F FB Rz dy s m0 my m' c p A k la lb er tab ok top block ltac:(clear -amount;lia) restored written wm valid') as saved'.
    pose proof saved' as (_ & inv' & _). pose proof inv' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & caller' & _).
    apply ExecF.evtF_done. eapply (next F FB sv R d0 dy s m0 mz m' c bit mode bs n off len mask raw Rz tab p A la lb er);
      first [exact granted|exact saved'|exact cell|exact round|idtac].
    + eapply (MutateReturnFrameAU.preserve F FB sv my m' bit mode n _ ok top locals written wm caller').
      intros a z high. cbn [disjoint_from fst snd];intuition lia.
    + eapply rw_cells_transport;[exact copied|exact written|exact wm|].
      cbn [disjoint_from cells_size csize fst snd]. rewrite Nat.add_0_r,Z2Nat.id by lia.
      unfold ARM_STACK_A,SAU_DS_FRAME in depth,top;intuition lia.
Qed.
End Modes.
