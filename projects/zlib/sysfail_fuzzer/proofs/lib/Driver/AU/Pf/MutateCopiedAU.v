(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateGrantedAU MutateHandleCopyAU
  MutateAllocationAU BufferNativeCopyAU DriverAstrRetainedCopyStateAU MutateCopyWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA StreamAreaA ArmFrameKitSA SpillFrameAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateAllocationModel.

Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Copied.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation wanted mode off n := (MutateAllocationModel.requested mode off n).
Local Notation copy mode off n bs := (firstn (Z.to_nat (wanted mode off n)) bs).
Local Notation mem_at tab F FB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo (MutateHandleCopyAU.fixed tab) HP AI (arm_ctxA F FB)).
Definition moved (F:actxA) (a:Z) (n:Z) (m mx:mem) := m=mx.
Definition post (F:actxA) (FB pv dst n off len:Z) (mask mode:N) (raw:Z) fr fc mx (bytes:list Z) ms :=
  BufferNativeCopyAU.result (wz MutateCopyWalkAU.copy_return) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A)
    (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB) (wz (raw mod 255)) (wz dst) (wz (off mod n)) (wz (wanted mode off n)) (wz (len mod n)) (wz SHB) (wz raw) fr fc mx (ac_lo F) (ac_s1 F) dst
    (length bytes) (to_bytes bytes) ms.
Definition restored F FB R (dy:DS) s m0 my c p A k la lb er tab :=
  MutateHandleCopyAU.fixed tab my dy (pws c) la lb /\
  mem_at tab F FB R (FilingModel.grant dy p (16+k)) s my c ((p,A,16+k)::la) lb er /\
  dfkA FB my /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 my.
Definition remaining_for (handles_mode:N->Prop) := forall F FB sv R d0 dy s m0 mz mx c bit mode bs n off len mask pv raw Rz tab p A la lb er
    fr fc ms,
  let dz:=FilingModel.grant dy p (16+wanted mode off n) in
  handles_mode mode ->
  MutateGrantedAU.state resv F FB sv R d0 dy s m0 mz c bit mode bs n off len mask raw Rz tab p A la lb er ->
  MutateAllocationAU.saved F mz bit mode pv n len mask -> frm0 fc ->
  moved F (A+16) (wanted mode off n) mz mx ->
  mem_at tab F FB Rz dz s mx c ((p,A,16+wanted mode off n)::la) lb er ->
  restored F FB Rz dy s m0 (ms_mem ms) c p A (wanted mode off n) la lb er tab ->
  post F FB pv (A+16) n off len mask mode raw fr fc mx (copy mode off n bs) ms ->
  implMDA Rz (MutateGrantedAU.tree resv bit mode bs n off len mask dz) s
    (MutateAllocationAU.final F FB R d0 m0 sv) ms.

Definition remaining := remaining_for (fun _=>True).

Theorem through : remaining -> MutateGrantedAU.remaining resv.
Proof.
  intros next F FB sv R d0 dy s m0 mz c bit mode bs n off len mask pv raw Rz tab p A la lb er
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc junk granted source pv_bound saved dest round.
  pose proof granted as (base & facts & byte & mask_eq & amount & length_eq & footprint & growth & valid &
    budget & opened & original & frame & fake & retained).
  pose proof base as (ctx & _). pose proof ctx as (ok & top & block & len_sv & _).
  pose proof ok as (_ & low & height & ceiling & limit & _ & _ & arena_top & _).
  pose proof facts as (_ & _ & _ & _ & _ & n_range & off_range & len_range & mode_range & _).
  pose proof opened as (vat & rel & wf & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) Rz s mz p A la lb (wanted mode off n) ltac:(lia) heap)
    as (_ & dst_bound & _ & _ & _ & dst_end & _).
  pose proof (MutateAllocationAU.C.hn_num23 resv F FB sv ctx) as (_ & caller_end & _).
  change (stk psegsAUS mz (ac_lo F) (ac_sp F)) in stack.
  pose proof (proj1 footprint) as stack_fp. pose proof (@ATOP_lo rc) as floor.
  unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in height,stack_fp.
  set (k:=wanted mode off n) in *.
  set (bytes:=copy mode off n bs) in *.
  change (zlength bytes=k) in length_eq.
  assert (nbytes:length bytes=Z.to_nat k) by (unfold zlength in length_eq;rewrite <-length_eq,Nat2Z.id;reflexivity).
  assert (fire:forall mx arg3,
    moved F (A+16) k mz mx ->
    mem_at tab F FB Rz (FilingModel.grant dy p (16+k)) s mx c ((p,A,16+k)::la) lb er ->
    MutateHandleCopyAU.fixed tab mx dy (pws c) la lb ->
    dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) mz mx ->
    MutateHandleCopyAU.source la pv bytes mx -> rw_cells psegsAUS mx (A+16) [CB (Z.to_nat k) junk] ->
    ExecF.evtF psegsAUS Rz (fun ms=>implMDA Rz (MutateGrantedAU.tree resv bit mode bs n off len mask (FilingModel.grant dy p (16+k))) s
      (MutateAllocationAU.final F FB R d0 m0 sv) ms)
      (MS (mkR (wz MutateCopyWalkAU.copy_return) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
        (wz (A+16)) (wz pv) (wz k) arg3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz (raw mod 255)) (wz (A+16)) (wz (off mod n)) (wz k) (wz (len mod n)) (wz SHB) (wz raw)
        t3 t4 t5 t6) fr (wz AddrAUS.f___asan_memcpy) fc None mx (seg_rom psegsAUS))).
  { intros mx arg3 writes inv originalx fakex presx data old. eapply ExecF.evtF_mono.
    - pose proof (MutateHandleCopyAU.call (arm_ctxA F FB) Rz (FilingModel.grant dy p (16+k)) s mx c tab p A
        (ac_s1 F) pv la lb er bytes junk (wz MutateCopyWalkAU.copy_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F))
        (wz (ac_s1 F)) arg3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz (raw mod 255)) (wz (A+16)) (wz (off mod n)) (wz k) (wz (len mod n)) (wz SHB) (wz raw) t3 t4 t5 t6 fr fc) as call.
      rewrite length_eq,nbytes in call.
      apply call;first [exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block))|exact footprint|exact inv|exact data|exact old|lia|idtac].
      all: change (ac_lo F+4096<=ac_s1 F<=ac_sp F-32) || change (ac_sp F-ARM_STACK_A+4096<=ac_s1 F);
        clear -height top;unfold ARM_STACK_A;lia.
    - intros ms finished.
      pose proof finished as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & my & eqms & mu & wm & mem_ok & copied & shadow & caller).
      rewrite Z2Nat.id in mu by lia.
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
      set (dz:=FilingModel.grant dy p (16+k)) in *.
      destruct (DriverAstrRetainedCopyStateAU.keep (arm_ctxA F FB) Rz s dz dy mx my c p A k (ac_s1 F) la lb er tab ltac:(clear -amount;lia) site
        ltac:(change (ac_lo F+4096<=ac_s1 F);clear -height top;lia) ltac:(change (ac_s1 F<=ac_sp F);clear -top;lia)
        inv originalx eq_refl eq_refl eq_refl eq_refl mu wm mem_ok) as (originaly & invy & keep).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA AI (arm_ctxA F FB) (fun _=>False) (winVA (arm_ctxA F FB)) mx my ltac:(tauto) keep) as narrow.
      assert (fakey:dfkA FB my).
      { eapply (SpillFrameAU.dfkA_presSA AI F FB);[|exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block)))|exact fakex|exact narrow].
        exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA (MutateHandleCopyAU.fixed tab) HP AI F FB Rz dz s mx c ((p,A,16+k)::la) lb er ok inv)). }
      assert (all:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 my).
      { eapply MutateAllocationAU.C.presFA_trans23;[exact retained|].
        eapply MutateAllocationAU.C.presFA_trans23;[exact presx|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact keep]. intros a []. }
      assert (recovered:restored F FB Rz dy s m0 (ms_mem ms) c p A k la lb er tab).
      { rewrite eqms. exact (conj originaly (conj invy (conj fakey all))). }
      rewrite <-nbytes in finished.
      eapply (next F FB sv R d0 dy s m0 mz mx c bit mode bs n off len mask pv raw Rz tab p A la lb er fr fc ms);
        first [exact I|exact granted|exact saved|exact round|exact writes|exact inv|exact recovered|exact finished]. }
  apply MutateAllocationAU.C.implMDA_prefix23.
  destruct saved as [len_n rest].
destruct (proj1 (rw_cells_app psegsAUS mz (ac_s1 F+48) [C8 (wz len)] [C8 (wz n)]) len_n) as [len_cell n_cell].
change (rw_cells psegsAUS mz (ac_s1 F+48+8) [C8 (wz n)]) in n_cell.
replace (ac_s1 F+48+8) with (ac_s1 F+56) in n_cell by lia.
eapply MutateCopyWalkAU.allocation_granted with (n:=n)(len:=len)(raw:=raw);first [exact dst_bound|exact n_range|exact len_range|exact byte|lia|exact mi|exact len_cell|exact n_cell|idtac].
- clear -top low height floor. unfold HIGHMEM_LO in *. lia.
- eapply rng_sub;[exact stack_fp|clear -top height;lia|clear -top arena_top;lia].
- apply fire;first [reflexivity|exact opened|exact original|exact fake|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_refl|exact source|exact dest].
Qed.
End Copied.
