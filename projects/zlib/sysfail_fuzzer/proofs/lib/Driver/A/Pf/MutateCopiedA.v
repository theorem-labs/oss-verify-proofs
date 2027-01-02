(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateGrantedA MutateHandleCopyA
  MutateAllocationA BufferNativeCopyA BufferCopyStateA SA_A27_s5 SA_A27_s5_stmt SA_A27_frame BufferOriginA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA StreamAreaA ArmFrameKitSA ArmSpillKitSA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateAllocationModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LocalCursorA ArmReadKitSA LibRepA ASpPresSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Copied.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation wanted mode off n := (MutateAllocationModel.requested mode off n).
Local Notation copy mode off n bs := (firstn (Z.to_nat (wanted mode off n)) bs).
Local Notation mem_at tab F FB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo (MutateHandleCopyA.fixed tab) HP AI (arm_ctxA F FB)).
Definition moved (F:actxA) (a:Z) (n:Z) (m mx:mem) := rw_cells psegsAS mx (ac_s1 F+40) [C8 (wz a);C8 (wz n)] /\ munch [(ac_s1 F+40,ac_s1 F+56)] m mx /\ wmono psegsAS m mx.
Definition post (F:actxA) (FB pv dst n off len:Z) (mask mode:N) (raw:Z) fr fc mx (bytes:list Z) ms :=
  BufferNativeCopyA.result (wz SA_A27_s5_stmt.SA27_RET_CPY) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A)
    (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (len mod n+1)) (wz (len mod n)) (wz len) (wz (off mod n)) (wz (wanted mode off n)) (wz (Z.of_N mode)) (wz SHB) fr fc mx (ac_lo F) (ac_s1 F) dst
    (length bytes) (to_bytes bytes) ms.
Definition restored F FB R (dy:DS) s m0 my c p A k la lb er tab :=
  MutateHandleCopyA.fixed tab my dy (pws c) la lb /\
  mem_at tab F FB R (FilingModel.grant dy p (16+k)) s my c ((p,A,16+k)::la) lb er /\
  dfkA FB my /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 my.
Definition remaining_for (handles_mode:N->Prop) := forall F FB sv R d0 dy s m0 mz mx c bit mode bs n off len mask pv raw Rz tab p A la lb er
    fr fc ms,
  let dz:=FilingModel.grant dy p (16+wanted mode off n) in
  handles_mode mode ->
  MutateGrantedA.state resv F FB sv R d0 dy s m0 mz c bit mode bs n off len mask raw Rz tab p A la lb er ->
  MutateAllocationA.saved F mz bit mode pv n len mask -> frm0 fc ->
  moved F (A+16) (wanted mode off n) mz mx ->
  mem_at tab F FB Rz dz s mx c ((p,A,16+wanted mode off n)::la) lb er ->
  restored F FB Rz dy s m0 (ms_mem ms) c p A (wanted mode off n) la lb er tab ->
  post F FB pv (A+16) n off len mask mode raw fr fc mx (copy mode off n bs) ms ->
  implMDA Rz (MutateGrantedA.tree resv bit mode bs n off len mask dz) s
    (MutateAllocationA.final F FB R d0 m0 sv) ms.

Definition remaining := remaining_for (fun _=>True).

Theorem through : remaining -> MutateGrantedA.remaining resv.
Proof.
  intros next F FB sv R d0 dy s m0 mz c bit mode bs n off len mask pv raw Rz tab p A la lb er
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc junk granted source pv_bound saved dest round.
  pose proof granted as (base & facts & byte & mask_eq & amount & length_eq & footprint & growth & valid &
    budget & opened & original & frame & fake & retained).
  pose proof base as (ctx & _). pose proof ctx as (ok & top & block & len_sv & _).
  pose proof ok as (_ & low & height & ceiling & limit & _ & _ & arena_top & _).
  pose proof facts as (_ & _ & _ & _ & _ & n_range & off_range & len_range & mode_range & _).
  pose proof opened as (vat & rel & wf & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) Rz s mz p A la lb (wanted mode off n) ltac:(lia) heap)
    as (_ & dst_bound & _ & _ & _ & dst_end & _).
  pose proof (MutateAllocationA.C.hn_num23 resv F FB sv ctx) as (_ & caller_end & _).
  change (stk psegsAS mz (ac_lo F) (ac_sp F)) in stack.
  pose proof (proj1 footprint) as stack_fp. pose proof (@ATOP_lo rc) as floor.
  unfold SA_DS_FRAME in top. unfold ARM_STACK_A in height,stack_fp.
  set (k:=wanted mode off n) in *.
  set (bytes:=copy mode off n bs) in *.
  change (zlength bytes=k) in length_eq.
  assert (nbytes:length bytes=Z.to_nat k) by (unfold zlength in length_eq;rewrite <-length_eq,Nat2Z.id;reflexivity).
  assert (fire:forall mx arg3,
    moved F (A+16) k mz mx ->
    mem_at tab F FB Rz (FilingModel.grant dy p (16+k)) s mx c ((p,A,16+k)::la) lb er ->
    MutateHandleCopyA.fixed tab mx dy (pws c) la lb ->
    dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSA F FB) mz mx ->
    MutateHandleCopyA.source la pv bytes mx -> rw_cells psegsAS mx (A+16) [CB (Z.to_nat k) junk] ->
    ExecF.evtF psegsAS Rz (fun ms=>implMDA Rz (MutateGrantedA.tree resv bit mode bs n off len mask (FilingModel.grant dy p (16+k))) s
      (MutateAllocationA.final F FB R d0 m0 sv) ms)
      (MS (mkR (wz SA_A27_s5_stmt.SA27_RET_CPY) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
        (wz (A+16)) (wz pv) (wz k) arg3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (len mod n+1)) (wz (len mod n)) (wz len) (wz (off mod n)) (wz k) (wz (Z.of_N mode)) (wz SHB)
        t3 t4 t5 t6) fr (wz AddrAS.f___asan_memcpy) fc None mx (seg_rom psegsAS))).
  { intros mx arg3 writes inv originalx fakex presx data old. eapply ExecF.evtF_mono.
    - pose proof (MutateHandleCopyA.call (arm_ctxA F FB) Rz (FilingModel.grant dy p (16+k)) s mx c tab p A
        (ac_s1 F) pv la lb er bytes junk (wz SA_A27_s5_stmt.SA27_RET_CPY) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F))
        (wz (ac_s1 F)) arg3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (len mod n+1)) (wz (len mod n)) (wz len) (wz (off mod n)) (wz k) (wz (Z.of_N mode)) (wz SHB) t3 t4 t5 t6 fr fc) as call.
      rewrite length_eq,nbytes in call.
      apply call;first [exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block))|exact footprint|exact inv|exact data|exact old|lia|idtac].
      all: change (ac_lo F+4096<=ac_s1 F<=ac_sp F-32) || change (ac_sp F-ARM_STACK_A+4096<=ac_s1 F);
        clear -height top;unfold ARM_STACK_A;lia.
    - intros ms finished.
      pose proof finished as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & my & eqms & mu & wm & mem_ok & copied & shadow & caller).
      rewrite Z2Nat.id in mu by lia.
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
      set (dz:=FilingModel.grant dy p (16+k)) in *.
      destruct (BufferCopyStateA.keep (arm_ctxA F FB) Rz s dz dy mx my c p A k (ac_s1 F) la lb er tab ltac:(clear -amount;lia) site
        ltac:(change (ac_lo F+4096<=ac_s1 F);clear -height top;lia) ltac:(change (ac_s1 F<=ac_sp F);clear -top;lia)
        inv originalx eq_refl eq_refl eq_refl eq_refl mu wm mem_ok) as (originaly & invy & keep).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA AI (arm_ctxA F FB) (fun _=>False) (winVA (arm_ctxA F FB)) mx my ltac:(tauto) keep) as narrow.
      assert (fakey:dfkA FB my).
      { eapply (ArmSpillKitSA.dfkA_presSA AI F FB);[|exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ block)))|exact fakex|exact narrow].
        exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_fb_apartSA (MutateHandleCopyA.fixed tab) HP AI F FB Rz dz s mx c ((p,A,16+k)::la) lb er ok inv)). }
      assert (all:presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 my).
      { eapply MutateAllocationA.C.presFA_trans23;[exact retained|].
        eapply MutateAllocationA.C.presFA_trans23;[exact presx|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact keep]. intros a []. }
      assert (recovered:restored F FB Rz dy s m0 (ms_mem ms) c p A k la lb er tab).
      { rewrite eqms. exact (conj originaly (conj invy (conj fakey all))). }
      rewrite <-nbytes in finished.
      eapply (next F FB sv R d0 dy s m0 mz mx c bit mode bs n off len mask pv raw Rz tab p A la lb er fr fc ms);
        first [exact I|exact granted|exact saved|exact round|exact writes|exact inv|exact recovered|exact finished]. }
  apply MutateAllocationA.C.implMDA_prefix23.
  destruct (FreeFrameBand.stack_bytes psegsAS mz _ _ (ac_s1 F+40) 8 stack ltac:(lia) ltac:(lia)) as (old40 & cell40).
assert (pair:rw_cells psegsAS mz (ac_s1 F+40) [C8 (le_bytes_to_word old40);C8 (wz pv)]).
{ apply (proj2 (rw_cells_app psegsAS mz (ac_s1 F+40) [C8 _] [C8 _])).
  split;[now apply SA_A27_frame.cb8_word27A|]. replace (ac_s1 F+40+Z.of_nat (cells_size [C8 (le_bytes_to_word old40)])) with (ac_s1 F+48) by (cbn;lia).
  exact (proj1 saved). }
eapply (SA_A27_s5.sa27_s5 _ Rz (ac_s1 F) (ac_s1 F) (V_A F) n len (A+16) pv k mz fr fc (le_bytes_to_word old40));
  first [eassumption|lia|idtac].
- clear -top low height floor. unfold HIGHMEM_LO in *. lia.
- eapply rng_sub;[exact stack_fp|clear -top height;lia|clear -top arena_top;lia].
- intros _ mx cells written mono mi'.
  pose proof (ArmReadKitSA.v_belowA F (actx_okA_site F ok)) as vm_low.
  assert (vat':VAT psegsAS mx (V_A F) c).
  { unfold VAT. eapply rw_cells_transport;[exact vat|exact written|exact mono|]. rewrite vcells_size.
    cbn [disjoint_from fst snd]. unfold SA_V_SIZE,VSIZE in *;intuition lia. }
  assert (wide:munch (LocalCursorA.operand_writes_to F 0 (ac_s1 F+56)) mz mx).
  { eapply munch_weaken;[|exact written]. intros x out. cbn [LocalCursorA.operand_writes_to outside fst snd] in *;intuition lia. }
  set (dz:=FilingModel.grant dy p (16+k)) in *.
  destruct (LocalCursorA.operand_open_to (MutateHandleCopyA.fixed tab) HP AI
    (LibRepA.ll_frameA _ _ (LibRepFullA.lib_lawsAH_full tab)) (LibRepA.ll_vmA _ _ (LibRepFullA.lib_lawsAH_full tab))
    ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
    F FB Rz dz dz s mz mx c c 0 (ac_s1 F+56) ((p,A,16+k)::la) lb er ok top block opened fake ltac:(lia) ltac:(lia)
    vat' rel wf eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl wide mono mi') as (inv & fakex & presx).
  pose proof opened as (_ & _ & _ & chain & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_chain_blocks_ofA _ _ _ _ chain) as mapping.
  change (p::map (fun b:aptrA*Z*Z=>fst (fst b)) la=p::map fst (d_arena dy)) in mapping. injection mapping as mapped.
  assert (originalx:MutateHandleCopyA.fixed tab mx dy (pws c) la lb).
  { eapply (BufferOriginA.keep (arm_ctxA F FB) Rz s mz mx p A k la lb tab dy (pws c));[lia| |exact heap|exact mapped|exact original| |exact mono].
    - exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)).
    - eapply munch_weaken;[|exact written]. intros x away.
      change (outside [(A+16,A+16+k);(ac_lo F,ac_sp F)] x) in away. cbn [outside fst snd] in *;intuition lia. }
  apply fire;[exact (conj cells (conj written mono))|exact inv|exact originalx|exact fakex|exact presx| |].
  + destruct source as [data (q & addr & cap & inside & at_base & fits)].
    assert (member:In (q,addr,cap) (ac_lb (arm_ctxA F FB)++((p,A,16+k)::la)++lb)).
    { apply in_or_app;right;right;apply in_or_app;now left. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ heap member) as (_ & _ & below).
    change (addr+cap<=ATOP) in below. split;[|eauto 8].
    eapply ASpPresSA.bytes_at_munchD;[exact data|exact written|].
    unfold to_bytes;rewrite length_map. cbn [disjoint_from fst snd]. unfold zlength in fits;intuition lia.
  + eapply rw_cells_transport;[exact dest|exact written|exact mono|].
    cbn [disjoint_from fst snd cells_size csize]. rewrite Nat.add_0_r,Z2Nat.id by lia. intuition lia.
Qed.
End Copied.
