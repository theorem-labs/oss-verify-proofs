(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferSourceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ASpPresSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac number := first [apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Section Keep.
Context {rc:runConstT}.
Variables (F:actxA) (sp:Z).
Hypothesis site:actx_siteA F.
Hypothesis stack:sp<=ac_sp F.
Let fake:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F).
Let fk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
Lemma shadow_span : SHB<=shadow_of (ac_lo F) /\ shadow_of sp <= 2^47/8+SHB /\
 SHB<=shadow_of fake /\ shadow_of fake+fk/8<=2^47/8+SHB.
Proof.
  pose proof site as (_ & lo & floor & ceiling & hi & _ & _ & _ & zone & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ zone) as (_ & f0 & _ & fhi).
  fold fake fk in f0,fhi. pose proof (@ATOP_lo rc).
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. unfold fk,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *. Z.div_mod_to_equations;lia.
Qed.
Local Ltac scratch_number h := destruct h as [<-|[<-|[<-|[]]]];first [number|left;number|right;number].
Lemma static_scratch a :
  In a [AddrAUS.d_sc_in;AddrAUS.d_sc_out;AddrAUS.d_sc_dict] -> disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA F sp) a 8.
Proof.
  intro cell.
  pose proof site as (_ & lo & _ & _ & _ & _ & _ & _ & zone & _ & _ & _ & _ & _ & vbase & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ zone) as (fbase & _). fold fake in fbase.
  pose proof shadow_span as (sh & _ & sf & _).
  assert (d1:a+8<=AddrAUS.img_hi) by (scratch_number cell).
  assert (d2:a+8<=SHB) by (scratch_number cell).
  assert (atop:AddrAUS.img_hi<=ATOP) by (eapply Z.le_trans;[|apply ATOP_lo];number).
  assert (df:a+8<=RSTDOUT \/ RSTDOUT+232<=a) by (scratch_number cell).
  assert (db:a+8<=RSTDOUT_BUF \/ RSTDOUT_BUF+1024<=a) by (scratch_number cell).
  change (AddrAUS.img_hi<=fake) in fbase. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA;fold fake fk.
  cbn [disjoint_from fst snd]. repeat split;try exact I;lia.
Qed.
Lemma static_area : disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA F sp) AddrAUS.d_sc_dict 8.
Proof. apply static_scratch;cbn;tauto. Qed.
Lemma heap_area kind R d s m c p n :
  MemInvAc LR HP AI F R d s m c -> BufferSourceAU.located (BufferSourceAU.Heap kind p) m -> 0<=n<=BufferSourceAU.payload_size kind ->
  disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA F sp) p n.
Proof.
  intros inv loc size. destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI F R d s m c) inv) as (la & lbl & er & opened).
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  destruct (BufferSourceAU.find F R s m la lbl (BufferSourceAU.Heap kind p) d loc scratch heap) as (id & member).
  assert (all:In (id,p-16,(BufferSourceAU.block_size kind)) (ac_lb F++la++lbl)) by (apply in_or_app;right;apply in_or_app;left;exact member).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l F la lbl _ all) as inheap.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ heap all) as (blk & _).
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (p-16) (p-16+(BufferSourceAU.block_size kind))) in blk.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ blk) as (image & _ & atop & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AHI_hb_fake _ _ _ _ _ id (p-16) (BufferSourceAU.block_size kind) heap inheap) as fake_sep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.V_apart_blk AI F 0 R s la lbl m heap site _ all) as vm_sep.
  change (p-16+(BufferSourceAU.block_size kind)<=V_A F \/ V_A F+SAU_V_SIZE<=p-16) in vm_sep.
  pose proof site as (_ & lo & _). pose proof shadow_span as (sh & sp_hi & sf & fk_hi).
  assert (shsep:p-16+(BufferSourceAU.block_size kind)<=SHB \/ 2^47/8+SHB<=p-16).
  { destruct blk as [[_ h]|[h _]];[left;change (p-16+(BufferSourceAU.block_size kind)<=2147446784) in h;unfold SHB;lia|
     right;exact h]. }
  assert (of1:RSTDOUT+232<=AddrAUS.img_hi) by number.
  assert (of2:RSTDOUT_BUF+1024<=AddrAUS.img_hi) by number.
  change (AddrAUS.img_hi<=p-16) in image. unfold SAU_V_SIZE in vm_sep.
  fold fake fk in fake_sep. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA;fold fake fk.
  unfold BufferSourceAU.block_size in *. cbn [disjoint_from fst snd]. repeat split;try exact I;lia.
Qed.
Lemma area R d s m c p n :
  MemInvAc LR HP AI F R d s m c -> BufferSourceAU.located (BufferSourceAU.Dictionary p) m -> 0<=n<=32768 ->
  disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA F sp) p n.
Proof. exact (heap_area BufferSourceAU.ScratchDictionary R d s m c p n). Qed.
Lemma preserve R d s m c p bs mx :
  MemInvAc LR HP AI F R d s m c -> BufferSourceAU.located (BufferSourceAU.Dictionary p) m ->
  bytes_at psegsAUS m p (to_bytes bs) -> zlength bs<=32768 -> munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA F sp) m mx ->
  BufferSourceAU.located (BufferSourceAU.Dictionary p) mx /\ bytes_at psegsAUS mx p (to_bytes bs).
Proof.
  intros inv loc old size changed. split.
  - split;[exact (proj1 loc)|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;[exact (proj2 loc)|exact changed|exact static_area].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.bytes_at_munchD;[exact old|exact changed|]. unfold to_bytes;rewrite length_map.
    eapply (area R d s m c p (zlength bs));[exact inv|exact loc|unfold zlength in *;lia].
Qed.
End Keep.
