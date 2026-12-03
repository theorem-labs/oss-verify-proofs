(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryRegionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA A_nsiteS ASpPresSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
Import ListNotations. Local Open Scope Z_scope.
Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Native:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.
Module Fake:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module Note:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Local Ltac number:=first [apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Section Pin.
Context {rc:runConstT}.
Variables (F:actxA)(sp:Z)(R R':footprint)(s s':PStateA)(m mx:mem)(p:aptrA)(A:Z)(LA LBL:list(aptrA*Z*Z))(ma:Z).
#[local] Abbreviation q:=(A+16).
#[local] Abbreviation head:=((p,A,128)::LA).
Lemma bytes_separate :
 actx_siteA F -> sp<=ac_sp F -> Heap.AHEAP AI (ac_L F) R (psa_m s) (LBa F head LBL) m ->
 disjoint_from (Note.noteWA F sp) (q+48) 8.
Proof.
 intros site stack heap.
 assert (all:In (p,A,128) (ac_lb F++head++LBL)) by (apply in_or_app;right;now left).
 pose proof (In_LBa_l F head LBL _ all) as member.
 pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap all) as (blk & _).
 change (Base.ablk A (A+128)) in blk. pose proof (Base.ablk_lin _ _ blk) as (image & _ & atop & _).
 pose proof (Native.AHI_hb_fake _ _ _ _ _ p A 128 heap member) as fake_sep.
 pose proof (V_apart_blk AI F 0 R s head LBL m heap site _ all) as vm_sep.
 change (A+128<=V_A F \/ V_A F+SAU_V_SIZE<=A) in vm_sep.
 pose proof site as (_ & lo & _).
 pose proof (DictionaryRegionA.shadow_span F sp site stack) as (sh & sp_hi & sf & fk_hi).
 assert (shsep:A+128<=SHB \/ 2^47/8+SHB<=A).
 { destruct blk as [[_ h]|[h _]];[left;change (A+128<=2147446784) in h;unfold SHB;lia|right;exact h]. }
 assert (of1:RSTDOUT+232<=AddrAUS.img_hi) by number.
 assert (of2:RSTDOUT_BUF+1024<=AddrAUS.img_hi) by number.
 change (AddrAUS.img_hi<=A) in image. unfold SAU_V_SIZE in vm_sep. unfold Note.noteWA.
 cbn [disjoint_from fst snd]. repeat split;try exact I;lia.
Qed.
Lemma after_note (rep rep':mem->DS->list Z->list(aptrA*Z*Z)->list(aptrA*Z*Z)->Prop)
 (d e:DS)(c c':vmc)(er:word):
 actx_siteA F -> sp<=ac_sp F -> MemInvAo rep HP AI F R d s m c head LBL er ->
 MemInvAc rep' HP AI F R' e s' mx c' -> d_arena e=d_arena d -> mv_arena c'=mv_arena c ->
 rw_cells psegsAUS m (q+48) [C8(wz ma)] -> munch (Note.noteWA F sp) m mx ->
 rw_cells psegsAUS mx (q+48) [C8(wz ma)] /\ (q+48) mod 8=0 /\ 0<q /\ q+48+8<=ac_lo F /\ q+48+8<=2^47 /\
 u8ro psegsAUS mx (shadow_of (q+48)) [Z_to_bv 8 0] /\ rng R' (q+48) 8 /\ rng R' (shadow_of (q+48)) 1.
Proof.
 intros site stack (_ & _ & _ & ar & _ & heap & _) inv same addr saved mu.
 pose proof (bytes_separate site stack heap) as apart.
 apply MemInvAc_iff in inv. destruct inv as (la & lb & ee & _ & _ & _ & ar' & _ & heap' & _).
 rewrite same,addr in ar'. destruct (d_arena d) as [|[u n] xs];[exact (False_rect _ ar)|].
 cbn [VmRepA.arena_chain] in ar. destruct ar as (-> & <- & ae & _). destruct la as [|[[u' ax] n'] xs'];[exact (False_rect _ ar')|].
 cbn [VmRepA.arena_chain] in ar'. destruct ar' as (-> & -> & axeq & _). rewrite ae in axeq. subst ax.
 destruct (StreamAreaA.geometry F R' s' mx u A xs' lb heap') as (zones & qq & al & region & img & upper & data & shadow & zeros).
 pose proof site as (_ & floor & _). pose proof (@ATOP_hi rc).
 assert (S:shadow_of(q+48)=shadow_of q+6) by (rewrite !ShzArithA.shadow_of_div;Z.div_mod_to_equations;lia).
 split;[eapply ASpPresSAU.rw_cells_munchD;[exact saved|exact mu|exact apart]|].
 split;[Z.div_mod_to_equations;lia|]. split;[lia|]. split;[lia|]. split;[lia|]. split.
 - unfold shz0 in zeros. assert (Nsh:nshz q 112=14%nat) by (apply Nat2Z.inj;rewrite ShzArithA.nshz_val by lia;Z.div_mod_to_equations;lia).
   rewrite Nsh in zeros. change (Mem.bytes_at psegsAUS mx (shadow_of q) (repeat (Z_to_bv 8 0) 6 ++ ([Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 7))) in zeros.
   apply Mem.bytes_at_app in zeros as [_ zeros]. apply Mem.bytes_at_app in zeros as [one _]. now rewrite S.
 - split;[eapply ExecF.rng_sub';[exact data|lia]|]. rewrite S. eapply ExecF.rng_sub';[exact shadow|lia].
Qed.
End Pin.
