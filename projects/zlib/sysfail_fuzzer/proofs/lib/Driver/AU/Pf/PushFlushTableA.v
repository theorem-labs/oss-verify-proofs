(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushModel DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Image Mem.
Import ListNotations.
Local Open Scope Z_scope.
Definition table:=AddrAUS.d_dsl_step__flushes.
Definition element (fl:N):=table+4*Z.of_N fl.

Lemma image fl : (fl<7)%N -> Image.ro_bytes_b psegsAUS (element fl) (cells_bytes [C4 (wz (ZArmsGen.def_flushes fl))])=true.
Proof. intro bound. assert (fl=0%N \/ fl=1%N \/ fl=2%N \/ fl=3%N \/ fl=4%N \/ fl=5%N \/ fl=6%N) by lia.
  destruct H as [choice | [choice | [choice | [choice | [choice | [choice | choice]]]]]];subst fl;vm_compute;reflexivity. Qed.

Definition argument (R:footprint) (m:mem) (fl:N) :=
  ro_cells psegsAUS m (element fl) [C4 (wz (ZArmsGen.def_flushes fl))] /\ rng R (element fl) 4 /\
  rng R (shadow_of (element fl)) 1 /\ exists k, Mem.mrd psegsAUS m (Mem.wa (shadow_of (element fl)))=Some (Z_to_bv 8 k) /\
    (k=0 \/ (1<=k<=7 /\ element fl mod 8+3<k)).

Theorem selected {rc:runConstT} F R m fl : (fl<7)%N -> fpA F R -> mem_inv psegsAUS m -> glob_shzSAU m -> argument R m fl.
Proof.
  intros bound (_ & _ & image_foot & shadow_foot & _) valid ((globals & _) & _).
  assert (position:0<=Z.of_N fl<7) by lia.
  assert (range:AddrAUS.img_lo<=element fl /\ element fl+4<=AddrAUS.img_hi).
  { unfold element,table;lia. }
  assert (halves:element fl mod 8=0 \/ element fl mod 8=4).
  { unfold element,table;Z.div_mod_to_equations;lia. }
  assert (granule:shadow_of (element fl+3)=shadow_of (element fl)).
  { unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia. }
  assert (flag:(element fl+3) mod 8=element fl mod 8+3) by (Z.div_mod_to_equations;lia).
  assert (listed:In (table,28) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A).
  { eapply nth_error_In with (n:=51%nat);vm_compute;reflexivity. }
  apply (proj1 (Forall_forall _ _) globals) in listed;destruct listed as [relro|shadow].
  { cbn [fst] in relro. exfalso;revert relro;vm_compute;intuition congruence. }
  cbn [fst snd] in shadow.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_read psegsAUS m table 28 (element fl+3)
    ltac:(vm_compute;easy) ltac:(lia) ltac:(vm_compute;easy) shadow ltac:(unfold element;lia)) as (k & byte & ok).
  split.
  - split;[exact (conj I I)|]. apply Mem.ro_bytes_at;[exact valid|unfold element,table;lia| |].
    + change (element fl+4<=2^64);unfold element,table;lia.
    + now apply Image.ro_bytes_b_sound,image.
  - split;[eapply ExecF.rng_sub;[exact image_foot|lia|lia]|]. split.
    + eapply ExecF.rng_sub;[exact shadow_foot| |];unfold shadow_of,SHB,element,table;
        rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia.
    + exists k. rewrite granule in byte. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.addr_ok in ok.
      rewrite flag in ok;exact (conj byte ok).
Qed.

Theorem from_driver {rc:runConstT} F FB R dy d s m c sv hw cap fl :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.st23c LR HP AI F FB R d s m c sv hw ->
  PushModel.operands dy=((cap,fl),d) -> argument R m fl.
Proof.
  intros (fp & (la & lbl & err & opened) & _) draw.
  pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & _ &
    _ & _ & _ & _ & _ & globals & _).
  apply (selected F R m fl);[|exact fp|exact valid|exact globals].
  unfold PushModel.operands,DeflateNewModel.choice in draw.
  destruct (DeflateNewModel.draw dy) as [lo d1], (DeflateNewModel.draw d1) as [hi d2], (DeflateNewModel.draw d2) as [byte dc].
  injection draw as _ <- _. apply N.mod_lt;discriminate.
Qed.
