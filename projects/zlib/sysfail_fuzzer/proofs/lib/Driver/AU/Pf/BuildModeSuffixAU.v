(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Arr Cells Frame Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeExtraAU BuildModeReadAU BuildModeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU build_mode_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BuildModeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Module Store := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeMemoryAU.
Module Extra := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeExtraAU.
Module Read := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeReadAU.
Module Input := BuildModeModel.Input.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation table := AddrAUS.d_build_mode__extra.
Record scratch := Scratch { ra:word; value:word; t1:word; t2:word; t3:word; t4:word; t5:word }.
Section Suffix.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (ctx:actxA) (a mode rw lo sp n:Z)
    (v:vmc) (payload:list byte) (m0:word->option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x3 x4 x5 x6 x7 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  #[local] Abbreviation state := (Store.state a mode lo sp v payload m0).
  #[local] Abbreviation ev m off r := (evtF segs R Q (MS r F (wz (AddrAUS.f_build_mode+off)) fc None m (seg_rom segs))).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  #[local] Abbreviation raw t := (Extra.regs (ra t) (wz sp) x3 x4 x5 x6 x7 (t3 t) (t4 t) (t5 t) x16 x17
      (wz a) x28 x29 x30 x31 mode rw n).
  Definition update (t:scratch) c u w := Scratch (ra t) c u w (t3 t) (t4 t) (t5 t).
  Definition regs i t := raw t i (value t) (t1 t) (t2 t).
  Hypotheses (L:Store.layout a mode lo sp v payload) (image:image_range)
    (vr:rng R a VSIZE) (vs:rng R (shadow_of a) (Z.of_nat (nshz a VSIZE)))
    (pr:rng R (mv_prog v) (mv_prog_len v)) (ps:rng R (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v)))).
  Hypotheses (base:shbase_ok segs m0) (bottom:ATOP<=lo) (stk:rng R lo (sp-lo)).
  Lemma operand m pc bytes i t :
    state pc bytes m ->
    (forall b q m' t',Input.obyte (mv_frame_end v) payload pc=(b,q) -> state q bytes m' ->
      ev m' 0x148 (raw t' i (wz (b mod 21)) (t1 t') (t2 t'))) ->
    ev m 0x110 (regs i t).
  Proof.
    intros S K.
    destruct t as [r val c1 c2 c3 c4 c5]. unfold regs;cbn [ra value t1 t2 t3 t4 t5]. unfold Extra.regs. do 2 zstep.
    eapply (Read.take R Q a mode lo sp v payload m0 F fc (wz (addr! (AddrAUS.f_build_mode+0x118)))
      x3 x4 x5 x6 x7 (wz rw) (wz mode) c1 c2 c3 c4 c5 x16 x17 (wz a) (wz SHB)
      (wz (18446744073709551615-mode)) (wz n) (wz i) (wz 135) (wz 21) (wz table) (wz n)
      (wz (18446744073709551615-table)) x28 x29 x30 x31 pc bytes m);try eassumption.
    intros b q m' ret u w d e f read after.
    pose proof (Store.cursor _ _ _ _ _ _ _ _ _ _ S) as bounds.
    pose proof (Input.obyte_range (mv_frame_end v) payload pc (proj2 bounds)) as range. rewrite read in range.
    rewrite ret_pc_even by (lia || reflexivity).
    eapply (Extra.reduce R Q F fc ret (wz sp) x3 x4 x5 x6 x7 d e f x16 x17 (wz a) x28 x29 x30 x31
      mode rw n m' i b u w);[exact (proj1 range)|exact image|].
    intros u' w'. apply (K b q m' (Scratch ret (wz b) u' w' d e f) read after).
  Qed.

  Hypotheses (ctx_ok:fpA ctx R) (globals:glob_shzSAU m0)
    (buffer_rng:rng R mode 16) (shadow_rng:rng R (shadow_of mode) 1)
    (zero:bytes_at segs m0 (shadow_of mode) [Z_to_bv 8 0]).
  #[local] Abbreviation encode := (map (Z_to_bv 8)).
  #[local] Abbreviation character j := (Prelim.znth ZArmsD.GZ_EXTRA j).

  Lemma put m pc i j t pre old tail :
    state pc (encode pre++old::tail) m -> i=Z.of_nat (length pre) -> 0<=i<n -> n<=7 -> 0<=j<21 ->
    (forall m' t',state pc (encode (pre++[character j])++tail) m' ->
      (i+1=n -> ev m' 0x1a8 (regs (i+1) t')) /\
      (i+1<n -> ev m' 0x110 (regs (i+1) t'))) ->
    ev m 0x148 (raw t i (wz j) (t1 t) (t2 t)).
  Proof.
    intros active offset idx size range K.
    pose proof (Store.globals _ _ _ _ _ _ _ _ _ _ L globals active) as present.
    pose proof (Store.buffer_area _ _ _ _ _ _ L) as area.
    assert (dest:0<=mode<2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in area;lia).
    destruct (Store.buffer_shadow _ _ _ _ _ _ _ _ _ _ _ i L active ltac:(lia) shadow_rng zero) as (shade & check).
    pose proof (Store.memory _ _ _ _ _ _ _ _ _ _ active) as inv.
    pose proof (Store.buffer _ _ _ _ _ _ _ _ _ _ active) as bytes.
    assert (len:i=Z.of_nat (length (encode pre))) by (rewrite length_map;exact offset).
    eapply Extra.put with (ctx:=ctx) (pre:=encode pre) (old:=old) (tail:=tail);try eassumption;try lia.
    - eapply rng_sub;[exact buffer_rng|lia|lia].
    - intros m' u w changed writes mono memory.
      pose proof (Store.after_write _ _ _ _ _ _ _ pc (encode pre) old tail (Z_to_bv 8 (character j))
        m m' i L active len ltac:(lia) changed memory writes mono) as next.
      replace (encode pre++Z_to_bv 8 (character j)::tail) with (encode (pre++[character j])++tail) in next
        by (rewrite map_app,<-app_assoc;reflexivity).
      exact (K m' (update t (wz (character j)) u w) next).
  Qed.

  Theorem walk : forall (fuel:nat) pre tail pc m t,
    let i:=Z.of_nat (length pre) in
    n=i+Z.of_nat (S fuel) -> n<=7 -> 8<=Z.of_nat (length (encode pre++tail)) ->
    state pc (encode pre++tail) m ->
    (forall ex q rest m' t',build_mode_siteSU.bm_extrasU (mv_frame_end v) payload pc (S fuel)=(ex,q) ->
      state q (encode (pre++ex)++rest) m' -> ev m' 0x1a8 (regs n t')) ->
    ev m 0x110 (regs i t).
  Proof.
    fix recurse 1. intros fuel pre tail pc m t i count size capacity active K.
    destruct tail as [|old tail].
    { rewrite app_nil_r,length_map in capacity. unfold i in count. rewrite Nat2Z.inj_succ in count. lia. }
    assert (idx:0<=i<n) by (unfold i in *;rewrite Nat2Z.inj_succ in count;lia).
    eapply operand;[exact active|]. intros b q m' t' read after.
    pose proof (Z.mod_pos_bound b 21 ltac:(lia)) as valid.
    set (ch:=character (b mod 21)).
    eapply (put m' q i (b mod 21) t' pre old tail after eq_refl idx size valid).
    intros mz tz saved. fold ch in saved.
    rewrite build_mode_siteSU_proof.bm_extrasU_S,read in K.
    destruct fuel as [|fuel].
    - split;[|cbn in count;lia]. intros done. rewrite done. eapply (K [ch] q tail mz tz);[reflexivity|exact saved].
    - split;[rewrite !Nat2Z.inj_succ in count;lia|]. intros more.
      assert (step:Z.of_nat (length (pre++[ch]))=i+1) by (unfold i;rewrite length_app;cbn [length];lia).
      rewrite <-step. eapply (recurse fuel (pre++[ch]) tail q mz tz);[lia|exact size| |exact saved|].
      + rewrite length_app,length_map in capacity |- *. cbn [length] in capacity. unfold i in step. lia.
      + intros ex endpc rest endm u result kept.
        apply (K (ch::ex) endpc rest endm u);[rewrite result;reflexivity|].
        rewrite <-app_assoc in kept. exact kept.
  Qed.
End Suffix.
