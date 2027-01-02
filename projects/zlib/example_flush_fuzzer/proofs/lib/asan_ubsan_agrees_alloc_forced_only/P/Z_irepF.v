(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState RefInflateSafeD RefInflateEqD RefInflateSafeTY ZApiInst ZTaintI ZSyncRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [the same relation as A/Z_zriAF.IRELF; restated here because a P text does not import from A/] *)
Definition IRELF (s_a : inflate_state) (x : istream) : Prop := ICALLF s_a (iz_s x).

Definition zr_i_defF (m : mem) (S : Z) (LBz : list block) (x : istream) : Prop :=
  exists (s_a : inflate_state) (L : ilay) (w : option bptr) (sp_ : bptr),
    il_S L = S
    /\ LBz = iblk_list w (il_Aw L) sp_ (il_As L)
    /\ (w = None <-> is_window_blk s_a = None)
    /\ IREPq m L s_a (iz_z x)
    /\ IRELF s_a x
    /\ ATY s_a
    /\ PATIqF s_a.

Lemma zr_i_defF_frame : forall m m' S LBz is, zr_i_defF m S LBz is ->
  (forall a, 0 <= a < 2^64 -> (S + 48 <= a < S + 112 \/ in_block LBz a) ->
     m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
  zr_i_defF m' S LBz is.
Proof.
  intros m m' S LBz x (s_a & L & w & sp_ & ES & EL & HW & HR & HI & HRe & HP) AG.
  exists s_a, L, w, sp_. repeat (split; [assumption|]). split; [|repeat (split; [assumption|]); assumption].
  pose proof HR as [HZ HS]. pose proof (ist_lay _ _ _ HS) as [(s1 & _ & s2 & _) HLW].
  apply (IREPq_agree m); [exact HR| |].
  - split.
    + intros a Ha. apply AG; [lia|]. right. subst LBz. exists (sp_, il_As L, 7176). split.
      * unfold iblk_list. apply in_or_app. right. left. reflexivity.
      * unfold blk_addr, blk_size. cbn [fst snd]. lia.
    + intros NE. destruct (HLW NE) as [(w1 & _ & w2 & _) _]. destruct w as [wp|]; [|exfalso; apply NE; apply HW; reflexivity].
      intros a Ha. apply AG; [lia|]. right. subst LBz. exists (wp, il_Aw L, 32768). split.
      * unfold iblk_list. apply in_or_app. left. left. reflexivity.
      * unfold blk_addr, blk_size. cbn [fst snd]. lia.
  - destruct HZ as (dt & p3 & resv & HZ). pose proof (rw_cells_bound psegs m _ _ HZ) as B.
    match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
    intros a Ha. apply AG; [lia|]. left. lia.
Qed.

Lemma zr_i_defF_stream : forall m S LBz is, zr_i_defF m S LBz is -> exists j : list byte, rw_cells psegs m (S + 48) [CB 64 j].
Proof.
  intros m S LBz x (s_a & L & w & sp_ & ES & _ & _ & [(dt & p3 & resv & HZ) _] & _). subst S.
  destruct (rw_cells_forget psegs m _ _ HZ) as (j & Hj). exists j. exact Hj.
Qed.

(* [the model state of a represented stream: INV, and inflateSync's no-free and reqwrap facts] *)
Lemma zr_i_defF_isync : forall m S LBz is, zr_i_defF m S LBz is ->
  INV (iz_s is) /\ is_wbits (iz_s is) = is_reqbits (iz_s is) /\ is_wbits (iz_s is) <> 0 /\ is_reqwrap (iz_s is) = 5.
Proof.
  intros m S LBz x (s_a & L & w & sp_ & _ & _ & _ & _ & HI & _ & HP).
  destruct HI as (HQ & _ & _ & I2 & ERW & ERB).
  unfold IEQ in HQ. cbv zeta in HQ.
  destruct HQ as ((_ & _ & _ & _ & _ & _ & _ & _ & Qwbits & _) & _).
  destruct HP as (_ & PB & _ & _ & _ & _ & _ & _ & PRW & PRB).
  split; [exact I2|]. split; [lia|]. split; lia.
Qed.
