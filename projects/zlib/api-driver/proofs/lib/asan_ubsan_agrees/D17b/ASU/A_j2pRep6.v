From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepQP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AQConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Lemma asegs_readable : forall z seg, 0 <= z -> find_segment asegs z 1 = Some seg -> seg_readable seg = true.
Proof.
  intros z seg Hz F. rewrite (AImg.a_find_segment_1 z Hz) in F.
  repeat (match type of F with (if ?c then _ else _) = _ => destruct c end); try discriminate F;
    injection F as <-; vm_compute; reflexivity.
Qed.

Lemma wview_mrd : forall (m : mem) (a : word), wview asegs m a <> None -> exists b, mrd asegs m a = Some b.
Proof.
  intros m a H. unfold mrd. destruct (m a) as [b|] eqn:E; [eexists; reflexivity|].
  unfold wview in H. rewrite E in H. unfold seg_rom, memory_read. change (Z.of_N 1) with 1.
  pose proof (bv_unsigned_in_range 64 a) as R.
  destruct (find_segment asegs (bv_unsigned a) 1) as [seg|] eqn:F; [|congruence].
  rewrite (asegs_readable _ _ (proj1 R) F).
  destruct (seg_writable seg); [|congruence].
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at _ _) as [b|]; [eexists; reflexivity | congruence].
Qed.

Section JR6.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

  Lemma j_img_stk : forall lo hi, 0 <= lo <= hi -> hi <= 2 ^ 64 ->
    existsb (mwr_covers lo (hi - lo)) asan_mem_facts = true -> stk asegs m lo hi.
  Proof using J usp.
    intros lo hi H1 H2 HE. pose proof (j_wr en inp w V m mo J lo (hi - lo) HE ltac:(lia)) as (W0 & W1 & W2).
    split; [lia|]. split; [lia|]. intros a Ha.
    specialize (W2 (a - lo) ltac:(lia)). replace (lo + (a - lo)) with a in W2 by lia.
    split; [exact W2 | exact (wview_mrd m _ W2)].
  Qed.

  Lemma j_aquar : ARepQ.AQUAR L (jst L) jX m.
  Proof using J U rc usp.
    apply ARepQP.AQUAR_init; try reflexivity.
    - unfold ARepQ.aquar_glob_const. split; jauto en inp w V m mo J.
    - unfold AQConst.aq_tcache, L, ABase.al_t, jL. cbn [ABase.al_V]. unfold jV. cbn [Nat.eqb].
      apply (rw_cells_recast asegs m _ [CB 32 (zeros 32)]); [| cbn; repeat split; exact I | reflexivity | reflexivity].
      change 32%nat with (Z.to_nat 32). apply (j_tzero en inp w V m mo J); lia.
    - jauto en inp w V m mo J.
    - unfold ARepQ.aintal. split; [jauto en inp w V m mo J|]. split; [|intros H; discriminate H].
      apply j_img_stk; [unfold AQConst.AIA_BASE, AQConst.AIA_SIZE; lia | unfold AQConst.AIA_BASE, AQConst.AIA_SIZE; lia
                       | vm_compute; reflexivity].
    - intros b Hb. inversion Hb.
  Qed.
End JR6.
