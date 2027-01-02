                                                                                                             
                                    
                                                                                                                                                                        
                                                                                                           
                                                             
                                                                                                                    
                                                                                                                   
                              
                                                                                                                              
                                                                                                                   
                                                        
                                                                                                              
                                                                                                                     
                                                                                                               
                                       
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA ShadowWrA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JS.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Lemma j_mfc : Forall (mfact_ok asegs V m) asan_mem_facts.
  Proof using J. pose proof (j_mf _ _ _ _ _ _ J) as H. apply Forall_app in H. exact (proj1 H). Qed.

  Lemma j_find : forall f, existsb (mfact_eqb f) asan_mem_facts = true -> mfact_ok asegs V m f.
  Proof using J. intros f H. exact (mfact_find asegs V m _ f j_mfc H). Qed.

                                                                                                                   
  Definition j_shlo : Z := 4096 * V 0%nat + 512 * V 10%nat + 2146402304.

  Lemma j_stack_sh0 : forall s, j_shlo <= s < 17594333495296 -> m (wa s) = Some (Z_to_bv 8 0).
  Proof using J.
    intros s Hs.
    pose proof (j_find (MZeroS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304))
                              (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10)))
                                    (ZLit 17592187092992)))
                       ltac:(vm_compute; reflexivity)) as H.
    cbn [mfact_ok zv] in H. unfold j_shlo in Hs.
    specialize (H (s - (4096 * V 0%nat + 512 * V 10%nat + 2146402304)) ltac:(lia)).
    replace (4096 * V 0%nat + 512 * V 10%nat + 2146402304 + (s - (4096 * V 0%nat + 512 * V 10%nat + 2146402304)))
      with s in H by lia. exact H.
  Qed.

  Lemma j_stack_shw : forall s n, j_shlo <= s -> s + n <= 17594333495296 -> 0 <= n -> wr_at asegs m s n.
  Proof using J.
    intros s n H1 H2 H3.
    pose proof (j_find (MWrS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304))
                             (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10)))
                                   (ZLit 17592187092992)))
                       ltac:(vm_compute; reflexivity)) as H.
    cbn [mfact_ok zv] in H. unfold j_shlo in H1. destruct H as (W1 & W2 & W3).
    split; [lia|]. split; [lia|]. intros i Hi.
    specialize (W3 (s + i - (4096 * V 0%nat + 512 * V 10%nat + 2146402304)) ltac:(lia)).
    replace (4096 * V 0%nat + 512 * V 10%nat + 2146402304 + (s + i - (4096 * V 0%nat + 512 * V 10%nat + 2146402304)))
      with (s + i) in W3 by lia. exact W3.
  Qed.

                                                          
  Lemma j_shw_rng : forall P len, 32768 * V 0%nat + 4096 * V 10%nat - 8388608 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
    j_shlo <= shadow_of P /\ shadow_of P + Z.of_nat (nshz P len) <= 17594333495296.
  Proof using .
    intros P len H1 H2 H3. unfold j_shlo, shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia.
    change (2 ^ 3) with 8. rewrite Z2Nat.id.
    2:{ assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
    assert (A1 : 4096 * V 0%nat + 512 * V 10%nat - 1048576 <= P / 8).
    { apply Z.div_le_lower_bound; lia. }
    assert (A2 : (P + len - 1) / 8 < 17592186044416).
    { apply Z.div_lt_upper_bound; lia. }
    lia.
  Qed.

  Lemma j_shz0 : forall P len, 32768 * V 0%nat + 4096 * V 10%nat - 8388608 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
    shz0 asegs m P len.
  Proof using J.
    intros P len H1 H2 H3. destruct (j_shw_rng P len H1 H2 H3) as [R1 R2].
    pose proof (j_V _ _ _ _ _ _ J 0%nat). pose proof (j_V _ _ _ _ _ _ J 10%nat).
    unfold j_shlo in R1. unfold shz0, u8ro, bytes_at. rewrite repeat_length.
    split; [lia|]. split; [lia|].
    intros i Hi. rewrite nth_error_repeat by exact Hi. unfold mrd.
    rewrite (j_stack_sh0 (shadow_of P + Z.of_nat i) ltac:(unfold j_shlo; lia)). reflexivity.
  Qed.

  Lemma j_shw : forall P len, 32768 * V 0%nat + 4096 * V 10%nat - 8388608 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
    shw asegs m P len.
  Proof using J.
    intros P len H1 H2 H3. destruct (j_shw_rng P len H1 H2 H3) as [R1 R2].
    unfold shw. apply j_stack_shw; lia.
  Qed.
End JS.
