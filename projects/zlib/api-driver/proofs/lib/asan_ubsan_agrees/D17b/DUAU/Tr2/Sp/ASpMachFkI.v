                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                          
                                                                                                                 
                                                                                                                        
                                                                                                                 
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI.
Open Scope Z_scope.

Section FkI.
  Context {rc : runConstT}.

                                                    
  Lemma hfake3_I : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP ASpMachI.AI_I L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0
    /\ ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ).
  Proof.
    intros L RNG st LB m H. unfold ASpMachI.AI_I in H. rewrite AInstanceF.AI_of_E in H.
    pose proof (AInstanceF.AHI_fake_geo L RNG st LB m H) as (G0 & G1 & _).
    pose proof (ABase.ablk_lin _ _ G1) as (B1 & B2 & B3 & B4).
    split; [| split; [| exact G1]].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng. destruct G1 as [(A1 & A2) | (A1 & A2)].
      + left. unfold ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. lia.
      + right. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO. lia.
    - apply Z.mod_divide in G0; [| lia]. apply Z.mod_divide; [lia |].
      destruct G0 as [q Eq]. exists (512 * q). lia.
  Qed.

                                                                 
  Lemma hfake2_I : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP ASpMachI.AI_I L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0.
  Proof.
    intros L RNG st LB m H. destruct (hfake3_I L RNG st LB m H) as (A & B & _). split; [exact A | exact B].
  Qed.
End FkI.
