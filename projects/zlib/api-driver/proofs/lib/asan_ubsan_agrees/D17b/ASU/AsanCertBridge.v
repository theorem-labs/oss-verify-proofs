                                  
                                                                                                                                                                                                                                                                                 
                                                                                                        
                                                                                                                  
                                                                                                                
                                                                                                                 
                                       
                                                                                                                
                                                                                                                  
                                                                                                                   
                               
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_asan_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertNA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertNC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertN2f. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertN2t.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartup.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

                                                    
Lemma cb_SEGS : AHS.SEGS = ASEGS.
Proof. reflexivity. Qed.
Lemma cb_LIM : AHS.LIM = source_alloc_limit.
Proof. reflexivity. Qed.
Lemma cb_LIM_init : AHS.LIM = AsanInit.LIMIT.
Proof. reflexivity. Qed.
Lemma cb_XE : AHS.XE = AsanStartup.XE0.
Proof. reflexivity. Qed.
Lemma cb_XB : AHS.XB = AsanStartup.XB0.
Proof. reflexivity. Qed.
Lemma cb_XNS : forall nx, AHS.XNSc nx = XNS ASEGS BOTH nx source_alloc_limit.
Proof. intros nx. reflexivity. Qed.

Lemma cb_chk : forall IT nx HS start p,
  AHS.chk IT nx HS start p
  = check ASEGS IT BOTH nx source_alloc_limit (XNS ASEGS BOTH nx source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
      HS 0 400048 3000 None start p.
Proof.
  intros IT nx HS start p. unfold AHS.chk.
  rewrite (cb_XNS nx), cb_SEGS, cb_LIM, cb_XE, cb_XB. reflexivity.
Qed.

                                                              
Lemma cb_certA : forall r : bool,
  check ASEGS AHS.IT0n BOTH NX0 source_alloc_limit (XNS ASEGS BOTH NX0 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSA r) 0 400048 3000 None (both_init r) startup_plan = COk shapeA.
Proof. intros r. rewrite <- cb_chk. exact (certA r). Qed.

Lemma cb_certB : forall r : bool,
  check ASEGS AHS.ITBn BOTH 207 source_alloc_limit (XNS ASEGS BOTH 207 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSB r) 0 400048 3000 None (AHC.stB r) startup_plan_segA = COk shapeB.
Proof. intros r. rewrite <- cb_chk. exact (certB r). Qed.

Lemma cb_certC : forall r : bool,
  check ASEGS AHS.ITCn BOTH 344 source_alloc_limit (XNS ASEGS BOTH 344 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSC r) 0 400048 3000 None (AHC.stC r) startup_plan_segB = COk shapeC.
Proof. intros r. rewrite <- cb_chk. exact (certC r). Qed.

Lemma cb_certD : forall r : bool,
  check ASEGS AHS.ITDn BOTH 394 source_alloc_limit (XNS ASEGS BOTH 394 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSD r) 0 400048 3000 None (AHC.stD r) startup_plan_segC = COk shapeD.
Proof. intros r. rewrite <- cb_chk. exact (certD r). Qed.

                                                                                            
Lemma cb_shape2t : shape2t = shape2.
Proof. reflexivity. Qed.

Lemma cb_cert2 : forall r : bool,
  check ASEGS AHS.IT2n BOTH 453 source_alloc_limit (XNS ASEGS BOTH 453 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HS2 r) 0 400048 3000 None (AHC.st2 r) startup2_plan = COk shape2.
Proof.
  intros [|]; rewrite <- cb_chk.
  - rewrite <- cb_shape2t. exact cert2_t.
  - exact cert2_f.
Qed.

                                                 
Lemma cb_IT0n_ok : itab_sound ASEGS AHS.IT0n.
Proof. unfold AHS.IT0n. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.
Lemma cb_ITBn_ok : itab_sound ASEGS AHS.ITBn.
Proof. unfold AHS.ITBn. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.
Lemma cb_ITCn_ok : itab_sound ASEGS AHS.ITCn.
Proof. unfold AHS.ITCn. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.
Lemma cb_ITDn_ok : itab_sound ASEGS AHS.ITDn.
Proof. unfold AHS.ITDn. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.
Lemma cb_IT2n_ok : itab_sound ASEGS AHS.IT2n.
Proof. unfold AHS.IT2n. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.

                                                           
Lemma cb_nxA : (NX0 <= NX0)%nat.
Proof. apply le_n. Qed.
Lemma cb_nxB : (NX0 <= 207)%nat.
Proof. apply Nat.leb_le. reflexivity. Qed.
Lemma cb_nxC : (NX0 <= 344)%nat.
Proof. apply Nat.leb_le. reflexivity. Qed.
Lemma cb_nxD : (NX0 <= 394)%nat.
Proof. apply Nat.leb_le. reflexivity. Qed.
Lemma cb_nx2 : (NX0 <= 453)%nat.
Proof. apply Nat.leb_le. reflexivity. Qed.
