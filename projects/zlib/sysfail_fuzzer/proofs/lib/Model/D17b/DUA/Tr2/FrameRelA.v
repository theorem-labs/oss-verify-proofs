(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase ARep AFake_iface AFake_arep AHeapP AInstance AInstanceF AInstanceM AMalloc_iface AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Import Segs6a FrameA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section R. Context {rc : runConstT}.

Lemma fk_fsize_mod8 : forall c, 0 <= c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c mod 8 = 0.
Proof.
  intros c Hc. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize.
  rewrite Z.pow_add_r by lia. change (2 ^ 6) with 64.
  rewrite <- Z.mul_mod_idemp_l by lia. reflexivity.
Qed.

Theorem fake_release_AHI :
  fake_release_a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AHeapP.AHEAP_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstance.AHI).
Proof.
  intros L RNG st LB m m' c F H AG NN FL.
  set (n := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c) in *.
  set (fa := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L c F) in *.
   
  pose proof H as (_ & _ & _ & HFK). cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstance.AHI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ARep.ah_fake] in HFK.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.afake_lb L _ m c F n HFK (or_introl eq_refl))
    as (Hc & _ & Npos & F64 & _).
  assert (N8 : n mod 8 = 0) by (apply fk_fsize_mod8; lia).
   
  set (m2 := fun x : word => if bv_eqb x (Z_to_bv 64 fa) then m x else m' x).
  assert (H2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AHeapP.AHEAP_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstance.AHI
                 L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F n :: LB) m2).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_frame L RNG st _ m m2 [(F, F + n); (shadow_of F, shadow_of F + n / 8)] H).
    -  
      intros x Hx. cbn [outside] in Hx. destruct Hx as (O1 & O2 & _). unfold m2.
      destruct (bv_eqb x (Z_to_bv 64 fa)) eqn:E; [reflexivity|].
      apply AG. cbn [in_franges]. intros [I1|[I2|[I3|[]]]]; [lia|lia|].
       
      assert (Ex : x = Z_to_bv 64 fa) by (rewrite <- (Z_to_bv_bv_unsigned _ x); f_equal; lia).
      subst x. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_eqb_refl in E. discriminate.
    -  
      intros x Hx. unfold m2. unfold wview in *.
      destruct (bv_eqb x (Z_to_bv 64 fa)); [exact Hx|].
      destruct (m' x) eqn:E1; [discriminate|].
      destruct (m x) eqn:E0; [exfalso; apply (NN x); [rewrite E0; discriminate| exact E1]| exact Hx].
    -  
      constructor; [|constructor; [|constructor]]; cbn [fst snd].
      + left. right. right. exists c, F, n. split; [left; reflexivity|]. lia.
      + right. right. right. right. exists c, F, n. split; [left; reflexivity|].
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_arep.fake_release_P _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstance.AHI_laws
                L RNG st LB m2 c F n H2) as H3.
  

  assert (EQ : forall x, m' x = write_to_mem m2 (wa fa) [Z_to_bv 8 0] x).
  { intros x. cbn [write_to_mem]. unfold m2, wa.
    destruct (bv_eqb x (Z_to_bv 64 fa)) eqn:E.
    - unfold bv_eqb in E. apply Z.eqb_eq, bv_eq in E. subst x. exact FL.
    - reflexivity. }
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_frame L RNG st LB _ m' [] H3).
  - intros x _. exact (EQ x).
  - intros x Hx. unfold wview in *. rewrite EQ. exact Hx.
  - constructor.
Qed.

End R.
