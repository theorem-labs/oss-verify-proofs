(*                      (claim            ; api r2         , ASan pin         , lps         ): DRAFT of
   D17b/DUA/Tr2/Sp/ASpMachFkI.v = THE r2 PORT of         D17b/DUA/Sp/ASpMachFkI.v (38 lines, replay count 0).                         
   (nothing mapped) and             ;                       D17b.DslSpec LibRepANoWin13 / BudConcA / BlkConcA -> D17b/DUA/Tr2
   (               ; 0 rewrites). Not yet compiled: it reaches AInstanceF (through ASpMachI.AI_I or directly), which
   is not placed. The older headers below describe the 11-15 text. *)
(*              (arm_machA's instance,           ): the fake-stack region facts the Zc mains take at the instance
   (unit-d's ZcC2MainA / ZcCMainA / ZcU2MainA Section hypothesis HFAKE): at AI_I the fake region is client memory in the
   amem sense, 8-aligned, and one ablk. All from AInstanceF.AHI_fake_geo (afake_geom: 4096-aligned, one ablk). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI.
Open Scope Z_scope.

Section FkI.
  Context {rc : runConstT}.

  (** the three-conjunct form (ZcU2MainA's HFAKE) *)
  Lemma hfake3_I : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP ASpMachI.AI_I L RNG st LB m ->
    LayoutA.amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0
    /\ ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ).
  Proof.
    intros L RNG st LB m H. unfold ASpMachI.AI_I in H. rewrite AInstanceF.AI_of_E in H.
    pose proof (AInstanceF.AHI_fake_geo L RNG st LB m H) as (G0 & G1 & _).
    pose proof (ABase.ablk_lin _ _ G1) as (B1 & B2 & B3 & B4).
    split; [| split; [| exact G1]].
    - unfold LayoutA.amem_rng. destruct G1 as [(A1 & A2) | (A1 & A2)].
      + left. unfold ABase.KLS, ShadowA.SHB in *. lia.
      + right. unfold LayoutA.HIGHMEM_LO. lia.
    - apply Z.mod_divide in G0; [| lia]. apply Z.mod_divide; [lia |].
      destruct G0 as [q Eq]. exists (512 * q). lia.
  Qed.

  (** the two-conjunct form (ZcC2MainA's and ZcCMainA's HFAKE) *)
  Lemma hfake2_I : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP ASpMachI.AI_I L RNG st LB m ->
    LayoutA.amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0.
  Proof.
    intros L RNG st LB m H. destruct (hfake3_I L RNG st LB m H) as (A & B & _). split; [exact A | exact B].
  Qed.
End FkI.
