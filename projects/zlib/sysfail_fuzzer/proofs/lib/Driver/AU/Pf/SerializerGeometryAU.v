(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
Module G := ser_gz_kind_SAU.
Section Geometry.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
    (RNG : footprint) (SPF f S lo W : Z).
Let sp := SPF + -160.
Let q := shadow_of f.
Let QS := shadow_of S.
Let BL := fb f :: LB.
Definition child := A_vnvA.vnv_entW L lo sp ++ [(S,S+20)].
Definition writes := (sp,SPF)::child.
Definition scratch := [(f,f+512);(q,q+64);(S,S+20);(sp-16,SPF)].
Definition ranges (a b : Z) := (f+8<=a /\ b<=f+504) \/ (q<=a /\ b<=q+64) \/
    (sp-16<=a /\ b<=sp+48) \/ (S<=a /\ b<=S+20).
Definition protect := forall x, 0<=x<2^64 -> A_serKeptA.ser_keptA LB writes x -> outside scratch x.
Definition geom := G.gz_geom_data SPF f S lo W.
Lemma geometry m :
  gz_scalar_preSAU AI L st BL RNG S QS sp lo W [] m ->
  8352<=W -> SPF<=S -> ATOP+4096<=lo -> f mod 64=0 ->
  ABase.al_fake L<=f -> f+512<=ABase.al_fake L+AFake_iface.FAKESZ ->
  geom /\ protect.
Proof.
  intros PRE WMIN SPS LA0 F64 FB0 FBE.
    pose proof PRE as (S8 & SH & S47 & EQS & SP_S & SP32 & IMG & LA & ROOM & W0 & W32 & SPH & ST & MI & BASE & UA & UG & HA & BK & FKR & TOP & SZ & FREE & ZS & SC & RST & RI & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (ABF : ABase.ablk f (f+512)) by exact (BK (fb f) (or_introl eq_refl)).
    pose proof (ABase.ablk_lin _ _ ABF) as (FI & F0 & FAT & FH).
    assert (FZ : f+512 <= SHB \/ HIGHMEM_LO <= f) by (clear - ABF;unfold ABase.ablk,ABase.KLS,SHB,HIGHMEM_LO in *;lia).
    assert (QZ : SHB <= q /\ q+64 <= HIGHMEM_LO) by (unfold q; rewrite ShzArithA.shadow_of_div; clear - F0 FH; unfold SHB,HIGHMEM_LO;Z.div_mod_to_equations;lia).
    assert (Iband : 0 < AddrAUS.img_hi < SHB) by (vm_compute;easy).
    assert (Gtop : HIGHMEM_LO <= ATOP) by (clear - AL; unfold HIGHMEM_LO;lia).
    assert (F8 : f mod 8 = 0) by (clear - F64; Z.div_mod_to_equations;lia).
    assert (SP : 0 <= sp < 2^64) by lia.
    assert (SUBSP : sp+160 = SPF) by (unfold sp;lia).
    assert (Rstk : rng RNG lo (sp-lo)) by (eapply rng_sub; [exact RST|lia|lia]).
    assert (QE : q+64 <= shadow_of (sp-W)) by (unfold q; rewrite !ShzArithA.shadow_of_div; clear - F64 FAT LA ROOM;Z.div_mod_to_equations;lia).
    assert (SW : SHB <= shadow_of (sp-W) /\ shadow_of (sp-W)+Z.of_nat (nshz (sp-W) W) <= HIGHMEM_LO).
    { rewrite ShzArithA.nshz_val by lia. rewrite !ShzArithA.shadow_of_div. unfold HIGHMEM_LO,SHB in *. clear - SPH WMIN LA ROOM AL;Z.div_mod_to_equations;lia. }
    assert (QSS : q+64 <= QS /\ SHB <= QS /\ QS+3 <= HIGHMEM_LO).
    { unfold q,QS; rewrite !ShzArithA.shadow_of_div. clear - S47 SH F64 FAT S8 LA ROOM WMIN SP_S. unfold SHB,HIGHMEM_LO in *;Z.div_mod_to_equations;lia. }
    assert (QSEP : q+64 <= f \/ f+512 <= q) by lia.
    assert (Gimg : A_SHGOT+8 <= AddrAUS.img_hi /\ A_SHVAR+8 <= AddrAUS.img_hi /\ A_UAR+4 <= AddrAUS.img_hi /\ RtCellsA.A_UARGOT+8 <= AddrAUS.img_hi) by (vm_compute;easy).
  split.
  - unfold geom,G.gz_geom_data; repeat (split;[assumption|]); assumption.
  - intros x XR K. pose proof (G.gz_small_out AI L st LB RNG SPF f S lo W m PRE F64 FB0 FBE x XR) as OUT.
    assert (K0 : A_serKeptA.ser_keptA LB child x).
    { eapply A_serKeptA.ser_kept_sub; [|exact K]. intros y H. exact (proj2 H). }
    specialize (OUT K0). change (outside [(f,f+512);(q,q+64);(S,S+20);(sp-16,sp)] x) in OUT.
    unfold scratch. cbn [outside] in OUT |- *. destruct OUT as (OF' & OQ & OS & Osp & _).
    repeat (split;[assumption|]). split;[|exact I].
    destruct K as [[OX _]|[(b & B & BX)|(a & (c & fp & n & B & RA) & E)]].
    + clear - OX Osp. lia.
    + pose proof (BK _ (or_intror B)) as AB. pose proof (ABase.ablk_lin _ _ AB). clear - BX H ROOM WMIN LA0; lia.
    + pose proof (BK _ (or_intror B)) as AB. pose proof (ABase.ablk_lin _ _ AB) as (L1 & L2 & M1 & M2).
      cbn [ABase.ab_addr ABase.ab_size] in M1,M2,L1,L2. rewrite E,ShzArithA.shadow_of_div.
      clear - M1 M2 L1 L2 RA ROOM WMIN LA0 AL;unfold SHB;Z.div_mod_to_equations;lia.
Qed.

Lemma away D a n : Forall (fun i : Z*Z => ranges (fst i) (snd i)) D ->
   (forall l u, ranges l u -> a+n<=l \/ u<=a) -> disjoint_from D a n.
Proof. intros F P. induction F as [|[l u] t X _ IH]; [exact I|split; [apply P,X|exact IH]]. Qed.
Lemma outside_writes D x : Forall (fun i : Z*Z => ranges (fst i) (snd i)) D ->
  outside scratch x -> outside D x.
Proof.
  intros F O. unfold scratch in O. cbn [outside] in O. induction F as [|[l u] t X _ IH];[exact I|].
  split; [|exact IH]. unfold ranges in X; cbn [fst snd] in X. clear - X O. lia.
Qed.
Lemma client D : f mod 64=0 -> geom -> Forall (fun i : Z*Z => ranges (fst i) (snd i)) D ->
  Forall (fun i : Z*Z => AMalloc_iface.aclient_range (AMalloc_iface.aci AI) BL (ATOP+4096) (fst i) (snd i-fst i)) D.
Proof.
  intros F64 GE F. induction F as [|[l u] t X _ IH]; [constructor|constructor;[|exact IH]].
  eapply (@G.gz_ranges_client rc AI LB SPF f S l u);[exact F64|].
  unfold geom,G.gz_geom_data in GE. unfold ranges in X. cbn [fst snd] in X.
  change (ATOP+4096<=l /\ u<=2^47 \/ f<=l /\ u<=f+512 \/ q<=l /\ u<=q+64).
  clear -X GE;unfold sp,q in *;lia.
Qed.
End Geometry.
