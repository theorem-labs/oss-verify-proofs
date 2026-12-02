(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsCursorCloseAU DeflateParamsStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdHeapKitA ZdRepA ZdRepLawsA A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From Stdlib Require Import Permutation.
Import ListNotations. Local Open Scope Z_scope.
Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Rep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Lemma outside_writes : forall W x, Forall (fun iv : Z * Z => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH x H2)].
Qed.

Section Writes.
Context {rc:runConstT}.
#[local] Abbreviation AHEAPa := (Heap.AHEAP AI).
#[local] Abbreviation CI := (Heap.aci AI).
  Lemma la_lbl_neq4 : forall L RNG st F LA LBL m b b', AHEAPa L RNG st (LBa F LA LBL) m -> In b LA -> In b' LBL ->
    to_ablock b <> to_ablock b'.
  Proof.
    intros L RNG st F LA LBL m b b' HP Hb Hb'.
    pose proof (Heap.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (E1 : LBa F LA LBL = map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))
      by (unfold LBa; rewrite !map_app, <- !app_assoc; reflexivity).
    rewrite E1 in ND.
    exact (nodup_app_neq _ _ _ _ ND (in_map _ _ _ (in_or_app _ _ _ (or_intror Hb)))
             (in_or_app _ _ _ (or_introl (in_map _ _ _ Hb')))).
  Qed.


Local Lemma ordinary_cursors F RNG (d:DS) s m m' c slot z ds hn pv W :
  actx_siteA F -> MemInvAc LR HP AI F RNG d s m c -> dinv d ->
  (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some(ZO_def z ds);h_n:=hn|} ->
  nthN slot (pws c) 0=pv ->
  munch W m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  Forall (fun iv:Z*Z => fst iv<snd iv /\
     ((forall a,fst iv<=a<snd iv -> Rep.cur_ivlA pv a) \/ (ac_lo F<=fst iv /\ snd iv<=ac_sp F))) W ->
  (exists ni ai no ao,Rep.zs_curwA m' pv ni ai no ao) ->
  MemInvAc LR HP AI F RNG d s m' c /\ presFA AI F (winVA F) m m'.
Proof.
  intros AOK MC DI SLT NTH PWSL MU WM MI' FW CW.
  destruct (DeflateParamsStreamA.stream F RNG d s m c slot z ds hn pv MC SLT NTH PWSL)
     as (LA & LBL & errv & HA & p & A & k & MO & LX & SREP & INL & EPV & BSZ & ABR & R1 & R2 & SH).
  pose proof MO as (_ & _ & _ & _ & _ & heap & _ & AEF & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK & _ & RT & _).
  fold (LBa F LA LBL) in heap.
  pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
  pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold ARM_STACK_A in ALS. unfold ATOP_MIN in AL. unfold ATOP_MAX in AH.
  set (sp:=ac_sp F).
    pose proof ABR as (BK & K0 & BT & A16).
    unfold Base.ablk, Base.AIMG_HI,
      Base.KLS in BK.
    assert (CURB : forall a, cur_ivlA pv a -> pv <= a < pv + 36) by (intros a Ha; unfold cur_ivlA in Ha; lia).
    assert (INL' : In (p, A, k) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INL).
     
    assert (heap' : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m').
    { eapply Heap.AI_frame; [exact heap| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|SK]); cbn [fst snd] in *;
        unfold Heap.aclient_range,
          Heap.aclient_app_range.
      - right; left. exists (to_ablock (p, A, k)). split; [apply In_LBa_l; exact INL'|].
        cbn [to_ablock Base.ab_addr Base.ab_size].
        cbn [fst snd]. pose proof (CURB l (CU l ltac:(lia))). pose proof (CURB (h - 1) (CU (h - 1) ltac:(lia))). lia.
      - left; left. lia. }
    assert (AEF' : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d).
    { eapply ZdHeapKitA.aef_cells_munchI;[exact AEF|exact MU|exact WM|].
      intros x n area. eapply deflateReset_siteSA_proof.disjoint_forallDR.
      eapply Forall_impl;[|exact FW]. intros [l h] (nonempty & [field|stack]); cbn [fst snd] in *.
      - pose proof (CURB l (field l ltac:(lia))). unfold PAEF_BLOCK,PAEF_EXT in area. lia.
      - unfold PAEF_BLOCK,PAEF_EXT in area. lia. }
    assert (RT' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m').
    { eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|].
      intros x Hx. try lazymatch type of Hx with ?page x => unfold page in Hx end. apply outside_writes. eapply Forall_impl; [| exact FW].
      intros [l h] (LH & [CU|SK]) Hin; cbn [fst snd] in *.
      - pose proof (CURB x (CU x Hin)). lia.
      - lia. }
     
    assert (SHR : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < HIGHMEM_LO).
    { intros a' Ha'. rewrite shadow_of_div. unfold SHB, HIGHMEM_LO. Z.div_mod_to_equations. lia. }
     
    assert (FRM : forall a, 0 <= a < 2^64 ->
               Heap.aclient_addr CI (LBa F LA LBL) sp a ->
               ~ (Rep.fp_strmA pv a \/ Rep.fp_blksA (Rep.bmapA (d_blocks d) LBL) (Rep.def_blksA ds) a) ->
               m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)).
    { intros a R CL NX. split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
      apply outside_writes. eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|SK]) Hin; cbn [fst snd] in *.
      - apply NX. left. unfold fp_strmA. pose proof (CURB a (CU a Hin)). lia.
      - unfold Heap.aclient_addr,
          Base.in_ranges, Base.in_block,
          Base.in_fake in CL.
        destruct CL as [CL|[CL|[CL|CL]]].
        + lia.
        + destruct CL as (iv & Hiv & R0).
          pose proof (Heap.AI_aci_img AI iv Hiv) as X.
          unfold Base.AIMG_HI in X. lia.
        + destruct CL as (b & Hb & R0).
          pose proof (Heap.AI_block_bounds AI _ _ _ _ _ b heap Hb) as X. lia.
        + destruct CL as (a' & Ha' & EA).
          assert (A' : 0 <= a' < 2^47).
          { destruct Ha' as [X|[(iv & Hiv & R0)|(cls & FA & fn & Hb & R0)]]; [lia| |].
            - pose proof (Heap.AI_aci_img AI iv Hiv).
              pose proof (Heap.AI_aci_lo AI iv Hiv).
              unfold Base.AIMG_HI in *. lia.
            - pose proof (Heap.AI_block_bounds AI _ _ _ _ _ _ heap Hb) as X.
              cbn [Base.ab_addr Base.ab_size]
                in X. unfold Base.AIMG_HI in X. lia. }
          subst a. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hin.
          rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin. clear - Hin A' SK ALO AL.
          Z.div_mod_to_equations. lia. }
     
    assert (SREP' : ZdRepA.srep_defA m' (bmapA (d_blocks d) LBL) HA pv z ds).
    { eapply ZdRepLawsA.srep_defA_cur_frame; [exact SREP| | exact CW].
      intros a R P. split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
      apply outside_writes. eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|SK]) Hin; cbn [fst snd] in *.
      - pose proof (CURB a (CU a Hin)) as CA.
        destruct P as [[FS NC]|[FB|(a' & Ha' & EA)]].
        + exact (NC (CU a Hin)).
        + destruct FB as (b0 & bl0 & Hb0 & Hbl0 & R0).
          pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
          assert (NEb : to_ablock (p, A, k) <> to_ablock bl0) by exact (la_lbl_neq4 _ _ _ F LA LBL m _ _ heap INL INb).
          pose proof (blkA_disjoint AI _ _ _ F LA LBL m _ _ heap (In_LBa_l _ _ _ _ INL')
                        (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) NEb) as D.
          destruct bl0 as [[p1 A1] k1].
          cbn [to_ablock Base.ab_addr Base.ab_size]
            in D.
          cbn [fst snd] in D. unfold ab3_addr, ab3_size in R0. cbn [fst snd] in R0. lia.
        + assert (A' : 0 <= a' < 2^47).
          { destruct Ha' as [FS|(b0 & bl0 & Hb0 & Hbl0 & R0)]; [unfold fp_strmA in FS; lia|].
            pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
            destruct (blkA_range AI _ _ _ F LA LBL m bl0 heap
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) as (X1 & X2 & X3).
            unfold Base.ablk, Base.AIMG_HI,
              Base.KLS in X1. lia. }
          pose proof (SHR a' A') as SR. subst a. unfold HIGHMEM_LO, SHB in *. lia.
      - destruct P as [[FS _]|[FB|(a' & Ha' & EA)]].
        + unfold fp_strmA in FS. lia.
        + destruct FB as (b0 & bl0 & Hb0 & Hbl0 & R0).
          pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
          destruct (blkA_range AI _ _ _ F LA LBL m bl0 heap
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) as (X1 & X2 & X3). lia.
        + assert (A' : 0 <= a' < 2^47).
          { destruct Ha' as [FS|(b0 & bl0 & Hb0 & Hbl0 & R0)]; [unfold fp_strmA in FS; lia|].
            pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
            destruct (blkA_range AI _ _ _ F LA LBL m bl0 heap
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) as (X1 & X2 & X3).
            unfold Base.ablk, Base.AIMG_HI,
              Base.KLS in X1. lia. }
          pose proof (SHR a' A') as SR. subst a. unfold HIGHMEM_LO, SHB in *. lia. }

  assert (stk':stk psegsAUS m' (ac_lo F) sp).
  { eapply A_dkitF.stk_wmonoA;[exact STK|lia|exact WM]. }
  eapply (DriverAstrDeflateParamsCursorCloseAU.close F RNG d s m m' c LA LBL errv HA slot z ds hn pv sp);
    first [exact AOK|exact MO|exact DI|exact LX|exact SLT|exact NTH|exact PWSL|exact SREP'|exact heap'|exact AEF'|exact MI'|exact RT'|exact stk'|exact FRM|unfold sp;lia].
Qed.
End Writes.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrImageAU.
Theorem cursors {rc:runConstT} F R (d:DS) s m mx c slot z ds n pv W :
  actx_siteA F -> MemInvAc DriverAstrRepAU.rep HP AI F R d s m c -> dinv d ->
  (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some(ZO_def z ds);h_n:=n|} ->
  nthN slot (pws c) 0=pv ->
  munch W m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
  Forall (fun iv:Z*Z=>fst iv<snd iv /\
    ((forall a,fst iv<=a<snd iv -> Rep.cur_ivlA pv a) \/ (ac_lo F<=fst iv /\ snd iv<=ac_sp F))) W ->
  (exists ni ai no ao,Rep.zs_curwA mx pv ni ai no ao) ->
  MemInvAc DriverAstrRepAU.rep HP AI F R d s mx c /\ presFA AI F (winVA F) m mx.
Proof.
  intros site strong di small member ptr writes mono memory inside fields.
  apply DriverAstrRepAU.cells in strong as [ordinary string].
  destruct (ordinary_cursors F R d s m mx c slot z ds n pv W site ordinary di small member ptr writes mono memory inside fields)
    as (inv & kept). split;[|exact kept]. apply DriverAstrRepAU.cells. split;[exact inv|].
  destruct (DeflateParamsStreamA.stream F R d s m c slot z ds n pv ordinary small member ptr)
    as (la & lb & er & ha & bp & a & k & _ & _ & _ & _ & addr & span & (block & rest) & _).
  pose proof (proj1 (Base.ablk_lin _ _ block)) as low. unfold Base.AIMG_HI in low.
  pose proof site as (_ & floor & _). pose proof (@ATOP_lo rc). unfold ATOP_MIN in *.
  eapply DriverAstrImageAU.preserved;[exact writes|exact mono| |exact string].
  apply deflateReset_siteSA_proof.disjoint_forallDR. eapply Forall_impl;[|exact inside].
  intros [l h] (range & [cursor|stack]);cbn [fst snd] in *;left.
  - specialize (cursor l ltac:(lia));unfold Rep.cur_ivlA in cursor;lia.
  - change AddrAUS.img_hi with 7831552;lia.
Qed.
