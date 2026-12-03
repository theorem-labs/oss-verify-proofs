(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AInstLawsSA to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/AInstanceM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AMallocTail AInstanceFSA AMallocTailI AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA AHeapFp8LawA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface ADslRanges AciLocaleSA AInstanceMSA AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AHeapGapLawA GzRclientLawsA.
Import ListNotations.
Open Scope Z_scope.

Section Fp8AciA.
  Context {rc : runConstT}.

   
  Lemma fp8_at_AI_SA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AHeapFp8LawA.GZA_AHEAP_FP8
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AHeapFp8LawA.GZA_AHEAP_FP8.
    intros L RNG s LBs m [[p A] n] H Hin.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.to_ablockS in Hin.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size.
    cbn [fst snd] in Hin |- *.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMallocTailI.AI_SA_tail8 L RNG s LBs m p A n H Hin)
      as (bs & _ & LEN & R).
    rewrite LEN in R. exact R.
  Qed.

   
  Lemma aci_file_AI_SA :
    exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA)
               /\ fst iv <= AddrAS.d___stdout_FILE /\ AddrAS.d___stdout_FILE + 232 <= snd iv.
  Proof.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA_aci.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AciRowsSA.covb_ok. vm_compute. reflexivity.
  Qed.

   
  Lemma aci_buf_AI_SA :
    exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA)
               /\ fst iv <= (addr! (AddrAS.d_stdout__buf + 0x8)) /\ (addr! (AddrAS.d_stdout__buf + 0x8)) + 1024 <= snd iv.
  Proof.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA_aci.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AciRowsSA.covb_ok. vm_compute. reflexivity.
  Qed.
End Fp8AciA.

Section OriginA.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Definition row_okb (iv : Z * Z) : bool :=
  (0 <=? fst iv) && (snd iv + 4096 <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi).

Lemma aci_rows_okb : forallb row_okb (AMalloc_iface.aci AInstanceFSA.AI_SA) = true.
Proof. rewrite AInstanceFSA.AI_SA_aci. vm_compute. reflexivity. Qed.

Lemma aci_bounds : forall iv, In iv (AMalloc_iface.aci AInstanceFSA.AI_SA) ->
  0 <= fst iv /\ snd iv + 4096 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi.
Proof.
  intros iv Hin. pose proof aci_rows_okb as B. rewrite forallb_forall in B. specialize (B iv Hin).
  unfold row_okb in B. apply andb_prop in B. destruct B as [B1 B2].
  apply Z.leb_le in B1. apply Z.leb_le in B2. clear - B1 B2. lia.
Qed.

 
Lemma aclient_origin_at_AI_SA : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRclientLawsA.GZA_ACLIENT_ORIGIN rc
    (AMalloc_iface.AHEAP AInstanceFSA.AI_SA) (AMalloc_iface.aclient_addr (AMalloc_iface.aci AInstanceFSA.AI_SA)).
Proof.
 intros L R s br bs m sp y [[id A] n] H Sub Ik S C.
 change (In (ABase.mkABlock (ABase.ABHeap id) A n) br) in Ik.
 cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd].
 destruct (AMalloc_iface.AI_block AInstanceFSA.AI_SA L R s br m id A n H Ik) as (_ & (BR & _) & _).
 destruct (AMalloc_iface.AI_block_bounds AInstanceFSA.AI_SA L R s br m _ H Ik) as (IM & _ & CE).
 change (AddrAS.img_hi <= A) in IM. change (A+n <= ATOP) in CE.
 destruct C as [ST|[(iv & Iv & Yr)|[Bl|(u & Orig & Eq)]]].
 - left; lia.
 - right; left. destruct (aci_bounds iv Iv). lia.
 - right; right; left; exact Bl.
 - right; right; right. pose proof (@ATOP_hi rc) as TOP. pose proof (@ATOP_lo rc) as BOT.
   pose proof (@GzCallInstSA.gzc_img_below rc) as IU. change (AddrAS.img_hi <= ATOP) in IU.
   pose proof GzCallInstSA.gzc_img_pos as IL. change (0 <= AddrAS.img_hi) in IL.
   assert (U : 0 <= u < 2^47).
   { destruct Orig as [St|[(iv & Iv & Ur)|(cls & B & sz & Ib & Ur)]].
     - lia.
     - destruct (aci_bounds iv Iv). lia.
     - destruct (AMalloc_iface.AI_block_bounds AInstanceFSA.AI_SA L R s br m _ H (Sub _ Ib)) as (B0 & _ & B1).
       change (AddrAS.img_hi <= B) in B0. change (B+sz <= ATOP) in B1. lia. }
   pose proof (ABase.shad_in_band u U) as Sh.
   change (ABase.KLS+4096 <= AsanEmbed.shad u < Shadow.KHIGH) in Sh.
   subst y. change (A+n < AsanEmbed.shad u \/ AsanEmbed.shad u < Shadow.KHIGH <= A).
   pose proof (ABase.ablk_disj_band A (A+n) BR) as Band.
   change (A+n <= ABase.KLS \/ Shadow.KHIGH <= A) in Band.
   destruct Band as [EL|HA]; [left; lia|right; exact (conj (proj2 Sh) HA)].
Qed.
End OriginA.

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes Decode InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg AProto ABase ABytes ACanary ARep ARepKit ARepFrame ALayout
  AHeapP ARepExt AMalloc_iface ADepot_iface APoisonR_iface AQConst ARepQ ARepQP ASec ASecFacts ASecFrame ASecStore F_adepot AFake_iface
  AFake_arep AInstance F_apoison_remap F_amalloc_arep AMallocS AShadowChunks ADslRanges F_aalloc3g AFreeGeo AFreeRead AInstanceM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Set Keyed Unification.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section GapA.
  Context {rc : runConstT}.

   
  Lemma hb_fake_strict : forall H L RNG st LB m p A n,
    AHEAP_P H L RNG st LB m -> In (HB p A n) LB -> A + n < al_fake L \/ al_fake L + 11571200 < A.
  Proof.
    intros H L RNG st LB m p A n (ALO & _ & [X [AR BL]] & _) Hin.
    destruct AR as (WF & _). pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
    destruct (proj1 BL p A n Hin) as [(b & Hb & Sb & Ub & Nb)|(mb & ms & Lp & EA & G)].
    2: { cbn [sec_wf1] in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7). destruct G7 as (_ & _ & _ & _ & _ & _ & CF & _).
         pose proof (sec_facts n ltac:(lia) G6) as SF. subst A. unfold SEC_UOFF. clear -G3 G4 G5 CF SF. lia. }
    destruct (BUSY b Hb) as [CLB M]. rewrite Sb in M. destruct M as (N0 & FIT & _).
    destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & QR).
    pose proof (size_of_class_facts (xb_class b) CLB) as [QS _].
    assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
    { apply QR. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map_iff. exists b. split; [reflexivity|].
      apply filter_In. split; [exact Hb| apply Z.eqb_refl]. }
    pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -QS; lia) (proj1 Q1) KB) as (P5 & P4 & P0).
    pose proof (ad_fake_res L ALO) as D. pose proof (ao_space L ALO) as RSP. unfold adisj in D.
    pose proof (rounded_size_ge (xb_n b)) as RG. pose proof (rz_size_ge16 (xb_n b)) as RZ.
    subst A n. unfold xb_user, xb_alloc, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. clear -P5 P4 Q1 Q2 CLB RSP D N0 FIT RG RZ. lia.
  Qed.

   
  Lemma gap_heapI : forall L RNG st LB m p1 A1 n1 b2,
    AHEAP_I L RNG st LB m -> In (HB p1 A1 n1) LB -> In b2 LB -> b2 <> HB p1 A1 n1 ->
    A1 + n1 < ab_addr b2 \/ ab_addr b2 + ab_size b2 < A1.
  Proof.
    intros L RNG st LB m p1 A1 n1 b2 AH H1 H2 NE0.
    assert (NE : HB p1 A1 n1 <> b2) by (intros E; apply NE0; symmetry; exact E).
    pose proof AH as (ALO & _ & [X [AR BL]] & HFK). cbn [AHI ah_fake] in HFK.
    pose proof (ao_res L ALO) as ORS. pose proof (ao_fake L ALO) as OFK. pose proof (ad_fake_res L ALO) as D_f_res. unfold aobj, adisj in ORS, OFK, D_f_res.
    destruct b2 as [[p2|c2] A2 n2]; cbn [ab_addr ab_size].
    - assert (NEP : p1 <> p2).
      { intros <-. pose proof BL as (_ & _ & NDI & _).
        assert (E : HB p1 A1 n1 = HB p1 A2 n2).
        { apply (nodup_filter_map_inj (fun k => match k with ABHeap _ => true | _ => false end) ab_kind LB); try assumption; try reflexivity.
          unfold hb_ids in NDI. clear -NDI. induction LB as [|b LB IH]; cbn; [constructor|]. cbn in NDI.
          destruct b as [[q|c] B k]; cbn in NDI |- *; [| apply IH; exact NDI]. inversion NDI as [|q' l' NI ND']; subst. constructor; [| apply IH; exact ND'].
          intros Hin. apply NI. apply List.filter_In in Hin. destruct Hin as [Hin _]. apply in_map_iff in Hin. destruct Hin as (b' & Eb & Hb').
          apply in_flat_map. exists b'. split; [exact Hb'|]. destruct b' as [[q''|c''] B' k']; cbn in Eb |- *; [| discriminate]. injection Eb as ->. left; reflexivity. }
        exact (NE E). }
      destruct (hb_cases L st X LB m p1 A1 n1 ALO AR BL H1) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & _ & KB & P5 & P4 & R1 & R2)|(mb & ms & Lp & EA & G & _ & INC)];
      destruct (hb_cases L st X LB m p2 A2 n2 ALO AR BL H2) as [(b' & Hb' & Sb' & Ub' & Nb' & CLB' & NB' & FIT' & LV' & _ & KB' & P5' & P4' & R1' & R2')|(mb' & ms' & Lp' & EA' & G' & _ & INC')].
      + destruct AR as (WF & _). pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
        assert (NEB : b <> b') by (intros <-; apply NEP; rewrite Sb in Sb'; injection Sb' as E; exact E).
        pose proof (rounded_size_ge (xb_n b)) as RG. pose proof (rz_size_ge16 (xb_n b)) as RZ.
        pose proof (rounded_size_ge (xb_n b')) as RG'. pose proof (rz_size_ge16 (xb_n b')) as RZ'.
        pose proof (size_of_class_facts (xb_class b) CLB) as [QS _]. pose proof (size_of_class_facts (xb_class b') CLB') as [QS' _].
        assert (SL : xb_alloc L b + size_of_class (xb_class b) <= xb_alloc L b' \/ xb_alloc L b' + size_of_class (xb_class b') <= xb_alloc L b).
        { destruct (Z.eq_dec (xb_class b) (xb_class b')) as [EC|NC].
          - destruct (PERC (xb_class b) CLB) as (Q1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & ND & _).
            assert (NK : xb_slot b <> xb_slot b').
            { intros EK. apply NEB. apply (nodup_map_inj xb_slot (List.filter (fun x => xb_class x =? xb_class b) (x_busy X))).
              - apply List.NoDup_app_remove_l in ND. apply List.NoDup_app_remove_l in ND. exact ND.
              - apply List.filter_In. split; [exact Hb| apply Z.eqb_refl].
              - apply List.filter_In. split; [exact Hb'| rewrite EC; apply Z.eqb_refl].
              - exact EK. }
            unfold xb_alloc. rewrite <- EC. apply slots_disjoint; [clear -KB; lia| clear -KB'; lia| exact NK| clear -QS; lia].
          - destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _). destruct (PERC (xb_class b') CLB') as (Q1' & Q2' & _).
            unfold K_FREEARR_OFF in Q2, Q2'.
            destruct (Z.lt_ge_cases (xb_class b) (xb_class b')) as [LT|GE].
            + left. pose proof (regions_sep L (xb_class b) (xb_class b') LT) as RS. unfold K_REGION in RS. clear -RS P4 P5' Q1 Q2. lia.
            + right. pose proof (regions_sep L (xb_class b') (xb_class b) ltac:(clear -GE NC; lia)) as RS. unfold K_REGION in RS. clear -RS P4' P5 Q1' Q2'. lia. }
        subst A1 n1 A2 n2. unfold xb_user. clear -SL FIT FIT' RG RZ RG' RZ' NB NB'. lia.
      + cbn [sec_wf1] in G'. destruct G' as (G1 & G2 & G3 & G4 & G5 & G6 & (_ & _ & Cr & _)).
        pose proof (sec_facts n2 ltac:(clear -G5; lia) G6) as SF. subst A2. unfold SEC_UOFF, xb_user in *. subst A1 n1.
        pose proof (rounded_size_ge (xb_n b)) as RG. pose proof (rz_size_ge16 (xb_n b)) as RZ.
        clear -R1 R2 FIT RG RZ Cr G3 G4 G5 SF NB. lia.
      + cbn [sec_wf1] in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & (_ & _ & Cr & _)).
        pose proof (sec_facts n1 ltac:(clear -G5; lia) G6) as SF. subst A1. unfold SEC_UOFF, xb_user in *. subst A2 n2.
        pose proof (rounded_size_ge (xb_n b')) as RG. pose proof (rz_size_ge16 (xb_n b')) as RZ.
        clear -R1' R2' FIT' RG RZ Cr G3 G4 G5 SF NB'. lia.
      + destruct AR as (WF & _ & _ & _ & _ & _ & HS & _). cbn [AHI ah_sec] in HS. unfold ASEC_of in HS.
        destruct HS as ((_ & _ & _ & _ & _ & _ & [ND PW]) & _).
        cbn [sec_wf1] in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & _). cbn [sec_wf1] in G'. destruct G' as (G1' & G2' & G3' & G4' & G5' & G6' & _).
        pose proof (sec_facts n1 ltac:(clear -G5; lia) G6) as SF. pose proof (sec_facts n2 ltac:(clear -G5'; lia) G6') as SF'.
        assert (NEC : CSec mb ms n1 <> CSec mb' ms' n2).
        { intros EC. apply NEP.
          assert (E : (p1, CSec mb ms n1) = (p2, CSec mb' ms' n2)); [| injection E as E1 _ _ _; exact E1].
          apply (nodup_filter_map_inj is_sec snd (map_to_list (a_live st))).
          - unfold sec_chunks_of, achunks in ND. rewrite filter_is_sec_app in ND. apply List.NoDup_app_remove_r in ND. exact ND.
          - apply list_elem_of_In. apply elem_of_map_to_list. exact Lp.
          - apply list_elem_of_In. apply elem_of_map_to_list. exact Lp'.
          - cbn. exact EC.
          - reflexivity. }
        pose proof (PW _ _ INC INC' NEC) as D. cbn [sec_mb sec_ms] in D. subst A1 A2. unfold SEC_UOFF. clear -D G4 G4' G5 G5' SF SF'. lia.
    - pose proof (hb_fake_strict _ L RNG st LB m p1 A1 n1 AH H1) as D1.
      destruct (afake_lb L LB m c2 A2 n2 HFK H2) as (_ & _ & K3 & _ & K5 & K6 & _). unfold FAKESZ in K6. clear -D1 K3 K5 K6. lia.
  Qed.

   
  Lemma gap_at_AI_SA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AHeapGapLawA.GZA_AHEAP_GAP
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AHeapGapLawA.GZA_AHEAP_GAP. intros L RNG s LBs m [[p A] n] b H Hk Hb NE.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.to_ablockS in Hk, NE.
    unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size. cbn [fst snd] in Hk, NE |- *.
    exact (gap_heapI L RNG s LBs m p A n b H Hk Hb NE).
  Qed.
End GapA.

Section KhighA.
  Context {rc : runConstT}.

   
  Lemma not_khigh_heapI : forall L R st LB m p A n,
    AHEAP_I L R st LB m -> In (HB p A n) LB -> A <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH.
  Proof.
    intros L R st LB m p A n AH Hin.
    pose proof AH as (ALO & _ & [X [AR BL]] & _).
    pose proof (ao_res_hi L ALO) as RH.
    destruct (hb_cases L st X LB m p A n ALO AR BL Hin) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & _ & KB & P5 & P4 & R1 & R2)|(mb & ms & Lp & EA & G & _ & INC)].
    - pose proof (rz_size_ge16 (xb_n b)) as RZ. unfold xb_user in Ub. subst A.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH. clear -RH R1 RZ. lia.
    - cbn [sec_wf1] in G. destruct G as (G1 & _). subst A. unfold SEC_UOFF. intros E.
      assert (Emb : mb = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH - 6144) by (clear -E; lia).
      rewrite Emb in G1. vm_compute in G1. discriminate G1.
  Qed.

   
  Lemma not_khigh_at_AI_SA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AHeapGapLawA.GZA_AHEAP_NOT_KHIGH
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AHeapGapLawA.GZA_AHEAP_NOT_KHIGH. intros L R s bs m [[p A] n] H Hk.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.to_ablockS in Hk.
    unfold LibBlkMapA.ab3_addr. cbn [fst snd] in Hk |- *.
    exact (not_khigh_heapI L R s bs m p A n H Hk).
  Qed.
End KhighA.
