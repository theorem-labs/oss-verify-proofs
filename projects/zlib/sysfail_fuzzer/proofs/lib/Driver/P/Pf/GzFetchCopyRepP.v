(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzReadM GzBytesL GzReadCP0 GzReadRunPf GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzStateRebuildP GzDeflBridgeP DPSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation PS := DPSImg.psegsS.
#[local] Abbreviation mem := (word -> option byte).

 
Lemma gz_error_m_setho : forall g n o e msg a,
  gz_error_m (gz_set_have n (gz_set_out o g)) e msg a = gz_set_have n (gz_set_out o (gz_error_m g e msg a)).
Proof.
  intros g n o e msg a. unfold gz_error_m.
  destruct msg as [s|]; [| reflexivity].
  destruct (e =? ZIface.Z_MEM_ERROR); [reflexivity|]. destruct a; reflexivity.
Qed.

Lemma gz_error_h_setho : forall {G : Type} (hk : ZHooksS.gzhooks G) g n o e msg (gh gh' : G) g',
  GzErrorS.gz_error_h hk g e msg gh = MRet (g', gh') ->
  GzErrorS.gz_error_h hk (gz_set_have n (gz_set_out o g)) e msg gh = MRet (gz_set_have n (gz_set_out o g'), gh').
Proof.
  intros G hk g n o e msg gh gh' g' H. unfold GzErrorS.gz_error_h in *.
  apply GzReadCP0.sbind_mret in H as (u & gh1 & E1 & H).
  assert (E1' : GzErrorS.gz_msg_free_h hk (gz_set_have n (gz_set_out o g)) gh = MRet (u, gh1)) by exact E1.
  unfold ZIface.sbind at 1. rewrite E1'. cbn [Prog.mbind].
  destruct msg as [s|].
  - destruct (e =? ZIface.Z_MEM_ERROR).
    + apply GzReadCP0.sret_mret in H as (-> & ->). unfold ZIface.sret. rewrite gz_error_m_setho. reflexivity.
    + apply GzReadCP0.sbind_mret in H as (r & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
      assert (E2' : ZHooksS.gh_malloc hk (gz_msg_size (gz_set_have n (gz_set_out o g)) s) gh1 = MRet (r, gh2))
        by exact E2.
      unfold ZIface.sbind. rewrite E2'. cbn [Prog.mbind]. unfold ZIface.sret. rewrite gz_error_m_setho. reflexivity.
  - apply GzReadCP0.sret_mret in H as (-> & ->). unfold ZIface.sret. rewrite gz_error_m_setho. reflexivity.
Qed.

 
Lemma cr_outside_dec : forall (W : list Lib.Frame.ivl) (x : Z), Lib.Frame.outside W x \/ ~ Lib.Frame.outside W x.
Proof.
  intros W. induction W as [|iv W' IH]; intros x; [left; exact I|].
  destruct iv as [lo hi]. cbn [Lib.Frame.outside].
  destruct (IH x) as [H|H]; [| right; intros [_ H']; exact (H H')].
  destruct (Z.le_gt_cases lo x) as [A|A]; [destruct (Z.lt_ge_cases x hi) as [B|B]|].
  - right. intros [N _]. exact (N (conj A B)).
  - left. split; [lia | exact H].
  - left. split; [lia | exact H].
Qed.

 
Lemma cr_nodup_ne : forall (l1 l2 : list N) x y, NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  induction l1 as [|z l1 IH]; intros l2 x y ND Hx Hy; [destruct Hx|].
  cbn [app] in ND. inversion ND as [|z' l' NI ND']; subst.
  destruct Hx as [<- | Hx].
  - intros ->. apply NI. apply list_elem_of_In. apply in_or_app. right. exact Hy.
  - exact (IH l2 x y ND' Hx Hy).
Qed.

 
Lemma cr_out_ne : forall g bo oo b, NoDup (gz_blks g) -> gz_out g = Some (bo, oo) ->
  In b (gz_owned (gz_set_out None g)) -> b <> bo.
Proof.
  intros g bo oo b ND HO Hb. unfold gz_owned, gz_blks in Hb, ND. cbn [tl app gz_set_out gz_out gz_in gz_msg gz_strm
    gz_path_blk gz_self] in Hb. rewrite HO in ND.
  set (I := match gz_in g with Some (b0, _) => [b0] | None => [] end) in *.
  set (Mg := match gz_msg g with GzMsg b0 _ => [b0] | GzNoMsg => [] end) in *.
  set (S := gz_strm_blks (gz_strm g)) in *.
  destruct Hb as [Hb | Hb].
  -  
    subst b. apply (cr_nodup_ne ([gz_self g; gz_path_blk g] ++ I) ([bo] ++ Mg ++ S)).
    + rewrite <- app_assoc. exact ND.
    + apply in_or_app. left. right. left. reflexivity.
    + left. reflexivity.
  - apply in_app_or in Hb. destruct Hb as [Hb | Hb].
    + apply (cr_nodup_ne ([gz_self g; gz_path_blk g] ++ I) ([bo] ++ Mg ++ S)).
      * rewrite <- app_assoc. exact ND.
      * apply in_or_app. right. exact Hb.
      * left. reflexivity.
    + intros ->. apply (cr_nodup_ne ([gz_self g; gz_path_blk g] ++ I ++ [bo]) (Mg ++ S) bo bo).
      * rewrite <- !app_assoc. exact ND.
      * apply in_or_app. right. apply in_or_app. right. left. reflexivity.
      * exact Hb.
      * reflexivity.
Qed.

 
Fixpoint cr_cells_ok (m m' : mem) (A : Z) (cs cs' : list cell) : Prop :=
  match cs, cs' with
  | [], [] => True
  | c :: r, c' :: r' =>
      csize c' = csize c
      /\ ((c' = c /\ forall a, A <= a < A + Z.of_nat (csize c) -> m' (Mem.wa a) = m (Mem.wa a))
          \/ rw_cells PS m' A [c'])
      /\ cr_cells_ok m m' (A + Z.of_nat (csize c)) r r'
  | _, _ => False
  end.

Lemma cr_cells_rebuild : forall cs cs' m m' A, rw_cells PS m A cs -> Lib.Frame.wmono PS m m' ->
  cr_cells_ok m m' A cs cs' -> rw_cells PS m' A cs'.
Proof.
  induction cs as [|c r IH]; intros cs' m m' A H WM OK; destruct cs' as [|c' r']; cbn [cr_cells_ok] in OK;
    try contradiction.
  - apply (GzStateP.rw_cells_agree PS m m' A [] H WM). intros a Ha. cbn [cells_size] in Ha. lia.
  - destruct OK as (Sz & K & OK').
    change (c :: r) with ([c] ++ r) in H. apply (proj1 (Startup_kit.rw_cells_app PS m A [c] r)) in H. destruct H as [H1 H2].
    change (c' :: r') with ([c'] ++ r'). apply (proj2 (Startup_kit.rw_cells_app PS m' A [c'] r')).
    cbn [cells_size] in H2 |- *. rewrite Sz.
    replace (A + Z.of_nat (csize c + 0)) with (A + Z.of_nat (csize c)) in H2 |- * by lia.
    split; [| exact (IH r' m m' _ H2 WM OK')].
    destruct K as [(-> & AG) | NEW]; [| exact NEW].
    apply (GzStateP.rw_cells_agree PS m m' A [c] H1 WM). intros a Ha. apply AG. cbn [cells_size] in Ha. lia.
Qed.



Ltac cr_cells_loop AGS C0 C8n C76 C88 RDg p :=
  repeat (split; [reflexivity|];
          split; [first [ left; split; [reflexivity| let a := fresh "a" in let Ha := fresh "Ha" in
                                         intros a Ha; cbn [csize GzStateP.c4 GzStateP.c8] in Ha; apply AGS; lia]
                        | right; match goal with |- rw_cells _ _ ?X _ =>
                            first [ replace X with p by (cbn [csize GzStateP.c4 GzStateP.c8]; lia); exact C0
                                  | replace X with (p + 8) by (cbn [csize GzStateP.c4 GzStateP.c8]; lia);
                                    match goal with |- context [if ?bb then _ else _] => destruct bb end;
                                    try (match goal with |- context [gz_next ?g] =>
                                           replace (gz_next g) with 0 by reflexivity end);
                                    rewrite ?Z.add_0_r; exact C8n
                                  | replace X with (p + 76) by (cbn [csize GzStateP.c4 GzStateP.c8]; lia); exact C76
                                  | replace X with (p + 88) by (cbn [csize GzStateP.c4 GzStateP.c8]; lia);
                                    erewrite RDg by reflexivity; exact C88 ] end ] |]);
  exact I.

Section GzFetchCopyRepP.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME PS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME PS gz_infrep.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.

   
  Lemma gf_copy_rep : forall (st1 : PState) (LB1 : list block) (m m1 : mem) (L : N -> option block) (p : Z)
      (g1 g1' : gzst) (bo : N) (oo : list Z) (oa : Z) (bytes : list Z) (W : list (Z * Z)),
    RHEAP st1 LB1 m -> GzStateP.gz_in_heap L g1 LB1 -> GzReadP.rep PS gz_defrep gz_infrep m L p g1 ->
    GzStateP.gz_has_def g1 = false -> gz_out g1 = Some (bo, oo) -> (exists kb, L bo = Some kb /\ blk_addr kb = oa) ->
    GzReadM.gz_rhinv g1 ->
    (g1' = gz_set_again 0 (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1)
     \/ g1' = gz_set_again 1 (gz_set_again 0 (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1))
     \/ g1' = gz_set_eof 1 (gz_set_again 0 (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1))) ->
    Z.of_nat (length bytes) <= 2 * gz_size g1 -> Forall (fun b => 0 <= b < 256) bytes ->
    0 <= gz_pos g1 + Z.of_nat (length bytes) /\ gz_pos g1 + gz_skip g1 + Z.of_nat (length bytes) <= GZ_OFF_MAX ->
    Lib.Frame.munch W m m1 -> Lib.Frame.wmono PS m m1 ->
    (forall a, ~ Lib.Frame.outside W a -> (p <= a < p + 248 \/ GzStateP.gz_blks_fp L (GzStateP.gz_owned g1) a) ->
       p <= a < p + 4 \/ p + 8 <= a < p + 16 \/ p + 76 <= a < p + 80 \/ p + 88 <= a < p + 92
       \/ oa <= a < oa + 2 * gz_size g1) ->
    rw_cells PS m1 p [C4 (Z_to_bv 64 (Z.of_nat (length bytes)))] -> rw_cells PS m1 (p + 8) [C8 (Z_to_bv 64 oa)] ->
    rw_cells PS m1 (p + 76) [C4 (Z_to_bv 64 (gz_again g1'))] -> rw_cells PS m1 (p + 88) [C4 (Z_to_bv 64 (gz_eof g1'))] ->
    rw_cells PS m1 oa [CB (length bytes) (GzStateP.zbytes bytes)] ->
    (exists rest, rw_cells PS m1 (oa + Z.of_nat (length bytes))
                    [CB (Z.to_nat (2 * gz_size g1 - Z.of_nat (length bytes))) rest]) ->
    GzReadP.rep PS gz_defrep gz_infrep m1 L p
      (gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1')).
  Proof using FDH FIH GZ_RHEAP_BELOW GZ_RHEAP_DISJ.
    intros st1 LB1 m m1 L p g1 g1' bo oo oa bytes W HRH HEAP REP HD HO (kb & Lkb & Akb) HRI HG1 LB FB PB MUN WM WIN
      C0 C8n C76 C88 CB0 (rest & CT).
    pose proof (@ATOP_hi rc) as HAT.
    pose proof HRI as (RM1 & _ & RO3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RSZ & _).
    destruct RO3 as [(_ & _ & Eo) | (P0 & bi0 & ii0 & bo' & oo' & _ & _ & Eo & Lo)]; [rewrite HO in Eo; discriminate|].
    rewrite HO in Eo. injection Eo as <- <-.
    unfold GzReadP.rep, GzStateP.gzrep in REP |- *.
    destruct REP as (pa & ma & ia & oa0 & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & SELF & CELLS & LP1 & LP2 & LZ1 & LZ2 & RNG & REST & NOB & MODE & APART).
    pose proof REST as (RPB & RPC & RMSG & RBUF & RSTRM).
    assert (BUF1 : GzStateP.gz_bufs g1 = true)
      by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (RBUF BUF1) as [BI BO].
    pose proof BO as BO'. unfold GzStateP.buf_ok in BO'. rewrite HO in BO'.
    destruct BO' as ((kb' & Lkb' & Akb' & Nkb) & _).
    rewrite Lkb in Lkb'. injection Lkb' as <-.
    assert (Eoa : oa0 = oa) by (rewrite <- Akb'; exact Akb). clear Akb'. subst oa0.
    destruct HEAP as (ND & INB & IDB).
     
    pose proof SELF as (ks & Lks & Aks & Nks).
    destruct (INB (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (ks' & Lks' & Iks).
    rewrite Lks in Lks'. injection Lks' as <-.
    destruct (GZ_RHEAP_BELOW st1 LB1 m ks HRH Iks) as (S0 & S1 & S2).
    assert (Ibo : In bo (gz_blks g1)).
    { pose proof (GzStateP.in_owned_out g1 bo oo HO) as Iw. unfold GzStateP.gz_owned in Iw.
      destruct (gz_blks g1) as [|x0 l0]; [destruct Iw| right; exact Iw]. }
    destruct (INB bo Ibo) as (kb2 & Lkb2 & Ikb). rewrite Lkb in Lkb2. injection Lkb2 as <-.
    destruct (GZ_RHEAP_BELOW st1 LB1 m kb HRH Ikb) as (K0 & K1 & K2).
    pose proof (APART bo kb (GzStateP.in_owned_out g1 bo oo HO) Lkb) as APO.
     
    assert (AGS : forall a, p <= a < p + 248 ->
              ~ (p <= a < p + 4 \/ p + 8 <= a < p + 16 \/ p + 76 <= a < p + 80 \/ p + 88 <= a < p + 92) ->
              m1 (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha Hn. destruct (cr_outside_dec W a) as [O | NO].
      - apply MUN. rewrite Mem.wa_unsigned by lia. exact O.
      - exfalso. destruct (WIN a NO (or_introl Ha)) as [X|[X|[X|[X|X]]]];
          [exact (Hn (or_introl X)) | exact (Hn (or_intror (or_introl X)))
          | exact (Hn (or_intror (or_intror (or_introl X)))) | exact (Hn (or_intror (or_intror (or_intror X)))) |].
        rewrite <- Akb in X. lia. }
     
    assert (AGO : forall b k a, In b (GzStateP.gz_owned (gz_set_out None g1)) -> L b = Some k ->
              blk_addr k <= a < blk_addr k + blk_size k -> m1 (Mem.wa a) = m (Mem.wa a)).
    { intros b k a Ib Lk Ha.
      pose proof (cr_out_ne g1 bo oo b ND HO Ib) as Nb.
      assert (Ib1 : In b (GzStateP.gz_owned g1)).
      { unfold GzStateP.gz_owned, gz_blks in Ib |- *. cbn [tl app gz_set_out gz_out gz_in gz_msg gz_strm
          gz_path_blk gz_self] in Ib |- *. rewrite HO.
        destruct Ib as [Ib|Ib]; [left; exact Ib| right; apply in_app_or in Ib; destruct Ib as [Ib|Ib];
          apply in_or_app; [left; exact Ib| right; right; exact Ib]]. }
      assert (Ib' : In b (gz_blks g1)).
      { unfold GzStateP.gz_owned in Ib1. destruct (gz_blks g1) as [|x0 l0]; [destruct Ib1| right; exact Ib1]. }
      destruct (INB b Ib') as (k' & Lk' & Ik). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 LB1 m k HRH Ik) as (B0 & B1 & B2).
      destruct (cr_outside_dec W a) as [O | NO].
      - apply MUN. rewrite Mem.wa_unsigned by lia. exact O.
      - exfalso. pose proof (APART b k Ib1 Lk) as APb.
        assert (FP : GzStateP.gz_blks_fp L (GzStateP.gz_owned g1) a)
          by (exists b, k; split; [exact Ib1|]; split; [exact Lk| exact Ha]).
        destruct (WIN a NO (or_intror FP)) as [X|[X|[X|[X|X]]]]; try lia.
        assert (Hid : blk_id k <> blk_id kb) by (intros E; exact (Nb (IDB b bo k kb Ib' Ibo Lk Lkb E))).
        destruct (GZ_RHEAP_DISJ st1 LB1 m k kb HRH Ik Ikb Hid); lia. }
     
    assert (R0 : GzStateP.gzrest PS gz_defrep gz_infrep m L p (gz_set_out None g1) pa ma ia oa).
    { destruct REST as (Hpb & Hpc & Hmsg & Hbuf & Hst). split; [exact Hpb|]. split; [exact Hpc|].
      split; [exact Hmsg|]. split; [| exact Hst].
      intros Hb. destruct (Hbuf Hb) as [Hi _]. split; [exact Hi | exact I]. }
    assert (AP0 : GzStateP.gz_apart L (gz_set_out None g1) p).
    { intros b k Hb Hk. apply (APART b k); [| exact Hk].
      unfold GzStateP.gz_owned, gz_blks in Hb |- *. cbn [tl app gz_set_out gz_out gz_in gz_msg gz_strm
        gz_path_blk gz_self] in Hb |- *. rewrite HO.
      destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply in_app_or in Hb; destruct Hb as [Hb|Hb];
        apply in_or_app; [left; exact Hb| right; right; exact Hb]]. }
    assert (RF : GzStateP.gzrest PS gz_defrep gz_infrep m1 L p (gz_set_out None g1) pa ma ia oa).
    { apply (GzStateRebuildP.gzrest_munch_fp PS gz_defrep gz_infrep m m1 L p (gz_set_out None g1) pa ma ia oa
               FDH FIH R0 AP0 WM).
      intros a [Ha | (b & k & Hb & Lk & Ha)] Hw.
      - apply AGS; [exact Ha|]. unfold GzStateP.gz_state_w in Hw. lia.
      - exact (AGO b k a Hb Lk Ha). }
    destruct RF as (Fpb & Fpc & Fmsg & Fbuf & Fst).
     
    assert (RD1 : GzStateP.gz_rd g1 = true) by (unfold GzStateP.gz_rd; rewrite RM1; reflexivity).
    assert (RDg : forall g, gz_mode g = gz_mode g1 -> GzStateP.gz_rd g = true)
      by (intros g E; unfold GzStateP.gz_rd in RD1 |- *; rewrite E; exact RD1).
    exists pa, ma, ia, oa, oa, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    destruct HG1 as [-> | [-> | ->]].
    all: unfold GzStateP.gz_rd in RD1.
    all: split; [exact SELF|].
    all: split.
     
    1: (apply (cr_cells_rebuild _ _ m m1 p CELLS WM); clear - AGS C0 C8n C76 C88 RDg;
        cr_cells_loop AGS C0 C8n C76 C88 RDg p).
    2: (apply (cr_cells_rebuild _ _ m m1 p CELLS WM); clear - AGS C0 C8n C76 C88 RDg;
        cr_cells_loop AGS C0 C8n C76 C88 RDg p).
    3: (apply (cr_cells_rebuild _ _ m m1 p CELLS WM); clear - AGS C0 C8n C76 C88 RDg;
        cr_cells_loop AGS C0 C8n C76 C88 RDg p).
    all: split; [exact LP1|]. all: split; [exact LP2|]. all: split; [exact LZ1|]. all: split; [exact LZ2|].
     
    all: assert (U32 : gz_u32 (Z.of_nat (length bytes))) by (unfold gz_u32; lia).
    all: assert (BOK : Forall (fun c => 0 <= c < 256) (GzReadM.write_at oo 0 bytes)).
    all: try (apply GzReadRunPf.write_at_Forall; [| exact FB];
              pose proof RNG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                                 (_ & _ & _ & BO4) & _);
              rewrite HO in BO4; exact BO4).
    all: assert (SZ0 : gz_s32 0) by (unfold gz_s32; lia).
    all: assert (SZ1 : gz_s32 1) by (unfold gz_s32; lia).
    all: split; [clear - RNG U32 PB BOK HO SZ0 SZ1; revert RNG U32 PB BOK; unfold gz_ranges, gz_posbound, gz_bytes_ok; rewrite HO;
                 cbn -[gz_u32 gz_s32 gz_s64 GZ_OFF_MAX GzReadM.write_at]; tauto|].
     
    all: split.
    all: try (unfold GzStateP.gzrest;
              split; [exact Fpb|]; split; [exact Fpc|]; split; [exact Fmsg|];
              split; [| exact Fst]).
    all: try (intros _; split; [destruct (Fbuf BUF1) as [Fi _]; exact Fi|]).
     
    all: lazymatch goal with |- GzStateP.buf_ok _ _ _ _ _ _ _ =>
             (unfold GzStateP.buf_ok, gz_out_live;
              cbn [gz_out gz_set_have gz_set_out gz_set_again gz_set_eof GzReadM.gz_set_xfer gz_set_skip gz_set_x
                   gz_set_pos gz_set_next gz_mode gz_have gz_next gz_strm gz_next_out];
              rewrite RM1, Z.eqb_refl;
              split; [exists kb; split; [exact Lkb|]; split; [exact Akb|]; rewrite GzBytesL.len_write_at; exact Nkb|];
              destruct (0 <? Z.of_nat (length bytes)) eqn:Pn; cbn [fst snd];
              [ apply Z.ltb_lt in Pn;
                split; [lia|]; split; [rewrite GzBytesL.len_write_at; lia|];
                exists [], rest;
                replace (Z.to_nat (0 + Z.of_nat (length bytes) - 0)) with (length bytes) by lia;
                replace (length (GzReadM.write_at oo 0 bytes) - Z.to_nat (0 + Z.of_nat (length bytes)))%nat
                  with (Z.to_nat (2 * gz_size g1 - Z.of_nat (length bytes)))
                  by (rewrite GzBytesL.len_write_at; lia);
                replace (GzStateS.gz_slice (GzReadM.write_at oo 0 bytes) 0 (0 + Z.of_nat (length bytes))) with bytes
                  by (rewrite Z.add_0_l;
                      pose proof (GzReadFacts.write_at_slice0 oo 0%nat bytes ltac:(rewrite ?GzBytesL.len_write_at; lia))
                        as WS;
                      cbn [firstn app Nat.add] in WS; exact (eq_sym WS));
                pose proof (GzDeflBridgeP.rw_cells_CB2_split_d m1 oa 0 [] (length bytes) (GzStateP.zbytes bytes)
                              eq_refl CB0) as C2;
                assert (C3 : rw_cells PS m1 oa ([CB 0 []; CB (length bytes) (GzStateP.zbytes bytes)]
                                         ++ [CB (Z.to_nat (2 * gz_size g1 - Z.of_nat (length bytes))) rest]))
                  by (apply (proj2 (Startup_kit.rw_cells_app PS m1 oa _ _)); split; [exact C2|];
                      match goal with |- rw_cells _ _ ?X _ =>
                        replace X with (oa + Z.of_nat (length bytes)) by (cbn [cells_size csize]; lia) end;
                      exact CT);
                exact C3
              | apply Z.ltb_ge in Pn; destruct bytes as [|b0 bs0]; [| cbn [length] in Pn; lia];
                split; [lia|]; split; [rewrite GzBytesL.len_write_at; lia|];
                exists [], rest; cbn [length Z.of_nat] in CT; rewrite Z.add_0_r in CT;
                pose proof (GzDeflBridgeP.rw_cells_CB2_split_d m1 oa 0 [] _ rest eq_refl CT) as C2;
                apply (proj1 (Startup_kit.rw_cells_app PS m1 oa [CB 0 []] _)) in C2; destruct C2 as [C2a C2b];
                pose proof (GzDeflBridgeP.rw_cells_CB2_split_d m1 _ 0 [] _ rest eq_refl C2b) as C3;
                assert (C4 : rw_cells PS m1 oa ([CB 0 []] ++ [CB 0 []; CB (Z.to_nat (2 * gz_size g1 - 0)) rest]))
                  by (apply (proj2 (Startup_kit.rw_cells_app PS m1 oa _ _)); split; [exact C2a| exact C3]);
                match goal with |- rw_cells _ _ _ [_; _; CB ?n _] =>
                  replace n with (Z.to_nat (2 * gz_size g1 - 0)) by (rewrite ?GzBytesL.len_write_at; lia) end;
                exact C4 ]) | _ => idtac end.
     
    all: try (split; [intros Hb; exfalso; change (GzStateP.gz_bufs g1 = false) in Hb; congruence|]).
    all: try (split; [exact MODE|]).
    all: try (intros b k Hb Hk; apply (APART b k); [| exact Hk];
              unfold GzStateP.gz_owned, gz_blks in Hb |- *;
              cbn [tl app gz_set_out gz_set_have gz_set_again gz_set_eof GzReadM.gz_set_xfer gz_set_skip gz_set_x
                   gz_set_pos gz_set_next gz_out gz_in gz_msg gz_strm gz_path_blk gz_self] in Hb |- *;
              rewrite HO; exact Hb).
  Qed.
End GzFetchCopyRepP.
