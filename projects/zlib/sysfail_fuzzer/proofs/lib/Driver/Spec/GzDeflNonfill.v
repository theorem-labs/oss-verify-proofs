(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Deflate DeflateGz GzHeader RefDeflateRel DeflateInv
  DeflInvCore DeflInvMain DeflInvStored DeflateBlk DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts GzWriteRun GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflNonfillN GzDeflNonfillF GzDeflNonfillF4.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Definition gz_cfg (g : gzst) : Prop :=
  forall z ds, gz_strm g = GzDef z ds -> DeflateState.ds_w_size ds = 32768 /\ DeflateState.ds_lit_bufsize ds = 16384.

Definition STORED_NMPROG : Prop :=
  forall ws hs PBL ILEN OCAP tot0 s flush,
    DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0 s -> DeflateState.ds_w_size s = 32768 ->
    DeflateState.ds_lit_bufsize s = 16384 ->
    0 <= flush <= 5 -> flush <> Z_FINISH -> snd (DeflateBlk.deflate_stored s flush) = DeflateLz.need_more ->
    DeflateState.cs_avail_out (DeflateState.ds_strm (fst (DeflateBlk.deflate_stored s flush))) = 0
    \/ (DeflateState.cs_avail_in (DeflateState.ds_strm (fst (DeflateBlk.deflate_stored s flush))) = 0
        /\ flush = Z_NO_FLUSH).

 
Lemma zlen_in_src_eq : forall g, gz_wok g -> gz_size g <> 0 -> zlength (in_src g []) = gz_avail_in g.
Proof.
  intros g W NZ. pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & _).
  destruct (GzCompRunPf.wok_in g W) as (I1 & _).
  destruct (I1 NZ) as [(A0 & _)|(q' & ENI & Q0 & AP & QA)].
  - unfold in_src, zfirst. rewrite A0. destruct (gz_next_in g); reflexivity.
  - unfold in_src. rewrite ENI, EI. cbn [buf_bytes]. unfold zfirst, zskip, zlength.
    rewrite length_firstn, length_skipn. unfold zlen in LI. lia.
Qed.

 
Lemma gm_core : forall z ds inp ao f, GzDinvFacts.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
  DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) f =
  (fst (Deflate.deflate_core (DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall inp ao z))) f),
   DeflateState.zret_of_cs (DeflateState.ds_strm (fst (Deflate.deflate_core
                             (DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall inp ao z))) f)))
     (snd (Deflate.deflate_core (DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall inp ao z))) f))).
Proof.
  intros z ds inp ao f (DI0 & _) G0. destruct (GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
  exact (ZdDeflGzU.deflate_gm_null GzHeader.gz_header_zero ds (mkZCall inp ao z) f G0 N1 N2 N3 N4).
Qed.


 
Definition CORE_QUIET (flush : Z) : Prop :=
  forall ws hs PBL ILEN OCAP tot0 s,
  DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 s -> 512 <= PBL -> DeflateState.ds_w_size s = 32768 ->
  DeflateState.ds_lit_bufsize s = 16384 ->
  0 < DeflateState.cs_avail_out (DeflateState.ds_strm s) ->
  snd (Deflate.deflate_core s flush) <> Z_STREAM_ERROR ->
  0 < DeflateState.cs_avail_out (DeflateState.ds_strm (fst (Deflate.deflate_core s flush))) ->
  forall st, DeflateState.cs_avail_in st = DeflateState.cs_avail_in (DeflateState.ds_strm (fst (Deflate.deflate_core s flush))) ->
    DeflateState.cs_out_rev st = [] -> 0 < DeflateState.cs_avail_out st ->
    snd (Deflate.deflate_core (DeflateState.set_strm (fst (Deflate.deflate_core s flush)) st) flush) = Z_STREAM_ERROR
    \/ DeflateState.cs_out_rev (DeflateState.ds_strm
         (fst (Deflate.deflate_core (DeflateState.set_strm (fst (Deflate.deflate_core s flush)) st) flush))) = [].

Lemma defl_step_nonfill_of_core : forall flush, 0 <= flush <= 5 -> CORE_QUIET flush ->
  forall g, GzWriteRun.gz_wokw g -> gz_cfg g -> 8 <= gz_size g -> 0 < gz_avail_out g ->
  let '(g1, _, rc1, made1) := defl_step g [] flush in
  rc1 <> ZW_STREAM_ERROR -> 0 < made1 -> 0 < gz_avail_out g1 ->
  let '(_, _, rc2, made2) := defl_step g1 [] flush in rc2 = ZW_STREAM_ERROR \/ made2 = 0.
Proof.
  intros flush FL CQ g WW CFG S8 AO.
  assert (NZ : gz_size g <> 0) by lia.
  destruct (defl_step g [] flush) as [[[g1 e1] rc1] made1] eqn:ED1.
  intros RC1 MD1 AO1.
  destruct (GzCompRunPf.ds_keep g flush g1 e1 rc1 made1 WW FL ED1) as (D1g & ->).
  pose proof D1g as (WW1 & _ & C1).
  assert (NZ1 : gz_size g1 <> 0) by (destruct C1 as (_ & E & _); rewrite E; exact NZ).
  pose proof WW as (W & XA & XB & XC).
  unfold defl_step in ED1. destruct (gz_strm g) as [|z ds|z st] eqn:ES.
  1,3: injection ED1; intros; subst; exfalso; apply RC1; reflexivity.
  destruct (XB z ds eq_refl) as (CK & DV).
  pose proof W as (_ & _ & _ & DR & _ & _ & _ & _ & Z0 & ZN).
  destruct (ZN NZ) as (SZ & _ & _ & D1 & D0).
  assert (DZ : gz_direct g = 0)
    by (destruct DR as [DR|DR]; [exact DR | destruct (D1 DR) as (_ & E2); rewrite ES in E2; discriminate E2]).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & _ & _ & _ & ES0 & GH0 & _).
  rewrite ES in ES0. injection ES0 as E1 E2. subst z0 ds0.
  destruct (CFG z ds ES) as (Wc & Lc).
  assert (ZC : RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z))
    by (apply (GzDinvFacts.gz_dinv_call g [] z ds W ES DV); [apply Forall_nil | reflexivity]).
  pose proof (zlen_in_src_eq g W NZ) as LIN.
  pose proof DV as (DI0 & LB & AD & _).
  rewrite (gm_core z ds (in_src g []) (gz_avail_out g) flush DV GH0) in ED1.
  set (s := DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall (in_src g []) (gz_avail_out g) z))) in ED1.
  pose proof (DeflInvCore.dcore_entry (DeflateState.ds_w_size ds) (DeflateState.ds_hash_size ds)
                (DeflateState.ds_lit_bufsize ds * 4) (zlength (in_src g [])) (gz_avail_out g) (zs_total_out z)
                ds (mkZCall (in_src g []) (gz_avail_out g) z) DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl
                eq_refl) as D.
  fold s in D.
  assert (HF : 0 <= flush < 16) by lia.
  destruct (DeflInvCore.core_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds LB _ HF s D)
    as (_ & Dc1 & _).
  pose proof (DeflInvCore.co_call _ _ _ _ _ _ _ Dc1) as CL1.
  pose proof (DeflateInv.dc_out _ _ _ _ CL1) as OUT1. pose proof (DeflateInv.dc_in _ _ _ _ CL1) as IN1.
  set (s' := fst (Deflate.deflate_core s flush)) in *.
  unfold in_adv in ED1. cbv beta iota zeta in ED1.
  injection ED1 as Eg1 _ E3 E4.
  assert (Ws : DeflateState.ds_w_size s = 32768) by (subst s; cbn [DeflateState.ds_w_size DeflateState.set_strm]; exact Wc).
  assert (Ls : DeflateState.ds_lit_bufsize s = 16384)
    by (subst s; cbn [DeflateState.ds_lit_bufsize DeflateState.set_strm]; exact Lc).
  assert (AOs : 0 < DeflateState.cs_avail_out (DeflateState.ds_strm s))
    by (subst s; cbn [DeflateState.ds_strm DeflateState.set_strm DeflateState.cstrm_of_call DeflateState.cs_avail_out
                      zc_avail_out]; exact AO).
  assert (NEs : snd (Deflate.deflate_core s flush) <> Z_STREAM_ERROR)
    by (intros X; apply RC1; rewrite <- E3; cbn [zr_rc DeflateState.zret_of_cs]; rewrite X; reflexivity).
  assert (MADE : zlen (DeflateState.cs_output (DeflateState.ds_strm s')) = made1)
    by (rewrite <- E4; reflexivity).
  assert (AO1' : gz_avail_out g1 = gz_avail_out g - made1)
    by (rewrite <- Eg1, <- MADE; reflexivity).
  change (zlength (DeflateState.cs_output (DeflateState.ds_strm s')) = made1) in MADE.
  rewrite GzDinvFacts.zlength_cs_output in MADE.
  assert (AOs' : 0 < DeflateState.cs_avail_out (DeflateState.ds_strm s')) by lia.
  assert (AI1 : gz_avail_in g1 = DeflateState.cs_avail_in (DeflateState.ds_strm s')).
  { assert (AIg1 : gz_avail_in g1 = gz_avail_in g - DeflateState.cs_next_in (DeflateState.ds_strm s'))
      by (rewrite <- Eg1; reflexivity).
    rewrite AIg1. rewrite <- LIN. lia. }
  pose proof (CQ _ _ _ _ _ _ s D LB Ws Ls AOs NEs AOs') as Q.
  pose proof WW1 as (W1 & XA1 & XB1 & XC1).
  assert (ES1 : gz_strm g1 = GzDef (DeflateState.zstrm_of_cs (DeflateState.ds_strm s')) s')
    by (rewrite <- Eg1; reflexivity).
  destruct (XB1 _ _ ES1) as (CK1 & DV1).
  pose proof W1 as (_ & _ & _ & DR1 & _ & _ & _ & _ & _ & ZN1).
  destruct (ZN1 NZ1) as (_ & _ & _ & D11 & D01).
  assert (DZ1 : gz_direct g1 = 0)
    by (destruct DR1 as [DR1|DR1]; [exact DR1 | destruct (D11 DR1) as (_ & E2); rewrite ES1 in E2; discriminate E2]).
  destruct (D01 DZ1) as (bo1 & os1 & z1 & ds1 & q1 & _ & _ & _ & ES2 & GH1 & _).
  rewrite ES1 in ES2. injection ES2 as E5 E6. subst z1 ds1.
  unfold defl_step. rewrite ES1.
  rewrite (gm_core _ s' (in_src g1 []) (gz_avail_out g1) flush DV1 GH1).
  pose proof (zlen_in_src_eq g1 W1 NZ1) as LIN1.
  destruct (Q (DeflateState.cstrm_of_call (mkZCall (in_src g1 []) (gz_avail_out g1)
                                            (DeflateState.zstrm_of_cs (DeflateState.ds_strm s')))))
    as [X|X].
  - cbn [DeflateState.cstrm_of_call DeflateState.cs_avail_in zc_input]. rewrite LIN1. exact AI1.
  - reflexivity.
  - cbn [DeflateState.cstrm_of_call DeflateState.cs_avail_out zc_avail_out]. lia.
  - unfold in_adv. cbv beta iota zeta. left. cbn [zr_rc DeflateState.zret_of_cs]. rewrite X. reflexivity.
  - unfold in_adv. cbv beta iota zeta. right. unfold zlen.
    change (Z.of_nat (length (DeflateState.cs_output (DeflateState.ds_strm (fst (Deflate.deflate_core
      (DeflateState.set_strm s' (DeflateState.cstrm_of_call (mkZCall (in_src g1 []) (gz_avail_out g1)
        (DeflateState.zstrm_of_cs (DeflateState.ds_strm s'))))) flush))))) = 0).
    unfold DeflateState.cs_output. rewrite X. reflexivity.
Qed.


 
Lemma gz_cfg_of_wokw : forall g, GzWriteRun.gz_wokw g -> gz_cfg g.
Proof.
  intros g WW z ds ES. pose proof WW as (W & _).
  pose proof W as (_ & _ & _ & DR & _ & _ & _ & _ & Z0 & ZN).
  destruct (Z.eq_dec (gz_size g) 0) as [E0|NZ].
  - destruct (Z0 E0) as (_ & _ & STR0 & _). rewrite ES in STR0. discriminate STR0.
  - destruct (ZN NZ) as (_ & _ & _ & D1 & D0).
    destruct DR as [DZ|DR].
    + destruct (D0 DZ) as (bo & os & z0 & ds0 & q & _ & _ & _ & ES0 & _ & EW & EL & _).
      rewrite ES in ES0. injection ES0 as E1 E2. subst z0 ds0. split; [exact EW | exact EL].
    + destruct (D1 DR) as (_ & E2). rewrite ES in E2. discriminate E2.
Qed.

 
Definition CQ_BLK : Prop :=
  forall flush, (flush = Z_PARTIAL_FLUSH \/ flush = Z_SYNC_FLUSH \/ flush = Z_FULL_FLUSH \/ flush = Z_BLOCK) ->
    CORE_QUIET flush.

Lemma defl_step_nonfill_ends_of : STORED_NMPROG -> CQ_BLK -> CORE_QUIET Z_FINISH ->
  forall g flush, GzWriteRun.gz_wokw g -> 8 <= gz_size g -> 0 <= flush <= 5 -> 0 < gz_avail_out g ->
  let '(g1, _, rc1, made1) := defl_step g [] flush in
  rc1 <> ZW_STREAM_ERROR -> 0 < made1 -> 0 < gz_avail_out g1 ->
  let '(_, _, rc2, made2) := defl_step g1 [] flush in rc2 = ZW_STREAM_ERROR \/ made2 = 0.
Proof.
  intros SNM CB CF g flush WW S8 FL AO.
  assert (CQ : CORE_QUIET flush).
  { assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
    destruct C as [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ].
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDeflNonfillN.core_quiet_nf SNM).
    - apply CB. left. reflexivity.
    - apply CB. right. left. reflexivity.
    - apply CB. right. right. left. reflexivity.
    - exact CF.
    - apply CB. right. right. right. reflexivity. }
  exact (defl_step_nonfill_of_core flush FL CQ g WW (gz_cfg_of_wokw g WW) S8 AO).
Qed.

 
Theorem defl_step_nonfill_ends : forall g flush, GzWriteRun.gz_wokw g -> 8 <= gz_size g -> 0 <= flush <= 5 ->
  0 < gz_avail_out g ->
  let '(g1, _, rc1, made1) := defl_step g [] flush in
  rc1 <> ZW_STREAM_ERROR -> 0 < made1 -> 0 < gz_avail_out g1 ->
  let '(_, _, rc2, made2) := defl_step g1 [] flush in rc2 = ZW_STREAM_ERROR \/ made2 = 0.
Proof.
  apply defl_step_nonfill_ends_of.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDeflNonfillF.stored_nmprog.
  - intros flush F ws hs PBL ILEN OCAP tot0 s.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDeflNonfillF.core_quiet_blk flush ws hs PBL ILEN OCAP tot0 s F).
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDeflNonfillF4.core_quiet_fin.
Qed.
