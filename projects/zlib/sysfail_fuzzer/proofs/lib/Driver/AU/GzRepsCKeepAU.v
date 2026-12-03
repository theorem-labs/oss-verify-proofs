(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require TreeModel DeflateDeq InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ZRepA ArmStmtSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA SrepFrameAU UnregAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdRepLawsA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.

 
 
 
Module KeepCellsA.
  Lemma c8_of_wrA : forall (m : mem) a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m a 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= a ->
    exists w : word, rw_cells psegsAUS m a [C8 w].
  Proof.
    intros m a W HI. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.wr_at_cellsU m a 8 W HI ltac:(lia)) as (junk & C).
    exists (le_bytes_to_word junk). pose proof C as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact C| cbn; split; exact I| | reflexivity].
    cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.le8_of_bytes. exact HL.
  Qed.

  Lemma c4_of_wrA : forall (m : mem) a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m a 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= a ->
    exists w : word, rw_cells psegsAUS m a [C4 w].
  Proof.
    intros m a W HI. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.wr_at_cellsU m a 4 W HI ltac:(lia)) as (junk & C).
    pose proof C as C0. destruct C0 as [[[L _] _] _]. cbn in L.
    exists (le_bytes_to_word junk).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact C | cbn; tauto | | reflexivity].
    cbn [cells_bytes cbytes app]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.le4_of_bytes by exact L. reflexivity.
  Qed.

   
  Lemma wr_at_wkeepA : forall (m m' : mem) a n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m a n ->
    (forall x, a <= x < a + n -> wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m' a n.
  Proof.
    intros m m' a n (H0 & H1 & H) K. split; [exact H0|]. split; [exact H1|].
    intros i Hi. apply (K (a + i)); [lia| exact (H i Hi)].
  Qed.

  Local Ltac rwkept AGk := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.rw_cells_keepK; [eassumption|];
    intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
    apply AGk; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_zs_kept; lia.

  

  Lemma zsrepA_keep_keptA : forall mok za zf (m m' : mem) pv S z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.zsrepA mok za zf m pv S z ->
    (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_zs_kept pv x -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m' pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.zsrepA mok za zf m' pv S z.
  Proof.
    intros mok za zf m m' pv S z ZS AGk WP HI.
    destruct ZS as (Zst & Zza & Zzf & Zop & Zti & Zto & Zdt & Zad & (ma & MOK & Zmsg)
                    & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & R1 & R2 & R3 & R4 & P0 & P8 & P256).
    assert (W1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m' (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_in) 8)
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.wr_at_sub psegsAUS m' pv 112); [exact WP| lia| lia]).
    assert (W2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m' (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_in) 4)
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.wr_at_sub psegsAUS m' pv 112); [exact WP| lia| lia]).
    assert (W3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m' (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_out) 8)
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.wr_at_sub psegsAUS m' pv 112); [exact WP| lia| lia]).
    assert (W4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m' (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_out) 4)
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.wr_at_sub psegsAUS m' pv 112); [exact WP| lia| lia]).
    assert (I1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_in) by lia.
    assert (I2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_in) by lia.
    assert (I3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_out) by lia.
    assert (I4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_out) by lia.
    destruct (c8_of_wrA m' _ W1 I1) as (ni' & D1).
    destruct (c4_of_wrA m' _ W2 I2) as (ai' & D2).
    destruct (c8_of_wrA m' _ W3 I3) as (no' & D3).
    destruct (c4_of_wrA m' _ W4 I4) as (ao' & D4).
    split; [rwkept AGk|]. split; [rwkept AGk|]. split; [rwkept AGk|]. split; [rwkept AGk|]. split; [rwkept AGk|].
    split; [rwkept AGk|]. split; [rwkept AGk|]. split; [rwkept AGk|].
    split; [exists ma; split; [exact MOK| rwkept AGk]|].
    split; [exists ni', ai', no', ao', rs; split; [exact D1| split; [exact D2| split; [exact D3| split; [exact D4| rwkept AGk]]]]|].
    exact (conj R1 (conj R2 (conj R3 (conj R4 (conj P0 (conj P8 P256)))))).
  Qed.
End KeepCellsA.

 
 
 
Module KeepDefA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateDeq.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Tac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Image
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ZBridge OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Walk
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepLawsA.

   
  Lemma def_rangesHzA : forall hdr L s st S p, 0 <= hdr -> dsk_blocksA hdr L s S p ->
    ds_self_blk s = ds_self_blk st -> ds_window_blk s = ds_window_blk st -> ds_prev_blk s = ds_prev_blk st ->
    ds_head_blk s = ds_head_blk st -> ds_pending_buf_blk s = ds_pending_buf_blk st ->
    forall P n, (P, n) = (S, DS_SIZE_A) \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p, arr_len (ds_window s))
                \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p, 2 * arr_len (ds_prev s))
                \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p, 2 * arr_len (ds_head s))
                \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p, arr_len (ds_pending_buf s)) ->
    forall a, P <= a < P + n -> fp_blksA L (def_blksA st) a.
  Proof.
    intros hdr L s st S p H0 (G1 & G2 & G3 & G4 & G5 & _) E1 E2 E3 E4 E5 P n HPn a Ha.
    destruct (in_def_blks st) as (I1 & I2 & I3 & I4 & I5).
    destruct HPn as [E|[E|[E|[E|E]]]]; injection E as -> ->.
    - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.grant_fpSF hdr L (ds_self_blk s) S _ _ a H0 G1); [rewrite E1; exact I1| exact Ha].
    - destruct G2 as (b & Eb & G). apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.grant_fpSF hdr L b _ _ _ a H0 G); [| exact Ha].
      apply I2. rewrite <- E2. exact Eb.
    - destruct G3 as (b & Eb & G). apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.grant_fpSF hdr L b _ _ _ a H0 G); [| exact Ha].
      apply I3. rewrite <- E3. exact Eb.
    - destruct G4 as (b & Eb & G). apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.grant_fpSF hdr L b _ _ _ a H0 G); [| exact Ha].
      apply I4. rewrite <- E4. exact Eb.
    - destruct G5 as (b & Eb & G). apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.grant_fpSF hdr L b _ _ _ a H0 G); [| exact Ha].
      apply I5. rewrite <- E5. exact Eb.
  Qed.

  Local Ltac ck_arrA AS := eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| eassumption].

   
  Lemma def_at_keepWA : forall za zf hdr m m' L HA pv z ds S p gh,
    srep_defA_at_hz za zf hdr m L HA pv z ds S p gh ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.zsrepA zmsg_defA za zf m' pv S z ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m' pv 112 ->
    (forall P n, (P, n) = (S, DS_SIZE_A) \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p, arr_len (ds_window ds))
                 \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p, 2 * arr_len (ds_prev ds))
                 \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p, 2 * arr_len (ds_head ds))
                 \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds)) -> agree_on m m' P (P + n)) ->
    (forall P n, (P, n) = (pv, 112) \/ (P, n) = (S, DS_SIZE_A) \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p, arr_len (ds_window ds))
                 \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p, 2 * arr_len (ds_prev ds))
                 \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p, 2 * arr_len (ds_head ds))
                 \/ (P, n) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds)) ->
       forall a, P <= a < P + n -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a))) ->
    srep_defA_at_hz za zf hdr m' L HA pv z ds S p gh.
  Proof.
    intros za zf hdr m m' L HA pv z ds S p gh
           (ZS & EP & S0 & S8 & SB & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HA' & PB & BL & WR & AP & IV & SH)
           ZS' WP' AG XS.
    pose proof IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SH0 & SHT & SAM & W16 & WH0 & WT & WAM & P16 & PH0 & PT & PAM
                      & H16 & HH0 & HT & HAM & B16 & BH0 & BT & BAM & _).
    pose proof DZ as (WB1 & HB1 & WS & _ & HS & _ & _ & LB & _ & WL & PL & HL & BL' & _).
    assert (AS : agree_on m m' S (S + DS_SIZE_A)) by (apply AG; left; reflexivity).
    assert (AW : agree_on m m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p + arr_len (ds_window ds)))
      by (apply AG; right; left; reflexivity).
    assert (AP' : agree_on m m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p + 2 * arr_len (ds_prev ds)))
      by (apply AG; right; right; left; reflexivity).
    assert (AH : agree_on m m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p + 2 * arr_len (ds_head ds)))
      by (apply AG; right; right; right; left; reflexivity).
    assert (AB : agree_on m m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds)))
      by (apply AG; right; right; right; right; reflexivity).
    assert (P2W : 0 < 2 ^ ds_w_bits ds) by (apply Z.pow_pos_nonneg; lia).
    assert (P2H : 0 < 2 ^ ds_hash_bits ds) by (apply Z.pow_pos_nonneg; lia).
    assert (P2L : 0 < 2 ^ (ds_hash_bits ds - 1)) by (apply Z.pow_pos_nonneg; lia).
    unfold DS_SIZE_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE in *.
    split; [exact ZS'|]. split; [exact EP|]. split; [exact S0|]. split; [exact S8|]. split; [exact SB|]. split; [exact GZ|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_scalars in *; eapply fields_keepK;
            [exact SC| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_layout_within| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE; lia| exact AS]|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_arrays, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_arrays in *.
      destruct AR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
      split; [ck_arrA AS|]. split; [ck_arrA AS|]. split; [ck_arrA AS|]. split; [ck_arrA AS|].
      split; [ck_arrA AS|]. split; [ck_arrA AS|]. split; [ck_arrA AS|]. split; [ck_arrA AS|].
      ck_arrA AS. }
    split; [exact TL|]. split; [exact RG|]. split; [exact DZ|]. split; [exact BY|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_windowA in *; eapply cells_keepK; [lia| lia| cbn; lia| | exact WA];
            replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p + 1 * arr_len (ds_window ds)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p + arr_len (ds_window ds)) by lia;
            exact AW|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_prevA in *; eapply cells_keepK; [lia| lia| cbn; lia| exact AP'| exact PA]|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_headA in *; eapply cells_keepK; [lia| lia| cbn; lia| exact AH| exact HA']|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_pendA in *; eapply cells_keepK; [lia| lia| cbn; lia| | exact PB];
            replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p + 1 * arr_len (ds_pending_buf ds))
              with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds)) by lia; exact AB|].
    split; [exact BL|].
    split.
    { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
      split; [eapply wr_at_keepK; [exact W1| exact AS]|]. split; [eapply wr_at_keepK; [exact W2| exact AW]|].
      split; [eapply wr_at_keepK; [exact W3| exact AP']|]. split; [eapply wr_at_keepK; [exact W4| exact AH]|].
      split; [eapply wr_at_keepK; [exact W5| exact AB]|]. rewrite EP. exact WP'. }
    split; [exact AP|]. split; [exact IV|].
    destruct SH as (X1 & X2 & X3 & X4 & X5 & X6).
    assert (M8 : forall q, q mod 16 = 0 -> q mod 8 = 0) by (intros q Hq; clear - Hq; Z.div_mod_to_equations; lia).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZP0 & ZP8 & ZP256).
    split; [rewrite EP in *; eapply shz0_keepK; [lia| exact ZP8| lia| exact X1| apply XS; left; reflexivity]|].
    split; [eapply shz0_keepK; [lia| apply M8; exact S16| unfold DS_SIZE_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE; lia| exact X2
                               | apply XS; right; left; reflexivity]|].
    split; [eapply shz0_keepK; [lia| apply M8; exact W16| lia| exact X3| apply XS; right; right; left; reflexivity]|].
    split; [eapply shz0_keepK; [lia| apply M8; exact P16| lia| exact X4| apply XS; right; right; right; left; reflexivity]|].
    split; [eapply shz0_keepK; [lia| apply M8; exact H16| lia| exact X5| apply XS; right; right; right; right; left; reflexivity]|].
    eapply shz0_keepK; [lia| apply M8; exact B16| lia| exact X6| apply XS; right; right; right; right; right; reflexivity].
  Qed.
End KeepDefA.

 
 
 
Module KeepInfA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Tac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Image
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ZBridge OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Walk
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.

   
  Lemma inf_blocksHzA : forall hdr L s st S W, 0 <= hdr -> isk_blocksA hdr L s S W ->
    is_self_blk s = is_self_blk st -> is_window_blk s = is_window_blk st ->
    (forall a, S <= a < S + IS_SIZE_A -> fp_blksA L (inf_blksA st) a)
    /\ (W <> 0 -> forall a, W <= a < W + arr_len (is_window s) -> fp_blksA L (inf_blksA st) a).
  Proof.
    intros hdr L s st S W H0 [(blk & HL & ES & RS) OW] E1 E2. split.
    - intros a Ha. exists (is_self_blk st), blk. split; [left; reflexivity|]. rewrite <- E1. split; [exact HL|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size. lia.
    - intros NW a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.ogrant_atA in OW. destruct (is_window_blk s) as [b|] eqn:EW; [| exfalso; exact (NW OW)].
      destruct OW as (blk' & HL' & EW' & RW). exists b, blk'. split.
      + unfold inf_blksA. right. rewrite <- E2. cbn. left. reflexivity.
      + split; [exact HL'|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size. lia.
  Qed.

   
  Lemma inf_at_keepWA : forall za zf hdr m m' L HA pv z s S W h,
    srep_infA_at_hz za zf hdr m L HA pv z s S W h ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.zsrepA zmsg_infA za zf m' pv S z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS m' pv 112 ->
    agree_on m m' S (S + IS_SIZE_A) ->
    (W <> 0 -> agree_on m m' W (W + arr_len (is_window s))) ->
    (forall a, pv <= a < pv + 112 -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a))) ->
    (forall a, S <= a < S + IS_SIZE_A -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a))) ->
    (W <> 0 -> forall a, W <= a < W + arr_len (is_window s) -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a))) ->
    srep_infA_at_hz za zf hdr m' L HA pv z s S W h.
  Proof.
    intros za zf hdr m m' L HA pv z s S W h (ZS & GZ & SC & LE & WK & CO & WI & RG & BL & WR & AP & IV & SH)
           ZS' WP' AS AW XZ XS XW.
    pose proof IV as (S16 & SH0 & SH1 & SAM & PH0 & PAM & WEQ & WIV & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & P256).
    unfold IS_SIZE_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_SIZE in *.
    split; [exact ZS'|].
    split; [exact GZ|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_scalars in *; eapply fields_keepK;
            [exact SC| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_layout_within| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_SIZE; lia| exact AS]|].
    split; [eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| exact LE]|].
    split; [eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| exact WK]|].
    split; [eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| exact CO]|].
    split.
    { intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
      eapply cells_keepK; [lia| lia| cbn; lia| | exact (WI NW)]. replace (W + 1 * arr_len (is_window s)) with
        (W + arr_len (is_window s)) by lia. exact (AW NW). }
    split; [exact RG|]. split; [exact BL|].
    split.
    { destruct WR as (WS & WW & WP). split; [eapply wr_at_keepK; [exact WS| exact AS]|].
      split; [intros NW; eapply wr_at_keepK; [exact (WW NW)| exact (AW NW)]| exact WP']. }
    split; [exact AP|]. split; [exact IV|].
    destruct SH as (SZ & SS & SW). split; [eapply shz0_keepK; [lia| exact P8| lia| exact SZ| exact XZ]|].
    split; [eapply shz0_keepK; [lia| clear - S16; Z.div_mod_to_equations; lia| unfold IS_SIZE_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_SIZE; lia
                               | exact SS| exact XS]|].
    intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
    eapply shz_keepK; [lia| clear - W16; Z.div_mod_to_equations; lia| rewrite WL; apply Z.pow_pos_nonneg; lia
                      | exact (SW NW)| exact (XW NW)].
  Qed.
End KeepInfA.

 
 
 
Theorem gz_defrepCA_keepA : GZA_DEFREP_HEAP_KEEP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA.
Proof.
  intros m m' L L' pv z ds (HA & s & DQ & (S & p & gh & AT) & R4 & LG & SY) HL WK KB XZ SB.
  exists HA.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepLawsA.DEQs_ids _ _ DQ) as (E1 & E2 & E3 & E4 & E5 & E6).
  pose proof AT as (ZS & EP & _ & _ & _ & _ & _ & _ & _ & _ & DZ & _ & _ & _ & _ & _ & BL & WR & _ & IV & _).
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SH0 & SHT & SAM & W16 & WH0 & WT & WAM & P16 & PH0 & PT & PAM
                    & H16 & HH0 & HT & HAM & B16 & BH0 & BT & BAM & SPH & _).
  assert (HD0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.HKA_ZC) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.HKA_ZC; cbn; lia).
  pose proof (KeepDefA.def_rangesHzA _ L s ds S p HD0 BL E1 E2 E3 E4 E5) as FR.
  assert (KBB : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds) a ->
                m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
  { intros a Ha. apply KB. right. exact Ha. }
  assert (AZk : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_zs_kept pv x -> m' (wa x) = m (wa x)).
  { intros x Hx. exact (proj1 (KB x (or_introl Hx))). }
  pose proof WR as (_ & _ & _ & _ & _ & W6).
  rewrite EP in W6, SPH.
  pose proof (KeepCellsA.wr_at_wkeepA m m' pv 112 W6 (fun x Hx Hw => WK x (or_introl Hx) Hw)) as WP'.
  pose proof (KeepCellsA.zsrepA_keep_keptA _ _ _ m m' pv S z ZS AZk WP' SPH) as ZS'.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.srep_defA_hz_mapA _ _ _ m' L L' HA pv z ds); [| intros b Hb; exact (HL b Hb)].
  exists s. split; [exact DQ|]. split; [| exact (conj R4 (conj LG SY))]. exists S, p, gh.
  apply (KeepDefA.def_at_keepWA _ _ _ m m' L HA pv z s S p gh AT ZS' WP').
  - intros P n HPn x Hx. exact (proj1 (KBB x (FR P n HPn x Hx))).
  - intros P n HPn a Ha. destruct HPn as [E|HPn].
    + injection E as -> ->. exact (XZ a Ha).
    + exact (proj2 (KBB a (FR P n HPn a Ha))).
Qed.

Theorem gz_infrepCA_keepA : GZA_INFREP_HEAP_KEEP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.
Proof.
  intros m m' L L' pv z st (HA & s & SQ & S & W & h & AT) HL WK KB XZ SB.
  exists HA.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.SEQr_ids _ _ SQ) as (E1 & E2 & E3).
  pose proof AT as (ZS & _ & _ & _ & _ & _ & _ & _ & BL & WR & _ & IV & _).
  pose proof IV as (S16 & SH0 & SH1 & SAM & PH0 & PAM & WEQ & WIV & _).
  assert (HD0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.HKA_ZC) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.HKA_ZC; cbn; lia).
  destruct (KeepInfA.inf_blocksHzA _ L s st S W HD0 BL E1 E2) as [FS FW].
  assert (KBB : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA st) a ->
                m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
  { intros a Ha. apply KB. right. exact Ha. }
  assert (AZk : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_zs_kept pv x -> m' (wa x) = m (wa x)).
  { intros x Hx. exact (proj1 (KB x (or_introl Hx))). }
  pose proof WR as (_ & _ & WP).
  pose proof (KeepCellsA.wr_at_wkeepA m m' pv 112 WP (fun x Hx Hw => WK x (or_introl Hx) Hw)) as WP'.
  pose proof (KeepCellsA.zsrepA_keep_keptA _ _ _ m m' pv S z ZS AZk WP' PH0) as ZS'.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.srep_infA_hz_mapA _ _ _ m' L L' HA pv z st); [| intros b Hb; exact (HL b Hb)].
  exists s. split; [exact SQ|]. exists S, W, h.
  apply (KeepInfA.inf_at_keepWA _ _ _ m m' L HA pv z s S W h AT ZS' WP').
  - intros x Hx. exact (proj1 (KBB x (FS x Hx))).
  - intros NW x Hx. exact (proj1 (KBB x (FW NW x Hx))).
  - exact XZ.
  - intros a Ha. exact (proj2 (KBB a (FS a Ha))).
  - intros NW a Ha. exact (proj2 (KBB a (FW NW a Ha))).
Qed.
