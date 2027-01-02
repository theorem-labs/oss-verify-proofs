(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Deflate DeflateGz GzHeader RefDeflateRel DeflateInv
  DeflInvCore DeflInvMain DeflInvStored DeflateBlk DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuDefs DeflMuGm DeflMuB0 DeflMuB1 DeflMuL2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflNonfillN GzDeflNonfillF GzDeflNonfillF4.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Definition Wc (g : gzst) (ext : list Z) : Prop :=
  8 <= gz_size g <= 4194320
  /\ (exists z ds, gz_strm g = GzDef z ds /\ GzDinvFacts.gz_dinv z ds /\ Deflate.deflateStateCheck ds = false
        /\ DeflateState.ds_gzhead ds = 0
        /\ DeflateState.ds_w_size ds = 32768 /\ DeflateState.ds_lit_bufsize ds = 16384)
  /\ 0 <= gz_avail_out g <= gz_size g
  /\ 0 <= gz_avail_in g < 2 ^ 32
  /\ (forall q, gz_next_in g = GpBuf q -> 0 <= q)
  /\ zlength (in_src g ext) = gz_avail_in g
  /\ Forall (fun b => 0 <= b < 256) (in_src g ext).

 
Lemma skipn_firstn_x : forall (A : Type) (m n : nat) (l : list A), skipn m (firstn n l) = firstn (n - m) (skipn m l).
Proof.
  intros A m. induction m as [|m IH]; intros n l.
  - cbn. rewrite Nat.sub_0_r. reflexivity.
  - destruct n as [|n]; [reflexivity|]. destruct l as [|x l]; cbn.
    + destruct (n - m)%nat; reflexivity.
    + apply IH.
Qed.

Lemma Forall_skipn_x : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (skipn n l).
Proof.
  intros P n. induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|x l]; cbn; [constructor|]. inversion H; subst. apply IH. assumption.
Qed.

Lemma zlength_zskip_x : forall (l : list Z) k, 0 <= k <= zlength l -> zlength (zskip k l) = zlength l - k.
Proof. intros l k K. unfold zskip. unfold zlength in *. rewrite length_skipn. lia. Qed.

 
Lemma in_src_adv : forall g ext k, 0 <= k <= gz_avail_in g -> (forall q, gz_next_in g = GpBuf q -> 0 <= q) ->
  in_src (fst (in_adv g ext k)) (snd (in_adv g ext k)) = zskip k (in_src g ext).
Proof.
  intros g ext k K Q.
  assert (E1 : gz_next_in (fst (in_adv g ext k)) = ptr_add (gz_next_in g) k) by reflexivity.
  assert (E2 : gz_avail_in (fst (in_adv g ext k)) = gz_avail_in g - k) by reflexivity.
  assert (E3 : gz_in (fst (in_adv g ext k)) = gz_in g) by reflexivity.
  assert (E4 : snd (in_adv g ext k) = match gz_next_in g with GpAt _ => zskip k ext | GpBuf _ => ext end)
    by reflexivity.
  unfold in_src at 1. rewrite E1, E2, E3, E4. unfold in_src.
  destruct (gz_next_in g) as [q|a] eqn:EN; cbn [ptr_add]; cbv iota.
  - assert (Q0 : 0 <= q) by (first [exact (Q q EN) | exact (Q q eq_refl)]).
    unfold zfirst, zskip. rewrite skipn_firstn_x, skipn_skipn.
    replace (Z.to_nat (q + k)) with (Z.to_nat k + Z.to_nat q)%nat by lia.
    f_equal. lia.
  - unfold zfirst, zskip. rewrite skipn_firstn_x. f_equal. lia.
Qed.

 
Lemma call_ok_c : forall g ext z ds, Wc g ext -> gz_strm g = GzDef z ds ->
  RefDeflateRel.zcall_ok (mkZCall (in_src g ext) (gz_avail_out g) z).
Proof.
  intros g ext z ds (S8 & (z0 & ds0 & E0 & DV & _) & AO & AI & _ & LIN & BIN) ES.
  rewrite ES in E0. injection E0 as <- <-.
  pose proof DV as (_ & _ & (A0 & _) & (TI & TO & DT) & _).
  unfold RefDeflateRel.zcall_ok. cbn [zc_strm zc_avail_out zc_input].
  split; [split; [exact TI | split; [exact TO | split; [lia | exact DT]]]|].
  split; [lia|]. split; [lia | exact BIN].
Qed.

 
Lemma gm_wcfg_c : forall z ds inp ao flush ds' zr, GzDinvFacts.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
  RefDeflateRel.zcall_ok (mkZCall inp ao z) -> 0 <= flush < 16 ->
  DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush = (ds', zr) ->
  DeflateState.ds_w_size ds' = DeflateState.ds_w_size ds
  /\ DeflateState.ds_lit_bufsize ds' = DeflateState.ds_lit_bufsize ds.
Proof.
  intros z ds inp ao flush ds' zr DV GH0 ZC HF E. pose proof DV as (DI0 & LB & AD & _).
  destruct (GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
  rewrite (ZdDeflGzU.deflate_gm_null GzHeader.gz_header_zero ds (mkZCall inp ao z) flush GH0 N1 N2 N3 N4) in E.
  injection E as E1 _.
  pose proof (DeflInvCore.dcore_entry (DeflateState.ds_w_size ds) (DeflateState.ds_hash_size ds)
                (DeflateState.ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z) ds (mkZCall inp ao z) DI0 ZC AD
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
  destruct (DeflInvCore.core_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds LB _ HF _ D)
    as (_ & D1 & _).
  rewrite E1 in D1.
  pose proof (DeflInvCore.co_ws _ _ _ _ _ _ _ D1) as W. pose proof (DeflInvCore.co_pbl _ _ _ _ _ _ _ D1) as P.
  split; [exact W | lia].
Qed.

 
Lemma deflate_gm_ai_c : forall z ds inp ao flush, 0 <= flush <= 5 ->
  GzDinvFacts.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 -> RefDeflateRel.zcall_ok (mkZCall inp ao z) ->
  DeflateState.cs_avail_in (DeflateState.ds_strm (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush)))
  = zlength inp - zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush)).
Proof.
  intros z ds inp ao flush HF5 (DI0 & LB & AD & _) G0 ZC.
  destruct (GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
  rewrite (ZdDeflGzU.deflate_gm_null GzHeader.gz_header_zero ds (mkZCall inp ao z) flush G0 N1 N2 N3 N4).
  cbn [snd fst]. unfold DeflateState.zret_of_cs. cbn [zr_consumed].
  set (s := DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall inp ao z))).
  pose proof (DeflInvCore.dcore_entry (DeflateState.ds_w_size ds) (DeflateState.ds_hash_size ds)
                (DeflateState.ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z) ds (mkZCall inp ao z) DI0 ZC AD
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
  fold s in D.
  assert (HF : 0 <= flush < 16) by lia.
  destruct (DeflInvCore.core_inv (DeflateState.ds_w_size ds) (DeflateState.ds_hash_size ds)
              (DeflateState.ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z) DeflInvMain.tfb_safe_holds
              DeflInvMain.tfb_room_holds LB flush HF s D)
    as (_ & D1 & _).
  pose proof (DeflInvCore.co_call _ _ _ _ _ _ _ D1) as CL1. pose proof (DeflateInv.dc_in _ _ _ _ CL1) as IN1.
  lia.
Qed.

 
Lemma gm_strm2_c : forall s c1 c2, DeflateState.cs_avail_in c1 = DeflateState.cs_avail_in c2 ->
  DeflMuGm.mu_gm (DeflateState.set_strm s c1) = DeflMuGm.mu_gm (DeflateState.set_strm s c2).
Proof.
  intros s c1 c2 E. rewrite <- (DeflMuL2C.gm_set_strm_x (DeflateState.set_strm s c1) c2) by (destruct s; cbn; congruence).
  destruct s; reflexivity.
Qed.

Lemma gm_bounds_c : forall s, DeflateState.ds_lit_bufsize s = 16384 -> 0 <= DeflMuDefs.mu_beta s ->
  0 <= DeflateState.ds_pending s -> 0 <= DeflateState.ds_bi_valid s ->
  0 <= DeflMuGm.mu_gm s <= DeflMuDefs.mu_run s + 16 + 8 + 65536.
Proof.
  intros s L B P V. unfold DeflMuGm.mu_gm, DeflMuGm.mu_H, DeflMuGm.mu_T, DeflMuGm.mu_F, DeflMuDefs.mu_run, DeflMuDefs.mu_blocks.
  rewrite L.
  assert (0 <= (DeflMuDefs.mu_beta s + (16384 - 2)) / (16384 - 1)) by (apply Z.div_pos; lia).
  assert (0 <= (DeflateState.ds_bi_valid s + 7) / 8) by (apply Z.div_pos; lia).
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; nia.
Qed.

 
Lemma cfg_c : forall g ext z ds, Wc g ext -> gz_strm g = GzDef z ds ->
  DeflateState.ds_lit_bufsize ds <= DeflateState.ds_w_size ds.
Proof.
  intros g ext z ds (_ & (z0 & ds0 & E0 & _ & _ & _ & WS & LBS) & _) ES.
  rewrite ES in E0. injection E0 as <- <-. lia.
Qed.

Lemma glue_c : forall flush, 0 <= flush <= 5 -> forall g ext, Wc g ext -> 0 < gz_avail_out g ->
  let '(g', ext', rc, made) := defl_step g ext flush in rc <> ZW_STREAM_ERROR ->
  exists z ds, gz_strm g = GzDef z ds
    /\ GzDinvFacts.gz_dinv z ds /\ DeflateState.ds_gzhead ds = 0
    /\ RefDeflateRel.zcall_ok (mkZCall (in_src g ext) (gz_avail_out g) z)
    /\ zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z) flush))
       <> Z_STREAM_ERROR
    /\ made = zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                          (mkZCall (in_src g ext) (gz_avail_out g) z) flush)))
    /\ gz_strm g' = GzDef (zr_strm (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                           (mkZCall (in_src g ext) (gz_avail_out g) z) flush)))
                         (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                 (mkZCall (in_src g ext) (gz_avail_out g) z) flush))
    /\ gz_avail_out g' = gz_avail_out g - made /\ 0 <= gz_avail_out g'
    /\ Wc g' ext' /\ gz_size g' = gz_size g
    /\ zlength (in_src g' ext') = DeflateState.cs_avail_in (DeflateState.ds_strm
         (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z) flush))).
Proof.
  intros flush HF g ext Wg A0.
  pose proof Wg as (S8 & (z & ds & EG & DV & CK & GH0 & WS & LBS) & AO & AI & QN & LIN & BIN).
  pose proof (call_ok_c g ext z ds Wg EG) as ZC.
  pose proof (deflate_gm_ai_c z ds (in_src g ext) (gz_avail_out g) flush HF DV GH0 ZC) as AIX.
  destruct (defl_step g ext flush) as [[[g' e] rc] made] eqn:ED. intros NE.
  exists z, ds.
  unfold defl_step in ED. rewrite EG in ED. cbv iota in ED.
  destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z) flush)
    as [ds' zr] eqn:EGM.
  cbn [fst snd] in AIX |- *.
  destruct (GzDinvFacts.defl_gm_keep z ds (in_src g ext) (gz_avail_out g) flush ds' zr DV GH0 CK ZC ltac:(lia) EGM)
    as (DV' & GH' & CK' & HD' & BL' & LO' & LC' & BO').
  destruct (gm_wcfg_c z ds (in_src g ext) (gz_avail_out g) flush ds' zr DV GH0 ZC ltac:(lia) EGM) as (WS' & LB').
  unfold in_adv in ED. cbv beta iota zeta in ED.
  injection ED as Eg Ee Erc Emd.
  assert (ZL : zlen (in_src g ext) = zlength (in_src g ext)) by reflexivity.
  assert (ZO : zlen (zr_output zr) = zlength (zr_output zr)) by reflexivity.
  assert (ZO0 : 0 <= zlen (zr_output zr)) by (unfold zlen; lia).
  assert (Eai : gz_avail_in g' = gz_avail_in g - zr_consumed zr) by (rewrite <- Eg; reflexivity).
  assert (Eni : gz_next_in g' = ptr_add (gz_next_in g) (zr_consumed zr)) by (rewrite <- Eg; reflexivity).
  assert (Ein : gz_in g' = gz_in g) by (rewrite <- Eg; reflexivity).
  assert (Esz : gz_size g' = gz_size g) by (rewrite <- Eg; reflexivity).
  assert (Eao : gz_avail_out g' = gz_avail_out g - zlen (zr_output zr)) by (rewrite <- Eg; reflexivity).
  assert (Est : gz_strm g' = GzDef (zr_strm zr) ds') by (rewrite <- Eg; reflexivity).
  assert (EIS : in_src g' e = in_src (fst (in_adv g ext (zr_consumed zr))) (snd (in_adv g ext (zr_consumed zr)))).
  { unfold in_src. rewrite Eni, Eai, Ein, <- Ee. reflexivity. }
  pose proof (in_src_adv g ext (zr_consumed zr) ltac:(lia) QN) as ISA. rewrite <- EIS in ISA.
  split; [exact EG|]. split; [exact DV|]. split; [exact GH0|]. split; [exact ZC|].
  split. { intros X. apply NE. rewrite <- Erc. exact X. }
  split. { rewrite <- Emd. exact ZO. }
  split. { exact Est. }
  split. { rewrite Eao, <- Emd. reflexivity. }
  split. { rewrite Eao. lia. }
  split.
  { unfold Wc. rewrite Esz, Est, Eao, Eai.
    split; [lia|].
    split. { exists (zr_strm zr), ds'. split; [reflexivity|]. split; [exact DV'|]. split; [exact CK'|].
             split; [exact GH'|]. split; [rewrite WS'; exact WS | rewrite LB'; exact LBS]. }
    split; [lia|]. split; [lia|].
    split.
    { intros q' Hq. rewrite Eni in Hq. unfold ptr_add in Hq.
      destruct (gz_next_in g) as [q|a] eqn:EN; [|discriminate Hq].
      injection Hq as <-. assert (Q0 : 0 <= q) by (first [exact (QN q EN) | exact (QN q eq_refl)]). lia. }
    split.
    { rewrite ISA. rewrite zlength_zskip_x by lia. lia. }
    { rewrite ISA. unfold zskip. apply Forall_skipn_x. exact BIN. } }
  split. { exact Esz. }
  rewrite ISA. rewrite zlength_zskip_x by lia. lia.
Qed.

Lemma rs_out_in_src : forall g ext, in_src (DeflMuL2C.rs_out g) ext = in_src g ext.
Proof. intros g ext. unfold DeflMuL2C.rs_out. destruct (gz_avail_out g =? 0); reflexivity. Qed.

Lemma reset_c : forall g ext, Wc g ext -> Wc (DeflMuL2C.rs_out g) ext
  /\ DeflMuL2C.PhiX (DeflMuL2C.rs_out g) ext = DeflMuL2C.PhiX g ext
  /\ 0 < gz_avail_out (DeflMuL2C.rs_out g) <= gz_size g
  /\ (gz_avail_out g = 0 \/ gz_avail_out g = gz_size g -> gz_avail_out (DeflMuL2C.rs_out g) = gz_size g)
  /\ (gz_avail_out g <> 0 -> DeflMuL2C.rs_out g = g).
Proof.
  intros g ext Wg. pose proof Wg as (S8 & ST & AO & AI & QN & LIN & BIN).
  pose proof (rs_out_in_src g ext) as RI.
  unfold DeflMuL2C.rs_out in *. destruct (Z.eqb_spec (gz_avail_out g) 0) as [Z0|Z0].
  - set (g1 := gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g))) in *.
    assert (F : gz_size g1 = gz_size g /\ gz_strm g1 = gz_strm g /\ gz_avail_out g1 = gz_size g
                /\ gz_avail_in g1 = gz_avail_in g /\ gz_next_in g1 = gz_next_in g)
      by (subst g1; repeat split).
    destruct F as (F1 & F2 & F3 & F4 & F5).
    split.
    { unfold Wc. rewrite F1, F2, F3, F4, F5, RI. split; [exact S8|]. split; [exact ST|]. split; [lia|].
      split; [exact AI|]. split; [exact QN|]. split; [exact LIN | exact BIN]. }
    split.
    { unfold DeflMuL2C.PhiX. rewrite F2, RI.
      destruct (gz_strm g); first [ (apply gm_strm2_c; reflexivity) | reflexivity ]. }
    rewrite F3. split; [lia|]. split; [intros _; reflexivity | intros X; lia].
  - split; [exact Wg|]. split; [reflexivity|]. split; [lia|].
    split; [intros [X|X]; [lia | exact X] | intros _; reflexivity].
Qed.

Lemma phi_c : forall g ext, Wc g ext -> 0 <= DeflMuL2C.PhiX g ext
  /\ (0 <= gz_avail_in g < 2 ^ 32 /\ DeflMuL2C.PhiX g ext <= 4 * gz_avail_in g + gz_avail_in g / 4095 + 860000).
Proof.
  intros g ext Wg. pose proof Wg as (S8 & (z & ds & EG & DV & CK & GH0 & WS & LBS) & AO & AI & QN & LIN & BIN).
  pose proof (call_ok_c g ext z ds Wg EG) as ZC.
  pose proof (DeflMuB1.call_bounds z ds (in_src g ext) (gz_avail_out g) DV ZC LBS) as CB. cbv zeta in CB.
  set (s := DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall (in_src g ext) (gz_avail_out g) z))) in *.
  destruct CB as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
  pose proof (DeflMuB0.mu0_bound s C1 C2 C3 C4 C5 C6 C7 C8) as M0.
  pose proof (gm_bounds_c s C7 C9 C10 C11) as GB.
  assert (EP : DeflMuL2C.PhiX g ext = DeflMuGm.mu_gm s) by (unfold DeflMuL2C.PhiX; rewrite EG; reflexivity).
  assert (AIs : DeflateState.cs_avail_in (DeflateState.ds_strm s) = gz_avail_in g) by (rewrite <- LIN; reflexivity).
  rewrite AIs in M0, C8. rewrite EP. lia.
Qed.

 
Definition STORED_NMPROGX : Prop :=
  forall ws hs PBL ILEN OCAP tot0 s flush,
    DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0 s -> DeflateState.ds_w_size s = 32768 ->
    DeflateState.ds_lit_bufsize s = 16384 ->
    0 <= flush <= 5 -> flush <> Z_FINISH -> snd (DeflateBlk.deflate_stored s flush) = DeflateLz.need_more ->
    DeflateState.cs_avail_out (DeflateState.ds_strm (fst (DeflateBlk.deflate_stored s flush))) = 0
    \/ (DeflateState.cs_avail_in (DeflateState.ds_strm (fst (DeflateBlk.deflate_stored s flush))) = 0
        /\ flush = Z_NO_FLUSH).

Definition CORE_QUIETX (flush : Z) : Prop :=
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

Definition CQ_BLKX : Prop :=
  forall flush, (flush = Z_PARTIAL_FLUSH \/ flush = Z_SYNC_FLUSH \/ flush = Z_FULL_FLUSH \/ flush = Z_BLOCK) ->
    CORE_QUIETX flush.

 
Lemma gm_core_c : forall z ds inp ao f, GzDinvFacts.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
  DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) f =
  (fst (Deflate.deflate_core (DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall inp ao z))) f),
   DeflateState.zret_of_cs (DeflateState.ds_strm (fst (Deflate.deflate_core
                             (DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall inp ao z))) f)))
     (snd (Deflate.deflate_core (DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall inp ao z))) f))).
Proof.
  intros z ds inp ao f (DI0 & _) G0. destruct (GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
  exact (ZdDeflGzU.deflate_gm_null GzHeader.gz_header_zero ds (mkZCall inp ao z) f G0 N1 N2 N3 N4).
Qed.

Lemma nonfill_of_core_c : forall flush, 0 <= flush <= 5 -> CORE_QUIETX flush ->
  forall g ext, Wc g ext -> 0 < gz_avail_out g ->
  let '(g1, ext1, rc1, made1) := defl_step g ext flush in
  rc1 <> ZW_STREAM_ERROR -> 0 < made1 -> 0 < gz_avail_out g1 ->
  let '(_, _, rc2, made2) := defl_step g1 ext1 flush in rc2 = ZW_STREAM_ERROR \/ made2 = 0.
Proof.
  intros flush FL CQ g ext Wg AO.
  pose proof (glue_c flush FL g ext Wg AO) as GL.
  destruct (defl_step g ext flush) as [[[g1 e1] rc1] made1] eqn:ED1.
  intros RC1 MD1 AO1.
  destruct (GL RC1) as (z & ds & EG & DV & GH0 & ZC & NE2 & MDe & EG1 & AOe & AO0 & W1 & SZ1 & AI1).
  pose proof Wg as (S8 & (z0 & ds0 & E0 & _ & _ & _ & Wc0 & Lc0) & _ & _ & _ & LIN & _).
  rewrite EG in E0. injection E0 as <- <-.
  pose proof DV as (DI0 & LB & AD & _).
  rewrite (gm_core_c z ds (in_src g ext) (gz_avail_out g) flush DV GH0) in NE2, MDe, EG1, AI1.
  set (s := DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall (in_src g ext) (gz_avail_out g) z)))
    in NE2, MDe, EG1, AI1.
  cbn [fst snd] in NE2, MDe, EG1, AI1.
  pose proof (DeflInvCore.dcore_entry (DeflateState.ds_w_size ds) (DeflateState.ds_hash_size ds)
                (DeflateState.ds_lit_bufsize ds * 4) (zlength (in_src g ext)) (gz_avail_out g) (zs_total_out z)
                ds (mkZCall (in_src g ext) (gz_avail_out g) z) DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl
                eq_refl) as D.
  fold s in D.
  assert (HF : 0 <= flush < 16) by lia.
  destruct (DeflInvCore.core_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds LB _ HF s D)
    as (_ & Dc1 & _).
  pose proof (DeflInvCore.co_call _ _ _ _ _ _ _ Dc1) as CL1.
  pose proof (DeflateInv.dc_out _ _ _ _ CL1) as OUT1.
  set (s' := fst (Deflate.deflate_core s flush)) in *.
  assert (Ws : DeflateState.ds_w_size s = 32768) by (subst s; cbn [DeflateState.ds_w_size DeflateState.set_strm]; exact Wc0).
  assert (Ls : DeflateState.ds_lit_bufsize s = 16384)
    by (subst s; cbn [DeflateState.ds_lit_bufsize DeflateState.set_strm]; exact Lc0).
  assert (AOs : 0 < DeflateState.cs_avail_out (DeflateState.ds_strm s))
    by (subst s; cbn [DeflateState.ds_strm DeflateState.set_strm DeflateState.cstrm_of_call DeflateState.cs_avail_out
                      zc_avail_out]; exact AO).
  assert (NEs : snd (Deflate.deflate_core s flush) <> Z_STREAM_ERROR)
    by (intros X; apply NE2; cbn [zr_rc DeflateState.zret_of_cs]; rewrite X; reflexivity).
  assert (MADE : zlength (DeflateState.cs_output (DeflateState.ds_strm s')) = made1) by (rewrite MDe; reflexivity).
  rewrite GzDinvFacts.zlength_cs_output in MADE.
  assert (AOs' : 0 < DeflateState.cs_avail_out (DeflateState.ds_strm s')) by lia.
  pose proof (CQ _ _ _ _ _ _ s D LB Ws Ls AOs NEs AOs') as Q.
  pose proof W1 as (_ & (z1 & ds1 & ES1 & DV1 & _ & GH1 & _) & _ & _ & _ & LIN1 & _).
  rewrite EG1 in ES1. injection ES1 as E5 E6. subst z1 ds1.
  cbn [zr_strm DeflateState.zret_of_cs] in DV1.
  unfold defl_step. rewrite EG1. cbv iota. cbn [zr_strm DeflateState.zret_of_cs].
  rewrite (gm_core_c _ s' (in_src g1 e1) (gz_avail_out g1) flush DV1 GH1).
  destruct (Q (DeflateState.cstrm_of_call (mkZCall (in_src g1 e1) (gz_avail_out g1)
                                            (DeflateState.zstrm_of_cs (DeflateState.ds_strm s')))))
    as [X|X].
  - cbn [DeflateState.cstrm_of_call DeflateState.cs_avail_in zc_input]. exact AI1.
  - reflexivity.
  - cbn [DeflateState.cstrm_of_call DeflateState.cs_avail_out zc_avail_out]. lia.
  - unfold in_adv. cbv beta iota zeta. left. cbn [zr_rc DeflateState.zret_of_cs]. rewrite X. reflexivity.
  - unfold in_adv. cbv beta iota zeta. right. unfold zlen.
    change (Z.of_nat (length (DeflateState.cs_output (DeflateState.ds_strm (fst (Deflate.deflate_core
      (DeflateState.set_strm s' (DeflateState.cstrm_of_call (mkZCall (in_src g1 e1) (gz_avail_out g1)
        (DeflateState.zstrm_of_cs (DeflateState.ds_strm s'))))) flush))))) = 0).
    unfold DeflateState.cs_output. rewrite X. reflexivity.
Qed.

Lemma nonfill_ends_of_c : STORED_NMPROGX -> CQ_BLKX -> CORE_QUIETX Z_FINISH ->
  forall flush, 0 <= flush <= 5 -> forall g ext, Wc g ext -> 0 < gz_avail_out g ->
  let '(g1, ext1, rc1, made1) := defl_step g ext flush in
  rc1 <> ZW_STREAM_ERROR -> 0 < made1 -> 0 < gz_avail_out g1 ->
  let '(_, _, rc2, made2) := defl_step g1 ext1 flush in rc2 = ZW_STREAM_ERROR \/ made2 = 0.
Proof.
  intros SNM CB CF flush FL.
  assert (CQ : CORE_QUIETX flush).
  { assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
    destruct C as [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ].
    - exact (GzDeflNonfillN.core_quiet_nf SNM).
    - apply CB. left. reflexivity.
    - apply CB. right. left. reflexivity.
    - apply CB. right. right. left. reflexivity.
    - exact CF.
    - apply CB. right. right. right. reflexivity. }
  exact (nonfill_of_core_c flush FL CQ).
Qed.

Lemma nonfill_c : forall flush, 0 <= flush <= 5 -> forall g ext, Wc g ext -> 0 < gz_avail_out g ->
  let '(g1, ext1, rc1, made1) := defl_step g ext flush in
  rc1 <> ZW_STREAM_ERROR -> 0 < made1 -> 0 < gz_avail_out g1 ->
  let '(_, _, rc2, made2) := defl_step g1 ext1 flush in rc2 = ZW_STREAM_ERROR \/ made2 = 0.
Proof.
  apply nonfill_ends_of_c.
  - exact GzDeflNonfillF.stored_nmprog.
  - intros flush F ws hs PBL ILEN OCAP tot0 s.
    exact (GzDeflNonfillF.core_quiet_blk flush ws hs PBL ILEN OCAP tot0 s F).
  - exact GzDeflNonfillF4.core_quiet_fin.
Qed.

 
Theorem dloop_fuel_wc : forall flush, 0 <= flush <= 5 -> forall g ext, Wc g ext ->
  DeflMuL2C.fl_endsx flush (dfuel g) g ext = true.
Proof.
  intros flush HF g ext Wg.
  apply (DeflMuL2C.fl_endsx_dfuel flush HF Wc).
  - exact reset_c.
  - intros g0 e0 (X & _). lia.
  - intros g0 e0 W0. exact (proj1 (phi_c g0 e0 W0)).
  - exact (DeflMuL2C.pass_of_gluex flush HF Wc cfg_c (glue_c flush HF)).
  - exact (nonfill_c flush HF).
  - intros g0 e0 W0. exact (proj2 (phi_c g0 e0 W0)).
  - exact Wg.
Qed.
