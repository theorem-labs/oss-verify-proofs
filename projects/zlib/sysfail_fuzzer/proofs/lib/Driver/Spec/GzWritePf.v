(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState RefDeflateRel Deflate DeflateGz GzHeader DeflateHdrpDef Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzDinvFacts GzRunFacts GzErrorRun GzErrorS StrError GzWriteRunPf GzCompRunPf GzPathS SysState ZHooksS GzRunS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.

Module GzWdir_p1.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition gz_inreset (g : gzst) : gzst := gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g).

Definition gz_wokd (g : gzst) : Prop :=
  gz_wok (gz_inreset g) /\ (exists a, gz_next_in g = GpAt a) /\ 0 <= gz_avail_in g.

Lemma Forall_firstn_d : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (firstn n l).
Proof. intros P n. induction n as [|n IH]; intros l H; [constructor|]. destruct l as [|x l]; [constructor|]. inversion H; subst. cbn. constructor; [assumption| apply IH; assumption]. Qed.

Lemma gz_dinv_call_d : forall (g : gzst) (ext : list Z) (z : zstrm) (ds : DeflateState.deflate_state),
  gz_wokd g -> gz_strm g = GzDef z ds -> GzDinvFacts.gz_dinv z ds ->
  byte_list ext -> zlen ext < 2 ^ 31 ->
  RefDeflateRel.zcall_ok (mkZCall (in_src g ext) (gz_avail_out g) z).
Proof.
  intros g ext z ds (WOK & (a & EN) & AN) HS (_ & _ & (A0 & _) & (TI & TO & DT) & _) BX LX.

  destruct g. unfold gz_wok, gz_inreset in WOK. cbn in WOK, HS, EN, AN.
  destruct WOK as (Mo & W2 & WB & Di & Sk & Ag & Rs & Fi & S0 & SN).
  assert (NZ : gz_size <> 0).
  { intros E. destruct (S0 E) as (_ & _ & E2 & _). rewrite HS in E2. discriminate E2. }
  destruct (SN NZ) as (Esz & _ & _ & D1 & D0).
  assert (DZ : gz_direct = 0).
  { destruct Di as [Di|Di]; [exact Di|]. destruct (D1 Di) as (_ & E2). rewrite HS in E2. discriminate E2. }
  destruct (D0 DZ) as (bo & os & z' & ds' & q & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q0 & Q1 & Q2 & Eao).
  unfold RefDeflateRel.zcall_ok. cbn [zc_strm zc_avail_out zc_input].
  split; [split; [exact TI| split; [exact TO| split; [cbn; clear - A0 Q0 Q1 Q2 Eao Esz W2 WB; lia | exact DT]]]|].
  unfold in_src. cbn. rewrite EN. unfold zfirst. unfold byte_list, zlen in *.
  split; [clear - Q0 Q1 Q2 Eao Esz W2 WB; lia|].
  split.
  - unfold zlength. rewrite firstn_length. clear - LX. lia.
  - apply Forall_firstn_d. exact BX.
Qed.
End GzWdir_p1.

Module GzWdir_q2.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.

Definition wokr (g : gzst) : Prop :=
  gz_mode g = GZ_WRITE
  /\ 8 <= gz_want g /\ 2 * gz_want g <= 8388640
  /\ (gz_direct g = 0 \/ gz_direct g = 1)
  /\ 0 <= gz_skip g
  /\ (gz_again g = 0 \/ gz_again g = 1) /\ (gz_reset g = 0 \/ gz_reset g = 1) /\ (gz_finish g = 0 \/ gz_finish g = 1)
  /\ (gz_size g = 0 -> gz_in g = None /\ gz_out g = None /\ gz_strm g = GzNoStrm)
  /\ (gz_size g <> 0 ->
        gz_size g = gz_want g
        /\ (exists b bs, gz_in g = Some (b, bs) /\ zlen bs = 2 * gz_want g /\ byte_list bs)
        /\ (gz_direct g = 1 -> gz_out g = None /\ gz_strm g = GzNoStrm)
        /\ (gz_direct g = 0 ->
              exists b os z ds q,
                gz_out g = Some (b, os) /\ zlen os = gz_want g /\ byte_list os
                /\ gz_strm g = GzDef z ds
                /\ DeflateState.ds_gzhead ds = 0
                /\ DeflateState.ds_w_size ds = 32768 /\ DeflateState.ds_lit_bufsize ds = 16384
                /\ DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds
                /\ gz_next_out g = GpBuf q /\ 0 <= gz_next g /\ gz_next g <= q /\ q <= gz_size g
                /\ gz_avail_out g = gz_size g - q)).

Lemma wokr_of_wok : forall g, gz_wok g -> wokr g.
Proof.
  intros g (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN). unfold wokr.
  split; [exact MD|]. split; [exact W1|]. split; [exact W2|]. split; [exact DR|]. split; [exact SK|].
  split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
  split; [intros E; destruct (Z0 E) as (I0 & O0 & S0 & _); split; [exact I0|]; split; [exact O0 | exact S0]|].
  intros E. destruct (ZN E) as (SZ & IN & _ & D1 & D0). split; [exact SZ|]. split; [exact IN|]. split; [exact D1 | exact D0].
Qed.

Lemma wokr_of_reset : forall g, gz_wok (GzWdir_p1.gz_inreset g) -> wokr g.
Proof. intros g W. exact (wokr_of_wok _ W). Qed.

Lemma wok_of_wokr0 : forall g, wokr g -> gz_avail_in g = 0 -> gz_next_in g = GpBuf 0 -> gz_wok g.
Proof.
  intros g (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN) A0 N0. unfold gz_wok.
  split; [exact MD|]. split; [exact W1|]. split; [exact W2|]. split; [exact DR|]. split; [exact SK|].
  split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
  split; [intros E; destruct (Z0 E) as (I0 & O0 & S0); split; [exact I0|]; split; [exact O0|]; split; [exact S0 | exact A0]|].
  intros E. destruct (ZN E) as (SZ & IN & D1 & D0). split; [exact SZ|]. split; [exact IN|].
  split; [left; split; [exact A0 | right; exists 0; split; [exact N0 | lia]]|]. split; [exact D1 | exact D0].
Qed.

Lemma reset_of_wokr : forall g, wokr g -> gz_wok (GzWdir_p1.gz_inreset g).
Proof. intros g W. apply wok_of_wokr0; [exact W | reflexivity | reflexivity]. Qed.

Definition dwok (g : gzst) (ext : list Z) : Prop :=
  wokr g /\ GW.gz_wokx g /\ (exists a, gz_next_in g = GpAt a)
  /\ 0 <= gz_avail_in g < 2 ^ 31 /\ gz_avail_in g <= zlen ext /\ byte_list ext.

Definition ddr (g : gzst) (ext : list Z) (g' : gzst) (ext' : list Z) : Prop :=
  dwok g' ext' /\ gz_blks g' = gz_blks g /\ GzCompRunPf.cr g g' /\ ext' = zskip (gz_avail_in g - gz_avail_in g') ext.

Lemma cr_refl_d : forall g, 0 <= gz_avail_in g -> GzCompRunPf.cr g g.
Proof.
  intros g A. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  split; [intros _; reflexivity | split; [exact (fun H => H) | split; reflexivity]].
Qed.

Lemma ddr_refl : forall g ext, dwok g ext -> ddr g ext g ext.
Proof.
  intros g ext DW. pose proof DW as (_ & _ & _ & (A0 & _) & _).
  split; [exact DW|]. split; [reflexivity|]. split; [apply cr_refl_d; exact A0|]. rewrite Z.sub_diag. reflexivity.
Qed.

Lemma zskip_add : forall (l : list Z) a b, 0 <= a -> 0 <= b -> zskip b (zskip a l) = zskip (a + b) l.
Proof. intros l a b A B. unfold zskip. rewrite skipn_skipn. f_equal. lia. Qed.

Lemma ddr_trans : forall g e g1 e1 g2 e2, ddr g e g1 e1 -> ddr g1 e1 g2 e2 -> ddr g e g2 e2.
Proof.
  intros g e g1 e1 g2 e2 (_ & B1 & C1 & E1) (D2 & B2 & C2 & E2).
  pose proof C1 as (_ & _ & _ & _ & _ & _ & A1 & _). pose proof C2 as (_ & _ & _ & _ & _ & _ & A2 & _).
  split; [exact D2|]. split; [congruence|]. split; [exact (GzCompRunPf.cr_trans _ _ _ C1 C2)|].
  rewrite E2, E1, zskip_add by lia. f_equal. lia.
Qed.

Lemma zlen_zskip_d : forall (l : list Z) c, 0 <= c <= zlen l -> zlen (zskip c l) = zlen l - c.
Proof. intros l c C. unfold zlen, zskip in *. rewrite length_skipn. lia. Qed.

Lemma byte_list_zskip : forall (l : list Z) c, byte_list l -> byte_list (zskip c l).
Proof. intros l c B. unfold byte_list, zskip in *. apply GzCompRunPf.Forall_skipn_c. exact B. Qed.

Lemma zlen_in_src_d : forall g ext a, gz_next_in g = GpAt a -> 0 <= gz_avail_in g ->
  zlen (in_src g ext) = Z.min (gz_avail_in g) (zlen ext).
Proof. intros g ext a E A. unfold in_src. rewrite E. unfold zfirst, zlen. rewrite length_firstn. lia. Qed.

Lemma gz_dinv_call_d2 : forall (g : gzst) (ext : list Z) (z : zstrm) (ds : DeflateState.deflate_state),
  GzWdir_p1.gz_wokd g -> gz_strm g = GzDef z ds -> GzDinvFacts.gz_dinv z ds ->
  byte_list ext -> gz_avail_in g < 2 ^ 31 ->
  RefDeflateRel.zcall_ok (mkZCall (in_src g ext) (gz_avail_out g) z).
Proof.
  intros g ext z ds (WOK & (a & EN) & AN) HS (_ & _ & (A0 & _) & (TI & TO & DT) & _) BX LX.
  destruct g. unfold gz_wok, GzWdir_p1.gz_inreset in WOK. cbn in WOK, HS, EN, AN, LX.
  destruct WOK as (Mo & W2 & WB & Di & Sk & Ag & Rs & Fi & S0 & SN).
  assert (NZ : gz_size <> 0).
  { intros E. destruct (S0 E) as (_ & _ & E2 & _). rewrite HS in E2. discriminate E2. }
  destruct (SN NZ) as (Esz & _ & _ & D1 & D0).
  assert (DZ : gz_direct = 0).
  { destruct Di as [Di|Di]; [exact Di|]. destruct (D1 Di) as (_ & E2). rewrite HS in E2. discriminate E2. }
  destruct (D0 DZ) as (bo & os & z' & ds' & q & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q0 & Q1 & Q2 & Eao).
  unfold RefDeflateRel.zcall_ok. cbn [zc_strm zc_avail_out zc_input].
  split; [split; [exact TI| split; [exact TO| split; [cbn; clear - A0 Q0 Q1 Q2 Eao Esz W2 WB; lia | exact DT]]]|].
  unfold in_src. cbn. rewrite EN. unfold zfirst. unfold byte_list, zlen in *.
  split; [clear - Q0 Q1 Q2 Eao Esz W2 WB; lia|].
  split.
  - unfold zlength. rewrite length_firstn. clear - LX AN. lia.
  - apply GzWdir_p1.Forall_firstn_d. exact BX.
Qed.

Lemma ds_keep_d : forall g ext flush g' ext' rc made, dwok g ext -> 0 <= flush <= 5 ->
  defl_step g ext flush = (g', ext', rc, made) -> ddr g ext g' ext'.
Proof.
  intros g ext flush g' ext' rc made DW FL ED.
  pose proof DW as (WR & WX & (a & EN) & (AN & AL) & AX & BX).
  pose proof WX as (XA & XB & XC).
  pose proof WR as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  unfold defl_step in ED. destruct (gz_strm g) as [|z ds|z st] eqn:ES.
  1,3: injection ED as <- <- _ _; apply ddr_refl; exact DW.
  destruct (XB z ds eq_refl) as (CK & DV).
  assert (NZ : gz_size g <> 0) by (intros E; destruct (Z0 E) as (_ & _ & E2); discriminate E2).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & D1 & D0).
  assert (DZ : gz_direct g = 0)
    by (destruct DR as [DR|DR]; [exact DR | destruct (D1 DR) as (_ & E2); discriminate E2]).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & EO & LO & BO & ES0 & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AO).
  injection ES0 as E1 E2. subst z0 ds0.
  assert (ZC : RefDeflateRel.zcall_ok (mkZCall (in_src g ext) (gz_avail_out g) z)).
  { apply (gz_dinv_call_d2 g ext z ds); [| exact ES | exact DV | exact BX | lia].
    split; [apply reset_of_wokr; exact WR|]. split; [exists a; exact EN | exact AN]. }
  destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z) flush)
    as [ds' zr] eqn:EG.
  destruct (GzDinvFacts.defl_gm_keep z ds (in_src g ext) (gz_avail_out g) flush ds' zr DV GH0 CK ZC ltac:(lia) EG)
    as (DV' & GH' & CK' & HD' & BL' & LO' & LC' & BO').
  destruct (GzCompRunPf.gm_wcfg z ds (in_src g ext) (gz_avail_out g) flush ds' zr DV GH0 ZC ltac:(lia) EG) as (EWd & ELd).
  rewrite (zlen_in_src_d g ext a EN AN) in LC'.
  unfold in_adv in ED. cbv beta iota zeta in ED. rewrite EN in ED. cbv iota in ED.
  injection ED as Eg Ee _ _.
  assert (FE : gz_self g' = gz_self g /\ gz_path_blk g' = gz_path_blk g /\ gz_mode g' = gz_mode g
               /\ gz_want g' = gz_want g /\ gz_direct g' = gz_direct g /\ gz_skip g' = gz_skip g
               /\ gz_size g' = gz_size g /\ gz_in g' = gz_in g /\ gz_again g' = gz_again g
               /\ gz_reset g' = gz_reset g /\ gz_finish g' = gz_finish g /\ gz_next g' = gz_next g
               /\ gz_err g' = gz_err g /\ gz_msg g' = gz_msg g /\ gz_path g' = gz_path g)
    by (rewrite <- Eg; repeat split).
  destruct FE as (Fself & Fpb & Fmode & Fwant & Fdir & Fskip & Fsize & Fin & Fag & Frs & Ffn & Fnext & Ferr & Fmsg & Fpath).
  assert (Eni : gz_next_in g' = GpAt (a + zr_consumed zr)) by (rewrite <- Eg; reflexivity).
  assert (Eai : gz_avail_in g' = gz_avail_in g - zr_consumed zr) by (rewrite <- Eg; reflexivity).
  assert (Eno : gz_next_out g' = GpBuf (ptr_off (gz_next_out g) + zlen (zr_output zr))) by (rewrite <- Eg; reflexivity).
  rewrite ENO in Eno. cbn [ptr_off] in Eno.
  assert (Eao : gz_avail_out g' = gz_avail_out g - zlen (zr_output zr)) by (rewrite <- Eg; reflexivity).
  assert (Eout : gz_out g' = buf_set (gz_out g) (splice (buf_bytes (gz_out g)) (ptr_off (gz_next_out g)) (zr_output zr)))
    by (rewrite <- Eg; reflexivity).
  rewrite EO, ENO in Eout. cbn [buf_set buf_bytes ptr_off] in Eout.
  assert (Est : gz_strm g' = GzDef (zr_strm zr) ds') by (rewrite <- Eg; reflexivity).
  pose proof (GzCompRunPf.zlen_nn (zr_output zr)) as ZO.
  assert (LX : 0 <= zr_consumed zr <= zlen ext) by lia.
  split; [|split; [|split]].
  -
    split; [|split; [|split; [|split; [|split]]]].
    + unfold wokr. rewrite Fmode, Fwant, Fdir, Fskip, Fag, Frs, Ffn, Fsize, Fin, Eout, Est, Eno, Eao, Fnext.
      split; [exact MD|]. split; [exact W1|]. split; [exact W2|]. split; [left; exact DZ|]. split; [exact SK|].
      split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
      split; [intros E; exfalso; exact (NZ E)|]. intros _.
      split; [exact SZ|]. split; [exists bi, bs; split; [exact EI|]; split; [exact LI | exact BI]|].
      split; [intros E; rewrite DZ in E; discriminate E|]. intros _.
      exists bo, (splice os q (zr_output zr)), (zr_strm zr), ds', (q + zlen (zr_output zr)).
      split; [reflexivity|]. split; [rewrite GzCompRunPf.zlen_splice; [exact LO | lia | lia]|].
      split; [apply GzCompRunPf.byte_list_splice; [exact BO | exact BO']|].
      split; [reflexivity|]. split; [exact GH'|]. split; [rewrite EWd; exact EW|]. split; [rewrite ELd; exact EL|].
      split; [exact HD'|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. split; [lia | lia].
    + unfold GW.gz_wokx. rewrite Ferr, Fmsg. split; [exact XA|]. split.
      * intros z' ds'' E. rewrite Est in E. injection E as E1 E2. subst z' ds''. split; [exact CK' | exact DV'].
      * unfold GzPathS.gz_path_ok. rewrite Fpath. exact XC.
    + exists (a + zr_consumed zr). exact Eni.
    + rewrite Eai. lia.
    + rewrite <- Ee, Eai, zlen_zskip_d by exact LX. lia.
    + rewrite <- Ee. apply byte_list_zskip. exact BX.
  - unfold gz_blks. rewrite Fself, Fpb, Fin, Eout, Fmsg, Est, EO, ES. cbn [gz_strm_blks]. rewrite BL'. reflexivity.
  - split; [exact Fself|]. split; [exact Fsize|]. split; [exact Fwant|]. split; [exact Fin|]. split; [exact Fskip|].
    split; [exact Fdir|]. split; [rewrite Eai; lia|].
    split; [| split; [rewrite Ferr; exact (fun H => H) | split; rewrite <- Eg; reflexivity]].
    intros A0. rewrite Eni, EN. f_equal. lia.
  - rewrite <- Ee, Eai. f_equal. lia.
Qed.

Lemma wokr_frame : forall g g',
  gz_mode g' = gz_mode g -> gz_want g' = gz_want g -> gz_direct g' = gz_direct g -> gz_skip g' = gz_skip g ->
  gz_size g' = gz_size g -> gz_in g' = gz_in g -> gz_out g' = gz_out g -> gz_strm g' = gz_strm g ->
  gz_next_out g' = gz_next_out g -> gz_avail_out g' = gz_avail_out g ->
  (forall q, gz_next_out g = GpBuf q -> 0 <= gz_next g <= q -> 0 <= gz_next g' <= q) ->
  (gz_again g' = 0 \/ gz_again g' = 1) -> (gz_reset g' = 0 \/ gz_reset g' = 1) -> (gz_finish g' = 0 \/ gz_finish g' = 1) ->
  wokr g -> wokr g'.
Proof.
  intros g g' E1 E2 E3 E4 E5 E6 E7 E8 E9 E11 NX A R F W.
  destruct W as (M & W1 & W2 & D & S & _ & _ & _ & Z0 & ZN).
  unfold wokr. rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E11.
  split; [exact M|]. split; [exact W1|]. split; [exact W2|]. split; [exact D|]. split; [exact S|].
  split; [exact A|]. split; [exact R|]. split; [exact F|].
  split; [exact Z0|].
  intros H. destruct (ZN H) as (SZ & IN & D1 & D0). split; [exact SZ|]. split; [exact IN|]. split; [exact D1|].
  intros DZ. destruct (D0 DZ) as (b & os & z & ds & q & EO & LO & BO & ES & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AO).
  exists b, os, z, ds, q. split; [exact EO|]. split; [exact LO|]. split; [exact BO|]. split; [exact ES|].
  split; [exact GH0|]. split; [exact EW|]. split; [exact EL|]. split; [exact HD|]. split; [exact ENO|].
  destruct (NX q ENO (conj N0 NQ)) as (N0' & NQ'). split; [exact N0'|]. split; [exact NQ'|]. split; [exact QS | exact AO].
Qed.

Lemma dwok_frame : forall g g' ext, dwok g ext -> wokr g' ->
  gz_err g' = gz_err g -> gz_msg g' = gz_msg g -> gz_strm g' = gz_strm g -> gz_path g' = gz_path g ->
  gz_next_in g' = gz_next_in g -> gz_avail_in g' = gz_avail_in g -> dwok g' ext.
Proof.
  intros g g' ext (_ & X & IN & AV & AX & BX) W E1 E2 E3 E4 E5 E6.
  split; [exact W|]. split; [exact (GzCompRunPf.wokx_frame g g' E1 E2 E3 E4 X)|]. rewrite E5, E6.
  split; [exact IN|]. split; [exact AV|]. split; [exact AX | exact BX].
Qed.

Lemma ddr_same_in : forall g g' ext, dwok g ext -> dwok g' ext -> gz_blks g' = gz_blks g ->
  gz_self g' = gz_self g -> gz_size g' = gz_size g -> gz_want g' = gz_want g -> gz_in g' = gz_in g ->
  gz_skip g' = gz_skip g -> gz_direct g' = gz_direct g -> gz_avail_in g' = gz_avail_in g ->
  gz_next_in g' = gz_next_in g -> gz_err g' = gz_err g -> gz_pos g' = gz_pos g -> gz_have g' = gz_have g ->
  ddr g ext g' ext.
Proof.
  intros g g' ext DW DW' B E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11. pose proof DW as (_ & _ & _ & (A0 & _) & _).
  split; [exact DW'|]. split; [exact B|].
  split.
  - split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E5|].
    split; [exact E6|]. split; [lia|].
    split; [intros _; exact E8 | split; [rewrite E9; exact (fun H => H) | split; [exact E10 | exact E11]]].
  - rewrite E7, Z.sub_diag. reflexivity.
Qed.

Lemma ddr_again : forall v g ext, (v = 0 \/ v = 1) -> dwok g ext -> ddr g ext (gz_set_again v g) ext.
Proof.
  intros v g ext V DW. pose proof DW as (WR & _). pose proof WR as (_ & _ & _ & _ & _ & _ & R & F & _).
  apply ddr_same_in; try reflexivity; [exact DW|].
  apply (dwok_frame g); try reflexivity; [exact DW|].
  apply (wokr_frame g); try reflexivity; [intros q _ H; exact H | exact V | exact R | exact F | exact WR].
Qed.

Lemma ddr_reset : forall v g ext, (v = 0 \/ v = 1) -> dwok g ext -> ddr g ext (gz_set_reset v g) ext.
Proof.
  intros v g ext V DW. pose proof DW as (WR & _). pose proof WR as (_ & _ & _ & _ & _ & A & _ & F & _).
  apply ddr_same_in; try reflexivity; [exact DW|].
  apply (dwok_frame g); try reflexivity; [exact DW|].
  apply (wokr_frame g); try reflexivity; [intros q _ H; exact H | exact A | exact V | exact F | exact WR].
Qed.

Lemma ddr_finish : forall v g ext, (v = 0 \/ v = 1) -> dwok g ext -> ddr g ext (gz_set_finish v g) ext.
Proof.
  intros v g ext V DW. pose proof DW as (WR & _). pose proof WR as (_ & _ & _ & _ & _ & A & R & _ & _).
  apply ddr_same_in; try reflexivity; [exact DW|].
  apply (dwok_frame g); try reflexivity; [exact DW|].
  apply (wokr_frame g); try reflexivity; [intros q _ H; exact H | exact A | exact R | exact V | exact WR].
Qed.

Lemma wo_keep_d : forall g g1 ext, dwok g ext -> GzCompRunPf.wo_rel g g1 -> ddr g ext g1 ext.
Proof.
  intros g g1 ext DW [E|(nx & E & B)]; subst g1; [apply ddr_refl; exact DW|].
  pose proof DW as (WR & _). pose proof WR as (_ & _ & _ & _ & _ & _ & R & F & _).
  apply ddr_same_in; try reflexivity; [exact DW|].
  apply (dwok_frame g); try reflexivity; [exact DW|].
  apply (wokr_frame g); try reflexivity;
    [intros q EQ H; rewrite EQ in B; cbn [ptr_off] in B; cbn [gz_next gz_set_next]; lia
    | left; reflexivity | exact R | exact F | exact WR].
Qed.

Lemma wokr_out0 : forall g, wokr g ->
  wokr (gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g))).
Proof.
  intros g W. destruct W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  unfold wokr.
  split; [exact MD|]. split; [exact W1|]. split; [exact W2|]. split; [exact DR|]. split; [exact SK|].
  split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
  split; [exact Z0|].
  intros NZ. destruct (ZN NZ) as (SZ & IN & D1 & D0).
  split; [exact SZ|]. split; [exact IN|]. split; [exact D1|].
  intros DZ. destruct (D0 DZ) as (bo & os & z & ds & q & EO & LO & BO & ES & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AO).
  exists bo, os, z, ds, 0.
  split; [exact EO|]. split; [exact LO|]. split; [exact BO|]. split; [exact ES|].
  split; [exact GH0|]. split; [exact EW|]. split; [exact EL|]. split; [exact HD|]. split; [reflexivity|].
  cbn [gz_next gz_set_next gz_size gz_set_next_out gz_set_avail_out gz_avail_out].
  split; [lia|]. split; [lia|]. split; [lia | lia].
Qed.

Lemma ao_keep_d : forall g ext, dwok g ext -> ddr g ext (GzCompRunPf.ao_fix g) ext.
Proof.
  intros g ext DW. unfold GzCompRunPf.ao_fix. destruct (gz_avail_out g =? 0); [|apply ddr_refl; exact DW].
  pose proof DW as (WR & _).
  apply ddr_same_in; try reflexivity; [exact DW|].
  apply (dwok_frame g); try reflexivity; [exact DW|]. apply wokr_out0. exact WR.
Qed.

Lemma wokr_strm : forall g z ds z' ds', wokr g -> gz_strm g = GzDef z ds ->
  DeflateState.ds_gzhead ds' = 0 -> DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds' ->
  DeflateState.ds_w_size ds' = 32768 -> DeflateState.ds_lit_bufsize ds' = 16384 ->
  wokr (gz_set_strm (GzDef z' ds') g).
Proof.
  intros g z ds z' ds' W ES GH0 HD EW EL.
  destruct W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  unfold wokr.
  split; [exact MD|]. split; [exact W1|]. split; [exact W2|]. split; [exact DR|]. split; [exact SK|].
  split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
  split.
  { intros E. destruct (Z0 E) as (_ & _ & E2). rewrite ES in E2. discriminate E2. }
  intros NZ. destruct (ZN NZ) as (SZ & IN & D1 & D0).
  split; [exact SZ|]. split; [exact IN|].
  split; [intros E; destruct (D1 E) as (_ & E2); rewrite ES in E2; discriminate E2|].
  intros DZ. destruct (D0 DZ) as (bo & os & z0 & ds0 & q & EO & LO & BO & ES0 & _ & _ & _ & _ & ENO & N0 & NQ & QS & AO).
  exists bo, os, z', ds', q.
  split; [exact EO|]. split; [exact LO|]. split; [exact BO|]. split; [reflexivity|].
  split; [exact GH0|]. split; [exact EW|]. split; [exact EL|]. split; [exact HD|]. split; [exact ENO|]. split; [exact N0|]. split; [exact NQ|].
  split; [exact QS | exact AO].
Qed.

Lemma rs_keep_d : forall g ext, dwok g ext -> ddr g ext (reset_strm g) ext.
Proof.
  intros g ext DW. pose proof DW as (WR & (XA & XB & XC) & IN & AV & AX & BX). unfold reset_strm.
  destruct (gz_strm g) as [|z ds|z st] eqn:ES; [apply ddr_refl; exact DW | | apply ddr_refl; exact DW].
  destruct (XB z ds eq_refl) as (CK & DV).
  pose proof WR as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  assert (NZ : gz_size g <> 0) by (intros E; destruct (Z0 E) as (_ & _ & E2); rewrite ES in E2; discriminate E2).
  destruct (ZN NZ) as (SZ & IN0 & D1 & D0).
  assert (DZ : gz_direct g = 0)
    by (destruct DR as [DR|DR]; [exact DR | destruct (D1 DR) as (_ & E2); rewrite ES in E2; discriminate E2]).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & EO & LO & BO & ES0 & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AO).
  rewrite ES in ES0. injection ES0 as E1 E2. subst z0 ds0.
  destruct (GzDinvFacts.reset14m_keep z ds DV GH0 CK) as (DV' & GH' & CK' & HD' & BL').
  destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER. cbn [fst snd] in DV', GH', CK', HD', BL'.
  destruct (GzCompRunPf.reset14m_wcfg ds (mkZCall [] 0 z) ds' zr ER) as (EW' & EL'). rewrite EW in EW'. rewrite EL in EL'.
  apply ddr_same_in; try reflexivity; [exact DW | |].
  - split; [apply (wokr_strm g z ds); assumption|].
    split.
    + unfold GW.gz_wokx. split; [exact XA|]. split; [|exact XC].
      intros z1 ds1 E. change (GzDef (zr_strm zr) ds' = GzDef z1 ds1) in E. injection E as E1 E2. subst z1 ds1.
      split; [exact CK' | exact DV'].
    + split; [exact IN|]. split; [exact AV|]. split; [exact AX | exact BX].
  - apply (GzCompRunPf.blks_strm_eq g z ds); assumption.
Qed.

Lemma dloop_runL_d : forall fuel g ext flush ret own, dwok g ext -> 0 <= flush <= 5 ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => dloop hk fuel g ext flush ret) own
    (fun r kept => kept = own /\ ddr g ext (snd (fst r)) (snd r)).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g ext flush ret own DW FL.
  - cbn [dloop]. apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | apply ddr_refl; exact DW].
  - cbn [dloop].
    eapply GzCompRunPf.bind00 with (R1 := fun og kept => kept = own /\ GzCompRunPf.wo_rel g (snd og)).
    { destruct (_ || _).
      - apply GzCompRunPf.wr_out_runL.
        pose proof (proj1 DW) as (_ & _ & _ & DR & _ & _ & _ & _ & Z0 & ZN).
        destruct (Z.eq_dec (gz_size g) 0) as [E|E].
        + destruct (Z0 E) as (_ & O0 & _). rewrite O0. apply Forall_nil.
        + destruct (ZN E) as (_ & _ & D1 & D0). destruct DR as [DZ|DZ].
          * destruct (D0 DZ) as (bo & os & _ & _ & _ & EO & _ & BO & _). rewrite EO. exact BO.
          * destruct (D1 DZ) as (O0 & _). rewrite O0. apply Forall_nil.
      - apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | left; reflexivity]. }
    intros [ok g1] kept (-> & WR). cbn [snd] in WR. cbv beta iota.
    pose proof (wo_keep_d g g1 ext DW WR) as D1.
    destruct ok; cbn [negb].
    2: { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | exact D1]. }
    change (if gz_avail_out g1 =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1))
            else g1) with (GzCompRunPf.ao_fix g1).
    pose proof (ddr_trans _ _ _ _ _ _ D1 (ao_keep_d g1 ext (proj1 D1))) as D2.
    destruct (defl_step (GzCompRunPf.ao_fix g1) ext flush) as [[[g3 ext3] rc] made] eqn:ED.
    pose proof (ds_keep_d (GzCompRunPf.ao_fix g1) ext flush g3 ext3 rc made (proj1 D2) FL ED) as D3.
    pose proof (ddr_trans _ _ _ _ _ _ D2 D3) as D4.
    destruct (rc =? ZW_STREAM_ERROR).
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | exact D4]. }
    destruct (made =? 0).
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | exact D4]. }
    eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply (IH g3 ext3 flush rc own (proj1 D4) FL)].
    intros a k (E1 & D5). split; [exact E1 | exact (ddr_trans _ _ _ _ _ _ D4 D5)].
Qed.

Ltac s32c := unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity.

Lemma dwok_err : forall g ext err msg alloc, dwok g ext -> dwok (gz_error_m g err msg alloc) ext.
Proof.
  intros g ext err msg alloc DW.
  pose proof DW as (WR & (XA & XB & XC) & IN & AV & AX & BX).
  pose proof WR as (_ & _ & _ & _ & _ & A & R & F & _).
  destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & m & -> & HM & _).
  split; [apply (wokr_frame g); try reflexivity; [intros q _ H; exact H | exact A | exact R | exact F | exact WR]|].
  split.
  - unfold GW.gz_wokx. split; [exact HM|]. split; [exact XB | exact XC].
  - split; [exact IN|]. split; [exact AV|]. split; [exact AX | exact BX].
Qed.

Lemma ddr_if_again : forall g0 e0 g1 e1 (c : bool), ddr g0 e0 g1 e1 -> ddr g0 e0 (if c then gz_set_again 1 g1 else g1) e1.
Proof.
  intros g0 e0 g1 e1 c D. destruct c; [|exact D].
  exact (ddr_trans _ _ _ _ _ _ D (ddr_again 1 g1 e1 (or_intror eq_refl) (proj1 D))).
Qed.

Lemma ddr_if_fin : forall g0 e0 g1 e1 (c1 c2 : bool), ddr g0 e0 g1 e1 ->
  ddr g0 e0 (if c1 then (if c2 then gz_set_reset 1 g1 else gz_set_finish 1 g1) else g1) e1.
Proof.
  intros g0 e0 g1 e1 c1 c2 D. destruct c1; [|exact D]. destruct c2.
  - exact (ddr_trans _ _ _ _ _ _ D (ddr_reset 1 g1 e1 (or_intror eq_refl) (proj1 D))).
  - exact (ddr_trans _ _ _ _ _ _ D (ddr_finish 1 g1 e1 (or_intror eq_refl) (proj1 D))).
Qed.

Lemma gzerr_runL_d : forall g0 ext0 g ext err s own, ddr g0 ext0 g ext -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err (Some s)) own
    (fun g1 kept => dwok g1 ext /\ Permutation (gz_blks g1) kept /\ GzCompRunPf.cr g0 g1
                    /\ ext = zskip (gz_avail_in g0 - gz_avail_in g1) ext0
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 ext0 g ext err s own (DW & BL & C0 & EE) P LS SE.
  pose proof DW as (_ & (XA & _ & XC) & _ & (A0 & _) & _).
  assert (P' : Permutation (gz_blks g) own) by (rewrite BL; exact P).
  eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply GzErrorRun.gz_error_runL].
  - intros g1 kept (P1 & alloc & E1). subst g1.
    pose proof (dwok_err g ext err (Some s) alloc DW) as W1.
    pose proof (GzCompRunPf.gz_error_m_err g err (Some s) alloc) as EE2.
    destruct (GzErrorRun.gz_error_m_errmsg g err (Some s) alloc) as (e & m & EQ & _ & _).
    rewrite EQ in W1, P1, EE2 |- *.
    assert (Se : gz_s32 e)
      by (change (gz_err (gz_set_errmsg e m g)) with e in EE2; destruct EE2 as [-> | ->]; [exact SE | exact GzCompRunPf.s32_mem]).
    split; [exact W1|]. split; [exact P1|].
    split.
    { eapply GzCompRunPf.cr_trans; [exact C0|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [change (0 <= gz_avail_in g <= gz_avail_in g); lia|].
      split; [intros _; reflexivity | split; [intros _; exact Se | split; reflexivity]]. }
    split; [change (ext = zskip (gz_avail_in g0 - gz_avail_in g) ext0); exact EE|].
    rewrite <- (Permutation_length P1), <- (Permutation_length P'). pose proof (GzCompRunPf.len_errmsg g e m). lia.
  - exact XA.
  - exact P'.
  - intros s' E b. injection E as <-. apply GzCompRunPf.msg_req_ok; [exact XC | exact LS].
Qed.

Lemma werr_runL_d : forall g0 ext0 g ext own, ddr g0 ext0 g ext -> Permutation (gz_blks g0) own ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) own
    (fun g1 kept => dwok g1 ext /\ Permutation (gz_blks g1) kept /\ GzCompRunPf.cr g0 g1
                    /\ ext = zskip (gz_avail_in g0 - gz_avail_in g1) ext0
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 ext0 g ext own D P. unfold werr.
  eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
  intros e kept ->. apply gzerr_runL_d; [apply ddr_if_again; exact D | exact P | apply GzCompRunPf.strerror_len | s32c].
Qed.

Definition err_rel_d (g0 : gzst) (ext0 : list Z) (own : list N) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  dwok (snd (fst r)) (snd r) /\ Permutation (gz_blks (snd (fst r))) kept /\ GzCompRunPf.cr g0 (snd (fst r))
  /\ snd r = zskip (gz_avail_in g0 - gz_avail_in (snd (fst r))) ext0
  /\ fst (fst r) = -1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1.

Lemma ret_err_d : forall g0 ext0 own (ext : list Z) g1 kept,
  dwok g1 ext /\ Permutation (gz_blks g1) kept /\ GzCompRunPf.cr g0 g1 /\ ext = zskip (gz_avail_in g0 - gz_avail_in g1) ext0
  /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1 ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun _ => ZIface.sret (-1, g1, ext)) kept (err_rel_d g0 ext0 own).
Proof.
  intros g0 ext0 own ext g1 kept (W & P & C & E & L). apply GzRunFacts.gz_runL_ret; [lia | lia |].
  unfold err_rel_d. cbn [fst snd].
  split; [exact W|]. split; [exact P|]. split; [exact C|]. split; [exact E|]. split; [reflexivity | exact L].
Qed.

Lemma err_ret_runL_d : forall g0 ext0 g ext err s own, ddr g0 ext0 g ext -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err (Some s)) (fun g1 => ZIface.sret (-1, g1, ext))) own
    (err_rel_d g0 ext0 own).
Proof.
  intros g0 ext0 g ext err s own D P LS SE.
  eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | apply (gzerr_runL_d g0 ext0 g ext err s own D P LS SE) |].
  intros g1 kept H. apply ret_err_d. exact H.
Qed.

Definition rc_rel_d (g : gzst) (ext : list Z) (own : list N) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  dwok (snd (fst r)) (snd r) /\ Permutation (gz_blks (snd (fst r))) kept /\ GzCompRunPf.cr g (snd (fst r))
  /\ snd r = zskip (gz_avail_in g - gz_avail_in (snd (fst r))) ext
  /\ ((fst (fst r) = 0 /\ kept = own) \/ (fst (fst r) = -1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1)).

Lemma err_to_rc_d : forall g ext own (r : Z * gzst * list Z) kept,
  err_rel_d g ext own r kept -> 1 <= GzCompRunPf.ntk r /\ rc_rel_d g ext own r kept.
Proof.
  intros g ext own r kept (W & P & C & E & R & L). split; [unfold GzCompRunPf.ntk; rewrite R, Z.eqb_refl; lia|].
  split; [exact W|]. split; [exact P|]. split; [exact C|]. split; [exact E|]. right. split; [exact R | exact L].
Qed.

Lemma rc_shift_d : forall g g' ext own r kept, GzCompRunPf.cr g g' -> gz_avail_in g' = gz_avail_in g ->
  rc_rel_d g' ext own r kept -> rc_rel_d g ext own r kept.
Proof.
  intros g g' ext own r kept C A (W & P & C' & E & D). split; [exact W|]. split; [exact P|].
  split; [exact (GzCompRunPf.cr_trans _ _ _ C C')|]. split; [rewrite <- A; exact E | exact D].
Qed.

Lemma tail_runLd_d : forall g ext flush own, dwok g ext -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) own (rc_rel_d g ext own).
Proof.
  intros g ext flush own DW FL P. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH)).
  { apply GzCompRunPf.runLd_ret; [apply GzCompRunPf.ntk_nn | lia |].
    pose proof (ddr_refl g ext DW) as (W & B & C & E).
    split; [exact DW|]. split; [exact P|]. split; [exact C|]. split; [exact E|]. left. split; reflexivity. }
  cbv zeta.
  assert (D0 : ddr g ext (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)) ext).
  { destruct (gz_reset g =? 0); [apply ddr_refl; exact DW|].
    pose proof (rs_keep_d g ext DW) as R1.
    exact (ddr_trans _ _ _ _ _ _ R1 (ddr_reset 0 _ _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  eapply (GzCompRunPf.runLd_bind_gen (fun _ => 0) 0 (fun _ b => GzCompRunPf.ntk b) (fun _ => 1) (fun _ => 0) GzCompRunPf.ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply GzRunFacts.gz_runLd_of_runL; apply dloop_runL_d; [exact (proj1 D0) | exact FL] |].
  intros [[co g1] ext1] kept (-> & D1). cbn [snd fst] in D1.
  split; [cbv beta; lia|].
  pose proof (ddr_trans _ _ _ _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply GzCompRunPf.runLd_ret; [apply GzCompRunPf.ntk_nn | lia |].
    assert (D3 : ddr g ext (if flush =? ZW_FINISH then gz_set_reset 1 g1 else g1) ext1).
    { destruct (flush =? ZW_FINISH); [|exact D2].
      exact (ddr_trans _ _ _ _ _ _ D2 (ddr_reset 1 g1 ext1 (or_intror eq_refl) (proj1 D2))). }
    destruct D3 as (W3 & B3 & C3 & E3). cbn [fst snd].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [exact E3|]. left; split; reflexivity.
  - eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (err_ret_runL_d g ext); [apply ddr_if_fin, ddr_if_again; exact D2 | exact P | apply GzCompRunPf.strerror_len | s32c]. }
    intros r k' H. apply err_to_rc_d. exact H.
  - eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         apply (err_ret_runL_d g ext); [exact D2 | exact P | exact GzCompRunPf.msg_corrupt_len | s32c]. }
    intros r k' H. apply err_to_rc_d. exact H.
Qed.

Lemma wr_direct_runL_d : forall fuel g ext own, dwok g ext ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => wr_direct hk fuel g ext) own
    (fun r kept => kept = own /\ ddr g ext (snd (fst r)) (snd r)).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g ext own DW.
  - cbn [wr_direct]. apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | apply ddr_refl; exact DW].
  - cbn [wr_direct]. destruct (gz_avail_in g =? 0) eqn:A0.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | apply ddr_refl; exact DW]. }
    apply Z.eqb_neq in A0. pose proof DW as (WR & WX & (a & EN) & (AN & AL) & AX & BX).
    pose proof WR as (_ & _ & _ & _ & _ & _ & R & F & _).
    set (bs1 := zfirst (Z.min (gz_avail_in g) WMAX) (in_src g ext)).
    assert (BS : Forall (fun b => 0 <= b < 256) bs1).
    { unfold bs1, in_src. rewrite EN. cbv iota beta. unfold zfirst.
      apply GzCompRunPf.Forall_firstn_c, GzCompRunPf.Forall_firstn_c. exact BX. }
    assert (LB : ZIface.zlength bs1 <= gz_avail_in g).
    { unfold bs1, zfirst, ZIface.zlength. rewrite length_firstn. lia. }
    unfold write0.
    eapply GzCompRunPf.bind00 with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 0 <= fst rg <= ZIface.zlength bs1)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply GzCompRunPf.bind00 with (R1 := fun _ kept => kept = own); [apply GzRunFacts.gz_runL_set_errno; reflexivity|].
      intros [] kept ->.
      eapply GzCompRunPf.bind00 with (R1 := fun r kept => kept = own /\ (r = -1 \/ 0 <= r <= ZIface.zlength bs1)).
      * apply GzRunFacts.gz_runL_write_res; [exact BS | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1.
      pose proof (ddr_again 0 g ext (or_introl eq_refl) DW) as DA.
      destruct (r <? 0) eqn:RN.
      * apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | exact DA].
      * apply Z.ltb_ge in RN.
        assert (R0 : 0 <= r <= gz_avail_in g) by lia.
        unfold in_adv. change (gz_next_in (gz_set_again 0 g)) with (gz_next_in g). rewrite EN. cbv beta iota zeta.
        set (g2 := gz_set_avail_in (gz_avail_in (gz_set_again 0 g) - r)
                     (gz_set_next_in (ptr_add (GpAt a) r) (gz_set_again 0 g))).
        assert (D2 : ddr (gz_set_again 0 g) ext g2 (zskip r ext)).
        { pose proof (proj1 DA) as (WA & XA' & _).
          split; [split|split; [|split]].
          - apply (wokr_frame (gz_set_again 0 g)); try reflexivity;
              [intros q _ H; exact H | left; reflexivity | exact R | exact F | exact WA].
          - split; [apply (GzCompRunPf.wokx_frame (gz_set_again 0 g)); try reflexivity; exact XA'|].
            split; [exists (a + r); reflexivity|].
            split; [change (0 <= gz_avail_in g - r < 2 ^ 31); lia|].
            split; [change (gz_avail_in g - r <= zlen (zskip r ext)); rewrite zlen_zskip_d by lia; lia|].
            apply byte_list_zskip. exact BX.
          - reflexivity.
          - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|].
            split; [change (0 <= gz_avail_in g - r <= gz_avail_in g); lia|].
            split; [intros E; exfalso; exact (A0 E) | split; [exact (fun H => H) | split; reflexivity]].
          - change (zskip r ext = zskip (gz_avail_in g - (gz_avail_in g - r)) ext). f_equal. lia. }
        eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply (IH g2 (zskip r ext) own (proj1 D2))].
        intros x k (E1 & D3). split; [exact E1|]. exact (ddr_trans _ _ _ _ _ _ (ddr_trans _ _ _ _ _ _ DA D2) D3).
Qed.

Lemma comp_k_runLd_d : forall g ext flush own, dwok g ext -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => GzCompRunPf.comp_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m ext flush (0, g)) own (rc_rel_d g ext own).
Proof.
  intros g ext flush own DW FL P. unfold GzCompRunPf.comp_k. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (negb (gz_direct g =? 0)) eqn:DN.
  - eapply (GzCompRunPf.runLd_bind_gen (fun _ => 0) 0 (fun _ b => GzCompRunPf.ntk b) (fun _ => 1) (fun _ => 0) GzCompRunPf.ntk 1);
      [intros; cbv beta; lia | lia | intros; cbv beta; lia
      | apply GzRunFacts.gz_runLd_of_runL; apply wr_direct_runL_d; exact DW |].
    intros [[ok g1] ext1] kept (-> & D1). cbn [fst snd] in D1. split; [cbv beta; lia|].
    cbv beta iota. destruct ok.
    + apply GzCompRunPf.runLd_ret; [apply GzCompRunPf.ntk_nn | lia |]. destruct D1 as (W1 & B1 & C1 & E1). cbn [fst snd].
      split; [exact W1|]. split; [rewrite B1; exact P|]. split; [exact C1|]. split; [exact E1|]. left; split; reflexivity.
    + eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
      2: { apply GzRunFacts.gz_runLd_of_runL.
           eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | apply (werr_runL_d g ext g1 ext1 own D1 P) |].
           intros g2 kept2 H. apply ret_err_d. exact H. }
      intros r k' H. apply err_to_rc_d. exact H.
  - destruct (gz_finish g =? 0).
    + apply tail_runLd_d; assumption.
    + cbv zeta.
      pose proof (ddr_finish 0 g ext (or_introl eq_refl) DW) as (WF & BF & CF & EF).
      set (gf := gz_set_finish 0 g) in *.
      assert (PF : Permutation (gz_blks gf) own) by (rewrite BF; exact P).
      assert (AFG : gz_avail_in gf = gz_avail_in g) by reflexivity.
      destruct ((gz_avail_in gf =? 0) && (flush =? ZW_FINISH)).
      * eapply GzCompRunPf.runLd_weaken_rel; [apply Z.le_refl | | apply tail_runLd_d; [exact WF | exact FL | exact PF]].
        intros r k' H. split; [lia | exact (rc_shift_d g gf ext own r k' CF AFG H)].
      * pose proof WF as (WrF & WxF & INF & (AF0 & AF1) & AFX & BXF).
        pose proof WrF as (_ & _ & _ & _ & _ & AgF & RsF & FnF & _).
        assert (DA0 : dwok (gz_set_avail_in 0 gf) []).
        { split; [apply (wokr_frame gf); try reflexivity; [intros q _ H; exact H | exact AgF | exact RsF | exact FnF | exact WrF]|].
          split; [apply (GzCompRunPf.wokx_frame gf); try reflexivity; exact WxF|].
          split; [exact INF|]. split; [change (0 <= 0 < 2 ^ 31); lia|].
          split; [change (0 <= zlen (@nil Z)); unfold zlen; cbn; lia | apply Forall_nil]. }
        eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntk 1 (fun a b => GzCompRunPf.ntk b - GzCompRunPf.ntk a) (fun a => if fst (fst a) =? -1 then 0 else 1)
                  (fun a => if fst (fst a) =? -1 then 1 else 0) GzCompRunPf.ntk 1);
          [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst (fst a) =? -1); lia
          | apply tail_runLd_d; [exact DA0 | unfold ZW_FINISH; lia | exact PF] |].
        intros [[r1 g1] ext1] kept (W1 & P1 & C1 & E1 & RR). cbn [fst snd] in W1, P1, C1, E1, RR.
        assert (WR : dwok (gz_set_avail_in (gz_avail_in gf) g1) ext /\ GzCompRunPf.cr gf (gz_set_avail_in (gz_avail_in gf) g1)).
        { destruct C1 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
          pose proof W1 as (Wr1 & Wx1 & IN1 & _).
          pose proof Wr1 as (_ & _ & _ & _ & _ & Ag1 & Rs1 & Fn1 & _).
          split; [split|].
          - apply (wokr_frame g1); try reflexivity; [intros q _ H; exact H | exact Ag1 | exact Rs1 | exact Fn1 | exact Wr1].
          - split; [apply (GzCompRunPf.wokx_frame g1); try reflexivity; exact Wx1|].
            split; [exact IN1|]. split; [change (0 <= gz_avail_in gf < 2 ^ 31); lia|].
            split; [change (gz_avail_in gf <= zlen ext); exact AFX | exact BXF].
          - split; [exact Es|]. split; [exact Ez|]. split; [exact Ew|]. split; [exact Ei|]. split; [exact Ek|].
            split; [exact Ed|].
            split; [change (0 <= gz_avail_in gf <= gz_avail_in gf); lia|].
            split; [intros _; exact (Nx eq_refl) | split; [exact Er | split; [exact Ep | exact Eh]]]. }
        destruct WR as (WR & CR).
        destruct RR as [(R0 & ->)|(R0 & L1)]; subst r1.
        -- split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
           cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
           eapply GzCompRunPf.runLd_weaken_rel; [apply Z.le_refl | | apply tail_runLd_d; [exact WR | exact FL | exact P1]].
           intros r k' H. split.
           ++ assert (N0 : GzCompRunPf.ntk ((0, g1), ext1) = 0) by reflexivity. rewrite N0. lia.
           ++ exact (rc_shift_d g _ ext own r k' (GzCompRunPf.cr_trans _ _ _ CF CR) AFG H).
        -- split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
           cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
           apply GzCompRunPf.runLd_ret; [unfold GzCompRunPf.ntk; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
           split; [exact WR|]. split; [exact P1|]. split; [exact (GzCompRunPf.cr_trans _ _ _ CF CR)|].
           split; [cbn [fst snd]; rewrite AFG, Z.sub_diag; reflexivity|].
           right. split; [reflexivity | exact L1].
Qed.

Lemma comp_x_d : forall g ext flush own, dwok g ext -> 0 <= flush <= 5 -> gz_size g <> 0 ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) own (rc_rel_d g ext own).
Proof.
  intros g ext flush own DW FL NZ P.
  assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
  unfold gz_comp_x. rewrite E.
  exact (comp_k_runLd_d g ext flush own DW FL P).
Qed.
End GzWdir_q2.

Module GzWdir_q3.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module P2 := GzWdir_q2.

Definition wd_rel (g0 : gzst) (put : Z) (r : Z * gzst) (kept : list N) : Prop :=
  GW.gz_wokw (snd r) /\ Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g0
  /\ (gz_s32 (gz_err g0) -> gz_s32 (gz_err (snd r))) /\ 0 <= fst r <= put.

Lemma wokr_pos : forall g p, P2.wokr g -> P2.wokr (gz_set_pos p g).
Proof.
  intros g p W. pose proof W as (_ & _ & _ & _ & _ & A & R & F & _).
  apply (P2.wokr_frame g); try reflexivity; [intros q _ H; exact H | exact A | exact R | exact F | exact W].
Qed.

Lemma wokr_avail : forall g n, P2.wokr g -> P2.wokr (gz_set_avail_in n g).
Proof.
  intros g n W. pose proof W as (_ & _ & _ & _ & _ & A & R & F & _).
  apply (P2.wokr_frame g); try reflexivity; [intros q _ H; exact H | exact A | exact R | exact F | exact W].
Qed.

Lemma wdir_runLd : forall fuel g src len put own,
  P2.wokr g -> GW.gz_wokx g -> (exists a, gz_next_in g = GpAt a) -> 0 < len < 2 ^ 31 -> len <= put ->
  len <= zlen src -> byte_list src -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd (fun _ => 1) 1 ZHooksD.G0
    (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) own (wd_rel g put).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g src len put own WR WX IN LN LP LS BX NZ P.
  - cbn [wdir_loop]. apply GzCompRunPf.runLd_ret; [lia | lia |].
    split; [split; [apply P2.reset_of_wokr; exact WR |]|].
    + exact WX.
    + split; [exact P|]. split; [reflexivity|]. split; [exact (fun H => H) | cbn [fst]; lia].
  - cbn [wdir_loop].
    assert (NL : Z.min UINT_MAX len = len) by (unfold UINT_MAX; lia).
    rewrite NL.
    set (g1 := gz_set_avail_in len g).
    assert (D1 : P2.dwok g1 src).
    { split; [apply wokr_avail; exact WR|].
      split; [exact WX|]. split; [exact IN|]. split; [change (0 <= len < 2 ^ 31); lia|].
      split; [change (len <= zlen src); exact LS | exact BX]. }
    eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntk 1 (fun a _ => if fst (fst a) =? -1 then 0 else 1)
              (fun a => if fst (fst a) =? -1 then 0 else 1) (fun a => if fst (fst a) =? -1 then 1 else 0) (fun _ => 1) 1);
      [intros a b; unfold GzCompRunPf.ntk; destruct (fst (fst a) =? -1); lia | lia
      | intros a; destruct (fst (fst a) =? -1); lia
      | apply P2.comp_x_d; [exact D1 | unfold ZW_NO_FLUSH; lia | exact NZ | exact P] |].
    intros [[r g2] src2] kept (W2 & P2' & C2 & E2 & RR). cbn [fst snd] in W2, P2', C2, E2, RR.
    pose proof C2 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & _ & _).
    change (0 <= gz_avail_in g2 <= len) in Av.
    assert (Eg1 : gz_avail_in g1 = len) by reflexivity. rewrite Eg1 in E2.
    pose proof W2 as (WR2 & WX2 & IN2 & _ & AX2 & BX2).
    cbv zeta.
    destruct RR as [(R0 & ->)|(R0 & L1)]; subst r.
    +
      split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      set (k := len - gz_avail_in g2).
      set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 + k)) g2).
      destruct (len - k =? 0) eqn:LZ.
      *
        apply GzCompRunPf.runLd_ret; [lia | lia |].
        apply Z.eqb_eq in LZ. assert (A0 : gz_avail_in g2 = 0) by (unfold k in LZ; lia).
        split; [split|].
        -- apply P2.wok_of_wokr0; [apply wokr_pos; exact WR2 | exact A0 | reflexivity].
        -- exact WX2.
        -- split; [exact P2'|]. split; [change (gz_self g2 = gz_self g); exact Es|].
           split; [exact Er | cbn [fst]; lia].
      * apply Z.eqb_neq in LZ.
        assert (LK : 0 <= k <= len) by (unfold k; lia).
        eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | |].
        2: { apply (IH g3 src2 (len - k) put own).
             - apply wokr_pos. exact WR2.
             - exact WX2.
             - exact IN2.
             - unfold k; lia.
             - lia.
             - rewrite E2, P2.zlen_zskip_d by lia. unfold k. lia.
             - exact BX2.
             - change (gz_size g2 <> 0). rewrite Ez. exact NZ.
             - exact P2'. }
        intros r k' (W4 & P4 & S4 & R4 & F4). split; [lia|].
        split; [exact W4|]. split; [exact P4|]. split; [rewrite S4; exact Es|].
        split; [intros H; exact (R4 (Er H)) | exact F4].
    +
      split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      apply GzCompRunPf.runLd_ret; [lia | lia |].
      split; [split|].
      * apply P2.reset_of_wokr. apply wokr_pos. exact WR2.
      * exact WX2.
      * split; [exact P2'|]. split; [change (gz_self g2 = gz_self g); exact Es|].
        split; [exact Er|]. cbn [fst].
        destruct (gz_again _ =? 0); lia.
Qed.
End GzWdir_q3.

Module GzWbuf_p2.
Import ListNotations.
Open Scope Z_scope.

Definition wb_rel (g : gzst) (own : list N) (put : Z) (r : Z * gzst) (kept : list N) : Prop :=
  GzWriteRun.gz_wokw (snd r) /\ Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g
  /\ gz_size (snd r) = gz_size g /\ (gz_s32 (gz_err g) -> gz_s32 (gz_err (snd r))) /\ 0 <= fst r <= put
  /\ ((fst r = put /\ kept = own) \/ (fst r < put /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1)).
Definition wbt (put : Z) (r : Z * gzst) : Z := if fst r <? put then 1 else 0.

Lemma zlen_zfirst : forall n l, 0 <= n -> n <= zlen l -> zlen (zfirst n l) = n.
Proof. intros n l H1 H2. unfold zlen, zfirst in *. rewrite length_firstn. lia. Qed.

Lemma zlen_zskip : forall n l, 0 <= n -> n <= zlen l -> zlen (zskip n l) = zlen l - n.
Proof. intros n l H1 H2. unfold zlen, zskip in *. rewrite length_skipn. lia. Qed.

Lemma zlen_splice_w : forall l off s, 0 <= off -> off + zlen s <= zlen l -> zlen (splice l off s) = zlen l.
Proof.
  intros l off s H1 H2. unfold splice, zlen, zfirst, zskip in *.
  rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Lemma Forall_firstn_w : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (firstn n l).
Proof. intros P n. induction n as [|n IH]; intros l H; [constructor|]. destruct l as [|x l]; [constructor|]. inversion H; subst. cbn. constructor; [assumption| apply IH; assumption]. Qed.

Lemma Forall_skipn_w : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (skipn n l).
Proof. intros P n. induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|x l]; [constructor|]. inversion H; subst. cbn. apply IH; assumption. Qed.

Lemma byte_list_splice_w : forall l off s, byte_list l -> byte_list s -> byte_list (splice l off s).
Proof.
  intros l off s Hl Hs. unfold byte_list, splice, zfirst, zskip in *.
  apply Forall_app. split; [apply Forall_firstn_w; exact Hl|]. apply Forall_app. split; [exact Hs| apply Forall_skipn_w; exact Hl].
Qed.

Lemma wok_in6 : forall g g' b bs',
  gz_wok g -> gz_size g <> 0 ->
  gz_mode g' = gz_mode g -> gz_want g' = gz_want g -> gz_direct g' = gz_direct g -> gz_skip g' = gz_skip g ->
  gz_size g' = gz_size g -> gz_out g' = gz_out g -> gz_strm g' = gz_strm g -> gz_next_out g' = gz_next_out g ->
  gz_avail_out g' = gz_avail_out g -> gz_next g' = gz_next g -> gz_again g' = gz_again g -> gz_reset g' = gz_reset g ->
  gz_finish g' = gz_finish g ->
  gz_in g' = Some (b, bs') -> zlen bs' = 2 * gz_want g -> byte_list bs' ->
  ((gz_avail_in g' = 0 /\ (gz_next_in g' = GpAt 0 \/ exists q, gz_next_in g' = GpBuf q /\ 0 <= q <= 2 * gz_want g))
   \/ (exists q, gz_next_in g' = GpBuf q /\ 0 <= q /\ 0 < gz_avail_in g' /\ q + gz_avail_in g' <= gz_size g)) ->
  gz_wok g'.
Proof.
  intros g g' b bs' W NZ E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 EI LI BI INC.
  destruct W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & _ & _ & D1 & D0).
  unfold gz_wok. rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, EI.
  split; [exact MD|]. split; [exact W1|]. split; [exact W2|]. split; [exact DR|]. split; [exact SK|].
  split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
  split; [intros H; exfalso; exact (NZ H)|].
  intros _. split; [exact SZ|]. split; [exists b, bs'; split; [reflexivity|]; split; [exact LI | exact BI]|].
  split; [exact INC|]. split; [exact D1 | exact D0].
Qed.

Lemma wbuf_step : forall g src len g1 have copy g2 g3,
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> 0 < len -> len <= zlen src -> byte_list src ->
  g1 = (if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g) ->
  have = ptr_off (gz_next_in g1) + gz_avail_in g1 ->
  copy = Z.min ((gz_size g1 - have) mod (UINT_MAX + 1)) len ->
  g2 = gz_set_in (buf_set (gz_in g1) (splice (buf_bytes (gz_in g1)) have (zfirst copy src))) g1 ->
  g3 = gz_set_pos (SysState.s64 (gz_pos g2 + copy)) (gz_set_avail_in (gz_avail_in g2 + copy) g2) ->
  GzWriteRun.gz_wokw g3 /\ gz_blks g3 = gz_blks g /\ gz_self g3 = gz_self g /\ gz_size g3 = gz_size g /\ 0 <= copy <= len
  /\ gz_err g3 = gz_err g.
Proof.
  intros g src len g1 have copy g2 g3 WW NZ L SL BS E1 EH EC E2 E3.
  destruct WW as (W & X). pose proof W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & (b & bs & EI & LI & BI) & INC & D1 & D0).
  assert (F1 : gz_in g1 = gz_in g /\ gz_size g1 = gz_size g /\ gz_avail_in g1 = gz_avail_in g
               /\ exists q, gz_next_in g1 = GpBuf q /\ 0 <= q /\ 0 <= gz_avail_in g /\ q + gz_avail_in g <= gz_size g
                            /\ (gz_avail_in g = 0 -> q = 0)).
  { subst g1. destruct (gz_avail_in g =? 0) eqn:A0.
    - apply Z.eqb_eq in A0. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists 0. cbn. split; [reflexivity|]. clear - A0 SZ W1. lia.
    - apply Z.eqb_neq in A0. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      destruct INC as [(A & _)|(q & EN & Q0 & AP & QA)]; [contradiction|].
      exists q. split; [exact EN|]. clear - Q0 AP QA A0. lia. }
  destruct F1 as (I1 & S1 & A1 & q & N1 & Q0 & AN & QS & QZ).
  assert (HV : have = q + gz_avail_in g) by (rewrite EH, N1, A1; reflexivity).
  assert (SB : gz_size g < 2 ^ 32) by (clear - SZ W2; lia).
  assert (CP : copy = Z.min (gz_size g - have) len).
  { rewrite EC, S1. f_equal. unfold UINT_MAX. apply Z.mod_small. clear - HV Q0 AN QS SB. lia. }
  assert (C0 : 0 <= copy <= len /\ have + copy <= gz_size g) by (rewrite CP; clear - HV Q0 AN QS L; lia).
  assert (EQS : gz_mode g3 = gz_mode g /\ gz_want g3 = gz_want g /\ gz_direct g3 = gz_direct g /\ gz_skip g3 = gz_skip g
                /\ gz_size g3 = gz_size g /\ gz_out g3 = gz_out g /\ gz_strm g3 = gz_strm g
                /\ gz_next_out g3 = gz_next_out g /\ gz_avail_out g3 = gz_avail_out g /\ gz_next g3 = gz_next g
                /\ gz_again g3 = gz_again g /\ gz_reset g3 = gz_reset g /\ gz_finish g3 = gz_finish g
                /\ gz_err g3 = gz_err g /\ gz_msg g3 = gz_msg g /\ gz_path g3 = gz_path g
                /\ gz_self g3 = gz_self g /\ gz_path_blk g3 = gz_path_blk g
                /\ gz_next_in g3 = gz_next_in g1 /\ gz_avail_in g3 = gz_avail_in g1 + copy
                /\ gz_in g3 = buf_set (gz_in g1) (splice (buf_bytes (gz_in g1)) have (zfirst copy src))).
  { subst g3 g2. subst g1. destruct (gz_avail_in g =? 0); repeat split; reflexivity. }
  destruct EQS as (E_mo & E_wa & E_di & E_sk & E_sz & E_ou & E_st & E_no & E_ao & E_ne & E_ag & E_re & E_fi
                   & E_er & E_ms & E_pa & E_se & E_pb & E_ni & E_ai & E_in).
  rewrite I1, EI in E_in. cbn [buf_set buf_bytes] in E_in.
  assert (LS : zlen (zfirst copy src) = copy) by (apply zlen_zfirst; clear - C0 SL; lia).
  assert (LN : zlen (splice bs have (zfirst copy src)) = 2 * gz_want g).
  { rewrite zlen_splice_w; [exact LI | clear - HV Q0 AN; lia |]. rewrite LS, LI. clear - C0 SZ W1. lia. }
  assert (BN : byte_list (splice bs have (zfirst copy src))).
  { apply byte_list_splice_w; [exact BI|]. unfold byte_list, zfirst in *. apply Forall_firstn_w. exact BS. }
  split; [split|].
  - apply (wok_in6 g g3 b (splice bs have (zfirst copy src))); try assumption.
    rewrite E_ni, E_ai, N1, A1.
    destruct (Z.eq_dec (gz_avail_in g + copy) 0) as [Z|Z].
    + left. split; [exact Z|]. right. exists q. split; [reflexivity|]. clear - Q0 QS AN SZ W1. lia.
    + right. exists q. split; [reflexivity|]. clear - Q0 Z AN C0 HV QS. lia.
  - destruct X as (XA & XB & XC). split; [rewrite E_er, E_ms; exact XA|]. split; [rewrite E_st; exact XB|].
    unfold GzPathS.gz_path_ok in *. rewrite E_pa. exact XC.
  - split; [unfold gz_blks; rewrite E_se, E_pb, E_in, EI, E_ou, E_ms, E_st; reflexivity|].
    split; [exact E_se|]. split; [exact E_sz|]. split; [exact (proj1 C0) | exact E_er].
Qed.

Lemma wbuf_runLd : forall fuel g src len put own,
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  0 < len <= put -> len <= zlen src -> byte_list src ->
  GzRunFacts.gz_runLd (wbt put) 1 ZHooksD.G0
    (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) own (wb_rel g own put).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g src len put own WW NZ P L SL BS.
  { cbn [wbuf_loop]. apply GzCompRunPf.runLd_ret; [unfold wbt; cbn [fst]; rewrite Z.ltb_irrefl; lia | lia |].
    split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (fun H => H)|]. split; [cbn [fst]; clear - L; lia|]. left. split; reflexivity. }
  cbn [wbuf_loop]. cbv zeta.
  set (g1 := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g).
  set (have := ptr_off (gz_next_in g1) + gz_avail_in g1).
  set (copy := Z.min ((gz_size g1 - have) mod (UINT_MAX + 1)) len).
  set (g2 := gz_set_in (buf_set (gz_in g1) (splice (buf_bytes (gz_in g1)) have (zfirst copy src))) g1).
  set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 + copy)) (gz_set_avail_in (gz_avail_in g2 + copy) g2)).
  destruct (wbuf_step g src len g1 have copy g2 g3 WW NZ (proj1 L) SL BS eq_refl eq_refl eq_refl eq_refl eq_refl)
    as (W3 & B3 & S3 & Z3 & C0 & R3).
  clearbody g3. clearbody g2. clearbody copy. clearbody have. clearbody g1.
  destruct (len - copy =? 0) eqn:L0.
  - cbv iota. apply GzCompRunPf.runLd_ret; [unfold wbt; cbn [fst]; rewrite Z.ltb_irrefl; lia | lia |].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact S3|]. split; [exact Z3|].
    split; [cbn [snd]; rewrite R3; exact (fun H => H)|].
    split; [cbn [fst]; clear - L; lia|]. left. split; reflexivity.
  - apply Z.eqb_neq in L0. cbv iota.
    eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntz 1 (fun a b => wbt put b - GzCompRunPf.ntz a)
              (fun a => if fst a =? -1 then 0 else 1) (fun a => if fst a =? -1 then 1 else 0) (wbt put) 1);
      [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia
      | apply GzCompRunPf.comp_m_nz; [exact W3 | unfold ZW_NO_FLUSH; lia | rewrite Z3; exact NZ | rewrite B3; exact P] |].
    intros [r g4] kept (W4 & P4 & C4 & D4). cbn [fst snd] in W4, P4, C4, D4.
    destruct C4 as (Es & Ez & _ & _ & _ & _ & _ & _ & Er & _).
    destruct D4 as [(R0 & ->)|(R0 & L4)]; subst r.
    + split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbv beta iota. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply GzCompRunPf.runLd_weaken_rel; [apply Z.le_refl | |
        apply IH; [exact W4 | rewrite Ez, Z3; exact NZ | exact P4 | clear - L C0 L0; lia
                  | rewrite zlen_zskip; [clear - C0 SL; lia | clear - C0; lia | clear - C0 SL; lia]
                  | unfold byte_list, zskip in *; apply Forall_skipn_w; exact BS]].
      intros r k' (Wr & Pr & Sr & Zr & Ror & Fr & Dr).
      split; [unfold GzCompRunPf.ntz; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Sr, Es, S3; reflexivity|].
      split; [rewrite Zr, Ez, Z3; reflexivity|].
      split; [intros H; apply Ror, Er; rewrite R3; exact H|]. split; [exact Fr | exact Dr].
    + split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbv beta iota. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      assert (FR : 0 <= (if gz_again g4 =? 0 then 0 else put - (len - copy)) < put)
        by (destruct (gz_again g4 =? 0); clear - L C0 L0; lia).
      apply GzCompRunPf.runLd_ret; [| lia |].
      * unfold wbt, GzCompRunPf.ntz. cbn [fst]. rewrite Z.eqb_refl.
        replace ((if gz_again g4 =? 0 then 0 else put - (len - copy)) <? put) with true
          by (symmetry; apply Z.ltb_lt; exact (proj2 FR)). lia.
      * split; [exact W4|]. split; [exact P4|]. split; [rewrite Es, S3; reflexivity|].
        split; [rewrite Ez, Z3; reflexivity|]. split; [cbn [snd]; intros H; apply Er; rewrite R3; exact H|].
        cbn [fst]. split; [clear - FR; lia|].
        right. split; [exact (proj2 FR) | exact L4].
Qed.
End GzWbuf_p2.

Module GzWbuf_p3.
Import ListNotations.
Open Scope Z_scope.

Definition pbq (g : gzst) : Prop :=
  (0 <= gz_skip g /\ 0 <= gz_pos g + gz_have g) /\ gz_pos g + gz_skip g + gz_have g <= 2 ^ 63 - 1.

Definition pin (g : gzst) (len : Z) : Prop :=
  0 <= gz_skip g /\ 0 <= gz_pos g + gz_have g /\ gz_u32 (gz_have g) /\ gz_pos g + gz_skip g + gz_have g + len <= 2 ^ 63 - 1.
Definition pout (g : gzst) (len : Z) (g' : gzst) : Prop :=
  pbq g' /\ gz_u32 (gz_have g') /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + len.

Definition plo (g : gzst) : Prop := - 2 ^ 63 <= gz_pos g.
Definition pmono (g : gzst) (len : Z) (g' : gzst) : Prop :=
  - 2 ^ 63 <= gz_pos g' <= gz_pos g + len /\ gz_skip g' = gz_skip g /\ gz_have g' = gz_have g.

Definition wb_rel3 (g : gzst) (own : list N) (put len : Z) (r : Z * gzst) (kept : list N) : Prop :=
  GzWbuf_p2.wb_rel g own put r kept /\ (pin g len -> pout g len (snd r)) /\ (plo g -> pmono g len (snd r)).

Lemma u32_bounds : forall x, gz_u32 x -> 0 <= x < 2 ^ 32.
Proof. intros x H. unfold gz_u32 in H. lia. Qed.

Lemma s64_lo : forall x, - 2 ^ 63 <= SysState.s64 x.
Proof.
  intros x. unfold SysState.s64, SysState.m64. pose proof (Z.mod_pos_bound x (2 ^ 64) ltac:(lia)).
  destruct (Z.ltb_spec (x mod 2 ^ 64) (2 ^ 63)); lia.
Qed.

Lemma s64_le : forall x, - 2 ^ 63 <= x -> SysState.s64 x <= x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64.
  destruct (Z.le_gt_cases 0 x) as [P|P].
  - pose proof (Z.mod_le x (2 ^ 64) P ltac:(lia)). pose proof (Z.mod_pos_bound x (2 ^ 64) ltac:(lia)).
    destruct (Z.ltb_spec (x mod 2 ^ 64) (2 ^ 63)); lia.
  - assert (E : x mod 2 ^ 64 = x + 2 ^ 64).
    { rewrite <- (Z.mod_small (x + 2 ^ 64) (2 ^ 64)) by lia.
      replace (x + 2 ^ 64) with (x + 1 * 2 ^ 64) by lia. rewrite Z.mod_add by lia. reflexivity. }
    rewrite E. destruct (x + 2 ^ 64 <? 2 ^ 63) eqn:C; [apply Z.ltb_lt in C; lia | lia].
Qed.

Lemma pmono_s64 : forall p c, - 2 ^ 63 <= p -> 0 <= c -> - 2 ^ 63 <= SysState.s64 (p + c) <= p + c.
Proof. intros p c H C. split; [apply s64_lo | apply s64_le; lia]. Qed.

Lemma wbuf_step3 : forall g src len g1 have copy g2 g3,
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> 0 < len -> len <= zlen src -> byte_list src ->
  g1 = (if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g) ->
  have = ptr_off (gz_next_in g1) + gz_avail_in g1 ->
  copy = Z.min ((gz_size g1 - have) mod (UINT_MAX + 1)) len ->
  g2 = gz_set_in (buf_set (gz_in g1) (splice (buf_bytes (gz_in g1)) have (zfirst copy src))) g1 ->
  g3 = gz_set_pos (SysState.s64 (gz_pos g2 + copy)) (gz_set_avail_in (gz_avail_in g2 + copy) g2) ->
  gz_skip g3 = gz_skip g /\ gz_have g3 = gz_have g /\ gz_pos g3 = SysState.s64 (gz_pos g + copy).
Proof.
  intros g src len g1 have copy g2 g3 WW NZ L SL BS E1 EH EC E2 E3.
  subst g3 g2 g1. destruct (gz_avail_in g =? 0); split; [reflexivity | split; reflexivity | reflexivity | split; reflexivity].
Qed.

Lemma wbuf_runLd3 : forall fuel g src len put own,
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  0 < len <= put -> len <= zlen src -> byte_list src ->
  GzRunFacts.gz_runLd (GzWbuf_p2.wbt put) 1 ZHooksD.G0
    (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) own (wb_rel3 g own put len).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g src len put own WW NZ P L SL BS.
  { cbn [wbuf_loop]. apply GzCompRunPf.runLd_ret; [unfold GzWbuf_p2.wbt; cbn [fst]; rewrite Z.ltb_irrefl; lia | lia |].
    split; [|split].
    - split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (fun H => H)|]. split; [cbn [fst]; clear - L; lia|]. left. split; reflexivity.
    - intros (S0 & H0 & U & B). cbn [snd]. unfold pout, pbq, GzBoundS.gz_sum. pose proof (u32_bounds _ U).
      split; [split; [split; lia | lia]|]. split; [exact U | lia].
    - intros PL. cbn [snd]. unfold pmono, plo in *. split; [lia|]. split; reflexivity. }
  cbn [wbuf_loop]. cbv zeta.
  set (g1 := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g).
  set (have := ptr_off (gz_next_in g1) + gz_avail_in g1).
  set (copy := Z.min ((gz_size g1 - have) mod (UINT_MAX + 1)) len).
  set (g2 := gz_set_in (buf_set (gz_in g1) (splice (buf_bytes (gz_in g1)) have (zfirst copy src))) g1).
  set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 + copy)) (gz_set_avail_in (gz_avail_in g2 + copy) g2)).
  destruct (GzWbuf_p2.wbuf_step g src len g1 have copy g2 g3 WW NZ (proj1 L) SL BS eq_refl eq_refl eq_refl eq_refl eq_refl)
    as (W3 & B3 & S3 & Z3 & C0 & R3).
  destruct (wbuf_step3 g src len g1 have copy g2 g3 WW NZ (proj1 L) SL BS eq_refl eq_refl eq_refl eq_refl eq_refl)
    as (K3 & H3 & P3).
  clearbody g3. clearbody g2. clearbody copy. clearbody have. clearbody g1.

  assert (PIN3 : pin g len -> gz_pos g3 = gz_pos g + copy /\ pin g3 (len - copy)).
  { intros (S0 & H0 & U & B). pose proof (u32_bounds _ U) as UB.
    assert (PE : gz_pos g3 = gz_pos g + copy) by (rewrite P3; apply GzCompRunPf.s64_id; lia).
    split; [exact PE|]. unfold pin. rewrite K3, H3, PE. split; [exact S0|]. split; [lia|]. split; [exact U | lia]. }
  assert (PLO3 : plo g -> - 2 ^ 63 <= gz_pos g3 <= gz_pos g + copy).
  { intros PL. unfold plo in PL. rewrite P3. apply pmono_s64; [exact PL | lia]. }
  destruct (len - copy =? 0) eqn:L0.
  - cbv iota. apply GzCompRunPf.runLd_ret; [unfold GzWbuf_p2.wbt; cbn [fst]; rewrite Z.ltb_irrefl; lia | lia |].
    split; [|split].
    + split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact S3|]. split; [exact Z3|].
      split; [cbn [snd]; rewrite R3; exact (fun H => H)|].
      split; [cbn [fst]; clear - L; lia|]. left. split; reflexivity.
    + intros PI. destruct (PIN3 PI) as (PE & (S3' & H3' & U3 & B3')). cbn [snd].
      unfold pout, pbq, GzBoundS.gz_sum. rewrite K3, H3, PE in *. pose proof (u32_bounds _ U3).
      split; [split; [split; lia | lia]|]. split; [exact U3 | lia].
    + intros PL. destruct (PLO3 PL). cbn [snd]. unfold pmono. split; [lia|]. split; [exact K3 | exact H3].
  - apply Z.eqb_neq in L0. cbv iota.
    eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntz 1 (fun a b => GzWbuf_p2.wbt put b - GzCompRunPf.ntz a)
              (fun a => if fst a =? -1 then 0 else 1) (fun a => if fst a =? -1 then 1 else 0) (GzWbuf_p2.wbt put) 1);
      [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia
      | apply GzCompRunPf.comp_m_nz; [exact W3 | unfold ZW_NO_FLUSH; lia | rewrite Z3; exact NZ | rewrite B3; exact P] |].
    intros [r g4] kept (W4 & P4 & C4 & D4). cbn [fst snd] in W4, P4, C4, D4.
    destruct C4 as (Es & Ez & _ & _ & Ek & _ & _ & _ & Er & Ep & Eh).

    assert (PIN4 : pin g len -> pin g4 (len - copy) /\ GzBoundS.gz_sum g4 = GzBoundS.gz_sum g + copy).
    { intros PI. destruct (PIN3 PI) as (PE & PI3). unfold pin in *. rewrite Ek, Ep, Eh.
      split; [exact PI3|]. unfold GzBoundS.gz_sum. rewrite Ek, Ep, Eh, PE, K3, H3. lia. }
    assert (PLO4 : plo g -> plo g4 /\ gz_pos g4 <= gz_pos g + copy /\ gz_skip g4 = gz_skip g /\ gz_have g4 = gz_have g).
    { intros PL. destruct (PLO3 PL). unfold plo. rewrite Ep, Ek, Eh, K3, H3.
      split; [lia|]. split; [lia|]. split; reflexivity. }
    destruct D4 as [(R0 & ->)|(R0 & L4)]; subst r.
    + split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbv beta iota. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply GzCompRunPf.runLd_weaken_rel; [apply Z.le_refl | |
        apply IH; [exact W4 | rewrite Ez, Z3; exact NZ | exact P4 | clear - L C0 L0; lia
                  | rewrite GzWbuf_p2.zlen_zskip; [clear - C0 SL; lia | clear - C0; lia | clear - C0 SL; lia]
                  | unfold byte_list, zskip in *; apply GzWbuf_p2.Forall_skipn_w; exact BS]].
      intros r k' ((Wr & Pr & Sr & Zr & Ror & Fr & Dr) & POr & PMr).
      split; [unfold GzCompRunPf.ntz; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      split; [|split].
      * split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Sr, Es, S3; reflexivity|].
        split; [rewrite Zr, Ez, Z3; reflexivity|].
        split; [intros H; apply Ror, Er; rewrite R3; exact H|]. split; [exact Fr | exact Dr].
      * intros PI. destruct (PIN4 PI) as (PI4 & SU4). destruct (POr PI4) as (Pb & U & Su).
        split; [exact Pb|]. split; [exact U|]. lia.
      * intros PL. destruct (PLO4 PL) as (PL4 & PP4 & SK4 & HV4). destruct (PMr PL4) as ((Lo & Hi) & SKr & HVr).
        unfold pmono. split; [lia|]. split; [rewrite SKr; exact SK4 | rewrite HVr; exact HV4].
    + split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbv beta iota. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      assert (FR : 0 <= (if gz_again g4 =? 0 then 0 else put - (len - copy)) < put)
        by (destruct (gz_again g4 =? 0); clear - L C0 L0; lia).
      apply GzCompRunPf.runLd_ret; [| lia |].
      * unfold GzWbuf_p2.wbt, GzCompRunPf.ntz. cbn [fst]. rewrite Z.eqb_refl.
        replace ((if gz_again g4 =? 0 then 0 else put - (len - copy)) <? put) with true
          by (symmetry; apply Z.ltb_lt; exact (proj2 FR)). lia.
      * split; [|split].
        -- split; [exact W4|]. split; [exact P4|]. split; [rewrite Es, S3; reflexivity|].
           split; [rewrite Ez, Z3; reflexivity|]. split; [cbn [snd]; intros H; apply Er; rewrite R3; exact H|].
           cbn [fst]. split; [clear - FR; lia|]. right. split; [exact (proj2 FR) | exact L4].
        -- intros PI. destruct (PIN4 PI) as ((S4 & H4 & U4 & B4) & SU4). cbn [snd].
           pose proof (u32_bounds _ U4). unfold pout, pbq.
           split; [split; [split; lia | lia]|]. split; [exact U4|]. lia.
        -- intros PL. destruct (PLO4 PL) as (PL4 & PP4 & SK4 & HV4). cbn [snd]. unfold pmono, plo in *.
           split; [lia|]. split; [exact SK4 | exact HV4].
Qed.
End GzWbuf_p3.

Module GzWdir_p4.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module P2 := GzWdir_q2.
Module W3 := GzWbuf_p3.

Definition wd_rel4 (g0 : gzst) (put len : Z) (r : Z * gzst) (kept : list N) : Prop :=
  GzWdir_q3.wd_rel g0 put r kept /\ (W3.pin g0 len -> W3.pout g0 len (snd r)) /\ (W3.plo g0 -> W3.pmono g0 len (snd r)).

Lemma pmono_of : forall g g' len, - 2 ^ 63 <= gz_pos g' <= gz_pos g + len ->
  gz_skip g' = gz_skip g -> gz_have g' = gz_have g -> W3.pmono g len g'.
Proof. intros g g' len P K H. split; [exact P|]. split; [exact K | exact H]. Qed.

Lemma pout_same : forall g g' len, 0 <= len -> W3.pin g len ->
  gz_pos g' = gz_pos g -> gz_skip g' = gz_skip g -> gz_have g' = gz_have g -> W3.pout g len g'.
Proof.
  intros g g' len L (S0 & H0 & U & B) Ep Ek Eh. pose proof (W3.u32_bounds _ U).
  unfold W3.pout, W3.pbq, GzBoundS.gz_sum. rewrite Ep, Ek, Eh.
  split; [split; [split; lia | lia]|]. split; [exact U | lia].
Qed.

Lemma wdir_runLd4 : forall fuel g src len put own,
  P2.wokr g -> GW.gz_wokx g -> (exists a, gz_next_in g = GpAt a) -> 0 < len < 2 ^ 31 -> len <= put ->
  len <= zlen src -> byte_list src -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd (fun _ => 1) 1 ZHooksD.G0
    (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) own (wd_rel4 g put len).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g src len put own WR WX IN LN LP LS BX NZ P.
  - cbn [wdir_loop]. apply GzCompRunPf.runLd_ret; [lia | lia |].
    split; [|split].
    + split; [split; [apply P2.reset_of_wokr; exact WR |]|].
      * exact WX.
      * split; [exact P|]. split; [reflexivity|]. split; [exact (fun H => H) | cbn [fst]; lia].
    + intros PI. cbn [snd]. apply pout_same; [lia | exact PI | reflexivity | reflexivity | reflexivity].
    + intros PL. cbn [snd]. unfold W3.plo in PL. apply pmono_of; [change (- 2 ^ 63 <= gz_pos g <= gz_pos g + len); lia
                                                                | reflexivity | reflexivity].
  - cbn [wdir_loop].
    assert (NL : Z.min UINT_MAX len = len) by (unfold UINT_MAX; lia).
    rewrite NL.
    set (g1 := gz_set_avail_in len g).
    assert (D1 : P2.dwok g1 src).
    { split; [apply GzWdir_q3.wokr_avail; exact WR|].
      split; [exact WX|]. split; [exact IN|]. split; [change (0 <= len < 2 ^ 31); lia|].
      split; [change (len <= zlen src); exact LS | exact BX]. }
    eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntk 1 (fun a _ => if fst (fst a) =? -1 then 0 else 1)
              (fun a => if fst (fst a) =? -1 then 0 else 1) (fun a => if fst (fst a) =? -1 then 1 else 0) (fun _ => 1) 1);
      [intros a b; unfold GzCompRunPf.ntk; destruct (fst (fst a) =? -1); lia | lia
      | intros a; destruct (fst (fst a) =? -1); lia
      | apply P2.comp_x_d; [exact D1 | unfold ZW_NO_FLUSH; lia | exact NZ | exact P] |].
    intros [[r g2] src2] kept (W2 & P2' & C2 & E2 & RR). cbn [fst snd] in W2, P2', C2, E2, RR.
    pose proof C2 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
    change (0 <= gz_avail_in g2 <= len) in Av.
    assert (Eg1 : gz_avail_in g1 = len) by reflexivity. rewrite Eg1 in E2.
    change (gz_pos g2 = gz_pos g) in Ep. change (gz_skip g2 = gz_skip g) in Ek. change (gz_have g2 = gz_have g) in Eh.
    pose proof W2 as (WR2 & WX2 & IN2 & _ & AX2 & BX2).
    cbv zeta.
    set (k := len - gz_avail_in g2).
    assert (LK : 0 <= k <= len) by (unfold k; lia).
    set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 + k)) g2).

    assert (PIN3 : W3.pin g len -> gz_pos g3 = gz_pos g + k /\ W3.pin g3 (len - k) /\
                   GzBoundS.gz_sum g3 = GzBoundS.gz_sum g + k).
    { intros (S0 & H0 & U & B). pose proof (W3.u32_bounds _ U) as UB.
      assert (PE : gz_pos g3 = gz_pos g + k)
        by (change (SysState.s64 (gz_pos g2 + k) = gz_pos g + k); rewrite Ep; apply GzCompRunPf.s64_id; lia).
      split; [exact PE|]. unfold W3.pin, GzBoundS.gz_sum.
      change (gz_skip g3) with (gz_skip g2). change (gz_have g3) with (gz_have g2). rewrite PE, Ek, Eh.
      split; [split; [exact S0|]; split; [lia|]; split; [exact U | lia] | lia]. }
    assert (PLO3 : W3.plo g -> - 2 ^ 63 <= gz_pos g3 <= gz_pos g + k).
    { intros PL. unfold W3.plo in PL. change (- 2 ^ 63 <= SysState.s64 (gz_pos g2 + k) <= gz_pos g + k).
      rewrite Ep. apply W3.pmono_s64; [exact PL | lia]. }
    destruct RR as [(R0 & ->)|(R0 & L1)]; subst r.
    + split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      destruct (len - k =? 0) eqn:LZ.
      * apply GzCompRunPf.runLd_ret; [lia | lia |].
        apply Z.eqb_eq in LZ. assert (A0 : gz_avail_in g2 = 0) by (unfold k in LZ; lia).
        split; [|split].
        -- split; [split|].
           ++ apply P2.wok_of_wokr0; [apply GzWdir_q3.wokr_pos; exact WR2 | exact A0 | reflexivity].
           ++ exact WX2.
           ++ split; [exact P2'|]. split; [change (gz_self g2 = gz_self g); exact Es|].
              split; [exact Er | cbn [fst]; lia].
        -- intros PI. destruct (PIN3 PI) as (PE & (S3 & H3 & U3 & B3) & SU). cbn [snd].
           pose proof (W3.u32_bounds _ U3). unfold W3.pout, W3.pbq.
           change (gz_skip (gz_set_next_in (GpBuf 0) g3)) with (gz_skip g3).
           change (gz_have (gz_set_next_in (GpBuf 0) g3)) with (gz_have g3).
           change (gz_pos (gz_set_next_in (GpBuf 0) g3)) with (gz_pos g3).
           change (GzBoundS.gz_sum (gz_set_next_in (GpBuf 0) g3)) with (GzBoundS.gz_sum g3).
           split; [split; [split; lia | lia]|]. split; [exact U3 | lia].
        -- intros PL. destruct (PLO3 PL). cbn [snd]. apply pmono_of; [change (- 2 ^ 63 <= gz_pos g3 <= gz_pos g + len); lia
                                                                    | exact Ek | exact Eh].
      * apply Z.eqb_neq in LZ.
        eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | |].
        2: { apply (IH g3 src2 (len - k) put own).
             - apply GzWdir_q3.wokr_pos. exact WR2.
             - exact WX2.
             - exact IN2.
             - unfold k; lia.
             - lia.
             - rewrite E2, P2.zlen_zskip_d by lia. unfold k. lia.
             - exact BX2.
             - change (gz_size g2 <> 0). rewrite Ez. exact NZ.
             - exact P2'. }
        intros r k' ((W4 & P4 & S4 & R4 & F4) & PO4 & PM4). split; [lia|].
        split; [|split].
        -- split; [exact W4|]. split; [exact P4|]. split; [rewrite S4; exact Es|].
           split; [intros H; exact (R4 (Er H)) | exact F4].
        -- intros PI. destruct (PIN3 PI) as (PE & PI3 & SU). destruct (PO4 PI3) as (Pb & U & Su).
           split; [exact Pb|]. split; [exact U|]. lia.
        -- intros PL. destruct (PLO3 PL) as (Lo3 & Hi3).
           assert (PL3 : W3.plo g3) by (unfold W3.plo; exact Lo3).
           destruct (PM4 PL3) as ((Lo & Hi) & SKr & HVr).
           apply pmono_of; [lia | rewrite SKr; exact Ek | rewrite HVr; exact Eh].
    + split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      apply GzCompRunPf.runLd_ret; [lia | lia |].
      split; [|split].
      * split; [split|].
        -- apply P2.reset_of_wokr. apply GzWdir_q3.wokr_pos. exact WR2.
        -- exact WX2.
        -- split; [exact P2'|]. split; [change (gz_self g2 = gz_self g); exact Es|].
           split; [exact Er|]. cbn [fst]. destruct (gz_again _ =? 0); lia.
      * intros PI. destruct (PIN3 PI) as (PE & (S3 & H3 & U3 & B3) & SU). cbn [snd].
        pose proof (W3.u32_bounds _ U3). unfold W3.pout, W3.pbq.
        change (gz_skip (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) with (gz_skip g3).
        change (gz_have (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) with (gz_have g3).
        change (gz_pos (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) with (gz_pos g3).
        change (GzBoundS.gz_sum (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) with (GzBoundS.gz_sum g3).
        split; [split; [split; lia | lia]|]. split; [exact U3 | lia].
      * intros PL. destruct (PLO3 PL). cbn [snd]. apply pmono_of; [change (- 2 ^ 63 <= gz_pos g3 <= gz_pos g + len); lia
                                                                  | exact Ek | exact Eh].
Qed.
End GzWdir_p4.

Module GzWrun_q1.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module P2 := GzWdir_q2.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Section WriteK.
  Local Open Scope sm_scope.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable gzerr_m : gzst -> Z -> option (list Z) -> SM G gzst.
  Variable strerror_m : Z -> list Z.
  Definition write_k (a : Z) (src : list Z) (len : Z) (rg : Z * gzst) : SM G (Z * gzst) :=
    let '(r0, g) := rg in
    if r0 =? -1 then sret (0, g)
    else
      do rg <- (if gz_skip g =? 0 then sret (0, g) else gz_zero_m hk gzerr_m strerror_m g) ;
      let '(r1, g) := rg in
      if r1 =? -1 then sret (0, g)
      else if len <? gz_size g then wbuf_loop hk gzerr_m strerror_m (S (S (Z.to_nat (2 * len)))) g src len len
      else
        do rg <- (if gz_avail_in g =? 0 then sret (0, g) else gz_comp_m hk gzerr_m strerror_m g ZW_NO_FLUSH) ;
        let '(r2, g) := rg in
        if r2 =? -1 then sret (0, g)
        else wdir_loop hk gzerr_m strerror_m (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len.
End WriteK.

Lemma write_k_eq : forall {G : Type} (hk : ZHooksS.gzhooks G) gzerr strerr g a src len, len <> 0 ->
  gz_write_m hk gzerr strerr g a src len
  = ZIface.sbind (if gz_size g =? 0 then gz_init_m hk gzerr g else ZIface.sret (0, g)) (write_k hk gzerr strerr a src len).
Proof. intros G hk gzerr strerr g a src len H. unfold gz_write_m. rewrite (proj2 (Z.eqb_neq len 0) H). reflexivity. Qed.

Lemma runL_ext : forall {A} n j garb (m1 m2 : GH -> SMG A) own R, (forall hk, m1 hk = m2 hk) ->
  GzRunFacts.gz_runL n j garb m2 own R -> GzRunFacts.gz_runL n j garb m1 own R.
Proof. intros A n j garb m1 m2 own R E H gh SW. rewrite (E (ZHooksS.hooksS garb)). exact (H gh SW). Qed.

Ltac s32c := unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity.

Lemma write_k_runL : forall g a src len own, GW.gz_wokw g -> gz_size g <> 0 -> 0 < len < 2 ^ 31 -> len <= zlen src ->
  byte_list src -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => write_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m a src len (0, g))
    own (fun r kept => GW.wrel g r kept /\ 0 <= fst r <= len).
Proof.
  intros g a src len own WW NZ LN LS BS P.
  apply (GzRunFacts.gz_runL_of_runLd (fun _ => 1) 1); [intros; lia|].
  unfold write_k. cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
  eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntz 1 (fun x _ => if fst x =? -1 then 0 else 1)
            (fun x => if fst x =? -1 then 0 else 1) (fun x => if fst x =? -1 then 1 else 0) (fun _ => 1) 1)
    with (R1 := GzCompRunPf.zrel g own);
    [intros x y; unfold GzCompRunPf.ntz; destruct (fst x =? -1); lia | lia | intros x; destruct (fst x =? -1); lia | |].
  { destruct (gz_skip g =? 0).
    - apply GzCompRunPf.runLd_ret; [unfold GzCompRunPf.ntz; cbn; lia | lia |].
      split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (fun H => H)|].
      split; [intros B U; split; [exact B|]; split; [exact U | reflexivity]|]. left; split; reflexivity.
    - assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
      unfold gz_zero_m. rewrite E. exact (GzCompRunPf.zero_rest g own WW NZ P). }
  intros [r1 g1] kept (W1 & P1 & S1 & Z1 & R1 & _ & D1). cbn [fst snd] in W1, P1, S1, Z1, R1, D1.
  destruct D1 as [(E1 & ->) | (E1 & L1)]; subst r1.
  - split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
    cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv beta iota.
    destruct (len <? gz_size g1) eqn:LT.
    +
      eapply GzCompRunPf.runLd_weaken_rel with (n := GzWbuf_p2.wbt len) (j := 1); [lia | |
        apply (GzWbuf_p2.wbuf_runLd _ g1 src len len own W1 ltac:(rewrite Z1; exact NZ) P1 ltac:(lia) LS BS)].
      intros r k' (Wr & Pr & Sr & Zr & Rr & Fr & _). split; [unfold GzWbuf_p2.wbt; destruct (fst r <? len); lia|].
      split; [|exact Fr]. split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Sr; exact S1|].
      intros H. exact (Rr (R1 H)).
    +
      eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntz 1 (fun x _ => if fst x =? -1 then 0 else 1)
                (fun x => if fst x =? -1 then 0 else 1) (fun x => if fst x =? -1 then 1 else 0) (fun _ => 1) 1)
        with (R1 := GzCompRunPf.cm_rel g1 own);
        [intros x y; unfold GzCompRunPf.ntz; destruct (fst x =? -1); lia | lia | intros x; destruct (fst x =? -1); lia | |].
      { destruct (gz_avail_in g1 =? 0).
        - apply GzCompRunPf.runLd_ret; [unfold GzCompRunPf.ntz; cbn; lia | lia |].
          split; [exact W1|]. split; [exact P1|].
          split; [apply GzCompRunPf.cr_of_eq; [exact (proj1 W1) | reflexivity ..] | left; split; reflexivity].
        - apply GzCompRunPf.comp_m_nz; [exact W1 | unfold ZW_NO_FLUSH; lia | rewrite Z1; exact NZ | exact P1]. }
      intros [r2 g2] kept2 (W2 & P2' & C2 & D2). cbn [fst snd] in W2, P2', C2, D2.
      pose proof C2 as (Es2 & Ez2 & _ & _ & _ & _ & _ & _ & Er2 & _).
      destruct D2 as [(E2 & ->) | (E2 & L2)]; subst r2.
      * split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
        cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv beta iota.
        pose proof (P2.wokr_of_wok g2 (proj1 W2)) as WR2.
        pose proof WR2 as (_ & _ & _ & _ & _ & A2 & Rs2 & F2 & _).
        eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | |
          apply (GzWdir_q3.wdir_runLd _ (gz_set_next_in (GpAt a) g2) src len len own)].
        -- intros r k' (Wr & Pr & Sr & Rr & Fr). split; [lia|].
           split; [|exact Fr]. split; [exact Wr|]. split; [exact Pr|].
           split; [rewrite Sr; change (gz_self g2 = gz_self g); rewrite Es2; exact S1|].
           intros H. apply Rr. change (gz_s32 (gz_err g2)). apply Er2. apply R1. exact H.
        -- apply (P2.wokr_frame g2); try reflexivity; [intros q _ H; exact H | exact A2 | exact Rs2 | exact F2 | exact WR2].
        -- exact (proj2 W2).
        -- exists a. reflexivity.
        -- lia.
        -- lia.
        -- exact LS.
        -- exact BS.
        -- change (gz_size g2 <> 0). rewrite Ez2, Z1. exact NZ.
        -- exact P2'.
      * split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
        cbn [fst]. rewrite Z.eqb_refl. cbv iota.
        apply GzCompRunPf.runLd_ret; [lia | lia |].
        split; [|cbn [fst]; lia]. split; [exact W2|]. split; [exact P2'|].
        split; [rewrite Es2; exact S1 | intros H; exact (Er2 (R1 H))].
  - split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
    cbn [fst]. rewrite Z.eqb_refl. cbv iota.
    apply GzCompRunPf.runLd_ret; [lia | lia |].
    split; [|cbn [fst]; lia]. split; [exact W1|]. split; [exact P1|]. split; [exact S1 | exact R1].
Qed.

Theorem gz_write_runL : forall g a src len, GW.gz_wokw g -> 0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0 (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len)
    (gz_blks g) (fun r kept => GW.wrel g r kept /\ 0 <= fst r <= len).
Proof.
  intros g a src len WW LN LS BS.
  apply (runL_ext _ _ _ _ (fun hk => ZIface.sbind (if gz_size g =? 0 then gz_init_m hk (GzErrorS.gz_error_h hk) g
                                                   else ZIface.sret (0, g))
                                       (write_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m a src len))).
  { intros hk. apply write_k_eq. lia. }
  destruct (gz_size g =? 0) eqn:SZ.
  - apply Z.eqb_eq in SZ.
    eapply (GzRunFacts.gz_runL_weaken (7 + 1) (7 + 1)); [lia | lia | intros x k H; exact H |].
    apply (GzRunFacts.gz_runL_bind 7 7 1 1) with (R1 := GzCompRunPf.irel g); [lia | apply GzCompRunPf.init_runL6; assumption |].
    intros [r0 g1] kept (WR1 & RS & _). cbn [fst snd] in RS.
    destruct RS as [(R0 & S0) | (R0 & S0)]; subst r0.
    + unfold write_k. cbv beta iota. rewrite Z.eqb_refl. cbv iota.
      apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [exact WR1 | cbn [fst]; lia].
    + pose proof WR1 as (WW1 & P1 & _).
      eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply (write_k_runL g1 a src len kept WW1 S0 LN LS BS P1)].
      intros r k' (W2 & F2). split; [exact (GzWriteRunPf.wrel_chain g (0, g1) kept r k' WR1 W2) | exact F2].
  - apply Z.eqb_neq in SZ.
    eapply (GzRunFacts.gz_runL_weaken (0 + 1) (0 + 1)); [lia | lia | intros x k H; exact H |].
    apply (GzRunFacts.gz_runL_bind 0 0 1 1) with (R1 := fun x kept => x = (0, g) /\ kept = gz_blks g);
      [lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
    intros x kept (-> & ->).
    exact (write_k_runL g a src len (gz_blks g) WW SZ LN LS BS (Permutation_refl _)).
Qed.

Theorem gz_write_run : GW.gz_write_run_stmt.
Proof.
  intros g a src len WW LN LS BS. apply GzRunFacts.gz_runS_of_runL. exact (gz_write_runL g a src len WW LN LS BS).
Qed.

Lemma msg_intlen_len : (List.length MSG_INTLEN <= 40)%nat.
Proof. unfold MSG_INTLEN. cbn [List.length]. lia. Qed.

Theorem gzwrite_runL : forall g a src len, (gz_mode g = GZ_WRITE -> GW.gz_wokw g) -> 0 <= len < 2 ^ 32 ->
  (len < 2 ^ 31 -> len <= zlen src /\ byte_list src) ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0 (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len)
    (gz_blks g)
    (fun r kept => (gz_mode g = GZ_WRITE -> GW.wrel g r kept)
                   /\ (gz_mode g <> GZ_WRITE -> r = (0, g) /\ Permutation (gz_blks g) kept) /\ 0 <= fst r <= len).
Proof.
  intros g a src len HW LN HL. unfold gzwrite_m.
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:RF.
  - apply GzRunFacts.gz_runL_ret; [lia | lia |].
    split; [intros M; split; [exact (HW M)|]; split; [apply Permutation_refl|]; split; [reflexivity | exact (fun H => H)]|].
    split; [intros _; split; [reflexivity | apply Permutation_refl] | cbn [fst]; lia].
  - apply orb_false_iff in RF as (RM & _). apply negb_false_iff, Z.eqb_eq in RM.
    pose proof (HW RM) as WW.
    eapply (GzRunFacts.gz_runL_weaken (0 + 8) (0 + 8)); [lia | lia | intros x k H; exact H |].
    apply (GzRunFacts.gz_runL_bind 0 0 8 8)
      with (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g Z_OK None None);
      [lia | apply GzErrorRun.gz_error_none_runL; [exact (proj1 (proj2 WW)) | apply Permutation_refl] |].
    intros g1 kept (P1 & ->).
    pose proof (GzCompRunPf.gz_error_m_wokw6 g Z_OK None None WW) as W1.
    destruct (GzErrorRun.gz_error_m_errmsg g Z_OK None None) as (e1 & m1 & EQ1 & _ & _).
    pose proof (GzCompRunPf.gz_error_m_err g Z_OK None None) as EE1.
    rewrite EQ1 in W1, P1, EE1 |- *.
    assert (Se1 : gz_s32 e1)
      by (change (gz_err (gz_set_errmsg e1 m1 g)) with e1 in EE1; destruct EE1 as [-> | ->]; s32c).
    assert (WR1 : GW.wrel g (0, gz_set_errmsg e1 m1 g) kept).
    { split; [exact W1|]. split; [exact P1|]. split; [reflexivity | intros _; exact Se1]. }
    set (g1 := gz_set_errmsg e1 m1 g) in *.
    destruct (2147483648 <=? len) eqn:LB.
    +
      eapply (GzRunFacts.gz_runL_weaken (1 + 0) (1 + 0)); [lia | lia | intros x k H; exact H |].
      apply (GzRunFacts.gz_runL_bind 1 1 0 0)
        with (R1 := fun g2 kept2 => Permutation (gz_blks g2) kept2 /\ exists alloc, g2 = gz_error_m g1 ZW_DATA_ERROR (Some MSG_INTLEN) alloc);
        [lia | apply GzErrorRun.gz_error_runL; [exact (proj1 (proj2 W1)) | exact P1 |] |].
      { intros s E b. injection E as <-. apply GzCompRunPf.msg_req_ok; [exact (proj2 (proj2 (proj2 W1))) | exact msg_intlen_len]. }
      intros g2 kept2 (P2' & alloc & ->).
      apply GzRunFacts.gz_runL_ret; [lia | lia |].
      pose proof (GzCompRunPf.gz_error_m_wokw6 g1 ZW_DATA_ERROR (Some MSG_INTLEN) alloc W1) as W2.
      pose proof (GzCompRunPf.gz_error_m_err g1 ZW_DATA_ERROR (Some MSG_INTLEN) alloc) as EE2.
      destruct (GzErrorRun.gz_error_m_errmsg g1 ZW_DATA_ERROR (Some MSG_INTLEN) alloc) as (e2 & m2 & EQ2 & _ & _).
      rewrite EQ2 in W2, P2', EE2 |- *.
      assert (Se2 : gz_s32 e2)
        by (change (gz_err (gz_set_errmsg e2 m2 g1)) with e2 in EE2; destruct EE2 as [-> | ->]; s32c).
      split; [intros _; split; [exact W2|]; split; [exact P2'|]; split; [reflexivity | intros _; exact Se2]|].
      split; [intros M; exfalso; exact (M RM) | cbn [fst]; lia].
    + apply Z.leb_gt in LB. destruct (HL ltac:(lia)) as (LS & BS).
      destruct (Z.eq_dec len 0) as [L0 | L0].
      * subst len. unfold gz_write_m. cbv beta iota. rewrite Z.eqb_refl.
        apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [intros _; exact WR1|]. split; [intros M; exfalso; exact (M RM) | cbn [fst]; lia].
      * eapply GzRunFacts.gz_runL_perm; [exact P1 | |].
        2: { eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
               apply (gz_write_runL g1 a src len W1 ltac:(lia) LS BS)].
             intros r k' (W2 & F2). split; [intros _; exact (GzWriteRunPf.wrel_chain g (0, g1) kept r k' WR1 W2)|].
             split; [intros M; exfalso; exact (M RM) | exact F2]. }
        intros r k k' Pk (Wr & _ & Fr). split; [|split; [intros M; exfalso; exact (M RM) | exact Fr]].
        intros M. destruct (Wr M) as (Wa & Pa & Sa & Ra). split; [exact Wa|].
        split; [exact (Permutation_trans Pa Pk)|]. split; [exact Sa | exact Ra].
Qed.

Theorem gzwrite_run : GW.gzwrite_run_stmt.
Proof.
  intros g a src len HW LN HL. apply GzRunFacts.gz_runS_of_runL. exact (gzwrite_runL g a src len HW LN HL).
Qed.
End GzWrun_q1.

Module GzWrun_p2.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module P2 := GzWdir_q2.
Module W3 := GzWbuf_p3.
Module Q1 := GzWrun_q1.

Definition wpb (g : gzst) (len : Z) (r : Z * gzst) : Prop :=
  (W3.pbq g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + len <= 2 ^ 63 - 1 -> W3.pbq (snd r))
  /\ (W3.pbq g -> gz_u32 (gz_have g) -> GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g + len).

Lemma wpb_same : forall g len r, 0 <= len ->
  gz_pos (snd r) = gz_pos g -> gz_skip (snd r) = gz_skip g -> gz_have (snd r) = gz_have g -> wpb g len r.
Proof.
  intros g len r L Ep Ek Eh. unfold wpb, W3.pbq, GzBoundS.gz_sum. rewrite Ep, Ek, Eh.
  split; [intros B _ _; exact B | intros _ _; lia].
Qed.

Lemma wpb_triple : forall g len r, 0 <= len ->
  (W3.pbq g -> gz_u32 (gz_have g) -> W3.pbq (snd r) /\ gz_u32 (gz_have (snd r)) /\ GzBoundS.gz_sum (snd r) = GzBoundS.gz_sum g) ->
  wpb g len r.
Proof.
  intros g len r L T. split; [intros B U _; exact (proj1 (T B U)) | intros B U; destruct (T B U) as (_ & _ & S); lia].
Qed.

Lemma plo_of_pbq : forall g, W3.pbq g -> gz_u32 (gz_have g) -> W3.plo g.
Proof. intros g ((S & H) & B) U. pose proof (W3.u32_bounds _ U). unfold W3.plo. lia. Qed.

Section ZeroPb.

  Hypothesis H_zero_pb : forall g own, GW.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
    GzRunFacts.gz_runLd GzCompRunPf.ntz 1 ZHooksD.G0
      (fun hk => ZIface.sbind (if gz_avail_in g =? 0 then ZIface.sret (0, g)
                               else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZW_NO_FLUSH)
                   (fun rg => let '(r1, g1) := rg in
                              if r1 =? -1 then ZIface.sret (-1, g1)
                              else zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g1))) true g1))
      own (fun r kept => GzCompRunPf.zrel g own r kept
             /\ (W3.pbq g -> gz_u32 (gz_have g) ->
                   W3.pbq (snd r) /\ gz_u32 (gz_have (snd r)) /\ GzBoundS.gz_sum (snd r) = GzBoundS.gz_sum g)).

  Lemma write_k_runL2 : forall g a src len own, GW.gz_wokw g -> gz_size g <> 0 -> 0 < len < 2 ^ 31 -> len <= zlen src ->
    byte_list src -> Permutation (gz_blks g) own ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => Q1.write_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m a src len (0, g))
      own (fun r kept => (GW.wrel g r kept /\ 0 <= fst r <= len) /\ wpb g len r).
  Proof using H_zero_pb.
    intros g a src len own WW NZ LN LS BS P.
    apply (GzRunFacts.gz_runL_of_runLd (fun _ => 1) 1); [intros; lia|].
    unfold Q1.write_k. cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntz 1 (fun x _ => if fst x =? -1 then 0 else 1)
              (fun x => if fst x =? -1 then 0 else 1) (fun x => if fst x =? -1 then 1 else 0) (fun _ => 1) 1)
      with (R1 := fun r kept => GzCompRunPf.zrel g own r kept
             /\ (W3.pbq g -> gz_u32 (gz_have g) ->
                   W3.pbq (snd r) /\ gz_u32 (gz_have (snd r)) /\ GzBoundS.gz_sum (snd r) = GzBoundS.gz_sum g));
      [intros x y; unfold GzCompRunPf.ntz; destruct (fst x =? -1); lia | lia | intros x; destruct (fst x =? -1); lia | |].
    { destruct (gz_skip g =? 0).
      - apply GzCompRunPf.runLd_ret; [unfold GzCompRunPf.ntz; cbn; lia | lia |].
        split.
        + split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (fun H => H)|].
          split; [intros B U; split; [exact B|]; split; [exact U | reflexivity]|]. left; split; reflexivity.
        + intros B U. split; [exact B|]. split; [exact U | reflexivity].
      - assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
        unfold gz_zero_m. rewrite E. exact (H_zero_pb g own WW NZ P). }
    intros [r1 g1] kept ((W1 & P1 & S1 & Z1 & R1 & _ & D1) & T1). cbn [fst snd] in W1, P1, S1, Z1, R1, D1, T1.

    assert (PIN1 : W3.pbq g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + len <= 2 ^ 63 - 1 -> W3.pin g1 len).
    { intros B U I. destruct (T1 B U) as (((Sk & Ph) & Bs) & U1 & Su). unfold W3.pin. unfold GzBoundS.gz_sum in Su.
      split; [exact Sk|]. split; [exact Ph|]. split; [exact U1 | lia]. }
    assert (PLO1 : W3.pbq g -> gz_u32 (gz_have g) -> W3.plo g1 /\ GzBoundS.gz_sum g1 = GzBoundS.gz_sum g).
    { intros B U. destruct (T1 B U) as (B1 & U1 & Su). split; [exact (plo_of_pbq g1 B1 U1) | exact Su]. }
    destruct D1 as [(E1 & ->) | (E1 & L1)]; subst r1.
    - split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv beta iota.
      destruct (len <? gz_size g1) eqn:LT.
      +
        eapply GzCompRunPf.runLd_weaken_rel with (n := GzWbuf_p2.wbt len) (j := 1); [lia | |
          apply (W3.wbuf_runLd3 _ g1 src len len own W1 ltac:(rewrite Z1; exact NZ) P1 ltac:(lia) LS BS)].
        intros r k' ((Wr & Pr & Sr & Zr & Rr & Fr & _) & POr & PMr).
        split; [unfold GzWbuf_p2.wbt; destruct (fst r <? len); lia|].
        split; [split; [|exact Fr]; split; [exact Wr|]; split; [exact Pr|]; split; [rewrite Sr; exact S1 | intros H; exact (Rr (R1 H))]|].
        split.
        * intros B U I. exact (proj1 (POr (PIN1 B U I))).
        * intros B U. destruct (PLO1 B U) as (PL & Su). destruct (PMr PL) as ((Lo & Hi) & SKr & HVr).
          unfold GzBoundS.gz_sum in *. rewrite SKr, HVr. lia.
      +
        eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntz 1 (fun x _ => if fst x =? -1 then 0 else 1)
                  (fun x => if fst x =? -1 then 0 else 1) (fun x => if fst x =? -1 then 1 else 0) (fun _ => 1) 1)
          with (R1 := GzCompRunPf.cm_rel g1 own);
          [intros x y; unfold GzCompRunPf.ntz; destruct (fst x =? -1); lia | lia | intros x; destruct (fst x =? -1); lia | |].
        { destruct (gz_avail_in g1 =? 0).
          - apply GzCompRunPf.runLd_ret; [unfold GzCompRunPf.ntz; cbn; lia | lia |].
            split; [exact W1|]. split; [exact P1|].
            split; [apply GzCompRunPf.cr_of_eq; [exact (proj1 W1) | reflexivity ..] | left; split; reflexivity].
          - apply GzCompRunPf.comp_m_nz; [exact W1 | unfold ZW_NO_FLUSH; lia | rewrite Z1; exact NZ | exact P1]. }
        intros [r2 g2] kept2 (W2 & P2' & C2 & D2). cbn [fst snd] in W2, P2', C2, D2.
        pose proof C2 as (Es2 & Ez2 & _ & _ & Ek2 & _ & _ & _ & Er2 & Ep2 & Eh2).

        assert (PIN2 : W3.pbq g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + len <= 2 ^ 63 - 1 ->
                       W3.pin (gz_set_next_in (GpAt a) g2) len).
        { intros B U I. pose proof (PIN1 B U I) as PI. unfold W3.pin in *.
          change (gz_skip (gz_set_next_in (GpAt a) g2)) with (gz_skip g2).
          change (gz_have (gz_set_next_in (GpAt a) g2)) with (gz_have g2).
          change (gz_pos (gz_set_next_in (GpAt a) g2)) with (gz_pos g2).
          rewrite Ek2, Ep2, Eh2. exact PI. }
        destruct D2 as [(E2 & ->) | (E2 & L2)]; subst r2.
        * split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
          cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv beta iota.
          pose proof (P2.wokr_of_wok g2 (proj1 W2)) as WR2.
          pose proof WR2 as (_ & _ & _ & _ & _ & A2 & Rs2 & F2 & _).
          eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | |
            apply (GzWdir_p4.wdir_runLd4 _ (gz_set_next_in (GpAt a) g2) src len len own)].
          -- intros r k' ((Wr & Pr & Sr & Rr & Fr) & POr & PMr). split; [lia|].
             split.
             ++ split; [|exact Fr]. split; [exact Wr|]. split; [exact Pr|].
                split; [rewrite Sr; change (gz_self g2 = gz_self g); rewrite Es2; exact S1|].
                intros H. apply Rr. change (gz_s32 (gz_err g2)). apply Er2. apply R1. exact H.
             ++ split.
                ** intros B U I. exact (proj1 (POr (PIN2 B U I))).
                ** intros B U. destruct (PLO1 B U) as (PL & Su).
                   assert (PL2 : W3.plo (gz_set_next_in (GpAt a) g2))
                     by (unfold W3.plo in *; change (- 2 ^ 63 <= gz_pos g2); rewrite Ep2; exact PL).
                   destruct (PMr PL2) as ((Lo & Hi) & SKr & HVr).
                   change (gz_pos (gz_set_next_in (GpAt a) g2)) with (gz_pos g2) in Hi.
                   change (gz_skip (gz_set_next_in (GpAt a) g2)) with (gz_skip g2) in SKr.
                   change (gz_have (gz_set_next_in (GpAt a) g2)) with (gz_have g2) in HVr.
                   unfold GzBoundS.gz_sum in *. rewrite SKr, HVr, Ek2, Eh2. rewrite Ep2 in Hi. lia.
          -- apply (P2.wokr_frame g2); try reflexivity; [intros q _ H; exact H | exact A2 | exact Rs2 | exact F2 | exact WR2].
          -- exact (proj2 W2).
          -- exists a. reflexivity.
          -- lia.
          -- lia.
          -- exact LS.
          -- exact BS.
          -- change (gz_size g2 <> 0). rewrite Ez2, Z1. exact NZ.
          -- exact P2'.
        * split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
          cbn [fst]. rewrite Z.eqb_refl. cbv iota.
          apply GzCompRunPf.runLd_ret; [lia | lia |].
          split.
          -- split; [|cbn [fst]; lia]. split; [exact W2|]. split; [exact P2'|].
             split; [rewrite Es2; exact S1 | intros H; exact (Er2 (R1 H))].
          -- apply wpb_triple; [lia|]. intros B U. destruct (T1 B U) as (B1 & U1 & Su). cbn [snd].
             unfold W3.pbq, GzBoundS.gz_sum in *. rewrite Ek2, Ep2, Eh2. split; [exact B1|]. split; [exact U1 | exact Su].
    - split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      apply GzCompRunPf.runLd_ret; [lia | lia |].
      split.
      + split; [|cbn [fst]; lia]. split; [exact W1|]. split; [exact P1|]. split; [exact S1 | exact R1].
      + apply wpb_triple; [lia|]. exact T1.
  Qed.

  Theorem gz_write_runL2 : forall g a src len, GW.gz_wokw g -> 0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len)
      (gz_blks g) (fun r kept => (GW.wrel g r kept /\ 0 <= fst r <= len) /\ wpb g len r).
  Proof using H_zero_pb.
    intros g a src len WW LN LS BS.
    apply (Q1.runL_ext _ _ _ _ (fun hk => ZIface.sbind (if gz_size g =? 0 then gz_init_m hk (GzErrorS.gz_error_h hk) g
                                                        else ZIface.sret (0, g))
                                            (Q1.write_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m a src len))).
    { intros hk. apply Q1.write_k_eq. lia. }
    destruct (gz_size g =? 0) eqn:SZ.
    - apply Z.eqb_eq in SZ.
      eapply (GzRunFacts.gz_runL_weaken (7 + 1) (7 + 1)); [lia | lia | intros x k H; exact H |].
      apply (GzRunFacts.gz_runL_bind 7 7 1 1) with (R1 := GzCompRunPf.irel g); [lia | apply GzCompRunPf.init_runL6; assumption |].
      intros [r0 g1] kept (WR1 & RS & Ek & Ep & Eh). cbn [fst snd] in RS, Ek, Ep, Eh.
      destruct RS as [(R0 & S0) | (R0 & S0)]; subst r0.
      + unfold Q1.write_k. cbv beta iota. rewrite Z.eqb_refl. cbv iota.
        apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [split; [exact WR1 | cbn [fst]; lia]|].
        apply wpb_same; [lia | exact Ep | exact Ek | exact Eh].
      + pose proof WR1 as (WW1 & P1 & _).
        eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply (write_k_runL2 g1 a src len kept WW1 S0 LN LS BS P1)].
        intros r k' ((W2 & F2) & PB2). split; [split; [exact (GzWriteRunPf.wrel_chain g (0, g1) kept r k' WR1 W2) | exact F2]|].
        unfold wpb, W3.pbq, GzBoundS.gz_sum in *. rewrite Ek, Ep, Eh in PB2. exact PB2.
    - apply Z.eqb_neq in SZ.
      eapply (GzRunFacts.gz_runL_weaken (0 + 1) (0 + 1)); [lia | lia | intros x k H; exact H |].
      apply (GzRunFacts.gz_runL_bind 0 0 1 1) with (R1 := fun x kept => x = (0, g) /\ kept = gz_blks g);
        [lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
      intros x kept (-> & ->).
      exact (write_k_runL2 g a src len (gz_blks g) WW SZ LN LS BS (Permutation_refl _)).
  Qed.
End ZeroPb.
End GzWrun_p2.

Theorem gz_write_run : GzWriteRun.gz_write_run_stmt.
Proof. exact GzWrun_q1.gz_write_run. Qed.

Theorem gzwrite_run : GzWriteRun.gzwrite_run_stmt.
Proof. exact GzWrun_q1.gzwrite_run. Qed.

Lemma zero_pb : ltac:(let T := type of GzWrun_p2.gz_write_runL2 in lazymatch T with forall _ : ?A, _ => exact A end).
Proof.
  intros g own WW NZ P.
  eapply (GzCompRunPf.runLd_weaken_rel GzCompRunPf.ntz GzCompRunPf.ntz 1 1);
    [lia | | exact (GzCompRunPf.zero_rest_pb g own WW NZ P)].
  intros r kept (Z0 & T0 & _). split; [lia|]. split; [exact Z0 | exact T0].
Qed.

Theorem gz_write_run_pb : GzWriteRun.gz_write_run_pb_stmt.
Proof.
  intros g a src len WW LN LS BS. apply GzRunFacts.gz_runS_of_runL.
  eapply GzRunFacts.gz_runL_weaken;
    [apply Z.le_refl | apply Z.le_refl | | exact (GzWrun_p2.gz_write_runL2 zero_pb g a src len WW LN LS BS)].
  intros r k ((W & F) & P1 & P2). split; [exact W|]. split; [exact F|]. split; [exact P1 | exact P2].
Qed.
