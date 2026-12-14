(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Zg_stoA_kit2.v md5                                 ; global table               (11 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* unit-d            a14 frame 1.4: deflate_stored sp - 320, binders j168 j192 j200 (follows Zg_stoA_kit's FRMS); source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_kit2.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_kit2.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_stoA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section KIT2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis LO : lo + ZA_STO_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation SI := (SINVS RT Σ0 L wsG hsG lbG flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation FRM := (FRMS L wsG hsG lbG flush used0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

Lemma SINVS_icpt_out : forall Σc k X (m m' : mem) j168 j192 j200 zp1 zp2 zp3 zresv (bs : list byte) (n : Z),
  SI Σc k X m j168 j192 j200 zp1 zp2 zp3 zresv ->
  let kk := length (cs_out_rev (ds_strm X)) in
  rt_after RT Σc (sp_ + -320) lo m m' ->
  rt_pres_ex (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) (dl_NO L + Z.of_nat kk) n m m' ->
  bytes_at asegs m' (dl_NO L + Z.of_nat kk) bs -> Z.of_nat (length bs) = n -> 0 < n -> (kk + Z.to_nat n <= length rest0)%nat ->
  denvAG RT Σc m' L wsG hsG lbG (sp_ + -320) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L wsG hsG lbG rest0 lo sp_) me m' /\ wmono asegs me m'
  /\ rw_cells asegs m' (sp_ + -320) (FRM j168 j192 j200)
  /\ DSTAGs haI asegs m' L X wsG hsG lbG /\ rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ u8arr asegs m' (dl_NO L) (firstn kk (outv rest0 (ds_strm X)) ++ bs ++ skipn (kk + Z.to_nat n) (outv rest0 (ds_strm X)))
  /\ din asegs m' L inp
  /\ (forall m'', munch (slow_W L wsG hsG lbG rest0 lo sp_) m' m'' -> wmono asegs m' m'' -> ART RT Σc m'').
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until n. intros SINV kk RA PRES BS LBS NP KL. subst kk.
  pose proof SINV as (SAME & ENV & PRS & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG. pose proof (iog_io0 _ _ _ _ _ _ _ _ _ IO) as SEPio.
  pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as SEPow. pose proof (iog_op _ _ _ _ _ _ _ _ _ IO) as SEPop.
  pose proof (iog_oh _ _ _ _ _ _ _ _ _ IO) as SEPoh. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS.
  pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart in SEPio, SEPos, SEPow, SEPop, SEPoh, SEPob, SEPoS. unfold sh_apart in SEPzo.
  pose proof ENV as [ART MI STK LOW TOP _ _ LV HOME ZSH _ LIB]. unfold USTACK_TOP in TOP.
  pose proof (shome_range RT AF Σc m _ _ ART HOME) as (FR0 & FRr1).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _).
  set (kk := length (cs_out_rev (ds_strm X))) in *. set (dd := dl_NO L + Z.of_nat kk) in *.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) x /\ ~ (dd <= x < dd + n)) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PRES a H1 H2)).
  assert (OL0 : (kk <= length rest0)%nat) by lia. unfold dout in OUT. pose proof (outv_length rest0 (ds_strm X) OL0) as OL.
  assert (NE : rest0 <> []) by (intros E; rewrite E in KL; cbn in KL; lia).
  destruct ONO as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|]. rewrite <- EL in INp.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σc)) by (apply LV; do 4 right; left; reflexivity).
  split.
  { apply (denvAG_icpt RT AF Σc m m' L (sp_ + -320) lo dd n ENV ltac:(lia) RA PRES).
    - intros x Hx. clear - GRw GRh GRl GRwa GRha GRla Hx SEPzo KL NP SR. subst dd. lia.
    - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [di_top haI] in IMG. unfold ZA_SEGTOP in IMG.
      clear - GRw GRh GRl GRwa GRha GRla Rx IMG KL NP NO0. subst dd. lia. }
  split.
  { intros a Ha Ho. rewrite (PRES a); [exact (PRS a Ha Ho)| |].
    - rewrite EL, EF. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp_); [exact Ha| auto| auto| lia].
    - unfold slow_W in Ho. cbn [outside] in Ho. destruct Ho as (_ & _ & _ & _ & _ & _ & _ & HNO & _). clear - GRw GRh GRl GRwa GRha GRla HNO KL NP. subst dd. lia. }
  split; [exact (wmono_trans _ _ _ _ WMe WM')|].
  split.
  { apply (rw_cells_agree asegs m m' _ _ FR). apply (agree_iv_of_pw _ m m' _ _ PW); [lia| |].
    - unfold FRMS, stoA_slots, stoA_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRMS, stoA_slots, stoA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP; lia| subst dd; lia]. }
  split.
  { apply (DSTAGs_agree haI asegs m m' L X ST). apply (ag_blocksAGs_of_pw haI _ m m' L LAY PW).
    intros x Hx. destruct (in_dchunksAG L wsG hsG lbG x Hx) as (q & qn & INq & Rq). split.
    - right; right; left. exists q, qn. split; [apply LV; exact INq| exact Rq].
    - unfold in_dblocksAG in Hx. subst dd. clear - GRw GRh GRl GRwa GRha GRla Hx SEPos SEPow SEPop SEPoh SEPob KL NP OL0. lia. }
  split.
  { apply (rw_cells_agree asegs m m' _ _ ZS). apply (agree_iv_of_pw _ m m' _ _ PW); [lia| |].
    - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
      split; [home_ac| subst dd; clear - GRw GRh GRl GRwa GRha GRla Hx SEPoS KL NP; lia]. }
  split.
  { destruct (u8arr_split3 asegs m (dl_NO L) _ kk (Z.to_nat n) OUT ltac:(rewrite OL; exact KL)) as (O1 & _ & O3).
    pose proof (proj2 OUT) as WR1. rewrite OL in WR1.
    apply u8arr_app. split.
    { apply (u8arr_agree asegs m m' _ _ O1). rewrite length_firstn, OL, Nat.min_l by lia.
      apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| subst dd; lia]. }
    rewrite length_firstn, OL, Nat.min_l by lia. apply u8arr_app. split.
    { fold dd. split; [exact BS|]. rewrite LBS. apply (wr_at_transport asegs m m'); [| exact WM'].
      apply (wr_at_sub m (dl_NO L) (Z.of_nat (length rest0))); [exact WR1| subst dd; lia| lia| subst dd; lia]. }
    replace (dl_NO L + Z.of_nat kk + Z.of_nat (length bs)) with (dl_NO L + Z.of_nat kk + Z.of_nat (Z.to_nat n)) by lia.
    apply (u8arr_agree asegs m m' _ _ O3). rewrite length_skipn, OL.
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| subst dd; lia]. }
  split.
  { unfold din in DIN. unfold din. apply (bytes_at_agree asegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0.
    try clear SEPio; try clear SEPiw.
    pose proof (iog_io _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPio.
    pose proof (iog_iw _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPiw. unfold apart in SEPio, SEPiw.
    destruct INO as [E0|[(pi & ki & INi & Q1 & Q2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
      (apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia| intros x Hx]).
    - split; [right; right; left; exists pi, ki; split; [rewrite EL; exact INi| lia]| subst dd; clear - GRw GRh GRl GRwa GRha GRla Hx SEPio KL NP; lia].
    - split; [left; lia| subst dd; clear - GRw GRh GRl GRwa GRha GRla Hx SEPio KL NP; lia]. }
  intros m'' MU WM. apply (ART_of_munch RT AF Σc m' m'' _ lo ART' LOW MU WM).
  apply (stoA_wclient RT Σc L rest0 lo sp_); [exact LV| exact HOME| right; exists p, pk; split; [exact INp| lia]| unfold USTACK_TOP; lia].
Qed.

Lemma SINVS_icpt_win : forall Σc k X (m m' : mem) j168 j192 j200 zp1 zp2 zp3 zresv (bs : list byte) (ofs n : Z),
  SI Σc k X m j168 j192 j200 zp1 zp2 zp3 zresv ->
  rt_after RT Σc (sp_ + -320) lo m m' ->
  rt_pres_ex (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) (dl_Aw L + ofs) n m m' ->
  bytes_at asegs m' (dl_Aw L + ofs) bs -> Z.of_nat (length bs) = n -> 0 <= ofs -> 0 <= n -> ofs + n <= (2 * wsG) ->
  arr_len (ds_window X) = 2 * ds_w_size X ->
  denvAG RT Σc m' L wsG hsG lbG (sp_ + -320) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L wsG hsG lbG rest0 lo sp_) me m' /\ wmono asegs me m'
  /\ rw_cells asegs m' (sp_ + -320) (FRM j168 j192 j200)
  /\ rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m' L rest0 (ds_strm X) /\ din asegs m' L inp
  /\ agree_iv (dl_As L) (dl_As L + 5968) m m' /\ agree_iv (dl_Ap L) (dl_Ap L + 2 * wsG) m m' /\ agree_iv (dl_Ah L) (dl_Ah L + 2 * hsG) m m'
  /\ agree_iv (dl_Ab L) (dl_Ab L + 4 * lbG) m m'
  /\ u8arr asegs m' (dl_Aw L) (firstn (Z.to_nat ofs) (av8 (ds_window X) (2 * wsG)) ++ bs ++ skipn (Z.to_nat ofs + Z.to_nat n) (av8 (ds_window X) (2 * wsG)))
  /\ (forall m'', munch (slow_W L wsG hsG lbG rest0 lo sp_) m' m'' -> wmono asegs m' m'' -> ART RT Σc m'').
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until n. intros SINV RA PRES BS LBS O0 N0 LE LW.
  pose proof SINV as (SAME & ENV & PRS & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'.
  pose proof (lag_sw _ _ _ _ _ LAY) as SEP8. pose proof (lag_wp _ _ _ _ _ LAY) as SEP10. pose proof (lag_wh _ _ _ _ _ LAY) as SEP9. pose proof (lag_wb _ _ _ _ _ LAY) as SEP11.
  pose proof (lag_Sw _ _ _ _ _ LAY) as SEP2. pose proof (lag_zw _ _ _ _ _ LAY) as SEP5. unfold apart, sh_apart in SEP8, SEP10, SEP9, SEP11, SEP2, SEP5.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG.
  pose proof (iog_io0 _ _ _ _ _ _ _ _ _ IO) as SEPio. pose proof (iog_iw0 _ _ _ _ _ _ _ _ _ IO) as SEPiw.
  pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as SEPow. unfold apart in SEPio, SEPiw, SEPow.
  pose proof ENV as [ART MI STK LOW TOP _ _ LV HOME ZSH _ LIB]. unfold USTACK_TOP in TOP.
  pose proof (shome_range RT AF Σc m _ _ ART HOME) as (FR0 & FRr1).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _).
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) x /\ ~ (dl_Aw L + ofs <= x < dl_Aw L + ofs + n)) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PRES a H1 H2)).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σc)) by (apply LV; do 4 right; left; reflexivity).
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σc)) by (apply LV; do 3 right; left; reflexivity).
  assert (INpv : In (dl_Ap L, 2 * wsG) (rt_live RT Σc)) by (apply LV; do 2 right; left; reflexivity).
  assert (INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σc)) by (apply LV; right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σc)) by (apply LV; left; reflexivity).
  split.
  { apply (denvAG_icpt RT AF Σc m m' L (sp_ + -320) lo (dl_Aw L + ofs) n ENV ltac:(lia) RA PRES).
    - intros x Hx. clear - GRw GRh GRl GRwa GRha GRla Hx SEP5 SR O0 N0 LE. lia.
    - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. pose proof (lag_w _ _ _ _ _ LAY) as (_ & _ & _ & Iw). cbn [di_top haI] in Iw. unfold ZA_SEGTOP in Iw.
      clear - GRw GRh GRl GRwa GRha GRla Rx Iw O0 N0 LE. lia. }
  split.
  { intros a Ha Ho. rewrite (PRES a); [exact (PRS a Ha Ho)| |].
    - rewrite EL, EF. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp_); [exact Ha| auto| auto| lia].
    - unfold slow_W in Ho. cbn [outside] in Ho. destruct Ho as (_ & _ & _ & HW & _). clear - GRw GRh GRl GRwa GRha GRla HW O0 N0 LE. lia. }
  split; [exact (wmono_trans _ _ _ _ WMe WM')|].
  split.
  { apply (rw_cells_agree asegs m m' _ _ FR). apply (agree_iv_of_pw _ m m' _ _ PW); [lia| |].
    - unfold FRMS, stoA_slots, stoA_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRMS, stoA_slots, stoA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP; lia| lia]. }
  split.
  { apply (rw_cells_agree asegs m m' _ _ ZS). apply (agree_iv_of_pw _ m m' _ _ PW); [lia| |].
    - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
      split; [home_ac| clear - GRw GRh GRl GRwa GRha GRla Hx SEP2 O0 N0 LE; lia]. }
  split.
  { unfold dout in OUT. unfold dout. apply (u8arr_agree asegs m m' _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    destruct ONO as [E0|(p & pk & INp & P1 & P2)]; [rewrite E0; cbn; intros a Ha; lia|].
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [rewrite EL; exact INp| lia]| clear - GRw GRh GRl GRwa GRha GRla Hx SEPow O0 N0 LE; lia]. }
  split.
  { unfold din in DIN. unfold din. apply (bytes_at_agree asegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0.
    try clear SEPio; try clear SEPiw.
    pose proof (iog_io _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPio.
    pose proof (iog_iw _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPiw. unfold apart in SEPio, SEPiw.
    destruct INO as [E0|[(pi & ki & INi & Q1 & Q2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
      (apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia| intros x Hx]).
    - split; [right; right; left; exists pi, ki; split; [rewrite EL; exact INi| lia]| clear - GRw GRh GRl GRwa GRha GRla Hx SEPiw O0 N0 LE; lia].
    - split; [left; lia| clear - GRw GRh GRl GRwa GRha GRla Hx SEPiw O0 N0 LE; lia]. }
  split; [apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia| intros x Hx; split; [right; right; left; exists (dl_As L), 5968; split; [exact INs| lia]| clear - GRw GRh GRl GRwa GRha GRla Hx SEP8 O0 N0 LE; lia]]|].
  split; [apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia| intros x Hx; split; [right; right; left; exists (dl_Ap L), (2 * wsG); split; [exact INpv| lia]| clear - GRw GRh GRl GRwa GRha GRla Hx SEP10 O0 N0 LE; lia]]|].
  split; [apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia| intros x Hx; split; [right; right; left; exists (dl_Ah L), (2 * hsG); split; [exact INh| lia]| clear - GRw GRh GRl GRwa GRha GRla Hx SEP9 O0 N0 LE; lia]]|].
  split; [apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia| intros x Hx; split; [right; right; left; exists (dl_Ab L), (4 * lbG); split; [exact INb| lia]| clear - GRw GRh GRl GRwa GRha GRla Hx SEP11 O0 N0 LE; lia]]|].
  split.
  { pose proof (stg_win _ _ _ _ _ _ _ _ _ ST) as Gwin. unfold dwinGs in Gwin.
    exact (win_splice RT Σc m m' L (av8 (ds_window X) (2 * wsG)) (sp_ + -320) ofs n bs Gwin (av8_zlength (ds_window X) (2 * wsG) ltac:(lia)) O0 N0 LE ltac:(lia) ltac:(lia) PRES INw BS LBS WM'). }
  intros m'' MU WM. apply (ART_of_munch RT AF Σc m' m'' _ lo ART' LOW MU WM).
  apply (stoA_wclient RT Σc L rest0 lo sp_); [exact LV| exact HOME| rewrite EL; exact ONO| unfold USTACK_TOP; lia].
Qed.
End KIT2.
