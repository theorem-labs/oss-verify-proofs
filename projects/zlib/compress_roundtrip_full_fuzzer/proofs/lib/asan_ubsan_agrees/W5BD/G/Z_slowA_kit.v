(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_kit.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_kit.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_kit.v from live:BOBB/Z_slowA_kit.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* B 1.4 (                        DEV d1): the frame's scratch slots are 144 / 152 / 160 / 192 / 216 at 1.4 (Z_slowA_defs d1), and slowRA fixes s, s + 96 in t3 / t4 (x21 / x26 are free; s0 holds SHB, so x8 is fixed and x27 is free). *)
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

Section KIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).

Definition FRMA (j144 j152 j160 j192 j216 : word) : list cell := slowA_slots L flush j144 j152 j160 j192 j216 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition SINVA (Σc : rts RT) (k : Z) (X : deflate_state) (m : mem) (j144 j152 j160 j192 j216 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  za_same RT Σ0 Σc k /\ denvAG RT Σc m L wsG hsG lbG (sp_ + -368) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L wsG hsG lbG rest0 lo sp_) me m /\ wmono bosegs me m
  /\ rw_cells bosegs m (sp_ + -368) (FRMA j144 j152 j160 j192 j216)
  /\ DSTAGs haI bosegs m L X wsG hsG lbG /\ rw_cells bosegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout bosegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat /\ din bosegs m L inp.

Definition SKA (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j144 j152 j160 j192 j216 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27) F (wz pc) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition SKAret (T : TSet) (Σc : rts RT) (k : Z) (code : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j144 j152 j160 j192 j216 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 x8 x9 (wz code) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz SL_EPI) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Hypothesis LO : lo + ZA_SLOW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Lemma SINVA_wclient : forall Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv,
  SINVA Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv -> wclient (slow_W L wsG hsG lbG rest0 lo sp_) (rt_live RT Σc) (rt_frames RT Σc) lo.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros ((EL & EF & _ & _) & ENV & _). rewrite EL, EF.
  apply (slowA_wclient RT Σ0 L rest0 lo sp_).
  - intros c Hc. rewrite <- EL. exact (deg_live _ _ _ _ _ _ _ _ _ ENV c Hc).
  - rewrite <- EL, <- EF. exact (deg_frame _ _ _ _ _ _ _ _ _ ENV).
  - exact ONO.
  - pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV). unfold USTACK_TOP in *. lia.
Qed.

Lemma SINVA_AM : forall Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv,
  SINVA Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv -> forall m', munch (slow_W L wsG hsG lbG rest0 lo sp_) m m' -> wmono bosegs m m' -> ART RT Σc m'.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros SI m' MU WM. pose proof SI as (_ & ENV & _).
  exact (ART_of_munch RT AF Σc m m' _ lo (deg_art _ _ _ _ _ _ _ _ _ ENV) (deg_low _ _ _ _ _ _ _ _ _ ENV) MU WM (SINVA_wclient _ _ _ _ _ _ _ _ _ _ _ _ _ SI)).
Qed.

Lemma SINVA_walk : forall Σc k X X' m m' j144 j152 j160 j192 j216 j144' j152' j160' j192' j216' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv,
  SINVA Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv ->
  munch (slow_W L wsG hsG lbG rest0 lo sp_) m m' -> wmono bosegs m m' -> mem_inv bosegs m' -> stk bosegs m' lo (sp_ + -368) -> zsh bosegs m' (dl_S L) 14 ->
  rw_cells bosegs m' (sp_ + -368) (FRMA j144' j152' j160' j192' j216') -> DSTAGs haI bosegs m' L X' wsG hsG lbG ->
  rw_cells bosegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) -> dout bosegs m' L rest0 (ds_strm X') ->
  Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  SINVA Σc k X' m' j144' j152' j160' j192' j216' zq1 zq2 zq3 zqv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zqv. intros SI MU WM MI STK ZSH FR ST ZS OUT ROOM. pose proof SI as (SAME & ENV & PRES & WMe & _ & _ & _ & _ & _ & DIN).
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zw _ _ _ _ _ LAY) as Z2. pose proof (lag_zp _ _ _ _ _ LAY) as Z3. pose proof (lag_zh _ _ _ _ _ LAY) as Z4.
  pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG.
  pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  split; [exact SAME|]. split.
  { apply (denvAG_ret RT AF Σc Σc m m' L (sp_ + -368) lo 0 (slow_W L wsG hsG lbG rest0 lo sp_) ENV ltac:(lia)).
    - split; [exact (SINVA_AM _ _ _ _ _ _ _ _ _ _ _ _ _ SI m' MU WM)| split; [exact MI| split; [exact WM| exact STK]]].
    - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]].
    - intros a Ha Ho. apply MU. exact Ho.
    - intros x Hx. clear - GRw GRh GRl GRwa GRha GRla Hx Z1 Z2 Z3 Z4 Z5 Z6 SEPzo SR LOS BS Blh. unfold slow_W. cbn [outside]. lia.
    - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
      pose proof (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Is). pose proof (lag_w _ _ _ _ _ LAY) as (_ & _ & _ & Iw). pose proof (lag_p _ _ _ _ _ LAY) as (_ & _ & _ & Ip).
      pose proof (lag_h _ _ _ _ _ LAY) as (_ & _ & _ & Ih). pose proof (lag_b _ _ _ _ _ LAY) as (_ & _ & _ & Ib). cbn [di_top haI] in Is, Iw, Ip, Ih, Ib, IMG, RS. unfold ZA_SEGTOP in *.
      clear - GRw GRh GRl GRwa GRha GRla Rx Is Iw Ip Ih Ib IMG RS LOS Blh. unfold slow_W. cbn [outside]. lia. }
  split; [intros a Ha Ho; rewrite (MU a Ho); exact (PRES a Ha Ho)|].
  split; [exact (wmono_trans _ _ _ _ WMe WM)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT|]. split; [exact ROOM|].
  unfold din in *.
  apply (bytes_at_agree bosegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0' _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _].
  eapply agree_iv_munch; [exact MU| lia| lia|]. clear - GRw GRh GRl GRwa GRha GRla SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0'. unfold apart, io_low in *. unfold slow_W. cbn [disjoint_from]. lia.
Qed.

Lemma za_same_trans : forall (Σ1 Σ2 Σ3 : rts RT) a b, za_same RT Σ1 Σ2 a -> za_same RT Σ2 Σ3 b -> za_same RT Σ1 Σ3 (a + b).
Proof. intros Σ1 Σ2 Σ3 a b (A1 & A2 & A3 & A5 & A4 & A6) (B1 & B2 & B3 & B5 & B4 & B6). split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [lia| intros mo H; exact (B6 mo (A6 mo H))]. Qed.

Lemma SINVA_call : forall Σc Σ' k k' X X' (m m' : mem) j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv (Wc : list (Z * Z)),
  SINVA Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv ->
  rt_after RT Σ' (sp_ + -368) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -368) Wc m m' ->
  (forall x, outside (slow_W L wsG hsG lbG rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -368 <= x < sp_ -> outside Wc x) ->
  (forall x, dl_NO L <= x < dl_NO L + Z.of_nat (length rest0) -> outside Wc x) ->
  DSTAGs haI bosegs m' L X' wsG hsG lbG -> rw_cells bosegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) -> cs_out_rev (ds_strm X') = cs_out_rev (ds_strm X) ->
  SINVA Σ' (k + k') X' m' j144 j152 j160 j192 j216 zq1 zq2 zq3 zqv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until Wc. intros SI RA SAME' PRESc W1 W2 W3 ST ZS EO. pose proof SI as (SAME & ENV & PRES & WMe & FR & _ & _ & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zw _ _ _ _ _ LAY) as Z2. pose proof (lag_zp _ _ _ _ _ LAY) as Z3. pose proof (lag_zh _ _ _ _ _ LAY) as Z4.
  pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG.
  pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -368) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -368) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split; [exact (za_same_trans _ _ _ _ _ SAME SAME')|]. split.
  { apply (denvAG_ret RT AF Σc Σ' m m' L (sp_ + -368) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
    - intros x Hx. apply W1. clear - GRw GRh GRl GRwa GRha GRla Hx Z1 Z2 Z3 Z4 Z5 Z6 SEPzo SR LOS BS Blh. unfold slow_W. cbn [outside]. lia.
    - intros x Hx. apply W1. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
      pose proof (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Is). pose proof (lag_w _ _ _ _ _ LAY) as (_ & _ & _ & Iw). pose proof (lag_p _ _ _ _ _ LAY) as (_ & _ & _ & Ip).
      pose proof (lag_h _ _ _ _ _ LAY) as (_ & _ & _ & Ih). pose proof (lag_b _ _ _ _ _ LAY) as (_ & _ & _ & Ib). cbn [di_top haI] in Is, Iw, Ip, Ih, Ib, IMG, RS. unfold ZA_SEGTOP in *.
      clear - GRw GRh GRl GRwa GRha GRla Rx Is Iw Ip Ih Ib IMG RS LOS Blh. unfold slow_W. cbn [outside]. lia. }
  split.
  { intros a Ha Ho. rewrite (PRESc a); [exact (PRES a Ha Ho)| |].
    - rewrite EL, EF. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp_); [exact Ha| auto| auto| lia].
    - apply W1. exact Ho. }
  split; [exact (wmono_trans _ _ _ _ WMe WM')|]. split.
  { apply (rw_cells_agree bosegs m m' _ _ FR). apply AGc; [lia| |].
    - unfold FRMA, slowA_slots, slowA_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRMA, slowA_slots, slowA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
  split; [exact ST|]. split; [exact ZS|]. split.
  { unfold dout. unfold dout in OUT.
    assert (E : outv rest0 (ds_strm X') = outv rest0 (ds_strm X)) by (unfold outv; rewrite EO; reflexivity). rewrite E.
    apply (u8arr_agree bosegs m m' _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    destruct ONO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0; cbn; intros a Ha; lia|].
    apply AGc; [lia| lia|]. intros x Hx. split; [right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia]| apply W3; exact Hx]. }
  split; [rewrite EO; exact ROOM|].
  unfold din in *. apply (bytes_at_agree bosegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _ _].
  unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  destruct INO as [E0|[(p & kk & INp & P1 & P2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
    (apply AGc; [lia| lia| intros x Hx; split; [| apply W1;
       clear - GRw GRh GRl GRwa GRha GRla Hx SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0 Blh BS; unfold io_low in NI0; unfold slow_W; cbn [outside]; lia]]).
  - right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia].
  - left. lia.
Qed.

Lemma SINVA_slots : forall Σc k X (m m' : mem) j144 j152 j160 j192 j216 j144' j152' j160' j192' j216' zp1 zp2 zp3 zresv (o1 o2 : Z),
  SINVA Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv ->
  munch [(o1, o2)] m m' -> sp_ + -368 <= o1 -> o2 <= sp_ + -104 ->
  munch (slow_W L wsG hsG lbG rest0 lo sp_) m m' -> wmono bosegs m m' -> mem_inv bosegs m' ->
  rw_cells bosegs m' (sp_ + -368) (FRMA j144' j152' j160' j192' j216') ->
  SINVA Σc k X m' j144' j152' j160' j192' j216' zp1 zp2 zp3 zresv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until o2. intros SI MUf O1 O2 MU WM MI FR. pose proof SI as (SAME & ENV & PRES & WMe & _ & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof LO as LO'. unfold ZA_SLOW_STACK, RT_STACK in LO'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  apply (SINVA_walk Σc k X X m m' j144 j152 j160 j192 j216 j144' j152' j160' j192' j216' zp1 zp2 zp3 zresv zp1 zp2 zp3 zresv SI MU WM MI).
  - apply (stk_transport_disjoint bosegs _ m m' lo (sp_ + -368) (deg_stk _ _ _ _ _ _ _ _ _ ENV) MUf WM). cbn [disjoint_from]. lia.
  - apply (zsh_munch bosegs _ m m' (dl_S L) 14 (deg_zsh _ _ _ _ _ _ _ _ _ ENV) MUf). cbn [disjoint_from]. lia.
  - exact FR.
  - apply (DSTAGs_agree haI bosegs m m' L X ST). eapply (ag_blocksAGs_munch haI); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia.
  - apply (rw_cells_transport bosegs _ m m' _ _ ZS MUf WM). unfold zs_call_cells, zs_priv_cells. cbn [disjoint_from cells_size csize Nat.add app length]. lia.
  - unfold dout in *. apply (u8arr_agree bosegs m m' _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia].
  - exact ROOM.
Qed.

Definition WINV (mb : mem) (X : deflate_state) (m : mem) (j144 j152 j160 j192 j216 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  munch (slow_W L wsG hsG lbG rest0 lo sp_) mb m /\ wmono bosegs mb m /\ mem_inv bosegs m /\ stk bosegs m lo (sp_ + -368) /\ zsh bosegs m (dl_S L) 14
  /\ rw_cells bosegs m (sp_ + -368) (FRMA j144 j152 j160 j192 j216) /\ DSTAGs haI bosegs m L X wsG hsG lbG /\ rw_cells bosegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout bosegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.

Lemma WINV_refl : forall Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv,
  SINVA Σc k X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv -> WINV m X m j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)|]. split; [exact (deg_stk _ _ _ _ _ _ _ _ _ ENV)|].
  split; [exact (deg_zsh _ _ _ _ _ _ _ _ _ ENV)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT| exact ROOM].
Qed.

Lemma SINVA_of_WINV : forall Σc k X X' mb m j144 j152 j160 j192 j216 j144' j152' j160' j192' j216' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv,
  SINVA Σc k X mb j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv -> WINV mb X' m j144' j152' j160' j192' j216' zq1 zq2 zq3 zqv -> SINVA Σc k X' m j144' j152' j160' j192' j216' zq1 zq2 zq3 zqv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zqv. intros SI (MU & WM & MI & STK & ZSH & FR & ST & ZS & OUT & ROOM).
  exact (SINVA_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI MU WM MI STK ZSH FR ST ZS OUT ROOM).
Qed.
End KIT.
Arguments SINVA : clear implicits.
Arguments SKA : clear implicits.
Arguments SKAret : clear implicits.
Arguments WINV : clear implicits.
