(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): HEAD with the gz_header record H = ca_hd v <> 0, the kit. Every
   path past the gzip test stores head->done := -1 (H + 72) after frame 496 := next (ihd_zh1, U's InflHdHdM): hd_zpreh
   is that prefix to +0x1ee0, LMEMA kept by        's InflHdHcrcA1.lmemA_hrec; hd_pre_posth turns the zlib cores'
   hd_pre into harm_postA, with the record at gzh_set_done g (-1) (hrepA6_done; hctxA does not see done) and
   MFRAMEAH (the frame store,        's mfah_rec for the record's). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHd2 InflHdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma dispatch_h_HEAD : forall flush s c r g H, is_mode s = HEAD ->
  dispatch_h ivar_16 flush (whd (mkW s c r) H, g) = harm_HEAD ivar_16 (mkW (iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with HEAD by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

Lemma NOCLR_done : forall g d, InflHdS.NOCLR g (gzh_set_done g d).
Proof. intros [] d. unfold InflHdS.NOCLR. cbn. split; [|split]; intros E; exact E. Qed.

Section PH.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation H := (ca_hd v).

  (** done is not in hctxA *)
  Lemma hctxA_done : forall hb g d, hctxA v RNG hb g -> hctxA v RNG hb (gzh_set_done g d).
  Proof using. intros hb g d HC. destruct g. exact HC. Qed.

  (** the record after head->done := -1 *)
  Lemma hrepA6_done : forall hb g (M : word -> option byte),
    hctxA v RNG hb g -> hrepA6 M H hb g ->
    hrepA6 (wbytes M (zw (H + 72)) (Z_to_le_bytes 4 (-1))) H hb (gzh_set_done g (-1)).
  Proof using.
    intros hb g M HC HR.
    destruct HC as (_ & Sx & Sn & Sc & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_done] in *.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done] in *.
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    set (M' := wbytes M (zw (H + 72)) (Z_to_le_bytes 4 (-1))).
    assert (HA : agree_out [(H + 72, 4)] M M').
    { unfold M'. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (Hg : forall x, M x <> None -> M' x <> None) by (intros x Hx; unfold M'; apply wbytes_grows, Hx).
    assert (DS : forall a n, H <= a -> a + n <= H + 72 -> disj_franges [(H + 72, 4)] a n).
    { intros a n A1 A2 x Hx Hin. cbn [in_franges] in Hin. lia. }
    assert (DB : forall p o, sep H 80 (match o with Some l => p | None => H end)
                                      (match o with Some l => zlength l | None => 0 end) ->
                 forall x, in_franges [(H + 72, 4)] x -> ~ obuf_inA p o x).
    { intros p [l|] Hs x Hx Hin; cbn [in_franges obuf_inA] in *; [unfold sep in Hs; lia | exact Hin]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(H + 72, 4)] M M' H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow H 80 H 80 y Ham Ham ltac:(lia) ltac:(lia) Hy). }
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Ctext]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Ctime]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cxfl]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cos]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cext]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cxl]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cxm]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cnm]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cnmm]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Ccm]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Ccmm]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Chcrc]|].
    split; [unfold M'; apply cell_write_same; [lia | cbn; lia]|].
    cbn [gzh_set_done gzh_done gzh_extra gzh_name gzh_comment].
    repeat match goal with |- (_ <= _ < _) /\ _ => split; [first [assumption | lia]|] end.
    split; [| split].
    (* InflHdSA r2: each buffer's shadow is apart from head->done's cell, which is client memory *)
    all: assert (HFc : forall y, in_franges [(H + 72, 4)] y -> exists a n, amem_rng a n /\ a <= y < a + n)
           by (intros y Hy; exists H, 80; split; [exact Ham | cbn [in_franges] in Hy; lia]).
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | exact (DB _ _ Sx) | exact (obuf_shA0_client _ M _ _ Bx HFc)].
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | exact (DB _ _ Sn) | exact (obuf_shA0_client _ M _ _ Bn HFc)].
    - eapply obufA_agree; [exact Bc | exact HA | exact Hg | exact (DB _ _ Sc) | exact (obuf_shA0_client _ M _ _ Bc HFc)].
  Qed.

  (** the zlib path's prefix memory with the record *)
  Definition M1h (r1 : iregs) (M : word -> option byte) : word -> option byte :=
    wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))) (zw (H + 72)) (Z_to_le_bytes 4 (-1)).

  (** frame 496 := next, head->done := -1: to the check at +0x1ee0 *)
  Lemma hd_zpreh : forall s c r r1 R M R1 hb g,
    hctxA v RNG hb g -> hrepA6 M H hb g ->
    ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 ->
    (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R1 (zw ihd_T) M s6a_rom) ->
    hde v (is_wrap s) (mkW s c r1) R1 -> ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r ->
    exists R3, mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R3 (zw ihd_Z1) (M1h r1 M) s6a_rom)
      /\ (forall q, reg_in q [11; 13]%bv = false -> getr R3 q = getr R1 q)
      /\ LMEMA v (mkW s c r1) (M1h r1 M).
  Proof using C FP.
    intros s c r r1 R M R1 hb g HC HR HE Hw Hng MS1 HH Ep Eo Er.
    pose proof HE as (HM & HX & _ & C488 & C504).   (* zlib 1.4 (          ): ENTRYA's 5th conjunct, frame 504 *)
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & _).
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FpH & FpHsh & _).
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (lmemA_next v (mkW s c r) r1 M C HM Ep Eo Er Hput) as HM1. cbn [wset_r] in HM1.
    pose proof (la_map_f _ _ _ HM) as MF0. unfold mapped in MF0.
    pose proof (la_sh _ _ _ HM1) as (Zs & _).
    pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM1)) as C48.
    cbn [is_head iset_head w_s] in C48.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    (* frame 496 := next, to the zlib path *)
    assert (MS2 : exists R2, mstepsF s6a_segs RNG (mkst R1 (zw ihd_T) M s6a_rom)
                    (mkst R2 (zw ihd_Z) (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))) s6a_rom)
                  /\ (forall q, reg_in q [11]%bv = false -> getr R2 q = getr R1 q)).
    { destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [W2|W2].
      - exact (ihd_t0_z2 M R1 FA (is_wrap s) (I0 + ir_next r1) (ir_hold r1) F9 G12 G21 G26 HFA Hw ltac:(lia) Hh64
                 ltac:(intros y Hy; apply MF0; lia) RNG FpF W2).
      - destruct Hng as [Hng|Hng]; [contradiction|].
        exact (ihd_t0_zm M R1 FA (is_wrap s) (I0 + ir_next r1) (ir_hold r1) F9 G12 G21 G26 HFA Hw ltac:(lia) Hh64
                 ltac:(intros y Hy; apply MF0; lia) RNG FpF W2 Hng). }
    destruct MS2 as (R2 & MS2 & FR2).
    set (Mf := wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
    (* the record at Mf *)
    assert (ZH : shz0 s6a_segs Mf H 80).
    { apply (shz0_agree s6a_segs [(FA + 496, 8)] M Mf H 80); [| | exact Hshz].
      - unfold Mf. apply agree_out_wbytes; [apply agree_out_refl | lia | cbn; lia |].
        intros y Hy. cbn [in_franges]. cbn in Hy. lia.
      - intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        exact (client_not_shadow H 80 FA 640 y Ham AmF ltac:(lia) ltac:(lia) Hy). }
    assert (N10 : Z.of_nat (nshz H 80) = 10).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia. }
    rewrite N10, ShadowSym.shadow_of_div in FpHsh.
    (* head->done := -1 *)
    (* zlib 1.4 (as InflGzHdA10.hd_zpre): the record check reloads (S + 56) >> 3 from frame 504, which the 496 store
       leaves alone *)
    assert (C504' : cell s6a_segs Mf (FA + 504) 8 ((S + 56) / 2 ^ 3)).
    { unfold Mf. rewrite <- Z.shiftr_div_pow2 by lia.
      apply cell_write_other; [exact C504 | lia | lia | lia | rewrite length_Z_to_le_bytes'; lia
                              | rewrite length_Z_to_le_bytes'; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
    destruct (ihd_zh1 Mf R2 S FA ltac:(iaA_keepr; exact F9) C504' HFA
                ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact F31) HS HSa AmS Zs RNG FpF FpS FpSs H C48 ltac:(lia)
                Hhal Ham ZH ltac:(intros y Hy; unfold Mf; apply wbytes_grows, Hmap; lia) FpH FpHsh)
      as (R3 & MS3 & FR3).
    exists R3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
    split; [intros q Hq; rewrite (FR3 q Hq); apply FR2; eapply reg_in_sub; [| exact Hq]; reflexivity|].
    exact (lmemA_hrec v C RNG (mkW s c r1) hb g Mf 72 (Z_to_le_bytes 4 (-1)) HM1 HC Himg Ham
             ltac:(intros y Hy; unfold Mf; apply wbytes_grows, Hmap; exact Hy) ltac:(lia) ltac:(cbn; lia)
             ltac:(cbn [w_r]; lia)).
  Qed.

  (** the zlib cores' hd_pre as harm_postA: the record at gzh_set_done g (-1) *)
  Lemma hd_pre_posth : forall s c r r1 w' R M R' M' hb g,
    hctxA v RNG hb g -> hrepA6 M H hb g -> is_head (w_s w') = 0 ->
    ENTRYA v (mkW s c r) R M -> 0 <= ir_put r <= NO ->
    hd_pre v RNG (mkW s c r) w' R M (M1h r1 M) R' M' ->
    exists R'' M'' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R'' (zw pc') M'' s6a_rom)
      /\ harm_postA v (mkW s c r) hb g M (HRun tt (whd w' H, gzh_set_done g (-1))) R'' M'' pc'.
  Proof using C FP.
    intros s c r r1 w' R M R' M' hb g HC HR E0 HE Hput
      (MS & HM' & HX' & HF' & G24 & G26 & G19 & G30 & Hmd & Hput' & Hnx & SB & Ep & MF1).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & _).
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & _).
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    destruct (ia_head_entry v C RNG w' R' M' FP HM' HX' HF' G24 G26 G19 G30 Hmd Hput' Hnx) as (R2 & M2 & MS2 & HE2 & MF2).
    cbn [w_r] in Ep, MF1. rewrite Ep in MF2.
    set (Mf := wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))).
    assert (MFf : MFRAMEA v (ir_put r) (ir_put r) M Mf)
      by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]).
    assert (MF12 : MFRAMEA v (ir_put r) (ir_put r) (M1h r1 M) M2) by exact (MFRAMEA_trans v _ _ _ _ _ _ MF1 MF2).
    exists R2, M2, (pca_arm (is_mode (w_s w'))).
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
    cbn [harm_postA]. rewrite (InflHd2.whd_whd0 w' H E0), InflHd2.is_mode_whd, InflHd2.ir_put_whd.
    split; [reflexivity|]. split; [exact HE2|].
    split; [unfold whd; cbn [w_s]; apply same_blocksA_head; exact SB|].
    split.
    { rewrite Ep. cbn [w_r].
      apply (MFRAMEAH_trans v hb g g (ir_put r) (ir_put r) (ir_put r) M (M1h r1 M) M2);
        [| exact (MFRAMEAH_of v hb g _ _ _ _ MF12) | intros x Hx; exact Hx].
      unfold M1h. fold Mf.
      apply (mfah_rec v hb g (ir_put r) M Mf 72 (Z_to_le_bytes 4 (-1)) (MFRAMEAH_of v hb g _ _ _ _ MFf));
        [lia | cbn; lia | lia | lia]. }
    split; [unfold whd; cbn [w_s]; apply is_head_set|].
    split.
    { apply (hrepA6_mframeA v C RNG hb (gzh_set_done g (-1)) (ir_put r) (ir_put r) (M1h r1 M) M2
               (hctxA_done hb g (-1) HC)); [| lia | lia | exact MF12].
      unfold M1h. fold Mf.
      apply (hrepA6_done hb g Mf HC).
      exact (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) M Mf HC HR ltac:(lia) ltac:(lia) MFf). }
    exact (CLRSA_noclr hb g (gzh_set_done g (-1)) M2 (NOCLR_done g (-1))).
  Qed.
End PH.
End FXG.
