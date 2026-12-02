(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (H3, inflate() on ASan, HCRC with the header record,           ): harm_HCRC_simA : InflHdSA.harm_stmtA HCRC,
   the twin of           's                 The record H = ca_hd v <> 0 changes only on the two ARun paths: head->hcrc
   := (flags >> 9) & 1 (H + 68) and head->done := 1 (H + 72) (InflGzHcrcA2.ihc_tailh), the model's hcrc_g
   (J6U/InflHdHcrcM). The BAD and leave paths store nothing in it. Here:
   - ia_rd_hrec / lmemA_hrec: the two cells are apart from every range LMEMA reads (hctxA, client_not_shadow), so LMEMA
     survives the stores;
   - hrepA6_hcst: hrepA6 at hcrc_g after them; hctxA_hcrc: hctxA does not see the two scalar fields;
   - mfah_rec: a store inside the record is one of MFRAMEAH's.
   r3 (       , COMMENT): hcrc_coreAh takes LMEMAN (frame 496 stale), as hcrc_coreA does. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_ClR11a.
(* zlib 1.4 (                  ): hcA_land_mod32 now lives in       's InflGzLibA; HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflGzHcrc3 InflHdS InflHdHcrcM.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*                     lia with the context's disjunctions cleared first (plain lia as the fallback) *)
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HR.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Abbreviation H := (ca_hd v).

  (** the struct's bytes are apart from every range LMEMA reads *)
  Lemma ia_rd_hrec : forall hb g, hctxA v RNG hb g -> AddrA.img_hi <= H -> amem_rng H 80 ->
    forall a n, ia_rd v a n -> disj_franges [(H, 80)] a n.
  Proof using C.
    intros hb g HC Himg Ham a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct HC as (HD & _).
    destruct (HD x ltac:(left; lia)) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10).
    idtac.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    unfold ia_rd in Hrd.
    destruct Hrd as [R1|[R1|[R1|[R1|[R1|[R1|[R1|[R1|R1]]]]]]]].
    - lia.
    - apply N1. unfold ia_frd in R1. lia.
    - apply N5. lia.
    - apply N4. lia.
    - apply N6. lia.
    - apply N7. lia.
    - apply N8. lia.
    - destruct R1 as (P & len & HinP & HL & -> & ->).
      exact (client_not_shadow P len H 80 x (ia_shz_am v C P len HinP HL) Ham HL ltac:(lia) Hx).
    - destruct R1 as [-> ->].
      exact (client_not_shadow NF IA_NFR H 80 x Am_N Ham ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  (** a store inside the struct keeps LMEMA *)
  Lemma lmemA_hrec : forall (w : iw) hb g (M : word -> option byte) (o : Z) (bs : list byte),
    LMEMA v w M -> hctxA v RNG hb g -> AddrA.img_hi <= H -> amem_rng H 80 -> mapped M H 80 -> 0 <= o -> o + Z.of_nat (length bs) <= 80 ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v w (wbytes M (zw (H + o)) bs).
  Proof using C.
    intros w hb g M o bs HM HC Himg Ham Hmap Ho Hb Hput.
    pose proof Ham as Ham0. unfold amem_rng, SHB, HIGHMEM_LO in Ham0.
    pose proof (ia_am v C) as (Am_C & _).
    assert (HA : agree_out [(H, 80)] M (wbytes M (zw (H + o)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros y Hy. cbn [in_franges]. lia. }
    apply (lmemA_agree v w M _ [(H, 80)] C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| exact (ia_rd_hrec hb g HC Himg Ham)
                                                                                  | | exact Hput].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | lia |].
      intros y Hy. apply Hmap. lia.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow CS IA_CSTK H 80 y Am_C Ham ltac:(unfold IA_CSTK; lia) Hin Hy).
  Qed.

  (** the header's two scalar fields are not in hctxA *)
  Lemma hctxA_hcrc : forall hb g b d, hctxA v RNG hb g -> hctxA v RNG hb (gzh_set_done (gzh_set_hcrc g b) d).
  Proof using. intros hb g b d HC. destruct g. exact HC. Qed.

  (** a store inside the struct is one of MFRAMEAH's *)
  Lemma mfah_rec : forall hb g p (M0 M : word -> option byte) (o : Z) (bs : list byte),
    MFRAMEAH v hb g p p M0 M -> 0 <= o -> o + Z.of_nat (length bs) <= 80 -> 0 <= H -> H + 80 <= 2 ^ 64 ->
    MFRAMEAH v hb g p p M0 (wbytes M (zw (H + o)) bs).
  Proof using.
    intros hb g p M0 M o bs (Hp & HG & HE) Ho Hb HH0 HH1.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7 A8 A9. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7 A8 A9) | lia | lia |].
    intros Hx. apply A8. left. lia.
  Qed.

  (** the record after head->hcrc := b and head->done := 1 *)
  Lemma hrepA6_hcst : forall hb g (M : word -> option byte) (b : Z),
    hctxA v RNG hb g -> hrepA6 M H hb g -> 0 <= b < 2 ->
    hrepA6 (wbytes (wbytes M (zw (H + 68)) (Z_to_le_bytes 4 b)) (zw (H + 72)) (Z_to_le_bytes 4 1)) H hb
           (gzh_set_done (gzh_set_hcrc g b) 1).
  Proof using.
    intros hb g M b HC HR Hb.
    destruct HC as (_ & Sx & Sn & Sc & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_done gzh_set_hcrc] in *.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done] in *.
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    set (M' := wbytes (wbytes M (zw (H + 68)) (Z_to_le_bytes 4 b)) (zw (H + 72)) (Z_to_le_bytes 4 1)).
    assert (HA : agree_out [(H + 68, 8)] M M').
    { unfold M'. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (Hg : forall x, M x <> None -> M' x <> None) by (intros x Hx; unfold M'; apply wbytes_grows, wbytes_grows, Hx).
    assert (DS : forall a n, H <= a -> a + n <= H + 68 -> disj_franges [(H + 68, 8)] a n).
    { intros a n A1 A2 x Hx Hin. cbn [in_franges] in Hin. lia. }
    assert (DB : forall p o, sep H 80 (match o with Some l => p | None => H end)
                                      (match o with Some l => zlength l | None => 0 end) ->
                 forall x, in_franges [(H + 68, 8)] x -> ~ obuf_inA p o x).
    { intros p [l|] Hs x Hx Hin; cbn [in_franges obuf_inA] in *; [unfold sep in Hs; lia | exact Hin]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(H + 68, 8)] M M' H 80 HA); [| exact Hshz].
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
    split.
    { unfold M'. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia
                                         | rewrite length_Z_to_le_bytes'; cbn; lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    split; [unfold M'; apply cell_write_same; [lia | cbn; lia]|].
    cbn [gzh_set_done gzh_set_hcrc gzh_hcrc gzh_done gzh_extra gzh_name gzh_comment].
    repeat match goal with |- (_ <= _ < _) /\ _ => split; [first [assumption | lia]|] end.
    (* r2 (InflHdSA r2): the two cells are client bytes, so off every buffer's shadow *)
    assert (FC : forall y, in_franges [(H + 68, 8)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists H, 80. cbn [in_franges] in Hy. split; [exact Ham | lia]. }
    split; [| split].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | exact (DB _ _ Sx) | exact (obuf_shA0_client _ M _ _ Bx FC)].
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | exact (DB _ _ Sn) | exact (obuf_shA0_client _ M _ _ Bn FC)].
    - eapply obufA_agree; [exact Bc | exact HA | exact Hg | exact (DB _ _ Sc) | exact (obuf_shA0_client _ M _ _ Bc FC)].
  Qed.

  (** two ranges apart when no point of one lies in the other *)
  Lemma hc_apart : forall a n b e, 0 < n -> b < e -> (forall x, a <= x < a + n -> ~ (b <= x < e)) ->
    a + n <= b \/ e <= a.
  Proof using.
    intros a n b e Hn Hbe Hx. destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
    destruct (Z_le_gt_dec e a) as [L'|L']; [right; exact L'|]. exfalso. apply (Hx (Z.max a b)); lia.
  Qed.

  (** the stored bit: bit 9 of the 32-bit flags *)
  Lemma hcbit : forall x, (x mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9 = Z.land (Z.shiftr x 9) 1.
  Proof using.
    intros x. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
    rewrite (Z.mod_mod_divide x (2 ^ 32) (2 ^ 10)) by (exists (2 ^ 22); reflexivity).
    change (2 ^ 1) with 2. Z.div_mod_to_equations. lia.
  Qed.

  Hypothesis FP : IAFP v RNG.

  (** the tail with the record, from +0x2cf4 to TYPE's arm: head->hcrc, head->done, then hcrc_crcR *)
  Lemma hcrc_tailRh : forall (s : inflate_state) (c : icall) (r0 r : iregs) (R : bvmap 5 word)
                             (M : word -> option byte) hb g,
    H <> 0 -> hctxA v RNG hb g -> hrepA6 M H hb g ->
    LMEMA v (mkW s c r0) M -> LXA v (mkW s c r0) -> RGA v (mkW s c r) -> is_mode s = HCRC ->
    ir_put r = ir_put r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_in r = ir_in r0 ->
    LFIXA v R -> LVARSA v (mkW s c r) R -> cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    getr R 23 = zw (ZP + 96) ->
    getr R 12 = zw (is_flags s mod 2 ^ 32) ->
    0 <= ir_put r <= NO -> 0 <= ir_next r <= NI ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw ihc_T2) M s6a_rom) (mkst R' (zw (pca_arm TYPE)) M' s6a_rom)
      /\ ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r) R' M'
      /\ MFRAMEAH v hb g (ir_put r0) (ir_put r) M M'
      /\ hrepA6 M' H hb (InflHdHcrcM.hcrc_g s g).
  Proof using C FP.
    intros s c r0 r R M hb g HH0 HC HR HM HX RG Hm Ep Eo Er Ei HF HV H1 H27 H12 Hput Hnx.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & _).
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    pose proof HC as (HD & _ & _ & _ & _ & _ & _ & _ & _ & _ & RH & RHs & _).
    assert (DHF : H + 80 <= FA \/ FA + 640 <= H).
    { pose proof (hc_apart H 80 FA sp ltac:(lia) ltac:(lia)
                    (fun x Hx => proj1 (HD x ltac:(left; lia)))) as X. lia. }
    assert (DHS : H + 80 <= S \/ S + 7176 <= H).
    { exact (hc_apart H 80 S (S + 7176) ltac:(lia) ltac:(lia)
               (fun x Hx => proj1 (proj2 (proj2 (proj2 (HD x ltac:(left; lia))))))). }
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia) Hhal ltac:(lia) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    (* ---- zlib 1.4 (as InflGzHcrcA4.hcrc_tailR): &head's shadow (frame 504), s6 := left, the two record stores,
       `jal crc32`; frame 496 := next moved into hcrc_crcR ---- *)
    pose proof (isl_head _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as C48. cbn [iset_head is_head w_s] in C48.
    assert (C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact H1).
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    assert (WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (WH68 : forall y : word, H + 68 <= bv_unsigned y < H + 76 -> M y <> None) by (intros y Hy; apply Hmap; lia).
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hfl32 : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (HH0' : 0 < H) by lia.
    pose proof (ihc_tailh M R FA S ZP) as W. iaA_feed W.
    specialize (W (ir_left r) (is_flags s mod 2 ^ 32) H). iaA_feed W.
    destruct W as (R2 & MS2 & B1 & B10 & B11 & B12 & B21 & Fr2).
    set (hc := (is_flags s mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9) in *.
    assert (Hhc : 0 <= hc < 2) by (unfold hc; Z.div_mod_to_equations; lia).
    (* ---- LMEMA (at r0) and the record across the two stores ---- *)
    pose proof (lmemA_hrec (mkW s c r0) hb g M 68 (Z_to_le_bytes 4 hc) HM HC Himg Ham Hmap ltac:(lia)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia) ltac:(cbn [w_r]; lia)) as HM2a.
    pose proof (lmemA_hrec (mkW s c r0) hb g _ 72 (Z_to_le_bytes 4 1) HM2a HC Himg Ham
                  ltac:(intros y Hy; apply wbytes_grows, Hmap, Hy) ltac:(lia)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia) ltac:(cbn [w_r]; lia)) as HM1.
    pose proof (hrepA6_hcst hb g M hc HC HR Hhc) as HR1.
    replace (gzh_set_done (gzh_set_hcrc g hc) 1) with (InflHdHcrcM.hcrc_g s g) in HR1
      by (unfold InflHdHcrcM.hcrc_g, hc; rewrite hcbit; reflexivity).
    (* ---- crc32 and the rest (hcrc_crcR, zlib 1.4) ---- *)
    destruct (hcrc_crcR v C RNG FP s c r0 r R R2 _ HM1 HX RG Hm Ep Eo Er Ei HF HV H27
                ltac:(intros q Hq; apply Fr2; eapply reg_in_sub; [| exact Hq]; reflexivity) B1 B11 B21 Hput Hnx)
      as (R5 & M5 & MS5 & HE5 & MF5).
    exists R5, M5. split; [eapply mstepsF_trans; [exact MS2 | exact MS5]|].
    split; [exact HE5|].
    split.
    - rewrite <- Ep.
      apply (MFRAMEAH_trans v hb g (InflHdHcrcM.hcrc_g s g) _ (ir_put r) _ _
               (wbytes (wbytes M (zw (H + 68)) (Z_to_le_bytes 4 hc)) (zw (H + 72)) (Z_to_le_bytes 4 1)));
        [| exact (MFRAMEAH_of v hb _ _ _ _ _ MF5) | intros x Hx; destruct g; exact Hx].
      apply (mfah_rec hb g _ M); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia | lia | lia].
      apply (mfah_rec hb g _ M); [exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_refl v (ir_put r) M)) | lia
                                 | rewrite length_Z_to_le_bytes'; cbn; lia | lia | lia].
    - exact (hrepA6_mframeA v C RNG hb _ (ir_put r) (ir_put r) _ M5 (hctxA_hcrc hb g _ _ HC) HR1 ltac:(lia) ltac:(lia) MF5).
  Qed.

  Lemma hc_whd0 : forall w h, is_head (w_s w) = 0 -> whd (whd w h) 0 = w.
  Proof using. intros [[] c r] h E; cbn in E |- *; subst; reflexivity. Qed.

  Lemma hc_noclr : forall g g', gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g ->
    gzh_comment g' = gzh_comment g -> InflHdS.NOCLR g g'.
  Proof using. intros g g' E1 E2 E3. split; [| split]; intros X; congruence. Qed.

  (** HCRC's code from its entry with the record H <> 0 (the seam as hcrc_coreA's) *)
  Lemma hcrc_coreAh : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte)
                             hb g,
    H <> 0 -> hctxA v RNG hb g -> hrepA6 M H hb g -> is_mode s = HCRC ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    RGA v (mkW s c r) -> 0 <= is_check s < 2 ^ 64 -> is_head s = 0 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm HCRC)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ harm_postA v (mkW s c r) hb g M (harm_HCRC (mkW (iset_head s H) c r, g)) R' M' pc'.
  Proof using C FP.
    intros s c r R M hb g HH0 HC HR Hm HMN HX HF HV H1 RG Hck Hhd0.
    (* r3 (       , COMMENT): frame 496 may be stale; run on LMEMA at r0 = irset_next r n0. The model facts read
       (RGA, the check's range, head = 0) in place of pinvc, which COMMENT's fall-through does not have *)
    pose proof HMN as (n0 & HM). cbn [wset_r w_r] in HM.
    set (r0 := irset_next r n0) in HM.
    assert (HX0 : LXA v (mkW s c r0)) by exact HX.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_flags s)); [exact CF|].
      change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    assert (Hfl : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    pose proof (hcA_land_mod32 (is_flags s) 512 ltac:(lia)) as EF.
    pose proof (ia_fs v _ _ 344 _ HM ltac:(unfold ia_fslots; ia_inl)) as C360.
    replace (pca_arm HCRC) with ihc_A by (vm_compute; reflexivity).
    assert (NC : forall g', gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g -> gzh_comment g' = gzh_comment g ->
                 forall M', CLRSA hb g g' M') by (intros g' E1 E2 E3 M'; apply CLRSA_noclr, hc_noclr; assumption).
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [Hf0|Hf1].
    { (* ======== FHCRC clear ======== *)
      rewrite (InflHdHcrcM.harm_HCRC_skip_h s c r g H HH0 Hf0).
      destruct (ihc_nofl M R FA S ZP (is_flags s mod 2 ^ 32) F9 F29 F25 HFA HS HZ Hfl Zs CF32
                  C360 RNG FpF FpS FpSs ltac:(rewrite EF; exact Hf0))
        as (R1 & MS1 & B12 & B27 & Fr1).
      destruct (hcrc_tailRh s c r0 r R1 M hb g HH0 HC HR HM HX0 RG Hm eq_refl eq_refl eq_refl eq_refl
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  H1 B27 B12 Rput ltac:(lia))
        as (R2 & M2 & MS2 & HE2 & MF2 & HR2).
      exists R2, M2, (pca_arm TYPE). split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact MF2|]. split; [apply is_head_set|]. split; [exact HR2|].
      apply NC; destruct g; reflexivity. }
    (* ======== FHCRC set: NEEDBITS(16) ======== *)
    destruct (hcrc_nb v C RNG FP s c r R M (is_flags s mod 2 ^ 32) HMN HF HV RG CF32 Hfl ltac:(rewrite EF; exact Hf1))
      as (R1 & r1 & [(EN & MS1 & HE1) | (EN & MS1 & LR1)] & Ep & Eo & Er & Ei & El).
    2: { (* the input ran out *)
      rewrite (InflHdHcrcM.harm_HCRC_leave_h s c r g H _ Hf1 EN).
      exists R1, M, pca_leave. split; [exact MS1|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). split; [reflexivity|].
      split.
      { unfold loop_postA.
        split; [apply LMEMANS_of; exists n0; exact (lmemA_rset v (mkW s c r0) (irset_next r1 n0) M HM eq_refl
                                             ltac:(cbn [ir_put irset_next]; exact Ep) ltac:(cbn [ir_out irset_next]; exact Eo)
                                             ltac:(cbn [ir_ret irset_next]; exact Er))|].
        split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
        split; [apply sbA_refl | exact LR1]. }
      split; [unfold whd; cbn [w_r]; rewrite Ep; exact (MFRAMEAH_of v hb g _ _ _ _ (mfA_refl v _ M))|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|]. split; [exact HR|].
      apply NC; reflexivity. }
    pose proof HE1 as (HF1 & G21 & G24 & G26 & G19 & G30 & G12 & G27 & RG1 & Hb16).
    pose proof HF1 as (F2a & F8a & F9a & F18a & F25a & F23a & F20a & F7a & F22a & F28a & F29a & F31a & F3a & F4a & F10a).
    cbn [w_r] in G21, G24, G26, G19, G30, Hb16.
    pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & Rlf1 & Rput1 & Rin1).
    cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1, Rlf1, Rput1, Rin1.
    assert (Hh1 : 0 <= ir_hold r1 < 2 ^ 64).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)). lia. }
    pose proof (cell_lo M (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    set (r2 := irset_bits (irset_hold r1 0) 0).
    assert (RG2 : RGA v (mkW s c r2)).
    { unfold r2, RGA. cbn [w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Rin1))))))); cbn; lia. }
    assert (OKpost : forall R2 M2,
               ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2) R2 M2 ->
               MFRAMEAH v hb g (ir_put r) (ir_put r2) M M2 -> hrepA6 M2 H hb (InflHdHcrcM.hcrc_g s g) ->
               harm_postA v (mkW s c r) hb g M
                 (HRun tt (whd (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2) H,
                           InflHdHcrcM.hcrc_g s g)) R2 M2 (pca_arm TYPE)).
    { intros R2 M2 HE2 MF2 HR2. cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact MF2|]. split; [apply is_head_set|]. split; [exact HR2|].
      apply NC; destruct g; reflexivity. }
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0|W1];
      [| destruct (Z.eq_dec (ir_hold r1) (Z.land (is_check s) 65535)) as [K0|K1]].
    - (* wrap & 4 clear: no compare *)
      rewrite (InflHdHcrcM.harm_HCRC_ok_h s c r g H HH0 r1 Hf1 EN (or_introl W0)). fold r2.
      destruct (ihc_chk_off M R1 FA S (ir_hold r1) (is_wrap s) F9a F25a G26 HFA HS Hh1
                  ltac:(lia) Zs C400 CW RNG FpF FpS FpSs W0)
        as (R2 & MS2 & B26 & B19 & Fr2).
      (*                     the same call in three sentences (same arguments, same order), lias with disjunctions cleared *)
      pose proof (hcrc_tailRh s c r0 r2 R2 M hb g HH0 HC HR HM HX0 RG2 Hm Ep Eo Er Ei
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
                        iaA_keepr; repeat split; assumption)) as TLh.
      specialize (TLh H1 ltac:(iaA_keepr; exact G27) ltac:(iaA_keepr; exact G12)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_nd)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_nd)).
      destruct TLh as (R3 & M3 & MS3 & HE3 & MF3 & HR3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      apply OKpost; [exact HE3 | exact MF3 | exact HR3].
    - (* wrap & 4 set, hold = check & 0xffff *)
      rewrite (InflHdHcrcM.harm_HCRC_ok_h s c r g H HH0 r1 Hf1 EN (or_intror K0)). fold r2.
      pose proof (cell_lo M (S + 40) 8 2 _ (isl_check _ _ _ _ _ _ _ Sc) ltac:(lia)) as CK.
      cbn [iset_head is_check] in CK. change (8 * Z.of_nat 2) with 16 in CK.
      assert (EK : Z.land (is_check s) 65535 = is_check s mod 2 ^ 16).
      { change 65535 with (Z.ones 16). apply Z.land_ones. lia. }
      rewrite EK in K0.
      pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
      destruct (ihc_chk_eq M R1 FA S (ir_hold r1) (is_wrap s) F9a F25a G26 HFA HS Hh1
                  ltac:(lia) Zs C400 CW RNG FpF FpS FpSs (is_check s mod 2 ^ 16) ltac:(apply Z.mod_pos_bound; lia)
                  C416 CK W1 K0)
        as (R2 & MS2 & B26 & B19 & Fr2).
      (*                     the same call in three sentences (same arguments, same order), lias with disjunctions cleared *)
      pose proof (hcrc_tailRh s c r0 r2 R2 M hb g HH0 HC HR HM HX0 RG2 Hm Ep Eo Er Ei
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
                        iaA_keepr; repeat split; assumption)) as TLh.
      specialize (TLh H1 ltac:(iaA_keepr; exact G27) ltac:(iaA_keepr; exact G12)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_nd)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_nd)).
      destruct TLh as (R3 & M3 & MS3 & HE3 & MF3 & HR3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      apply OKpost; [exact HE3 | exact MF3 | exact HR3].
    - (* the mismatch: BAD, the record untouched *)
      rewrite (InflHdHcrcM.harm_HCRC_bad_h s c r g H r1 Hf1 EN W1 K1).
      destruct (hcrc_badR v C RNG FP (is_flags s mod 2 ^ 32) s c r0 r1 R1 M HM HX0 Hm Hck HE1 Ep Eo Er Ei W1 K1)
        as (R2 & M2 & MS2 & HE2 & MF2).
      exists R2, M2, (pca_arm BAD).
      split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact (MFRAMEAH_of v hb g _ _ _ _ MF2)|]. split; [apply is_head_set|].
      split; [exact (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r1) M M2 HC HR ltac:(lia) ltac:(lia) MF2)|].
      apply NC; reflexivity.
  Qed.
End HR.

Lemma dispatch_h_HCRC : forall flush s c r g H, is_mode s = HCRC ->
  dispatch_h ivar_16 flush (whd (mkW s c r) H, g) = harm_HCRC (mkW (iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with HCRC by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

(** HCRC's arm with the gz_header record (InflHdSA.harm_stmtA) *)
Theorem harm_HCRC_simA : harm_stmtA HCRC.
Proof.
  intros v RNG w R M hb g C FP HH0 HC Hm HE HP HR. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_HCRC (ca_flush v) s c r g (ca_hd v) Hm).
  destruct HE as (HM & HX & (HF & HV & _ & _) & _ & H1).
  (* zlib 1.4 (driver world): next past the pad is pinvc's own bound (InflArmN6a.NPA_of_pinvc) *)
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ HP) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. InflArmLib6.open_pinv HP.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  exact (hcrc_coreAh v C RNG FP s c r R M hb g HH0 HC HR Hm (LMEMAN_of v _ M HM) HX HF HV H1 RG
           (InflGzHcrc3.hc_sr_check s SR) Hhd0).
Qed.
End FXG.
