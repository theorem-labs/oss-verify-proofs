(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA13.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): the header crc kit for HEAD's gzip path and FLAGS / TIME / OS /
   EXLEN (CRC2 / CRC4): hbuf is the 4-byte hole [NF + 32, NF + 36) of the hbuf frame; a store into it keeps LMEMA
   (lmemA_hole, by InflMem6a.lmemA_agree) and MFRAMEA (mfA_hole); its shadow byte is 4 (hbuf_shz). The crc tables'
   shadow (                 1: the T-form arms take Ck6aStmt.ck_tabs_shz0 at entry) is kept by every store into the
   client objects or the callees' stack (ck_tabs_agreeA). The calls: crc32(0, Z_NULL, 0) by        's
   AUB21/Ck6aNullF.crc32_null_run6aF_ok (gz_crcnull_callA) and crc32(check, hbuf, n) by        's
                                    (gz_crc_callA), each with LMEMA across by InflA_StkA.lmemA_stk. U's twin is       's
   J6U/InflGzCrcB.gz_crc_call.
   zlib 1.4 (mmap-port           ): the calls' return address is in ra (x1), as the callee contracts
   (AUB21/Ck6aNullF.crc32_null_run6aF, Ck6aStmtF.crc32_run6aF) take it; the text had x22. *)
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
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Arr Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aNullF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** two / four single-byte cells make one read (J6U/InflGzLib's, on the ASan image) *)
Lemma rdn2_cellsA : forall mem a x0 x1, 0 <= a -> a + 2 <= 2 ^ 64 ->
  cell s6a_segs mem a 1 x0 -> cell s6a_segs mem (a + 1) 1 x1 ->
  rdn s6a_segs mem (zw a) 2 = Some (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1).
Proof.
  intros mem a x0 x1 Ha Hn H0 H1. unfold cell in *.
  change 2%nat with (1 + 1)%nat. apply rdn_app; [exact H0|].
  rewrite <- zw_add_nat. exact H1.
Qed.

Lemma rdn4_cellsA : forall mem a x0 x1 x2 x3, 0 <= a -> a + 4 <= 2 ^ 64 ->
  cell s6a_segs mem a 1 x0 -> cell s6a_segs mem (a + 1) 1 x1 -> cell s6a_segs mem (a + 2) 1 x2 ->
  cell s6a_segs mem (a + 3) 1 x3 ->
  rdn s6a_segs mem (zw a) 4 = Some (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1 ++ Z_to_le_bytes 1 x2 ++ Z_to_le_bytes 1 x3).
Proof.
  intros mem a x0 x1 x2 x3 Ha Hn H0 H1 H2 H3. unfold cell in *.
  change 4%nat with (1 + (1 + (1 + 1)))%nat. apply rdn_app; [exact H0|].
  rewrite <- zw_add_nat. apply rdn_app; [exact H1|].
  rewrite <- zw_add_nat, <- Z.add_assoc. apply rdn_app; [exact H2|].
  rewrite <- zw_add_nat, <- Z.add_assoc. exact H3.
Qed.

Section K.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** hbuf's hole *)
  Definition HOLEA : franges := [(NF + 32, 4)].

  (** no range LMEMA reads meets the hole *)
  Lemma ia_rd_hole : forall a n, ia_rd v a n -> disj_franges HOLEA a n.
  Proof using C.
    intros a n H x Hx Hin.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & Am_lf & Am_df & Am_or & _).
    pose proof (ia_nfr8 v C) as N8.
    unfold HOLEA in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. unfold IA_NFR in *.
    unfold ia_rd in H. destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - unfold ia_frd in H. lia.
    - lia.
    - lia.
    - destruct (ia_d_sI v C x ltac:(lia)) as (_ & _ & N1). unfold IA_NFR in N1. lia.
    - destruct (ia_d_sP v C x ltac:(lia)) as (_ & _ & N1). unfold IA_NFR in N1. lia.
    - destruct (ia_d_sW v C x ltac:(lia)) as (_ & _ & N1). unfold IA_NFR in N1. lia.
    - destruct H as (P & len & HinP & HL & -> & ->).
      pose proof (ia_shz_am v C P len HinP HL) as AmP.
      exact (no_shadow_inS NF 64 P len x Am_N AmP HL ltac:(lia) Hx).
    - destruct H as (-> & ->).
      apply (no_shadow_inS NF 64 NF 64 x Am_N Am_N ltac:(lia) ltac:(lia)). rewrite N8. exact Hx.
  Qed.

  (** a store into the hole keeps LMEMA *)
  Lemma lmemA_hole : forall (w : iw) (M : word -> option byte) (a : Z) (bs : list byte),
    LMEMA v w M -> NF + 32 <= a -> a + Z.of_nat (length bs) <= NF + 36 -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v w (wbytes M (zw a) bs).
  Proof using C.
    intros w M a bs HM H1 H2 Hput.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _).
    unfold IA_NFR in *.
    assert (AG : agree_out HOLEA M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros x Hx. unfold HOLEA. cbn [in_franges]. lia. }
    pose proof (la_map_N _ _ _ HM) as MN. unfold mapped, IA_NFR in MN.
    apply (lmemA_agree v w M _ HOLEA C HM AG ltac:(intros x Hx; apply wbytes_grows, Hx)).
    - apply (mem_inv_wbytes M a bs (la_inv _ _ _ HM)); [lia | lia |]. intros x Hx. apply MN. lia.
    - exact ia_rd_hole.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact AG | | exact Stk].
      intros y Hy Hin. unfold HOLEA in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS NF 64 CS IA_CSTK y Am_N Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
    - exact Hput.
  Qed.

  (** a change inside the hole is one of MFRAMEA's *)
  Lemma mfA_hole : forall p (M M' : word -> option byte), agree_out HOLEA M M' ->
    (forall x : word, M x <> None -> M' x <> None) -> MFRAMEA v p p M M'.
  Proof.
    intros p M M' AG GR. split; [lia|]. split; [exact GR|].
    intros x X1 X2 X3 X4 X5 X6 X7 X8. apply AG. unfold HOLEA. cbn [in_franges]. lia.
  Qed.

  (** hbuf's shadow: one byte, 4, for its 4 addressable bytes *)
  Lemma hbuf_shz : forall w M n, LMEMA v w M -> 1 <= n <= 4 -> shz s6a_segs M (NF + 32) n.
  Proof using C.
    intros w M n HM Hn.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & Hb & _).
    assert (E1 : Z.shiftr (NF + 32) 3 = Z.shiftr NF 3 + 4)
      by (rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (E2 : Z.shiftr (NF + 32 + n - 1) 3 = Z.shiftr NF 3 + 4)
      by (rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (EN : nshz (NF + 32) n = 1%nat).
    { unfold nshz. rewrite E1, E2. replace (Z.shiftr NF 3 + 4 - (Z.shiftr NF 3 + 4) + 1) with 1 by lia. reflexivity. }
    exists 4. split.
    - right. split; [lia|]. Z.div_mod_to_equations. lia.
    - unfold shz_bytes. rewrite EN. cbn [Nat.pred repeat app].
      unfold Arr.u8ro, Mem.bytes_at in *. destruct Hb as (B0 & B1 & B2).
      unfold shadow_of in *. rewrite E1.
      assert (L8 : length ia_hbuf_sh = 8%nat) by reflexivity. rewrite L8 in B1.
      split; [lia|]. split; [cbn [length Z.of_nat Pos.of_succ_nat] in *; lia|].
      intros i Hi. cbn [length] in Hi. assert (Ei : i = 0%nat) by lia. subst i.
      specialize (B2 4%nat ltac:(cbn; lia)).
      replace (Z.shiftr NF 3 + 4 + SHB + Z.of_nat 0) with (Z.shiftr NF 3 + SHB + Z.of_nat 4) by (cbn [Z.of_nat]; lia).
      rewrite B2. reflexivity.
  Qed.

  (** the crc tables' shadow is kept by a change to the client objects and the callees' stack *)
  Lemma ck_tabs_agreeA : forall (M M' : word -> option byte) (F : franges),
    (forall x, in_franges F x -> (FA <= x < sp) \/ (NF <= x < NF + 64) \/ (ZP <= x < ZP + 112) \/ (S <= x < S + 7176)
                                \/ in_franges (StackA.stk_out CSP IA_CSTK) x) ->
    agree_out F M M' -> ck_tabs_shz0 M -> ck_tabs_shz0 M'.
  Proof using C.
    intros M M' F HF HA (T1 & T2 & T3).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    assert (D : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
                disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H0 H1 H2 y Hy Hin. apply HF in Hin.
      pose proof (sh_img_below P len H0 H1 H2) as (B1 & B2).
      assert (AmP : amem_rng P len) by (unfold amem_rng, SHB; lia).
      assert (Mono : shadow_of HIGHMEM_LO <= shadow_of CS).
      { unfold shadow_of, HIGHMEM_LO, IA_CSTK in *. rewrite !Z.shiftr_div_pow2 by lia. apply Z.add_le_mono_r.
        apply Z.div_le_mono; lia. }
      destruct Hin as [Hin|[Hin|[Hin|[Hin|Hin]]]].
      - exact (no_shadow_inS FA (sp - FA) P len y AmFr AmP H1 ltac:(lia) Hy).
      - exact (no_shadow_inS NF 64 P len y Am_N AmP H1 Hin Hy).
      - exact (no_shadow_inS ZP 112 P len y Am_Z AmP H1 Hin Hy).
      - exact (no_shadow_inS S 7176 P len y Am_S AmP H1 Hin Hy).
      - unfold StackA.stk_out in Hin. cbn [in_franges] in Hin. unfold IA_CSTK, HIGHMEM_LO in *.
        destruct Hin as [Hin|[Hin|[]]]; lia. }
    split; [|split].
    - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
  Qed.

  (** one store into a client object keeps the crc tables' shadow *)
  Lemma ck_tabs_w : forall (M : word -> option byte) (a : Z) (bs : list byte), ck_tabs_shz0 M ->
    0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (forall x, a <= x < a + Z.of_nat (length bs) ->
       (FA <= x < sp) \/ (NF <= x < NF + 64) \/ (ZP <= x < ZP + 112) \/ (S <= x < S + 7176)) ->
    ck_tabs_shz0 (wbytes M (zw a) bs).
  Proof using C.
    intros M a bs T H0 H1 Hin.
    apply (ck_tabs_agreeA M _ [(a, Z.of_nat (length bs))]); [| | exact T].
    - intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]].
      destruct (Hin x Hx) as [E|[E|[E|E]]]; [left | right; left | right; right; left | right; right; right; left];
        exact E.
    - apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros x Hx. cbn [in_franges]. lia.
  Qed.

  (** crc32(0, Z_NULL, 0) = 0 from a state at f_crc32 with ra and sp = CSP *)
  Lemma gz_crcnull_callA : forall (w : iw) (R1 : bvmap 5 word) (M : word -> option byte) (ret : Z),
    LMEMA v w M -> 0 <= ir_put (w_r w) <= NO -> ret_ok (zw ret) ->
    getr R1 1 = zw ret -> getr R1 2 = zw CSP -> getr R1 11 = zw 0 ->
    exists R2 M3,
      mstepsF s6a_segs RNG (mkst R1 (zw AddrA.f_crc32) M s6a_rom) (mkst R2 (zw ret) M3 s6a_rom)
      /\ getr R2 10 = zw 0 /\ getr R2 2 = zw CSP
      /\ (forall q : reg, reg_in q ck_clob6a = false -> getr R2 q = getr R1 q)
      /\ LMEMA v w M3 /\ (forall p, MFRAMEA v p p M M3)
      /\ (ck_tabs_shz0 M -> ck_tabs_shz0 M3).
  Proof using C FP.
    intros w R1 M ret HM Hput Hret G1 G2 G11.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    destruct (Ck6aNullF.crc32_null_run6aF_ok RNG M R1 CSP (zw ret)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold CRC_FR6A, IA_CSTK in *; lia)
                (la_inv _ _ _ HM)
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M CSP 18 Hm8 H16 ltac:(lia) Stk)))
                Hret G1 G2 G11
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia
                                      | unfold CRC_FR6A, IA_CSTK in *; lia]))
      as (R2 & M3 & MS & A10 & A2 & FR & AG & GR & INV & STK).
    exists R2, M3. split; [exact MS|]. split; [exact A10|]. split; [exact A2|]. split; [exact FR|].
    split; [exact (lmemA_stk v w M M3 18 C HM ltac:(lia) AG GR INV STK Hput)|].
    split; [intros p; exact (mfA_stk v C p M M3 18 ltac:(lia) AG GR)|].
    intros T. apply (ck_tabs_agreeA M M3 (StackA.stk_out CSP CRC_FR6A)); [| exact AG | exact T].
    intros x Hx. right; right; right; right.
    exact (stkk_out_sub CSP 18 x Hm8 H16 ltac:(lia) Hx).
  Qed.

  (** crc32(ck, hbuf, n) over the bytes d at the hole, from a state at f_crc32 with ra, sp = CSP, a0 = ck,
      a1 = NF + 32, a2 = n *)
  Lemma gz_crc_callA : forall (w : iw) (R1 : bvmap 5 word) (M : word -> option byte) (d : list byte) (ret ck : Z),
    ck_tabs_shz0 M -> LMEMA v w M -> 0 <= ir_put (w_r w) <= NO -> ret_ok (zw ret) ->
    0 <= ck < 2 ^ 64 -> (1 <= length d <= 4)%nat ->
    rdn s6a_segs M (zw (NF + 32)) (length d) = Some d ->
    getr R1 1 = zw ret -> getr R1 2 = zw CSP -> getr R1 10 = zw ck -> getr R1 11 = zw (NF + 32) ->
    getr R1 12 = zw (Z.of_nat (length d)) ->
    exists R2 M3,
      mstepsF s6a_segs RNG (mkst R1 (zw AddrA.f_crc32) M s6a_rom) (mkst R2 (zw ret) M3 s6a_rom)
      /\ getr R2 10 = zw (icrc32_upd ck (map (fun b : byte => bv_unsigned b) d)) /\ getr R2 2 = zw CSP
      /\ (forall q : reg, reg_in q ck_clob6a = false -> getr R2 q = getr R1 q)
      /\ LMEMA v w M3 /\ (forall p, MFRAMEA v p p M M3) /\ ck_tabs_shz0 M3.
  Proof using C FP.
    intros w R1 M d ret ck T HM Hput Hret Hck Hlen Hrdn G1 G2 G10 G11 G12.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_d_NC v C) as DNC.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    unfold IA_NFR in *.
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    assert (RIs : rng RNG IMGSH6A_RLO IMGSH6A_RLEN).
    { pose proof (fa_shimg v RNG FP) as K. unfold nshz in K. rewrite Z2Nat.id in K by (compute; discriminate).
      unfold shadow_of, SHB in K. unfold IMGSH6A_RLO, IMGSH6A_RLEN. exact K. }
    assert (Hn : 1 <= Z.of_nat (length d) <= 4) by lia.
    assert (Esh : shadow_of (NF + 32) = NF / 2 ^ 3 + 2147450880 + 4).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
    assert (Ens : Z.of_nat (nshz (NF + 32) (Z.of_nat (length d))) = 1).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia. }
    destruct (Ck6aProofF.crc32_run6aF_ok RNG M R1 ck (NF + 32) d CSP (zw ret) Hrdn Hck ltac:(lia) ltac:(lia)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold CRC_FR6A, IA_CSTK in *; lia)
                ltac:(unfold amem_rng in Am_N |- *; lia)
                ltac:(unfold CRC_FR6A, IA_CSTK in *; lia)
                (la_inv _ _ _ HM) (proj1 (la_rt _ _ _ HM)) T
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M CSP 18 Hm8 H16 ltac:(lia) Stk)))
                ltac:(intros _; exact (hbuf_shz w M _ HM Hn))
                Hret G1 G2 G10 G11 G12 Rimg RIs
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia
                                      | unfold CRC_FR6A, IA_CSTK in *; lia])
                ltac:(eapply rng_sub; [exact Rnf | lia | lia])
                ltac:(intros _; rewrite Esh, Ens; eapply rng_sub; [exact Rns | lia | lia]))
      as (R2 & M3 & MS & A10 & A2 & FR & AG & GR & INV & STK).
    exists R2, M3. split; [exact MS|]. split; [exact A10|]. split; [exact A2|]. split; [exact FR|].
    split; [exact (lmemA_stk v w M M3 18 C HM ltac:(lia) AG GR INV STK Hput)|].
    split; [intros p; exact (mfA_stk v C p M M3 18 ltac:(lia) AG GR)|].
    apply (ck_tabs_agreeA M M3 (StackA.stk_out CSP CRC_FR6A)); [| exact AG | exact T].
    intros x Hx. right; right; right; right.
    exact (stkk_out_sub CSP 18 x Hm8 H16 ltac:(lia) Hx).
  Qed.
End K.
End FXG.
