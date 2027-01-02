(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzLibA.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* mmap-port            (zlib 1.4, the J6A header family): byte copies of generic lemmas the header arms use, so
   that a family text needs neither InflA_LvR1a / InflA_LvR2a / InflA_LvR5a (whose imports InflA_Lv1a / InflA_En1a
   are red or slow at 1.4) nor InflGzHcrcA4 for a helper: InflGzHcrcA4's hcA_land_mod32, mfa0_stk and cell_lo,
   InflA_LvR5a's amem_rng_sub and sh_rng_sub, InflA_LvR2a's icset_adler_fieldsA, InflA_LvR1a's ia_rd_z_Z and
   lmemA_zw, InflA_LvR6a's sh_img_below, InflGzHdA12's mfA_stk, InflGzHdA13's ck_tabs_agreeA and ck_tabs_w. Same
   statements and proofs; the cut follows       's InflA_LlLib. *)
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
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)

(** the binary reads flags as a 32-bit word (`lwu`) (InflGzHcrcA4) *)
Lemma hcA_land_mod32 : forall a m, 0 <= m < 2 ^ 32 -> Z.land (a mod 2 ^ 32) m = Z.land a m.
Proof.
  intros a m Hm. rewrite <- (Z.land_ones a 32) by lia.
  rewrite <- Z.land_assoc, (Z.land_comm (Z.ones 32) m), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** (InflA_LvR2a) *)
Lemma icset_adler_fieldsA : forall c m,
  ic_next_in (icset_adler c m) = ic_next_in c /\ ic_avail_in (icset_adler c m) = ic_avail_in c
  /\ ic_next_out (icset_adler c m) = ic_next_out c /\ ic_avail_out (icset_adler c m) = ic_avail_out c
  /\ ic_input (icset_adler c m) = ic_input c /\ ic_outbuf (icset_adler c m) = ic_outbuf c
  /\ ic_total_in (icset_adler c m) = ic_total_in c /\ ic_total_out (icset_adler c m) = ic_total_out c
  /\ ic_msg (icset_adler c m) = ic_msg c /\ ic_data_type (icset_adler c m) = ic_data_type c
  /\ ic_adler (icset_adler c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

(** the shadow of an image range lies below HighMem and below HighMem's shadow (InflA_LvR6a) *)
Lemma sh_img_below : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
  shadow_of P + Z.of_nat (nshz P len) <= HIGHMEM_LO /\ shadow_of P + Z.of_nat (nshz P len) <= shadow_of HIGHMEM_LO.
Proof.
  intros P len H0 H1 H2. unfold shadow_of, nshz, SHB, HIGHMEM_LO.
  rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

(** (InflA_LvR5a) *)
Lemma amem_rng_sub : forall P L P' L', amem_rng P L -> P <= P' -> 0 <= L' -> P' + L' <= P + L -> amem_rng P' L'.
Proof. intros P L P' L' H H1 H2 H3. unfold amem_rng in *. lia. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** (InflA_LvR5a) *)
Lemma sh_rng_sub : forall RNG P L P' L', 0 <= P -> P <= P' -> 0 < L' -> P' + L' <= P + L ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P L)) -> rng RNG (shadow_of P') (Z.of_nat (nshz P' L')).
Proof.
  intros RNG P L P' L' H0 H1 H2 H3 H. eapply rng_sub; [exact H| |].
  - unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  - unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia.
    rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the low k bytes of a cell (InflGzHcrcA4) *)
Lemma cell_lo : forall (M : word -> option byte) a n k x, cell s6a_segs M a n x -> (k <= n)%nat ->
  cell s6a_segs M a k (x mod 2 ^ (8 * Z.of_nat k)).
Proof using.
  intros M a n k x H Hk.
  assert (H' : cell s6a_segs M a k x).
  { unfold cell in *. rewrite (rdn_firstn s6a_segs M n (zw a) _ k H) by lia.
    rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
  apply (cell_mod s6a_segs M a k x _ H'). apply Z.mod_mod. apply Z.pow_nonzero; lia.
Qed.

Section HT.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation CSP := (ca_CSP v).

  (** a callee's writes in its own window [CSP - 8k, CSP) and its shadow are one of MFRAMEA0's (InflGzHcrcA4) *)
  Lemma mfa0_stk : forall p M0 M M' k, MFRAMEA0 v p p M0 M -> 0 < k < 2048 ->
    agree_out (StackA.stk_out CSP (8 * k)) M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    MFRAMEA0 v p p M0 M'.
  Proof using C.
    intros p M0 M M' k (Hp & HG & HE) Hk HA HG'.
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    unfold IA_CSTK, HIGHMEM_LO in *.
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    split; [exact Hp|]. split; [intros x Hx; apply HG', HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite <- (HE x A1 A2 A3 A4 A5 A6 A7).
    apply HA. intros Hin.
    pose proof (stkk_out_sub CSP k (bv_unsigned x) Hm8 ltac:(lia) Hk Hin) as Hin'.
    unfold StackA.stk_out in Hin'. cbn [in_franges] in Hin'. unfold IA_CSTK in *.
    destruct Hin' as [H|[H|[]]]; [apply A3; lia | apply A4; exact H].
  Qed.
End HT.

Section HdK.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** a callee in its own window [CSP - 8k, CSP) is one of MFRAMEA's (InflGzHdA12) *)
  Lemma mfA_stk : forall p M M' k, 0 < k < 2048 -> agree_out (StackA.stk_out CSP (8 * k)) M M' ->
    (forall x : word, M x <> None -> M' x <> None) -> MFRAMEA v p p M M'.
  Proof using C.
    intros p M M' k Hk AG GR.
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    unfold IA_CSTK, HIGHMEM_LO in *.
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    split; [lia|]. split; [exact GR|].
    intros x X1 X2 X3 X4 X5 X6 X7 X8. apply AG. intros Hin.
    pose proof (stkk_out_sub CSP k (bv_unsigned x) Hm8 ltac:(lia) Hk Hin) as H'.
    unfold StackA.stk_out in H'. cbn [in_franges] in H'. unfold IA_CSTK in X3, X4.
    destruct H' as [H'|[H'|[]]]; [apply X3; lia | apply X4; lia].
  Qed.

  (** the crc tables' shadow is kept by a change to the client objects and the callees' stack (InflGzHdA13) *)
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

  (** one store into a client object keeps the crc tables' shadow (InflGzHdA13) *)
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
End HdK.

Section LvR1.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** every range LMEMA reads outside the z_stream is apart from all of it (InflA_LvR1a) *)
  Lemma ia_rd_z_Z : ictxA v -> forall a n, ia_rd_z v a n -> disj_franges [(ZP, 112)] a n.
  Proof.
    intros C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_o_Z v C) as OZ.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_z in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - unfold ia_frd in H. exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - pose proof (ia_d_ZS v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZI v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZO v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZW v C) as D. unfold sep in D. lia.
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS ZP 112 P len x Am_Z (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS ZP 112 NF IA_NFR x Am_Z Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  (** a change inside the z_stream keeps LMEMA, for the icall the z_stream now states (InflA_LvR1a) *)
  Lemma lmemA_zw : forall (w : iw) (c' : icall) (M M' : word -> option byte),
    ictxA v -> LMEMA v w M -> (forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) -> M' x = M x) ->
    (forall x : word, M x <> None -> M' x <> None) -> 0 <= ir_put (w_r w) <= NO ->
    ic_input c' = ic_input (w_c w) -> ic_outbuf c' = ic_outbuf (w_c w) -> izsA v M' c' ->
    LMEMA v (wset_c w c') M'.
  Proof.
    intros w c' M M' C HM HO HG Hput Ei Eo Hzs.
    pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_am v C) as (Am_C & _ & _ & Am_Z & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    assert (HA : agree_out [(ZP, 112)] M M').
    { intros x Hx. apply HO. intros Hin. apply Hx. cbn [in_franges]. lia. }
    apply (lmemA_zagree v w c' M M' _ C HM HA HG); [| exact (ia_rd_z_Z C) | | exact Hput | exact Ei | exact Eo | exact Hzs].
    - apply (mem_inv_agree _ M M' HA); [| exact (la_inv _ _ _ HM)].
      intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]]. apply (la_map_Z _ _ _ HM). lia.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS ZP 112 CS IA_CSTK y Am_Z Am_C ltac:(unfold IA_CSTK; lia) Hin Hy).
  Qed.
End LvR1.
End FXG.
