(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): EXLEN with the gz_header record, over EXTRA's record core:
   harm_EXLEN_simAT_of : harm_EXTRA_coreAT -> InflArmT6a.harm_stmtAT EXLEN.
   - rec_facts: what RECINV and LMEMA say of the record's place H; ck_tabs_rec: a store into client memory keeps the crc
     tables' shadow;
   - exl_fromN_h: FEXTRA clear from +0xaa8, head->extra := NULL (iex_noext1), then InflGzRecA2.exl_X_h;
   - exl_tailG_h: from +0x10fc, length := hold and head->extra_len := hold (iex_len1), the header crc off or on, then
     exl_X_h; exl_fromP_h: from +0x1098 (the loop, then exl_tailG_h or the leave);
   - the model steps are J6U/InflHdExl3.harm_EXLEN_skip_h / _run_h / _leave_h. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzExlM InflGzLib InflArmLib6 InflHdS InflHd2 InflHdLoop InflHdExl3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA3.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma dispatch_h_EXLEN' : forall flush s c r g H, is_mode s = EXLEN ->
  dispatch_h ivar_16 flush (whd (mkW s c r) H, g) = harm_EXLEN (mkW (iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with EXLEN by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

Section P18.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation H := (ca_hd v).

  (** the record's place *)
  Lemma rec_facts : forall hb g0 g (M : word -> option byte) (w : iw),
    RECINV v RNG hb g0 g M -> LMEMA v w M ->
    cell s6a_segs M (S + 56) 8 H /\ 0 < H < 2 ^ 47 /\ H mod 8 = 0 /\ amem_rng H 80 /\ shz0 s6a_segs M H 80
    /\ (forall y : word, H <= bv_unsigned y < H + 80 -> M y <> None) /\ (S + 7176 <= H \/ H + 80 <= S)
    /\ (H + 80 <= FA \/ FA + 640 <= H) /\ (NF + 64 <= H \/ H + 80 <= NF) /\ rng RNG H 80
    /\ rng RNG (H / 2 ^ 3 + 2147450880) 10 /\ AddrA.img_hi <= H /\ hctxA v RNG hb g.
  Proof using C.
    intros hb g0 g M w (HC0 & HK & HR & _) HM.
    pose proof (hctxA_hrel v RNG hb g0 g M HC0 HK HR) as HC.
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & _).
    pose proof HC as (HF & _ & _ & _ & _ & _ & _ & _ & _ & _ & RH & RHs & _).
    pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C48.
    cbn [is_head iset_head w_s] in C48.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    assert (Hin : forall x, H <= x < H + 80 -> hfpA6 H hb g x) by (intros x Hx; left; exact Hx).
    split; [exact C48|]. split; [lia|]. split; [exact Hhal|]. split; [exact Ham|]. split; [exact Hshz|].
    split; [intros y Hy; apply Hmap; lia|].
    split; [destruct (hc_apart H 80 S (S + 7176) ltac:(lia) ltac:(lia)
                       (fun x Hx => match HF x (Hin x Hx) with conj _ (conj _ (conj _ (conj N4 _))) => N4 end));
            lia|].
    split; [destruct (hc_apart H 80 FA sp ltac:(lia) ltac:(lia)
                       (fun x Hx => match HF x (Hin x Hx) with conj N1 _ => N1 end)); lia|].
    split; [destruct (hc_apart H 80 NF (NF + IA_NFR) ltac:(lia) ltac:(unfold IA_NFR; lia)
                       (fun x Hx => match HF x (Hin x Hx) with conj _ (conj N2 _) => N2 end)); unfold IA_NFR in *; lia|].
    split; [exact RH|].
    split; [| split; [exact Himg | exact HC]].
    assert (Ens : Z.of_nat (nshz H 80) = 10).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia. }
    rewrite Ens, ShadowSym.shadow_of_div in RHs. unfold SHB in RHs. exact RHs.
  Qed.

  (** a store into client memory keeps the crc tables' shadow *)
  Lemma ck_tabs_rec : forall (M : word -> option byte) (a n : Z) (bs : list byte),
    amem_rng a n -> 0 <= a -> Z.of_nat (length bs) <= n -> ck_tabs_shz0 M -> ck_tabs_shz0 (wbytes M (zw a) bs).
  Proof using.
    intros M a n bs Ama Ha Hn (T1 & T2 & T3).
    pose proof Ama as Ama'. unfold amem_rng, SHB, HIGHMEM_LO in Ama'.
    assert (HA : agree_out [(a, Z.of_nat (length bs))] M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros y Hy. cbn [in_franges]. lia. }
    assert (D : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
                disj_franges [(a, Z.of_nat (length bs))] (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H0 H1 H2 y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      pose proof (sh_img_below P len H0 H1 H2) as (B1 & B2).
      assert (AmP : amem_rng P len) by (unfold amem_rng, SHB; lia).
      exact (no_shadow_inS a n P len y Ama AmP H1 ltac:(lia) Hy). }
    split; [|split].
    - exact (shz0_agree s6a_segs _ M _ _ _ HA (D AddrA.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz0_agree s6a_segs _ M _ _ _ HA (D AddrA.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs _ M _ _ _ HA (D AddrA.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
  Qed.

  Section X.
    Hypothesis XCh : harm_EXTRA_coreAT.

    (** FEXTRA clear with the record, from +0xaa8: head->extra := NULL *)
    Lemma exl_fromN_h : forall (w0 : iw) (M0 : word -> option byte) hb g0 g s c r n0 R M,
      Ck6aStmt.ck_tabs_shz0 M -> H <> 0 -> is_mode s = EXLEN -> RECINV v RNG hb g0 g M ->
      LMEMA v (mkW s c (irset_next r n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
      LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R -> cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
      pinvc NI NO WN TOT0 (mkW s c r) -> Z.land (is_flags s) 1024 = 0 ->
      same_blocksA (w_s w0) s -> MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r) M0 M ->
      0 <= ir_next r ->   (* HNE-2 A7: next past the pad (zlib 1.4, as InflGzExlA9.exl_fromN) *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw iex_N) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ harm_postA v w0 hb g0 M0 (harm_EXLEN (mkW (iset_head s H) c r, g)) R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s c r n0 R M T HH0 Hm RI HM C504 HX HF HV H1 PI Hf SB0 MF0 N4.
      rewrite (InflHdExl3.harm_EXLEN_skip_h s c r g H HH0 Hf).
      pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
      pose proof (RGA_of_pinvc v _ PI N4) as RG.
      pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      destruct (rec_facts hb g0 g M _ RI HM)
        as (C48 & Hhd & Hhda & AmH & ZH & WH & DSH & DFH & DNH & FpH & FpHs & Himg & HCg).
      pose proof (ia_fpF v RNG FP C) as FpF.
      pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      (* zlib 1.4 (as InflGzExlA9.exl_fromN): the head cell's shadow from frame 504 *)
      assert (H1' : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact H1).
      destruct (iex_noext1 M R FA S F9 F25 F31 HFA HS HSa AmS Zs H1' RNG FpF FpS FpSs
                  H C48 Hhd Hhda AmH ZH ltac:(intros y Hy; apply WH; lia) FpH FpHs)
        as (R2 & MS2 & FR2).
      assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
      assert (Hput : 0 <= ir_put (irset_next r n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_hrec v C RNG _ hb g M 24 (Z_to_le_bytes 8 0) HM HCg Himg AmH
                    ltac:(intros y Hy; apply WH; lia) ltac:(lia) ltac:(cbn; lia) Hput) as HM1.
      pose proof (recinv_xnull v C RNG hb g0 g M (ir_put r) RI ltac:(lia)) as RI1.
      destruct RI1 as (HC0 & HK1 & HR1 & HCL1 & En1 & Ec1 & Ex1).
      destruct (exl_X_h v C RNG FP XCh w0 M0 hb g0 (gzh_set_extra g None) s c r n0 R2 _
                  (ck_tabs_rec M (H + 24) 56 (Z_to_le_bytes 8 0)
                     ltac:(unfold amem_rng in *; lia) ltac:(lia) ltac:(cbn; lia) T)
                  HH0 HC0 HK1 HR1 HCL1 En1 Ec1 Ex1 HM1
                  ltac:(apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia])
                  (LXA_exlX v s c r s r HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  ltac:(apply cell_write_other; [exact H1 | lia | cbn; lia | lia | cbn; lia | cbn; lia])
                  (InflGzExlA4.pinvc_exl_skip NI NO WN TOT0 NI32 NO32 s c r PI Hm Hf) SB0
                  ltac:(eapply MFRAMEAH_trans;
                        [exact MF0
                        | apply (mfah_rec v hb g0 _ M M 24 (Z_to_le_bytes 8 0));
                          [apply MFRAMEAH_of; apply MFRAMEA_refl | lia | cbn; lia | lia | lia]
                        | intros x Hx; exact Hx])
                  ltac:(lia) ltac:(lia))
        as (R3 & M3 & pc3 & MS3 & POST).
      exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
    Qed.
  End X.
End P18.
End FXG.
