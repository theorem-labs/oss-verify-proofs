(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExlA7.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): EXLEN over the relation, part 3: FEXTRA set, after NEEDBITS(16)
   (+0x10fc), no record: length := hold, the header crc off or on (crc32(check, hbuf, 2) via gz_crc_callA2), then exl_X
   into EXTRA's core. Frame 496 stays stale: the walk state carries the dispatch's next n0 (irset_next .. n0).
   zlib 1.4 (mmap-port           ): InflGzExlA2's 1.4 walks: length's walk loads a5 := S + 16 (frame 384) for the wrap
   test, frame 504 = (S + 56) >> 3 (ENTRYA's last conjunct) goes to exl_X where the text had x22, CRC2 saves nothing
   in frame 16 and links ra; next stays in s10 (hde's x26) through the call; InflA_LlLib in place of InflA_ClR11a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzExlM InflGzLib InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA6.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section P9.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Hypothesis XC : arm_EXTRA_coreAT.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Lemma exl_tail : forall s c r r1 R M R1,
    Ck6aStmt.ck_tabs_shz0 M -> ca_hd v = 0 -> is_mode s = EXLEN -> ENTRYA v (mkW s c r) R M ->
    pinvc NI NO WN TOT0 (mkW s c r) -> Z.land (is_flags s) 1024 <> 0 ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    mstepsF s6a_segs RNG (mkst R (zw (pca_arm EXLEN)) M s6a_rom) (mkst R1 (zw iex_L) M s6a_rom) ->
    hde v (is_flags s mod 2 ^ 32) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm EXLEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M
           (arm_EXTRA (mkW (iset_mode (InflGzExlM.el_s1 s (ir_hold r1)) EXTRA) c (irset_bits (irset_hold r1 0) 0)))
           R' M' pc'.
  Proof using C FP XC.
    intros s c r r1 R M R1 T HD0 Hm HE PI Hf HN MS1 HH Ep Eo Er Ei El.
    pose proof HE as (HM & HX & _ & C504 & C504n).
    pose proof HX as (X1 & _). cbn [w_s] in X1.
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _). unfold IA_NFR in *.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
    assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
    assert (Hw : 0 <= is_wrap s < 8) by lia.
    assert (C504n' : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504n).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C384.
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 44).
    { pose proof AmS as AmS2. unfold LayoutA.amem_rng, SHB in AmS2.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er) as HM0.
    cbn [wset_r] in HM0.
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as C48. cbn [is_head iset_head w_s] in C48.
    rewrite HD0 in C48.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    (* length := hold *)
    destruct (iex_len0 M R1 FA S (ir_hold r1) F9 F25 F28 G26 F31 HFA HS HSa Hh64 DS AmS Zs C504' C504n' C384
                ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs C48) as (R2 & MS2 & A15 & FR2).
    pose proof (lmemA_upd_length v (mkW s c (irset_next r1 (ir_next r))) M (wrap32 (ir_hold r1)) C HM0
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as HM1.
    cbn [wset_s w_s] in HM1.
    assert (EB : Z_to_le_bytes 4 (wrap32 (ir_hold r1)) = Z_to_le_bytes 4 (ir_hold r1)).
    { unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Mem.Z_to_le_bytes_mod. lia. }
    rewrite EB in HM1.
    set (M1 := wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (ir_hold r1))) in HM1.
    pose proof (ck_tabs_w v C M (S + 108) (Z_to_le_bytes 4 (ir_hold r1)) T ltac:(lia) ltac:(cbn; lia)
                  ltac:(intros x Hx; cbn in Hx; right; right; right; lia)) as T1.
    fold M1 in T1.
    assert (C504_1 : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3))
      by (unfold M1; apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (C504n_1 : cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3))
      by (unfold M1; apply cell_write_other; [exact C504n | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (MF1 : MFRAMEA v (ir_put r) (ir_put r) M M1)
      by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
    assert (L512 : Z.land (is_flags s mod 2 ^ 32) 512 = Z.land (is_flags s) 512)
      by (apply land_mod32; [lia | reflexivity]).
    assert (Hf32 : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
    pose proof (la_sc _ _ _ HM1) as Sc1.
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as CW4.
    cbn [is_wrap iset_head iset_length w_s] in CW4.
    assert (Cw1 : cell s6a_segs M1 (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M1 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    (* the state EXTRA gets: no record, frame 496 stale *)
    assert (LV : forall (Rx : bvmap 5 word), getr Rx 26 = zw (I0 + ir_next r1) -> getr Rx 27 = zw (ir_have r1) ->
                 getr Rx 20 = zw 0 -> getr Rx 19 = zw 0 -> getr Rx 29 = zw (ir_left r1) ->
                 forall s', LVARSA v (mkW s' c (irset_bits (irset_hold r1 0) 0)) Rx).
    { intros Rx A21 A24 A26 A19 A30 s'. unfold LVARSA. cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits
                                                          irset_hold].
      repeat split; assumption. }
    (* lia splits every disjunction in the context: keep only the three separations used below *)
    clear X1 DZF' DSF' DZS' DNZ DZS DZF.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [H512|H512];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
    3: {
      (* the header crc on: hbuf := hold's two bytes, crc32(check, hbuf, 2), check := it (zlib 1.4: nothing is saved
         in frame 16; s6 holds left across the call) *)
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
      assert (Eel : InflGzExlM.el_s1 s (ir_hold r1) = iset_check (iset_length s (wrap32 (ir_hold r1))) c1)
        by (unfold InflGzExlM.el_s1, hcrc_on;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Eel.
      assert (W8 : forall z, 0 <= wrap8 z < 256)
        by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
      assert (Hc1 : 0 <= c1 < 2 ^ 64)
        by (unfold c1; apply InflateInvRun.icrc32_upd_range; constructor; [apply W8 | constructor; [apply W8 | constructor]]).
      assert (Hck : 0 <= is_check s < 2 ^ 64).
      { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
        pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
        unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HC & _). exact HC. }
      pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as Cck.
      cbn [is_check iset_length w_s] in Cck.
      pose proof (ia_fs v _ _ 392 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C416.
      pose proof (ia_fs v _ _ 56 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C56.
      pose proof (la_map_f _ _ _ HM1) as MF1'. unfold mapped in MF1'.
      pose proof (la_map_N _ _ _ HM1) as MN1. unfold mapped, IA_NFR in MN1.
      assert (Hx : 0 <= I0 + ir_next r1 < 2 ^ 64) by lia.
      assert (Hl : 0 <= ir_left r1 < 2 ^ 64) by lia.
      destruct (iex_hc_on M1 R2 FA S (is_flags s mod 2 ^ 32) (is_wrap s) ltac:(iaA_keepr; exact F9)
                  ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G12) A15 HFA HFAa HS HSa Hf32 Hw DS AmS AmF Zs1 Cw1
                  RNG FpF FpS FpSs NF (ir_hold r1) (ir_left r1) (is_check s)
                  ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G30) Hh64 Hl Hck ltac:(lia) ltac:(lia) DNS ltac:(lia)
                  C416 C56 Cck ltac:(intros y Hy; apply MN1; lia) Rnf Am_N
                  ltac:(rewrite L512; exact H512) H4)
        as (R3 & MS3 & K1 & K10 & K11 & K12 & K27 & K19 & K22 & FR3).
      set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)).
      assert (Hput1' : 0 <= ir_put (irset_next r1 (ir_next r)) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HM1 ltac:(lia) ltac:(cbn; lia) Hput1')
        as K2b.
      pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                    Hput1') as HM2.
      set (M2 := wbytes (wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1))) (zw (NF + 33))
                        (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)))
        in HM2, MS3.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2.
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [exact T1 | lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      assert (Hrdn : rdn s6a_segs M2 (zw (NF + 32)) 2 = Some d).
      { unfold d. apply rdn2_cellsA; [lia | lia | |].
        - unfold M2. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia | cbn; lia
                                             | left; cbn; lia].
        - unfold M2. replace (NF + 32 + 1) with (NF + 33) by lia. apply cell_write_same; [lia | cbn; lia]. }
      destruct (gz_crc_callA2 v C RNG FP _ R3 M2 d iex_K (is_check s) T2 HM2 Hput1'
                  ltac:(apply ret_ok_even; reflexivity) Hck ltac:(unfold d; cbn; lia) Hrdn K1 ltac:(iaA_keepr; exact F2) K10 K11 K12)
        as (R4 & M3 & MS4 & A10 & A2 & FR4 & HM3 & MF3 & T3 & AG).
      assert (A10' : getr R4 10 = zw c1).
      { rewrite A10. unfold c1, d. do 2 f_equal. rewrite !wrap8_mod, Z.shiftr_div_pow2 by lia.
        exact (InflGzLib.bytes2_val _ _). }
      (* the return: check := c1, the reloads *)
      pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
      pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C424.
      pose proof (ia_fs v _ _ 416 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C432.
      pose proof (ia_fs v _ _ 456 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C440.
      pose proof (ia_fs v _ _ 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C456.
      rewrite ShadowSym.shadow_of_div in C456. unfold SHB in C456.
      pose proof (ia_fs v _ _ 464 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C472.
      pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
      destruct (iex_hc_ret M3 R4 FA S FK c1 (ir_left r1)
                  ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) A10' ltac:(iaA_keepr; exact K19)
                  ltac:(iaA_keepr; exact K27) ltac:(iaA_keepr; exact K22)
                  HFA HS HSa (ia_FK _ C) Hc1 Hl DS AmS Zs3 C424 C432 C440 C456 C472 C480
                  ltac:(intros y Hy; apply MS3'; lia) RNG FpF FpS FpSs)
        as (R5 & MS5 & B26 & B19 & B10 & B7 & B30 & B29 & B28 & B31 & B22 & FR5).
      pose proof (lmemA_upd_check v _ M3 c1 C HM3 Hput1') as HM4. cbn [wset_s w_s] in HM4.
      pose proof (lmemA_rset v (mkW (iset_check (iset_length s (wrap32 (ir_hold r1))) c1) c (irset_next r1 (ir_next r)))
                    (irset_next (irset_bits (irset_hold r1 0) 0) (ir_next r)) _ HM4 eq_refl eq_refl eq_refl eq_refl)
        as HMf.
      cbn [wset_r] in HMf.
      pose proof (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                    ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia)) as T4.
      assert (C504_4 : cell s6a_segs (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (FA + 488) 8 (Z.shiftr (S + 108) 3)).
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 488 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (C504n_4 : cell s6a_segs (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (FA + 504) 8 (Z.shiftr (S + 56) 3)).
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 504 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504n_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (MF4 : MFRAMEA v (ir_put r) (ir_put r) M (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1))).
      { eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
        eapply MFRAMEA_trans; [| exact (MF3 (ir_put r))].
        eapply MFRAMEA_trans; [exact MF1 |]. unfold M2.
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
        apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      destruct (exl_X v C RNG FP XC (mkW s c r) M (iset_check (iset_length s (wrap32 (ir_hold r1))) c1) c
                  (irset_bits (irset_hold r1 0) 0) (ir_next r) R5 _ T4 HD0 HMf C504_4
                  (LXA_exlX v s c r _ _ HX Hm eq_refl eq_refl eq_refl eq_refl Ei Er)
                  ltac:(apply (LFIXA_rest v R1 R5 HF);
                        first [assumption | (iaA_keepr; reflexivity) | (iaA_keepr; assumption)])
                  (LV R5 ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact G24) B26 B19 B30 _)
                  C504n_4
                  ltac:(rewrite <- Eel; exact (InflGzExlA4.pinvc_exl_run NI NO WN TOT0 NI32 NO32 s c r r1 PI Hm Hf HN))
                  ltac:(cbn [w_s]; unfold same_blocksA; cbn [iset_check iset_length is_self_blk is_window_blk is_wbits];
                        repeat split; reflexivity)
                  ltac:(cbn [w_r ir_put irset_bits irset_hold]; rewrite Ep; exact MF4)
                  ltac:(cbn [ir_put irset_bits irset_hold]; lia) ltac:(InflArmN6a.a7nb))
        as (R6 & M6 & pc6 & MS6 & POST).
      exists R6, M6, pc6. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
               (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                 (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6))))). }
    all: assert (Eel : InflGzExlM.el_s1 s (ir_hold r1) = iset_length s (wrap32 (ir_hold r1)))
           by (unfold InflGzExlM.el_s1, hcrc_on;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: assert (MS3 : exists R3, mstepsF s6a_segs RNG (mkst R2 (zw iex_C) M1 s6a_rom) (mkst R3 (zw iex_D) M1 s6a_rom)
                         /\ getr R3 20 = zw 0 /\ getr R3 19 = zw 0
                         /\ (forall q, reg_in q [11; 13; 19; 20]%bv = false -> getr R3 q = getr R2 q)).
    1: { destruct (iex_hc_off M1 R2 FA S (is_flags s mod 2 ^ 32) (is_wrap s) ltac:(iaA_keepr; exact G12) HFA HS Hf32
                     Hw RNG ltac:(rewrite L512; exact H512)) as (R3 & MS3 & A26 & A19 & FR3).
         exists R3. split; [exact MS3|]. split; [exact A26|]. split; [exact A19|].
         intros q Hq. apply FR3. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    2: { exact (iex_hc_w0 M1 R2 FA S (is_flags s mod 2 ^ 32) (is_wrap s) ltac:(iaA_keepr; exact F9)
                  ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G12) A15 HFA HS HSa Hf32 Hw AmS Zs1 Cw1 RNG FpF FpS
                  FpSs ltac:(rewrite L512; exact H512) H4). }
    all: destruct MS3 as (R3 & MS3 & A26 & A19 & FR3).
    all: rewrite Eel.
    all: pose proof (lmemA_rset v (mkW (iset_length s (wrap32 (ir_hold r1))) c (irset_next r1 (ir_next r)))
                       (irset_next (irset_bits (irset_hold r1 0) 0) (ir_next r)) M1 HM1 eq_refl eq_refl eq_refl eq_refl)
           as HMf.
    all: cbn [wset_r] in HMf.
    all: destruct (exl_X v C RNG FP XC (mkW s c r) M (iset_length s (wrap32 (ir_hold r1))) c
                     (irset_bits (irset_hold r1 0) 0) (ir_next r) R3 M1 T1 HD0 HMf C504_1
                     (LXA_exlX v s c r _ _ HX Hm eq_refl eq_refl eq_refl eq_refl Ei Er)
                     ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                     (LV R3 ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact G24) A26 A19 ltac:(iaA_keepr; exact G30) _)
                     C504n_1
                     ltac:(rewrite <- Eel; exact (InflGzExlA4.pinvc_exl_run NI NO WN TOT0 NI32 NO32 s c r r1 PI Hm Hf HN))
                     ltac:(cbn [w_s]; unfold same_blocksA; cbn [iset_length is_self_blk is_window_blk is_wbits];
                           repeat split; reflexivity)
                     ltac:(cbn [w_r ir_put irset_bits irset_hold]; rewrite Ep; exact MF1)
                     ltac:(cbn [ir_put irset_bits irset_hold]; lia) ltac:(InflArmN6a.a7nb))
           as (R4 & M4 & pc4 & MS4 & POST).
    all: exists R4, M4, pc4.
    all: split; [| exact POST].
    all: exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                  (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))).
  Qed.
End P9.
End FXG.
