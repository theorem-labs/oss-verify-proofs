(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): EXLEN with the gz_header record, part 2, and the theorem
   harm_EXLEN_simAT_of : harm_EXTRA_coreAT -> InflArmT6a.harm_stmtAT EXLEN.
   - exl_crcG: +0x1148 to +0x1fd8, the header crc off or on, on any memory after length := hold (InflGzExlA9.exl_tailG's
     middle, with the stores' MFRAMEA for every put);
   - exl_tailG_h: from +0x10fc with the record: length := hold, head->extra_len := hold (iex_len1), exl_crcG, then
     InflGzRecA2.exl_X_h; exl_fromP_h: from +0x1098, the loop, then exl_tailG_h or the leave.
   zlib 1.4 (                  , as       's 1.4 InflGzExlA7 / ExlA8 / ExlA9): STATEMENT CHANGE (no citer outside
          's 26 texts; InflGzRecA6 is the one citer of exl_fromP_h): exl_crcG, exl_tailG_h and exl_fromP_h take the
   frame-488 cell (S + 108) >> 3 where 1.3.1 had frame 504 = (S + 92) >> 3, and the frame-504 cell (S + 56) >> 3 where
   1.3.1 had getr R 1 = (S + 48) >> 3; exl_crcG takes a5 = S + 16 (x15, from iex_len1) and gives no ra; exl_tailG_h and
   exl_fromP_h take next past the pad (0 <= ir_next, as ExlA9); length at S + 108, check at S + 40, flags at S + 28;
   InflA_LlLib in place of InflA_ClR11a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require InflNb6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section P19.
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

  (** +0x1148 .. +0x1fd8 on any memory after length := hold (zlib 1.4, as       's 1.4 InflGzExlA7.exl_tail's crc
      part): nothing is saved in frame 16 (s6 holds left across the call); a5 = S + 16 (x15, from iex_len0 / iex_len1)
      feeds the wrap test; check at S + 40; the frame cells 488 = (S + 108) >> 3 and 504 = (S + 56) >> 3 are carried
      through *)
  Lemma exl_crcG : forall s c r1 n0 (R2 : bvmap 5 word) (Mx : word -> option byte),
    Ck6aStmt.ck_tabs_shz0 Mx ->
    LMEMA v (mkW (iset_length s (wrap32 (ir_hold r1))) c (irset_next r1 n0)) Mx ->
    cell s6a_segs Mx (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    cell s6a_segs Mx (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    LXA v (mkW s c r1) -> RGA v (mkW s c r1) -> 0 <= is_check s < 2 ^ 64 ->
    LFIXA v R2 -> getr R2 26 = zw (I0 + ir_next r1) -> getr R2 27 = zw (ir_have r1) ->
    getr R2 20 = zw (ir_hold r1) -> getr R2 29 = zw (ir_left r1) -> getr R2 15 = zw (S + 16) ->
    getr R2 12 = zw (is_flags s mod 2 ^ 32) ->
    exists R3 Mx',
      mstepsF s6a_segs RNG (mkst R2 (zw iex_C) Mx s6a_rom) (mkst R3 (zw iex_D) Mx' s6a_rom)
      /\ Ck6aStmt.ck_tabs_shz0 Mx'
      /\ LMEMA v (mkW (InflGzExlM.el_s1 s (ir_hold r1)) c (irset_next r1 n0)) Mx'
      /\ cell s6a_segs Mx' (FA + 488) 8 (Z.shiftr (S + 108) 3)
      /\ cell s6a_segs Mx' (FA + 504) 8 (Z.shiftr (S + 56) 3)
      /\ LFIXA v R3 /\ getr R3 26 = zw (I0 + ir_next r1) /\ getr R3 27 = zw (ir_have r1) /\ getr R3 20 = zw 0
      /\ getr R3 19 = zw 0 /\ getr R3 29 = zw (ir_left r1)
      /\ (forall p, MFRAMEA v p p Mx Mx').
  Proof using C FP.
    intros s c r1 n0 R2 Mx T HM1 C488_1 C504_1 HX RG Hck HF G21 G24 G26 G30 A15 G12.
    pose proof HX as (X1 & _). cbn [w_s] in X1.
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
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hw : 0 <= is_wrap s < 8) by lia.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    assert (L512 : Z.land (is_flags s mod 2 ^ 32) 512 = Z.land (is_flags s) 512)
      by (apply land_mod32; [lia | reflexivity]).
    assert (Hf32 : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
    pose proof (la_sc _ _ _ HM1) as Sc1.
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as CW4.
    cbn [is_wrap iset_head iset_length w_s] in CW4.
    assert (Cw1 : cell s6a_segs Mx (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs Mx 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    clear X1 DZF' DSF' DZS' DNZ DZS DZF.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [H512|H512];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
    3: {
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
      assert (Eel : InflGzExlM.el_s1 s (ir_hold r1) = iset_check (iset_length s (wrap32 (ir_hold r1))) c1)
        by (unfold InflGzExlM.el_s1, hcrc_on;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Eel.
      assert (W8 : forall z, 0 <= wrap8 z < 256)
        by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
      assert (Hc1 : 0 <= c1 < 2 ^ 64)
        by (unfold c1; apply InflateInvRun.icrc32_upd_range; constructor; [apply W8 | constructor; [apply W8 | constructor]]).
      pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as Cck.
      cbn [is_check iset_length w_s] in Cck.
      pose proof (ia_fs v _ _ 392 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C416.
      pose proof (ia_fs v _ _ 56 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C56.
      pose proof (la_map_N _ _ _ HM1) as MN1. unfold mapped, IA_NFR in MN1.
      assert (Hl : 0 <= ir_left r1 < 2 ^ 64) by lia.
      destruct (iex_hc_on Mx R2 FA S (is_flags s mod 2 ^ 32) (is_wrap s) F9 F25 G12 A15 HFA HFAa HS HSa Hf32 Hw DS AmS
                  AmF Zs1 Cw1 RNG FpF FpS FpSs NF (ir_hold r1) (ir_left r1) (is_check s)
                  G26 G30 Hh64 Hl Hck ltac:(lia) ltac:(lia) DNS ltac:(lia)
                  C416 C56 Cck ltac:(intros y Hy; apply MN1; lia) Rnf Am_N
                  ltac:(rewrite L512; exact H512) H4)
        as (R3 & MS3 & K1 & K10 & K11 & K12 & K27 & K19 & K22 & FR3).
      set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)).
      assert (Hput1' : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HM1 ltac:(lia) ltac:(cbn; lia) Hput1')
        as K2b.
      pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                    Hput1') as HM2.
      set (M2 := wbytes (wbytes Mx (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1))) (zw (NF + 33))
                        (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)))
        in HM2, MS3.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2.
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [exact T | lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      assert (Hrdn : rdn s6a_segs M2 (zw (NF + 32)) 2 = Some d).
      { unfold d. apply rdn2_cellsA; [lia | lia | |].
        - unfold M2. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia | cbn; lia
                                             | left; cbn; lia].
        - unfold M2. replace (NF + 32 + 1) with (NF + 33) by lia. apply cell_write_same; [lia | cbn; lia]. }
      destruct (gz_crc_callA2 v C RNG FP _ R3 M2 d iex_K (is_check s) T2 HM2 Hput1'
                  ltac:(apply ret_ok_even; reflexivity) Hck ltac:(unfold d; cbn; lia) Hrdn K1 ltac:(iaA_keepr; exact F2)
                  K10 K11 K12)
        as (R4 & M3 & MS4 & A10 & A2 & FR4 & HM3 & MF3 & T3 & AG).
      assert (A10' : getr R4 10 = zw c1).
      { rewrite A10. unfold c1, d. do 2 f_equal. rewrite !wrap8_mod, Z.shiftr_div_pow2 by lia.
        exact (InflGzLib.bytes2_val _ _). }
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
      exists R5, (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5))|].
      split; [exact (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                       ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia))|].
      split; [exact HM4|].
      split.
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 488 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C488_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      split.
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 504 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      split; [apply (LFIXA_rest v R2 R5 HF); first [assumption | (iaA_keepr; reflexivity) | (iaA_keepr; assumption)]|].
      split; [iaA_keepr; exact G21|]. split; [iaA_keepr; exact G24|]. split; [exact B26|]. split; [exact B19|].
      split; [exact B30|].
      intros p.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
      eapply MFRAMEA_trans; [| exact (MF3 p)]. unfold M2.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
      apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
    all: assert (Eel : InflGzExlM.el_s1 s (ir_hold r1) = iset_length s (wrap32 (ir_hold r1)))
           by (unfold InflGzExlM.el_s1, hcrc_on;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: assert (MS3 : exists R3, mstepsF s6a_segs RNG (mkst R2 (zw iex_C) Mx s6a_rom) (mkst R3 (zw iex_D) Mx s6a_rom)
                         /\ getr R3 20 = zw 0 /\ getr R3 19 = zw 0
                         /\ (forall q, reg_in q [11; 13; 19; 20]%bv = false -> getr R3 q = getr R2 q)).
    1: { destruct (iex_hc_off Mx R2 FA S (is_flags s mod 2 ^ 32) (is_wrap s) G12 HFA HS Hf32
                     Hw RNG ltac:(rewrite L512; exact H512)) as (R3 & MS3 & A26 & A19 & FR3).
         exists R3. split; [exact MS3|]. split; [exact A26|]. split; [exact A19|].
         intros q Hq. apply FR3. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    2: { exact (iex_hc_w0 Mx R2 FA S (is_flags s mod 2 ^ 32) (is_wrap s) F9 F25 G12 A15 HFA HS HSa Hf32 Hw AmS Zs1 Cw1
                  RNG FpF FpS FpSs ltac:(rewrite L512; exact H512) H4). }
    all: destruct MS3 as (R3 & MS3 & A26 & A19 & FR3).
    all: rewrite Eel.
    all: exists R3, Mx.
    all: split; [exact MS3|]. all: split; [exact T|]. all: split; [exact HM1|].
    all: split; [exact C488_1|]. all: split; [exact C504_1|].
    all: split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
    all: split; [iaA_keepr; exact G21|]. all: split; [iaA_keepr; exact G24|]. all: split; [exact A26|].
    all: split; [exact A19|]. all: split; [iaA_keepr; exact G30|].
    all: intros p; apply MFRAMEA_refl.
  Qed.

  Section X.
    Hypothesis XCh : harm_EXTRA_coreAT.

    (** from +0x10fc with the record (zlib 1.4: length at S + 108; the frame cells 488 = (S + 108) >> 3 and
        504 = (S + 56) >> 3; next past the pad, as InflGzExlA9.exl_tailG) *)
    Lemma exl_tailG_h : forall (w0 : iw) (M0 : word -> option byte) hb g0 g s c r1 n0 R1 M,
      Ck6aStmt.ck_tabs_shz0 M -> H <> 0 -> is_mode s = EXLEN -> RECINV v RNG hb g0 g M ->
      LMEMA v (mkW s c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
      cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
      LXA v (mkW s c r1) -> hde v (is_flags s mod 2 ^ 32) (mkW s c r1) R1 ->
      pinvc NI NO WN TOT0 (mkW (iset_mode (InflGzExlM.el_s1 s (ir_hold r1)) EXTRA) c (irset_bits (irset_hold r1 0) 0)) ->
      0 <= is_check s < 2 ^ 64 ->
      same_blocksA (w_s w0) s -> MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M ->
      0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R1 (zw iex_L) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ harm_postA v w0 hb g0 M0
             (harm_EXTRA (mkW (iset_head (iset_mode (InflGzExlM.el_s1 s (ir_hold r1)) EXTRA) H) c
                              (irset_bits (irset_hold r1 0) 0), gzh_set_extra_len g (wrap32 (ir_hold r1))))
             R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s c r1 n0 R1 M T HH0 Hm RI HM C504 C504n HX HH PIe Hck SB0 MF0 N4.
      pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
      cbn [w_r] in G21, G24, G26, G19, G30, B16.
      pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
      pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
      assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
        by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
      assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
      assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3))
        by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504).
      assert (C504n' : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3))
        by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504n).
      pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C384.
      destruct (rec_facts v C RNG hb g0 g M _ RI HM)
        as (C48 & Hhd & Hhda & AmH & ZH & WH & DSH & DFH & DNH & FpH & FpHs & Himg & HCg).
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      (* length := hold, head->extra_len := hold; a5 := S + 16 *)
      destruct (iex_len1 M R1 FA S (ir_hold r1) F9 F25 F28 G26 F31 HFA HS HSa Hh64 DS AmS Zs C504' C504n' C384
                  ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs H C48 Hhd Hhda AmH ZH
                  ltac:(intros y Hy; apply WH; lia) DSH FpH FpHs) as (R2 & MS2 & A15 & FR2).
      assert (EB : Z_to_le_bytes 4 (wrap32 (ir_hold r1)) = Z_to_le_bytes 4 (ir_hold r1)).
      { unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Mem.Z_to_le_bytes_mod. lia. }
      assert (Hput : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_upd_length v (mkW s c (irset_next r1 n0)) M (wrap32 (ir_hold r1)) C HM Hput) as HM1.
      cbn [wset_s w_s] in HM1. rewrite EB in HM1.
      set (M1 := wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (ir_hold r1))) in HM1.
      assert (MFw : MFRAMEA v (ir_put r1) (ir_put r1) M M1)
        by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
      pose proof (recinv_mf v C RNG hb g0 g M M1 (ir_put r1) RI Hput1 MFw) as RI1.
      pose proof RI1 as (_ & _ & HR1 & _).
      pose proof (hctxA_hrel v RNG hb g0 g M1 (proj1 RI1) (proj1 (proj2 RI1)) HR1) as HCg1.
      pose proof (hrepA6_xlen v RNG hb g M1 (wrap32 (ir_hold r1)) HCg1 HR1
                    ltac:(unfold wrap32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia;
                          apply Z.mod_pos_bound; lia)) as HRh.
      rewrite EB in HRh.
      pose proof (recinv_rec v C RNG hb g0 g (gzh_set_extra_len g (wrap32 (ir_hold r1))) M1 32 (Z_to_le_bytes 4 (ir_hold r1))
                    (ir_put r1) RI1 ltac:(lia) ltac:(cbn; lia) Hput1 HRh
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)) as RIh.
      pose proof (lmemA_hrec v C RNG _ hb g M1 32 (Z_to_le_bytes 4 (ir_hold r1)) HM1 HCg1 Himg AmH
                    ltac:(intros y Hy; unfold M1; apply wbytes_grows, WH; lia) ltac:(lia) ltac:(cbn; lia) Hput) as HMh.
      set (Mh := wbytes M1 (zw (H + 32)) (Z_to_le_bytes 4 (ir_hold r1))) in RIh, HMh.
      assert (Th : ck_tabs_shz0 Mh).
      { unfold Mh. apply (ck_tabs_rec M1 (H + 32) 48); [unfold amem_rng in *; lia | lia | cbn; lia |].
        unfold M1. exact (ck_tabs_w v C M (S + 108) (Z_to_le_bytes 4 (ir_hold r1)) T ltac:(lia) ltac:(cbn; lia)
                            ltac:(intros x Hx; cbn in Hx; right; right; right; lia)). }
      assert (C488h : cell s6a_segs Mh (FA + 488) 8 (Z.shiftr (S + 108) 3)).
      { unfold Mh, M1. apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (C504h : cell s6a_segs Mh (FA + 504) 8 (Z.shiftr (S + 56) 3)).
      { unfold Mh, M1. apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504n | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (MFh : MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 Mh).
      { unfold Mh. eapply MFRAMEAH_trans;
          [exact (mfah_step v hb g0 _ _ M0 M M1 MF0 MFw)
          | apply (mfah_rec v hb g0 _ M1 M1 32 (Z_to_le_bytes 4 (ir_hold r1)));
            [apply MFRAMEAH_of; apply MFRAMEA_refl | lia | cbn; lia | lia | lia]
          | intros x Hx; exact Hx]. }
      destruct (exl_crcG s c r1 n0 R2 Mh Th HMh C488h C504h HX RG Hck
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact G24) ltac:(iaA_keepr; exact G26)
                  ltac:(iaA_keepr; exact G30) A15 ltac:(iaA_keepr; exact G12))
        as (R3 & Mx & MS3 & Tx & HMx & C488x & C504x & HF3 & A21 & A24 & A26 & A19 & A30 & MFx).
      pose proof (recinv_mf v C RNG hb g0 _ Mh Mx (ir_put r1) RIh Hput1 (MFx (ir_put r1))) as RIx.
      destruct RIx as (HC0 & HKx & HRx & HCLx & Enx & Ecx & Exx).
      pose proof (lmemA_rset v (mkW (InflGzExlM.el_s1 s (ir_hold r1)) c (irset_next r1 n0))
                    (irset_next (irset_bits (irset_hold r1 0) 0) n0) Mx HMx eq_refl eq_refl eq_refl eq_refl) as HMf.
      cbn [wset_r] in HMf.
      assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
      destruct (exl_X_h v C RNG FP XCh w0 M0 hb g0 _ (InflGzExlM.el_s1 s (ir_hold r1)) c (irset_bits (irset_hold r1 0) 0) n0
                  R3 Mx Tx HH0 HC0 HKx HRx HCLx Enx Ecx Exx HMf C488x
                  (LXA_exlX v s c r1 (InflGzExlM.el_s1 s (ir_hold r1)) (irset_bits (irset_hold r1 0) 0) HX Hm
                     ltac:(unfold InflGzExlM.el_s1; destruct (hcrc_on s); reflexivity)
                     ltac:(unfold InflGzExlM.el_s1; destruct (hcrc_on s); reflexivity)
                     ltac:(unfold InflGzExlM.el_s1; destruct (hcrc_on s); reflexivity)
                     ltac:(unfold InflGzExlM.el_s1; destruct (hcrc_on s); reflexivity) eq_refl eq_refl)
                  HF3
                  ltac:(unfold LVARSA; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold];
                        repeat split; assumption)
                  C504x PIe
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA, InflGzExlM.el_s1; destruct (hcrc_on s);
                        cbn [iset_check iset_length is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  ltac:(cbn [ir_put irset_bits irset_hold]; exact (mfah_step v hb g0 _ _ M0 Mh Mx MFh (MFx (ir_put r1))))
                  ltac:(cbn [ir_put irset_bits irset_hold]; lia) ltac:(InflNb6a.a7nb_in N4))
        as (R4 & M4 & pc4 & MS4 & POST).
      exists R4, M4, pc4. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)).
    Qed.

    (** FEXTRA set with the record, from +0x1098 (bits <= 15; zlib 1.4: the frame cells 488 and 504, next past the
        pad, as InflGzExlA9.exl_fromP) *)
    Lemma exl_fromP_h : forall (w0 : iw) (M0 : word -> option byte) hb g0 g s c r n0 R M,
      Ck6aStmt.ck_tabs_shz0 M -> H <> 0 -> is_mode s = EXLEN -> RECINV v RNG hb g0 g M ->
      LMEMA v (mkW s c (irset_next r n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
      LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R -> cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
      getr R 12 = zw (is_flags s mod 2 ^ 32) ->
      pinvc NI NO WN TOT0 (mkW s c r) -> Z.land (is_flags s) 1024 <> 0 -> ir_bits r <= 15 ->
      same_blocksA (w_s w0) s -> MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r) M0 M ->
      0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw iex_P) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ harm_postA v w0 hb g0 M0 (harm_EXLEN (mkW (iset_head s H) c r, g)) R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s c r n0 R M T HH0 Hm RI HM C504 HX HF HV H1 H12 PI Hf B15 SB0 MF0 N4.
      pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
      pose proof (RGA_of_pinvc v _ PI N4) as RG.
      pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
      assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
      pose proof (InflHdLoop.pinvc_head0 _ _ _ _ _ PI) as Hhd0. cbn [w_s] in Hhd0.
      destruct (iex_pre RNG M R (I0 + ir_next r) (ir_bits r) V21 V19 ltac:(lia) ltac:(lia))
        as (R1 & MS1 & A11 & A14 & A15 & FR1).
      assert (HT1 : hdh v (is_flags s mod 2 ^ 32) (mkW s c r) R1).
      { unfold hdh. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
        split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
        split; [exact A11|]. split; [exact A14|]. split; [exact A15|]. split; [iaA_keepr; exact H12|].
        split; [iaA_keepr; exact F31|].
        split; [exact RG | exact B15]. }
      destruct (iex_loopn v C RNG FP _ s c r n0 R1 M HM HT1)
        as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
      - rewrite (InflHdExl3.harm_EXLEN_run_h s c r g H HH0 r1 Hf HN).
        pose proof (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M HM eq_refl Ep Eo Er) as HM1.
        cbn [wset_r] in HM1.
        assert (Hck : 0 <= is_check s < 2 ^ 64).
        { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
          pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
          unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HC & _). exact HC. }
        destruct (exl_tailG_h w0 M0 hb g0 g s c r1 n0 R2 M T HH0 Hm RI HM1 C504 H1
                    (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)
                    HE2 (InflGzExlA4.pinvc_exl_run NI NO WN TOT0 NI32 NO32 s c r r1 PI Hm Hf HN) Hck SB0
                    ltac:(rewrite Ep; exact MF0) ltac:(InflNb6a.a7nb_in HE2))
          as (R3 & M3 & pc3 & MS3 & POST).
        exists R3, M3, pc3. split; [| exact POST].
        exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
      - rewrite (InflHdExl3.harm_EXLEN_leave_h s c r g H (mkW s c r1) Hf HN).
        pose proof (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M HM eq_refl Ep Eo Er) as HM1.
        cbn [wset_r] in HM1.
        exists R2, M, pca_leave.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        apply (harm_leave_post v RNG w0 hb g0 g M0 M (mkW s c r1) R2 RI);
          [| cbn [w_r]; rewrite Ep; exact MF0 | cbn [w_s]; exact Hhd0].
        unfold loop_postA.
        assert (HMn : LMEMAn v (mkW s c r1) M) by (split; [exists n0; exact HM1 | exact C504]).
        split; [exact (lmemAn_N v _ _ HMn)|].
        split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
        split; [exact SB0 | exact LR].
    Qed.
  End X.
End P19.

Theorem harm_EXLEN_simAT_of : harm_EXTRA_coreAT -> harm_stmtAT EXLEN.
Proof.
  intros XCh. unfold harm_stmtAT. intros v RNG w R M hb g T C FP HH0 HC Hm HE PI HR.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_EXLEN' (ca_flush v) s c r g (ca_hd v) Hm).
  pose proof (recinv_init v RNG hb g M HC HR) as RI.
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504 & C504n).
  pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
  (* zlib 1.4 (driver world): next past the pad is pinvc's own bound (InflArmN6a.NPA_of_pinvc) *)
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ PI) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
  cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
  pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                              & HI0 & I47 & HNI & AmI).
  pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
  pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
  pose proof (InflHdLoop.pinvc_head0 _ _ _ _ _ PI) as Hhd0. cbn [w_s] in Hhd0.
  destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [Hf|Hf].
  { (* FEXTRA clear: to +0xa8c *)
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ (ca_S v) _ _ (la_sc _ _ _ HM)) as CF.
    cbn [is_flags iset_head w_s] in CF.
    assert (Cf : cell s6a_segs M (ca_S v + 28) 4 (is_flags s mod 2 ^ 32)).
    { eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Hf32 : Z.land (is_flags s mod 2 ^ 32) 1024 = 0)
      by (rewrite land_mod32 by first [lia | reflexivity]; exact Hf).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    (* r2 port fix (as          's ExlA5 l.185): the placed InflGzExlA1.iex_noext closes over fewer Section variables
       (no x, no Hx), so the call drops (ca_I0 v + ir_next r) and the Hx ltac:(lia) *)
    destruct (iex_noext M R (ca_S v) (is_flags s mod 2 ^ 32) F29 F25 HS HSa AmS Zs Cf
                ltac:(apply Z.mod_pos_bound; lia) RNG FpS FpSs Hf32) as (R1 & MS1 & A12 & FR1).
    pose proof (lmemA_rset v (mkW s c r) (irset_next r (ir_next r)) M HM eq_refl eq_refl eq_refl eq_refl) as HM0.
    cbn [wset_r] in HM0.
    destruct (exl_fromN_h v C RNG FP XCh (mkW s c r) M hb g g s c r (ir_next r) R1 M T HH0 Hm RI HM0 C504 HX
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                C504n PI Hf ltac:(cbn [w_s]; apply sbA_refl)
                ltac:(cbn [w_r]; apply MFRAMEAH_of; apply MFRAMEA_refl) N4)
      as (R2 & M2 & pc2 & MS2 & POST).
    exists R2, M2, pc2. split; [| exact POST].
    rewrite iex_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2). }
  destruct (iex_nb v C RNG FP s c r R M HM HF HV RG Hf)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  - rewrite (InflHdExl3.harm_EXLEN_run_h s c r g (ca_hd v) HH0 r1 Hf HN).
    assert (NI32 : 0 <= ca_NI v < 2 ^ 32) by lia. assert (NO32 : 0 <= ca_NO v < 2 ^ 32) by lia.
    pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er) as HM1.
    cbn [wset_r] in HM1.
    assert (Hck : 0 <= is_check s < 2 ^ 64).
    { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
      pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
      unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HCk & _). exact HCk. }
    destruct (exl_tailG_h v C RNG FP XCh (mkW s c r) M hb g g s c r1 (ir_next r) R1 M T HH0 Hm RI HM1 C504 C504n
                (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) HH
                (InflGzExlA4.pinvc_exl_run _ _ _ _ NI32 NO32 s c r r1 PI Hm Hf HN) Hck
                ltac:(cbn [w_s]; apply sbA_refl)
                ltac:(cbn [w_r]; rewrite Ep; apply MFRAMEAH_of; apply MFRAMEA_refl)
                ltac:(InflNb6a.a7nb_in HH))
      as (R2 & M2 & pc2 & MS2 & POST).
    exists R2, M2, pc2. split; [| exact POST].
    rewrite iex_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2).
  - rewrite (InflHdExl3.harm_EXLEN_leave_h s c r g (ca_hd v) (mkW s c r1) Hf HN).
    destruct (exl_leaveP v C RNG s c r r1 R M R1 HE MS1 LR Ep Eo Er Ei El) as (R' & M' & pc' & MS & HP).
    exists R', M', pc'. split; [exact MS|].
    exact (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r1)) M R' M' pc' HC
             ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP).
Qed.
End FXG.
