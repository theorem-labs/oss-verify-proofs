(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): FLAGS with the gz_header record, over EXTRA's core:
   harm_FLAGS_simAT_of : harm_EXTRA_coreAT -> InflArmT6a.harm_stmtAT FLAGS.
   - fl_crcG: +0x2158 to +0x21f8, the header crc off or on, on any memory (InflGzFlA4.fl_okX's middle);
   - fl_modeX_h: +0x21f8, mode := TIME, into TIME's loop entry with the record (InflGzRecA7.tm_fromQ_h);
   - fl_okX_h: +0xdec after NEEDBITS(16), the method and the reserved flags good, head = H: flags := hold
     (InflGzFlA1.ifl_ok), head->text := bit 8 of hold (InflGzRecW.ifl_t1), fl_crcG, fl_modeX_h;
   - the two BAD exits store nothing in the record: InflGzFlA4.fl_badX and InflHdLoopA.harm_post_of0A.
   zlib 1.4 (                  , as       's 1.4 InflGzFlA4): STATEMENT CHANGE (no citer outside        's 26 texts):
   fl_crcG, fl_modeX_h and fl_okX_h take the frame-488 cell (S + 108) >> 3 where 1.3.1 had frame 504 = (S + 92) >> 3,
   and the frame-504 cell (S + 56) >> 3 where 1.3.1 had getr R 1 = (S + 48) >> 3; fl_crcG takes a4 = S + 16 (x14, from
   ifl_t1) and gives no ra; fl_modeX_h and fl_okX_h take next past the pad (0 <= ir_next, as FlA4); flags at S + 28,
   check at S + 40; the CRC2 call saves nothing in frame 16; InflA_LlLib in place of InflA_ClR11a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzOsM InflGzTmM InflGzFlM InflGzLib InflArmLib6 InflHdS InflHd2
  InflHdLoop InflHdFl2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflLoop6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require InflNb6a.
Import ListNotations.
Local Open Scope Z_scope.
(*            the zify flag line is #[local] (           , class A: new ports #[local] from the start). *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               speed fix (proof only;      step 3 text-local,     ): LiaFastL ed.4 for every lia of this text (the Hh64 assert
   was 2.258 s u in b9r3). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma dispatch_h_FLAGS' : forall flush s c r g H, is_mode s = FLAGS ->
  dispatch_h ivar_16 flush (whd (mkW s c r) H, g) = harm_FLAGS (mkW (iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with FLAGS by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

Section P22.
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

  (** +0x2158 .. +0x21f8 on any memory after flags := hold: the header crc off or on (zlib 1.4, as InflGzFlA4.fl_okX's
      crc part: a4 = S + 16 from ifl_t0 / ifl_t1 feeds the wrap test; nothing saved in frame 16; check at S + 40; the
      frame cells 488 and 504 are carried through) *)
  Lemma fl_crcG : forall s c r1 n0 (R3 : bvmap 5 word) (Mx : word -> option byte),
    Ck6aStmt.ck_tabs_shz0 Mx ->
    LMEMA v (mkW (InflGzFlM.fl_s1 s (ir_hold r1)) c (irset_next r1 n0)) Mx ->
    cell s6a_segs Mx (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    cell s6a_segs Mx (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    LXA v (mkW s c r1) -> RGA v (mkW s c r1) -> 0 <= is_check s < 2 ^ 64 ->
    LFIXA v R3 -> getr R3 26 = zw (I0 + ir_next r1) -> getr R3 27 = zw (ir_have r1) ->
    getr R3 20 = zw (ir_hold r1) -> getr R3 29 = zw (ir_left r1) -> getr R3 14 = zw (S + 16) ->
    exists R4 Mx',
      mstepsF s6a_segs RNG (mkst R3 (zw ifl_C) Mx s6a_rom) (mkst R4 (zw ifl_F) Mx' s6a_rom)
      /\ Ck6aStmt.ck_tabs_shz0 Mx'
      /\ LMEMA v (mkW (InflGzFlM.fl_s2 s (ir_hold r1)) c (irset_next r1 n0)) Mx'
      /\ cell s6a_segs Mx' (FA + 488) 8 (Z.shiftr (S + 108) 3)
      /\ cell s6a_segs Mx' (FA + 504) 8 (Z.shiftr (S + 56) 3)
      /\ LFIXA v R4 /\ getr R4 26 = zw (I0 + ir_next r1) /\ getr R4 27 = zw (ir_have r1)
      /\ getr R4 29 = zw (ir_left r1)
      /\ (forall p, MFRAMEA v p p Mx Mx').
  Proof using C FP.
    intros s c r1 n0 R3 M1 T1 HM1 C504_1 C504n_1 HX RG Hck HF G21 G24 G26 G30 A14.
    unfold InflGzFlM.fl_s1 in HM1.
    set (s1 := iset_flags s (swrap32 (ir_hold r1))) in *.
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
    assert (Hput1' : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
    pose proof (la_sc _ _ _ HM1) as Sc1.
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as CW4.
    cbn [is_wrap iset_head w_s] in CW4.
    assert (Cw : cell s6a_segs M1 (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M1 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    assert (L512 : Z.land (swrap32 (ir_hold r1)) 512 = Z.land (ir_hold r1) 512)
      by (apply land_swrap32; [lia | reflexivity]).
    clear X1 DZF' DSF' DZS' DNZ DZS DZF.
    destruct (Z.eq_dec (Z.land (ir_hold r1) 512) 0) as [H512|H512];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
    3: {
      (* the header crc on *)
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
      assert (Efl : InflGzFlM.fl_s2 s (ir_hold r1) = iset_check s1 c1)
        by (unfold InflGzFlM.fl_s2, InflGzFlM.fl_s1, hcrc_on; fold s1; cbn [is_flags is_wrap s1 iset_flags];
            unfold s1; cbn [is_flags is_wrap iset_flags]; rewrite L512;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Efl.
      assert (W8 : forall z, 0 <= wrap8 z < 256)
        by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
      assert (Hc1 : 0 <= c1 < 2 ^ 64)
        by (unfold c1; apply InflateInvRun.icrc32_upd_range; constructor; [apply W8 | constructor; [apply W8 | constructor]]).
      pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as Cck.
      cbn [is_check iset_head w_s] in Cck.
      pose proof (ia_fs v _ _ 392 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C416.
      pose proof (ia_fs v _ _ 56 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C56.
      pose proof (la_map_N _ _ _ HM1) as MN. unfold mapped, IA_NFR in MN.
      assert (Hl : 0 <= ir_left r1 < 2 ^ 64) by lia.
      destruct (ifl_hc_on M1 R3 FA S (ir_hold r1) (is_wrap s) F9 F25 G26 A14 HFA HFAa HS HSa Hh64 Hw DS AmS AmF Zs1 Cw
                  RNG FpF FpS FpSs NF (ir_left r1) (is_check s)
                  G30 Hl Hck ltac:(lia) ltac:(lia) DNS ltac:(lia) C416 C56 Cck
                  ltac:(intros y Hy; apply MN; lia) Rnf Am_N H512 H4)
        as (R4 & MS4 & K1 & K10 & K11 & K12 & K20 & K19 & K22 & FR4).
      set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)).
      pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HM1 ltac:(lia) ltac:(cbn; lia) Hput1')
        as K2b.
      pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                    Hput1') as HM2.
      set (M2 := wbytes (wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1))) (zw (NF + 33))
                        (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)))
        in HM2, MS4.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2.
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [exact T1 | lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      assert (Hrdn : rdn s6a_segs M2 (zw (NF + 32)) 2 = Some d).
      { unfold d. apply rdn2_cellsA; [lia | lia | |].
        - unfold M2. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia | cbn; lia
                                             | left; cbn; lia].
        - unfold M2. replace (NF + 32 + 1) with (NF + 33) by lia. apply cell_write_same; [lia | cbn; lia]. }
      destruct (gz_crc_callA2 v C RNG FP _ R4 M2 d ifl_K (is_check s) T2 HM2 Hput1'
                  ltac:(apply ret_ok_even; reflexivity) Hck ltac:(unfold d; cbn; lia) Hrdn K1 ltac:(iaA_keepr; exact F2)
                  K10 K11 K12)
        as (R5 & M3 & MS5 & A10 & A2 & FR5 & HM3 & MF3 & T3 & AG).
      assert (A10' : getr R5 10 = zw c1).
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
      destruct (ifl_hc_ret M3 R5 FA S FK c1 (ir_left r1)
                  ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) A10' ltac:(iaA_keepr; exact K19)
                  ltac:(iaA_keepr; exact K20) ltac:(iaA_keepr; exact K22)
                  HFA HS HSa (ia_FK _ C) Hc1 Hl DS AmS Zs3 C424 C432 C440 C456 C472 C480
                  ltac:(intros y Hy; apply MS3'; lia) RNG FpF FpS FpSs)
        as (R6 & MS6 & B10 & B7 & B30 & B29 & B28 & B31 & B22 & FR6).
      pose proof (lmemA_upd_check v _ M3 c1 C HM3 Hput1') as HM4. cbn [wset_s w_s] in HM4.
      exists R6, (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6))|].
      split; [exact (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                       ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia))|].
      split; [exact HM4|].
      split.
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 488 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      split.
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 504 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504n_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      split; [apply (LFIXA_rest v R3 R6 HF); first [assumption | (iaA_keepr; reflexivity) | (iaA_keepr; assumption)]|].
      split; [iaA_keepr; exact G21|]. split; [iaA_keepr; exact G24|]. split; [exact B30|].
      intros p.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
      eapply MFRAMEA_trans; [| exact (MF3 p)]. unfold M2.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
      apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
    all: assert (Efl : InflGzFlM.fl_s2 s (ir_hold r1) = s1)
           by (unfold InflGzFlM.fl_s2, InflGzFlM.fl_s1, hcrc_on; fold s1; unfold s1; cbn [is_flags is_wrap iset_flags];
               rewrite L512;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: rewrite Efl.
    all: assert (MS4 : exists R4, mstepsF s6a_segs RNG (mkst R3 (zw ifl_C) M1 s6a_rom) (mkst R4 (zw ifl_F) M1 s6a_rom)
                         /\ (forall q, reg_in q [11; 13]%bv = false -> getr R4 q = getr R3 q)).
    1: { destruct (ifl_hc_off M1 R3 FA S (ir_hold r1) G26 Hh64 RNG H512) as (R4 & MS4 & FR4).
         exists R4. split; [exact MS4|].
         intros q Hq. apply FR4. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    2: { destruct (ifl_hc_w0 M1 R3 FA S (ir_hold r1) (is_wrap s) F25 G26 A14 HS HSa Hh64 Hw AmS Zs1 Cw RNG
                     FpS FpSs H512 H4) as (R4 & MS4 & FR4).
         exists R4. split; [exact MS4|].
         intros q Hq. apply FR4. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    all: destruct MS4 as (R4 & MS4 & FR4).
    all: exists R4, M1.
    all: split; [exact MS4|]. all: split; [exact T1|]. all: split; [exact HM1|].
    all: split; [exact C504_1|]. all: split; [exact C504n_1|].
    all: split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
    all: split; [iaA_keepr; exact G21|]. all: split; [iaA_keepr; exact G24|]. all: split; [iaA_keepr; exact G30|].
    all: intros p; apply MFRAMEA_refl.
  Qed.

  Section X.
    Hypothesis XCh : harm_EXTRA_coreAT.

    (** from +0x21f8 with the record: mode := TIME, then TIME's loop entry (zlib 1.4: as InflGzFlA4.fl_modeX) *)
    Lemma fl_modeX_h : forall (w0 : iw) (M0 : word -> option byte) hb g0 g s1 c r1 n0 R M,
      Ck6aStmt.ck_tabs_shz0 M -> H <> 0 -> is_mode s1 = FLAGS -> RECINV v RNG hb g0 g M ->
      LMEMA v (mkW s1 c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
      LXA v (mkW s1 c r1) -> LFIXA v R -> RGA v (mkW s1 c r1) ->
      getr R 26 = zw (I0 + ir_next r1) -> getr R 27 = zw (ir_have r1) -> getr R 29 = zw (ir_left r1) ->
      cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
      pinvc NI NO WN TOT0 (mkW (iset_mode s1 TIME) c (irset_bits (irset_hold r1 0) 0)) ->
      same_blocksA (w_s w0) s1 -> MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M ->
      0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw ifl_F) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ harm_postA v w0 hb g0 M0
             (harm_TIME (mkW (iset_head (iset_mode s1 TIME) H) c (irset_bits (irset_hold r1 0) 0), g)) R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s1 c r1 n0 R M T HH0 Hm RI HM C504 HX HF RG G21 G24 G30 G1 PIe SB0 MF0 N4.
      pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
      pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
      pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      destruct (ifl_mode M R FA S F9 F7 F22' HFA HS HSa AmS Zs C488 ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs)
        as (R2 & MS2 & B19 & B26 & FR2).
      assert (Hput : 0 <= ir_put r1 <= NO) by lia.
      assert (Hput1 : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_upd_mode v (mkW s1 c (irset_next r1 n0)) M TIME C HM Hput1) as HM1.
      cbn [wset_s w_s] in HM1.
      pose proof (lmemA_rset v (mkW (iset_mode s1 TIME) c (irset_next r1 n0))
                    (irset_next (irset_bits (irset_hold r1 0) 0) n0) _ HM1 eq_refl eq_refl eq_refl eq_refl) as HM2.
      cbn [wset_r] in HM2.
      set (M1 := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16182)) in *.
      assert (T1 : ck_tabs_shz0 M1)
        by (exact (ck_tabs_w v C M (S + 8) (Z_to_le_bytes 4 16182) T ltac:(lia) ltac:(cbn; lia)
                     ltac:(intros x Hx; cbn in Hx; right; right; right; lia))).
      assert (C504_1 : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3))
        by (unfold M1; apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (C504n_1 : cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3))
        by (unfold M1; apply cell_write_other; [exact G1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (MFw : MFRAMEA v (ir_put r1) (ir_put r1) M M1)
        by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
      pose proof (recinv_mf v C RNG hb g0 g M M1 (ir_put r1) RI Hput MFw) as RI1.
      pose proof (mfah_step v hb g0 _ _ M0 M M1 MF0 MFw) as MF1.
      destruct (tm_fromQ_h v C RNG FP XCh w0 M0 hb g0 g (iset_mode s1 TIME) c (irset_bits (irset_hold r1 0) 0) n0 R2 M1
                  T1 HH0 eq_refl RI1 HM2 C504_1
                  (LXA_flX v s1 c r1 s1 _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold];
                        iaA_keepr; repeat split; assumption)
                  C504n_1 PIe ltac:(cbn [ir_bits irset_bits]; lia)
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
                        cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) ltac:(InflNb6a.a7nb_in N4))
        as (R3 & M3 & pc3 & MS3 & POST).
      exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
    Qed.

    (** from +0xdec after NEEDBITS(16), the method and the reserved flags good, head = H (zlib 1.4: flags at S + 28;
        head->text from +0x208c, InflGzRecW.ifl_t1 at 1.4, a4 := S + 16) *)
    Lemma fl_okX_h : forall (w0 : iw) (M0 : word -> option byte) hb g0 g s c r1 n0 R1 M,
      Ck6aStmt.ck_tabs_shz0 M -> H <> 0 -> is_mode s = FLAGS -> RECINV v RNG hb g0 g M ->
      LMEMA v (mkW s c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
      cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
      LXA v (mkW s c r1) -> ose v (mkW s c r1) R1 ->
      ir_hold r1 mod 2 ^ 8 = 8 -> Z.land (ir_hold r1) 57344 = 0 ->
      pinvc NI NO WN TOT0 (mkW (iset_mode (InflGzFlM.fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)) ->
      0 <= is_check s < 2 ^ 64 ->
      same_blocksA (w_s w0) s -> MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M ->
      0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R1 (zw ifl_X) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ harm_postA v w0 hb g0 M0
             (harm_TIME (mkW (iset_head (iset_mode (InflGzFlM.fl_s2 s (ir_hold r1)) TIME) H) c
                             (irset_bits (irset_hold r1 0) 0),
                         gzh_set_text g (Z.land (Z.shiftr (ir_hold r1) 8) 1)))
             R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s c r1 n0 R1 M T HH0 Hm RI HM C504 C504n HX HH Hm8 Hres PIe Hck SB0 MF0 N4.
      pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G1 & RG & B16).
      cbn [w_r] in G21, G24, G26, G19, G30, B16.
      pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
      assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
        by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
      assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      (* flags := hold *)
      destruct (ifl_ok M R1 S (ir_hold r1) F25 F29 G26 HS HSa Hh64 AmS Zs ltac:(intros y Hy; apply MS; lia) RNG FpS FpSs
                  Hm8 Hres) as (R2 & MS2 & FR2).
      assert (Hput : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_upd_flags v (mkW s c (irset_next r1 n0)) M (swrap32 (ir_hold r1)) C HM Hput) as HM1.
      cbn [wset_s w_s] in HM1. rewrite bytes4_swrap32 in HM1.
      set (M1 := wbytes M (zw (S + 28)) (Z_to_le_bytes 4 (ir_hold r1))) in HM1, MS2.
      assert (T1 : ck_tabs_shz0 M1)
        by (exact (ck_tabs_w v C M (S + 28) (Z_to_le_bytes 4 (ir_hold r1)) T ltac:(lia) ltac:(cbn; lia)
                     ltac:(intros x Hx; cbn in Hx; right; right; right; lia))).
      assert (C488_1 : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3))
        by (unfold M1; apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (C504_1 : cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3))
        by (unfold M1; apply cell_write_other; [exact C504n | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (C504_1' : cell s6a_segs M1 (FA + 504) 8 ((S + 56) / 2 ^ 3))
        by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504_1).
      assert (MFw : MFRAMEA v (ir_put r1) (ir_put r1) M M1)
        by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
      pose proof (recinv_mf v C RNG hb g0 g M M1 (ir_put r1) RI Hput1 MFw) as RI1.
      pose proof (mfah_step v hb g0 _ _ M0 M M1 MF0 MFw) as MF1.
      destruct (rec_facts v C RNG hb g0 g M1 _ RI1 HM1)
        as (C48 & Hhd & Hhda & AmH & ZH & WH & DSH & DFH & DNH & FpH & FpHs & Himg & HCg).
      pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
      pose proof (ia_fs v _ _ 384 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C384.
      (* head->text := bit 8 of hold; a4 := S + 16 *)
      destruct (ifl_t1 M1 R2 FA S H (ir_hold r1) ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25)
                  ltac:(iaA_keepr; exact F31) ltac:(iaA_keepr; exact G26) HFA HS HSa Hh64 AmS Zs1 C504_1' C384 C48 Hhd
                  Hhda AmH ZH WH RNG FpF FpS FpSs FpH FpHs) as (R3 & MS3 & A14 & FR3).
      set (t := Z.land (Z.shiftr (ir_hold r1) 8) 1).
      rewrite (InflHdFl2.bit8 (ir_hold r1) ltac:(lia)) in MS3. fold t in MS3.
      replace (zw H) with (zw (H + 0)) in MS3 by (rewrite Z.add_0_r; reflexivity).
      assert (Ht : 0 <= t < 2).
      { unfold t. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
      pose proof RI1 as (_ & _ & HR1 & _).
      pose proof (hrepA6_text v RNG hb g M1 t HCg HR1 Ht) as HR2.
      pose proof (recinv_rec v C RNG hb g0 g (gzh_set_text g t) M1 0 (Z_to_le_bytes 4 t) (ir_put r1)
                    RI1 ltac:(lia) ltac:(cbn; lia) Hput1 HR2
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)) as RI2.
      pose proof (lmemA_hrec v C RNG _ hb g M1 0 (Z_to_le_bytes 4 t) HM1 HCg Himg AmH
                    ltac:(intros y Hy; apply WH; lia) ltac:(lia) ltac:(cbn; lia) Hput) as HM2.
      set (M2 := wbytes M1 (zw (H + 0)) (Z_to_le_bytes 4 t)) in HM2, MS3, RI2.
      assert (T2 : ck_tabs_shz0 M2)
        by (unfold M2; apply (ck_tabs_rec M1 (H + 0) 80); [unfold amem_rng in *; lia | lia | cbn; lia | exact T1]).
      assert (C488_2 : cell s6a_segs M2 (FA + 488) 8 (Z.shiftr (S + 108) 3))
        by (unfold M2; apply cell_write_other; [exact C488_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (C504_2 : cell s6a_segs M2 (FA + 504) 8 (Z.shiftr (S + 56) 3))
        by (unfold M2; apply cell_write_other; [exact C504_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (MF2 : MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M2).
      { eapply MFRAMEAH_trans;
          [exact MF1
          | unfold M2; apply (mfah_rec v hb g0 _ M1 M1 0 (Z_to_le_bytes 4 t));
            [apply MFRAMEAH_of; apply MFRAMEA_refl | lia | cbn; lia | lia | lia]
          | intros x Hx; exact Hx]. }
      destruct (fl_crcG s c r1 n0 R3 M2 T2 HM2 C488_2 C504_2 HX RG Hck
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact G24) ltac:(iaA_keepr; exact G26)
                  ltac:(iaA_keepr; exact G30) A14)
        as (R4 & Mx & MS4 & Tx & HMx & C488x & C504x & HF4 & A21 & A24 & A30 & MFx).
      pose proof (recinv_mf v C RNG hb g0 _ M2 Mx (ir_put r1) RI2 Hput1 (MFx (ir_put r1))) as RIx.
      pose proof (LXA_flset v s c r1 _ HX Hm (swrap32_range (ir_hold r1))) as HX1.
      destruct (fl_modeX_h w0 M0 hb g0 (gzh_set_text g t) (InflGzFlM.fl_s2 s (ir_hold r1)) c r1 n0 R4 Mx Tx HH0
                  ltac:(unfold InflGzFlM.fl_s2, InflGzFlM.fl_s1;
                        destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))); exact Hm)
                  RIx HMx C488x
                  ltac:(unfold InflGzFlM.fl_s2, InflGzFlM.fl_s1;
                        destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))); exact HX1)
                  HF4
                  ltac:(unfold InflGzFlM.fl_s2, InflGzFlM.fl_s1;
                        destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))); exact RG)
                  A21 A24 A30 C504x PIe
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA, InflGzFlM.fl_s2, InflGzFlM.fl_s1;
                        destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1))));
                        cbn [iset_check iset_flags is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  (mfah_step v hb g0 _ _ M0 M2 Mx MF2 (MFx (ir_put r1))) N4)
        as (R5 & M5 & pc5 & MS5 & POST).
      exists R5, M5, pc5. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3
               (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5))).
    Qed.
  End X.
End P22.

Theorem harm_FLAGS_simAT_of : harm_EXTRA_coreAT -> harm_stmtAT FLAGS.
Proof.
  intros XCh. unfold harm_stmtAT. intros v RNG w R M hb g T C FP HH0 HC Hm HE PI HR.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_FLAGS' (ca_flush v) s c r g (ca_hd v) Hm).
  pose proof (recinv_init v RNG hb g M HC HR) as RI.
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504 & C504n).
  (* zlib 1.4 (driver world): next past the pad is pinvc's own bound (InflArmN6a.NPA_of_pinvc) *)
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ PI) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  pose proof (InflHdLoop.pinvc_head0 _ _ _ _ _ PI) as Hhd0. cbn [w_s] in Hhd0.
  pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
  assert (NI32 : 0 <= ca_NI v < 2 ^ 32) by lia. assert (NO32 : 0 <= ca_NO v < 2 ^ 32) by lia.
  destruct (ifl_nb v C RNG FP s c r R M HM HF HV RG)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  2: { rewrite (InflHdFl2.harm_FLAGS_leave_h s c r g (ca_hd v) (mkW s c r1) HN).
       assert (HP : arm_postA v (mkW s c r) M (ALeave (mkW s c r1)) R1 M pca_leave).
       { cbn [arm_postA]. split; [reflexivity|].
         split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
         unfold loop_postA.
         split; [exact (lmemAn_N v _ _ (lmemAn_rset v (mkW s c r) r1 M (lmemAn_of v _ _ HM C504) Ep Eo Er))|].
         split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
         split; [apply sbA_refl | exact LR]. }
       exists R1, M, pca_leave. split; [rewrite ifl_A_eq; exact MS1|].
       exact (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r1)) M R1 M pca_leave HC
                ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP). }
  pose proof HH as (_ & _ & _ & _ & _ & _ & _ & RG1 & _).
  pose proof RG1 as (_ & _ & _ & Rb1 & Rhold1 & _). cbn [w_r] in Rb1, Rhold1.
  assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
    by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
  pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er) as HM1.
  cbn [wset_r] in HM1.
  pose proof (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) as HX1.
  assert (L255 : Z.land (swrap32 (ir_hold r1)) 255 = ir_hold r1 mod 2 ^ 8).
  { rewrite land_swrap32 by first [lia | reflexivity]. change 255 with (Z.ones 8). apply Z.land_ones. lia. }
  assert (LRES : Z.land (swrap32 (ir_hold r1)) 57344 = Z.land (ir_hold r1) 57344)
    by (apply land_swrap32; [lia | reflexivity]).
  destruct (fl_badX v C RNG FP (mkW s c r) M R s c r1 (ir_next r) R1 M ltac:(rewrite ifl_A_eq; exact MS1) HM1 HX1 Hm HH
              ltac:(cbn [w_s]; apply sbA_refl) ltac:(cbn [w_r]; apply mfA_refl) ltac:(cbn [w_r]; exact Ep))
    as (BM & BF).
  destruct (Z.eq_dec (ir_hold r1 mod 2 ^ 8) 8) as [M8|M8].
  2: { rewrite (InflHdFl2.harm_FLAGS_bad_h s c r g (ca_hd v) r1 MSG_unknown_compression_method HN);
         [| left; split; [rewrite L255; exact M8 | reflexivity]].
       destruct (BM M8) as (R' & M' & pc' & MS & HP).
       exists R', M', pc'. split; [exact MS|].
       exact (harm_post_of0A v C RNG hb g (mkW s c r)
                (ARun tt (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD)
                              (icset_msg c MSG_unknown_compression_method) r1)) M R' M' pc' HC
                ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP). }
  destruct (Z.eq_dec (Z.land (ir_hold r1) 57344) 0) as [F0|F0].
  2: { rewrite (InflHdFl2.harm_FLAGS_bad_h s c r g (ca_hd v) r1 MSG_unknown_header_flags_set HN);
         [| right; split; [rewrite L255; exact M8 | split; [rewrite LRES; exact F0 | reflexivity]]].
       destruct (BF M8 F0) as (R' & M' & pc' & MS & HP).
       exists R', M', pc'. split; [exact MS|].
       exact (harm_post_of0A v C RNG hb g (mkW s c r)
                (ARun tt (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD)
                              (icset_msg c MSG_unknown_header_flags_set) r1)) M R' M' pc' HC
                ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP). }
  rewrite (InflHdFl2.harm_FLAGS_run_h s c r g (ca_hd v) HH0 r1 HN ltac:(rewrite L255; exact M8)
             ltac:(rewrite LRES; exact F0)).
  assert (Hck : 0 <= is_check s < 2 ^ 64).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HCk & _). exact HCk. }
  destruct (fl_okX_h v C RNG FP XCh (mkW s c r) M hb g g s c r1 (ir_next r) R1 M T HH0 Hm RI HM1 C504 C504n HX1 HH M8 F0
              (pinvc_fl_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN ltac:(rewrite L255; exact M8)
                 ltac:(rewrite LRES; exact F0)) Hck ltac:(cbn [w_s]; apply sbA_refl)
              ltac:(cbn [w_r]; rewrite Ep; apply MFRAMEAH_of; apply MFRAMEA_refl)
              ltac:(InflNb6a.a7nb_in HH))
    as (R2 & M2 & pc2 & MS2 & POST).
  exists R2, M2, pc2. split; [| exact POST].
  rewrite ifl_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2).
Qed.
End FXG.
