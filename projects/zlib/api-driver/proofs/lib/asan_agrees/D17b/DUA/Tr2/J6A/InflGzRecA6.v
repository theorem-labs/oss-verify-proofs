(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): OS with the gz_header record, over EXTRA's core:
   harm_OS_simAT_of : harm_EXTRA_coreAT -> InflArmT6a.harm_stmtAT OS.
   - recinv_rec2: two scalar stores into the record (head->xflags, head->os);
   - os_crcG: +0x6c8 to +0x784, the header crc off or on, on any memory (InflGzOsA4.os_tailG's middle);
   - os_modeX_h: +0x784, mode := EXLEN, into EXLEN's code with the record (InflGzRecA4.exl_fromN_h / InflGzRecA5.exl_fromP_h);
   - os_tailG_h: +0x670 after NEEDBITS(16), head = H: the two stores (InflGzRecW.ios_t1), os_crcG, os_modeX_h;
   - os_fromQ_h: OS's loop entry +0x95c with the record (TIME falls in there).
   zlib 1.4 (                  , as       's 1.4 InflGzOsA4 / OsA5): STATEMENT CHANGE (no citer outside        's 26
   texts; InflGzRecA7 is the one citer of os_fromQ_h): os_crcG, os_modeX_h, os_tailG_h and os_fromQ_h take the
   frame-488 cell (S + 108) >> 3 where 1.3.1 had frame 504 = (S + 92) >> 3, and the frame-504 cell (S + 56) >> 3 where
   1.3.1 had getr R 1 = (S + 48) >> 3; os_modeX_h, os_tailG_h and os_fromQ_h take next past the pad (0 <= ir_next, as
   OsA4 / OsA5); flags at S + 28, check at S + 40; the CRC2 call saves nothing in frame 16; InflA_LlLib in place of
   InflA_ClR11a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzExlM InflGzOsM InflGzLib InflArmLib6 InflHdS InflHd2 InflHdLoop
  InflHdOs2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzFlA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflLoop6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzRecW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require InflNb6a.
Import ListNotations.
Local Open Scope Z_scope.
(*            the zify flag line is #[local] (           , class A: new ports #[local] from the start). *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               speed fix (proof only;      step 3 text-local,     ): LiaFastL ed.4 for every lia of this text (the Hh64 assert
   was 2.333 s u in b9r3). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma dispatch_h_OS' : forall flush s c r g H, is_mode s = OS ->
  dispatch_h ivar_16 flush (whd (mkW s c r) H, g) = harm_OS (mkW (iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with OS by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

Section R2.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Local Abbreviation NO := (ca_NO v).
  Local Abbreviation H := (ca_hd v).

  (** two scalar stores into the record: g' keeps g's buffers and caps *)
  Lemma recinv_rec2 : forall hb g0 g g' M (o1 o2 : Z) (b1 b2 : list byte) p, RECINV v RNG hb g0 g M ->
    0 <= o1 -> o1 + Z.of_nat (length b1) <= 80 -> 0 <= o2 -> o2 + Z.of_nat (length b2) <= 80 -> 0 <= p <= NO ->
    hrepA6 (wbytes (wbytes M (zw (H + o1)) b1) (zw (H + o2)) b2) H hb g' ->
    gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g -> gzh_comment g' = gzh_comment g ->
    gzh_extra_max g' = gzh_extra_max g -> gzh_name_max g' = gzh_name_max g -> gzh_comm_max g' = gzh_comm_max g ->
    RECINV v RNG hb g0 g' (wbytes (wbytes M (zw (H + o1)) b1) (zw (H + o2)) b2).
  Proof using C.
    intros hb g0 g g' M o1 o2 b1 b2 p (HC0 & HK & HR & HCL & En & Ec & Ex) Ho1 Hb1 Ho2 Hb2 Hp HR' E1 E2 E3 E4 E5 E6.
    pose proof HR as (Hh0 & _ & Hh80 & _).
    assert (HK' : ZiHdKept.hrel g0 g')
      by exact (ZiHdKept.hrel_trans g0 g g' HK (ZiHdKept.hrel_set_scalar g g' E1 E2 E3 E4 E5 E6)).
    split; [exact HC0|]. split; [exact HK'|]. split; [exact HR'|].
    split; [| split; [rewrite E2; exact En|]; split; [rewrite E3; exact Ec | rewrite E1; exact Ex]].
    refine (CLRSA_step v C RNG hb g0 g g' M _ p p HC0 HK HR ltac:(lia) ltac:(lia)
              (mfah_rec v hb g p M _ o2 b2
                 (mfah_rec v hb g p M M o1 b1 ltac:(apply MFRAMEAH_of; apply MFRAMEA_refl) Ho1 Hb1 ltac:(lia) ltac:(lia))
                 Ho2 Hb2 ltac:(lia) ltac:(lia)) HCL
              (CLRSA_noclr hb g g' _ _) _ _ _).
    - unfold InflHdS.NOCLR. rewrite E1, E2, E3. split; [|split]; intros N; exact N.
    - intros N1 N2. rewrite E1 in N2. exfalso. exact (N1 N2).
    - intros N1 N2. rewrite E2 in N2. exfalso. exact (N1 N2).
    - intros N1 N2. rewrite E3 in N2. exfalso. exact (N1 N2).
  Qed.
End R2.

Section P20.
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

  (** +0x6c8 .. +0x784 on any memory: the header crc off or on (zlib 1.4, as InflGzOsA4.os_tailG's crc part: nothing
      saved in frame 16; check at S + 40; flags at S + 28; the frame cells 488 and 504 are carried through) *)
  Lemma os_crcG : forall s c r1 n0 (R2 : bvmap 5 word) (Mx : word -> option byte),
    Ck6aStmt.ck_tabs_shz0 Mx ->
    LMEMA v (mkW s c (irset_next r1 n0)) Mx -> cell s6a_segs Mx (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    cell s6a_segs Mx (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    LXA v (mkW s c r1) -> RGA v (mkW s c r1) -> 0 <= is_check s < 2 ^ 64 ->
    LFIXA v R2 -> getr R2 26 = zw (I0 + ir_next r1) -> getr R2 27 = zw (ir_have r1) ->
    getr R2 20 = zw (ir_hold r1) -> getr R2 29 = zw (ir_left r1) ->
    exists R3 Mx',
      mstepsF s6a_segs RNG (mkst R2 (zw ios_C) Mx s6a_rom) (mkst R3 (zw ios_F) Mx' s6a_rom)
      /\ Ck6aStmt.ck_tabs_shz0 Mx'
      /\ LMEMA v (mkW (InflGzOsM.os_s1 s (ir_hold r1)) c (irset_next r1 n0)) Mx'
      /\ cell s6a_segs Mx' (FA + 488) 8 (Z.shiftr (S + 108) 3)
      /\ cell s6a_segs Mx' (FA + 504) 8 (Z.shiftr (S + 56) 3)
      /\ LFIXA v R3 /\ getr R3 26 = zw (I0 + ir_next r1) /\ getr R3 27 = zw (ir_have r1)
      /\ getr R3 29 = zw (ir_left r1)
      /\ getr R3 19 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall p, MFRAMEA v p p Mx Mx').
  Proof using C FP.
    intros s c r1 n0 R2 M T HM C504 C504n HX RG Hck HF G21 G24 G26 G30.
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
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    (* flags byte 1, wrap *)
    pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as CF. cbn [is_flags iset_head w_s] in CF.
    assert (Cf : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    set (fb := (is_flags s mod 2 ^ 32 / 2 ^ 8) mod 2 ^ 8).
    assert (Cfb : cell s6a_segs M (S + 28 + 1) 1 fb).
    { pose proof (cell_byte1 M (S + 28) _ Cf) as Cb. unfold fb.
      eapply cell_mod; [exact Cb | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Hfb : 0 <= fb < 256) by (unfold fb; apply Z.mod_pos_bound; lia).
    assert (E512 : Z.land fb 2 = 0 <-> Z.land (is_flags s) 512 = 0).
    { unfold fb. rewrite fb_512. rewrite land_mod32 by first [reflexivity | lia]. reflexivity. }
    (*               (proof only): reflexivity first on land_mod32's side goals; the failing whole-context lia on the
       Z.land goal made this sentence 1.844 s u in b9r4 (RecA7's twin sentence 2.027 s) *)
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as CW4.
    cbn [is_wrap iset_head w_s] in CW4.
    assert (Cw : cell s6a_segs M (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    clear X1 DZF' DSF' DZS' DNZ DZS DZF.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [H512|H512];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
    3: {
      (* the header crc on *)
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
      assert (Eos : InflGzOsM.os_s1 s (ir_hold r1) = iset_check s c1)
        by (unfold InflGzOsM.os_s1, hcrc_on;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Eos.
      assert (W8 : forall z, 0 <= wrap8 z < 256)
        by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
      assert (Hc1 : 0 <= c1 < 2 ^ 64)
        by (unfold c1; apply InflateInvRun.icrc32_upd_range; constructor; [apply W8 | constructor; [apply W8 | constructor]]).
      pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as Cck.
      cbn [is_check iset_head w_s] in Cck.
      pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
      pose proof (ia_fs v _ _ 56 _ HM ltac:(unfold ia_fslots; ia_inl)) as C56.
      pose proof (la_map_N _ _ _ HM) as MN. unfold mapped, IA_NFR in MN.
      assert (Hl : 0 <= ir_left r1 < 2 ^ 64) by lia.
      destruct (ios_hc_on M R2 FA S fb (is_wrap s) F9 F25 F29 HFA HFAa HS HSa Hfb Hw DS AmS AmF Zs Cfb C400 Cw RNG
                  FpF FpS FpSs NF (ir_hold r1) (ir_left r1) (is_check s)
                  G26 G30 Hh64 Hl Hck ltac:(lia) ltac:(lia) DNS ltac:(lia)
                  C416 C56 Cck ltac:(intros y Hy; apply MN; lia) Rnf Am_N
                  ltac:(intros E; apply H512; apply E512; exact E) H4)
        as (R3 & MS3 & K1 & K10 & K11 & K12 & K23 & K20 & K22 & K19 & FR3).
      set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)).
      assert (Hput1' : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HM ltac:(lia) ltac:(cbn; lia) Hput1')
        as K2b.
      pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                    Hput1') as HM2.
      set (M2 := wbytes (wbytes M (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1))) (zw (NF + 33))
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
      destruct (gz_crc_callA2 v C RNG FP _ R3 M2 d ios_K (is_check s) T2 HM2 Hput1'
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
      destruct (ios_hc_ret M3 R4 FA S FK c1 (ir_left r1)
                  ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) A10' ltac:(iaA_keepr; exact K20)
                  ltac:(iaA_keepr; exact K23) ltac:(iaA_keepr; exact K22)
                  HFA HS HSa (ia_FK _ C) Hc1 Hl DS AmS Zs3 C424 C432 C440 C456 C472 C480
                  ltac:(intros y Hy; apply MS3'; lia) RNG FpF FpS FpSs)
        as (R5 & MS5 & B10 & B7 & B30 & B29 & B28 & B31 & B22 & FR5).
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
        apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      split.
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 504 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504n | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      split; [apply (LFIXA_rest v R2 R5 HF); first [assumption | (iaA_keepr; reflexivity) | (iaA_keepr; assumption)]|].
      split; [iaA_keepr; exact G21|]. split; [iaA_keepr; exact G24|]. split; [exact B30|].
      split; [iaA_keepr; exact K19|].
      intros p.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
      eapply MFRAMEA_trans; [| exact (MF3 p)]. unfold M2.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
      apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
    all: assert (Eos : InflGzOsM.os_s1 s (ir_hold r1) = s)
           by (unfold InflGzOsM.os_s1, hcrc_on;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: rewrite Eos.
    all: assert (MS3 : exists R3, mstepsF s6a_segs RNG (mkst R2 (zw ios_C) M s6a_rom) (mkst R3 (zw ios_F) M s6a_rom)
                         /\ getr R3 19 = zw ((S + 28) / 2 ^ 3 + 2147450880)
                         /\ (forall q, reg_in q [11; 13; 19]%bv = false -> getr R3 q = getr R2 q)).
    1: { destruct (ios_hc_off M R2 FA S fb (is_wrap s) F25 F29
                     HFA HS HSa Hfb Hw AmS Zs Cfb RNG FpS FpSs ltac:(apply E512; exact H512)) as (R3 & MS3 & A19 & FR3).
         exists R3. split; [exact MS3|]. split; [exact A19|].
         intros q Hq. apply FR3. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    2: { exact (ios_hc_w0 M R2 FA S fb (is_wrap s) F9 F25 F29 HFA HS HSa Hfb Hw AmS Zs Cfb C400 Cw RNG FpF FpS FpSs
                  ltac:(intros E; apply H512; apply E512; exact E) H4). }
    all: destruct MS3 as (R3 & MS3 & A19 & FR3).
    all: exists R3, M.
    all: split; [exact MS3|]. all: split; [exact T|]. all: split; [exact HM|].
    all: split; [exact C504|]. all: split; [exact C504n|].
    all: split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
    all: split; [iaA_keepr; exact G21|]. all: split; [iaA_keepr; exact G24|]. all: split; [iaA_keepr; exact G30|].
    all: split; [exact A19|].
    all: intros p; apply MFRAMEA_refl.
  Qed.

  Section X.
    Hypothesis XCh : harm_EXTRA_coreAT.

    (** from +0x784 with the record: mode := EXLEN, then EXLEN's code (zlib 1.4: as InflGzOsA4.os_modeX) *)
    Lemma os_modeX_h : forall (w0 : iw) (M0 : word -> option byte) hb g0 g s1 c r1 n0 R M,
      Ck6aStmt.ck_tabs_shz0 M -> H <> 0 -> is_mode s1 = OS -> RECINV v RNG hb g0 g M ->
      LMEMA v (mkW s1 c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
      LXA v (mkW s1 c r1) -> LFIXA v R -> RGA v (mkW s1 c r1) ->
      getr R 26 = zw (I0 + ir_next r1) -> getr R 27 = zw (ir_have r1) -> getr R 29 = zw (ir_left r1) ->
      cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) -> getr R 19 = zw ((S + 28) / 2 ^ 3 + 2147450880) ->
      pinvc NI NO WN TOT0 (mkW (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0)) ->
      same_blocksA (w_s w0) s1 -> MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M ->
      0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw ios_F) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ harm_postA v w0 hb g0 M0
             (harm_EXLEN (mkW (iset_head (iset_mode s1 EXLEN) H) c (irset_bits (irset_hold r1 0) 0), g)) R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s1 c r1 n0 R M T HH0 Hm RI HM C504 HX HF RG G21 G24 G30 G1 G19 PIe SB0 MF0 N4.
      pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
      pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
      pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
      pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as CF.
      cbn [is_flags iset_head w_s] in CF.
      assert (Cf : cell s6a_segs M (S + 28) 4 (is_flags s1 mod 2 ^ 32)).
      { eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
      assert (Hf32 : 0 <= is_flags s1 mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
      assert (L1024 : Z.land (is_flags s1 mod 2 ^ 32) 1024 = Z.land (is_flags s1) 1024)
        by (apply land_mod32; [lia | reflexivity]).
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      assert (Hput : 0 <= ir_put r1 <= NO) by lia.
      assert (Hput1 : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_upd_mode v (mkW s1 c (irset_next r1 n0)) M EXLEN C HM Hput1) as HM1.
      cbn [wset_s w_s] in HM1.
      pose proof (lmemA_rset v (mkW (iset_mode s1 EXLEN) c (irset_next r1 n0))
                    (irset_next (irset_bits (irset_hold r1 0) 0) n0) _ HM1 eq_refl eq_refl eq_refl eq_refl) as HM2.
      cbn [wset_r] in HM2.
      set (M1 := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16184)) in *.
      assert (T1 : ck_tabs_shz0 M1)
        by (exact (ck_tabs_w v C M (S + 8) (Z_to_le_bytes 4 16184) T ltac:(lia) ltac:(cbn; lia)
                     ltac:(intros x Hx; cbn in Hx; right; right; right; lia))).
      assert (C504_1 : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3))
        by (unfold M1; apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (C504n_1 : cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3))
        by (unfold M1; apply cell_write_other; [exact G1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (MFw : MFRAMEA v (ir_put r1) (ir_put r1) M M1)
        by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
      pose proof (recinv_mf v C RNG hb g0 g M M1 (ir_put r1) RI Hput MFw) as RI1.
      pose proof (mfah_step v hb g0 _ _ M0 M M1 MF0 MFw) as MF1.
      assert (HX1 : LXA v (mkW (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0)))
        by exact (LXA_osX v s1 c r1 s1 _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      assert (SB1 : same_blocksA (w_s w0) (iset_mode s1 EXLEN)).
      { eapply sbA_trans; [exact SB0 |]. unfold same_blocksA. cbn [iset_mode is_self_blk is_window_blk is_wbits].
        repeat split; reflexivity. }
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
      destruct (Z.eq_dec (Z.land (is_flags s1) 1024) 0) as [Hf|Hf].
      - destruct (ios_mode_n M R FA S (is_flags s1 mod 2 ^ 32) F9 F7 F22' G19 F29 HFA HS HSa Hf32 AmS Zs C488 Cf
                    ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs ltac:(rewrite L1024; exact Hf))
          as (R2 & MS2 & B26 & B19 & B12 & FR2).
        fold M1 in MS2.
        destruct (exl_fromN_h v C RNG FP XCh w0 M0 hb g0 g (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0) n0 R2 M1
                    T1 HH0 eq_refl RI1 HM2 C504_1 HX1
                    ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    ltac:(unfold LVARSA; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold];
                          iaA_keepr; repeat split; assumption)
                    C504n_1 PIe ltac:(cbn [is_flags iset_mode]; exact Hf) SB1
                    ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) ltac:(InflNb6a.a7nb_in N4))
          as (R3 & M3 & pc3 & MS3 & POST).
        exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
      - destruct (ios_mode_p M R FA S (is_flags s1 mod 2 ^ 32) F9 F7 F22' G19 F29 HFA HS HSa Hf32 AmS Zs C488 Cf
                    ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs ltac:(rewrite L1024; exact Hf))
          as (R2 & MS2 & B26 & B19 & B12 & FR2).
        fold M1 in MS2.
        destruct (exl_fromP_h v C RNG FP XCh w0 M0 hb g0 g (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0) n0 R2 M1
                    T1 HH0 eq_refl RI1 HM2 C504_1 HX1
                    ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    ltac:(unfold LVARSA; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold];
                          iaA_keepr; repeat split; assumption)
                    C504n_1 ltac:(cbn [is_flags iset_mode]; exact B12)
                    PIe ltac:(cbn [is_flags iset_mode]; exact Hf) ltac:(cbn [ir_bits irset_bits]; lia) SB1
                    ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) ltac:(InflNb6a.a7nb_in N4))
          as (R3 & M3 & pc3 & MS3 & POST).
        exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
    Qed.

    (** from +0x670 after NEEDBITS(16), head = H: head->xflags, head->os, the crc, mode := EXLEN (zlib 1.4: the two
        stores from +0x674, InflGzRecW.ios_t1 at 1.4) *)
    Lemma os_tailG_h : forall (w0 : iw) (M0 : word -> option byte) hb g0 g s c r1 n0 R1 M,
      Ck6aStmt.ck_tabs_shz0 M -> H <> 0 -> is_mode s = OS -> RECINV v RNG hb g0 g M ->
      LMEMA v (mkW s c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
      cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
      LXA v (mkW s c r1) -> ose v (mkW s c r1) R1 ->
      pinvc NI NO WN TOT0 (mkW (iset_mode (InflGzOsM.os_s1 s (ir_hold r1)) EXLEN) c (irset_bits (irset_hold r1 0) 0)) ->
      0 <= is_check s < 2 ^ 64 ->
      same_blocksA (w_s w0) s -> MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M ->
      0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R1 (zw ios_X) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ harm_postA v w0 hb g0 M0
             (harm_EXLEN (mkW (iset_head (iset_mode (InflGzOsM.os_s1 s (ir_hold r1)) EXLEN) H) c
                              (irset_bits (irset_hold r1 0) 0),
                          gzh_set_os (gzh_set_xflags g (Z.land (ir_hold r1) 255)) (swrap32 (Z.shiftr (ir_hold r1) 8))))
             R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s c r1 n0 R1 M T HH0 Hm RI HM C504 C504n HX HH PIe Hck SB0 MF0 N4.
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
      assert (C504n' : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3))
        by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504n).
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      destruct (rec_facts v C RNG hb g0 g M _ RI HM)
        as (C48 & Hhd & Hhda & AmH & ZH & WH & DSH & DFH & DNH & FpH & FpHs & Himg & HCg).
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      (* head->xflags := hold & 0xff, head->os := hold >> 8 *)
      destruct (ios_t1 M R1 FA S H (ir_hold r1) F9 F25 F31 G26 HFA HS HSa Hh64 AmS Zs C504n' C48 Hhd Hhda AmH ZH WH RNG
                  FpF FpS FpSs FpH FpHs) as (R2 & MS2 & FR2).
      set (xf := Z.land (ir_hold r1) 255). set (os := swrap32 (Z.shiftr (ir_hold r1) 8)).
      assert (Exf : Z_to_le_bytes 4 (ir_hold r1 mod 2 ^ 8) = Z_to_le_bytes 4 xf).
      { unfold xf. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
      assert (Eos : Z_to_le_bytes 4 (ir_hold r1 / 2 ^ 8) = Z_to_le_bytes 4 os).
      { unfold os. rewrite InflGzFlA4.bytes4_swrap32, Z.shiftr_div_pow2 by lia. reflexivity. }
      rewrite Exf, Eos in MS2.
      assert (Hxf : - 2 ^ 31 <= xf < 2 ^ 31).
      { unfold xf. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
        pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)). lia. }
      pose proof (swrap32_range (Z.shiftr (ir_hold r1) 8)) as Hos. fold os in Hos.
      pose proof RI as (_ & _ & HR & _).
      pose proof (hrepA6_xfos v RNG hb g M xf os HCg HR Hxf Hos) as HR2.
      pose proof (recinv_rec2 v C RNG hb g0 g (gzh_set_os (gzh_set_xflags g xf) os) M 16 20
                    (Z_to_le_bytes 4 xf) (Z_to_le_bytes 4 os) (ir_put r1) RI ltac:(lia) ltac:(cbn; lia) ltac:(lia)
                    ltac:(cbn; lia) Hput1 HR2
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)) as RI2.
      assert (Hput : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_hrec v C RNG _ hb g M 16 (Z_to_le_bytes 4 xf) HM HCg Himg AmH
                    ltac:(intros y Hy; apply WH; lia) ltac:(lia) ltac:(cbn; lia) Hput) as HM1.
      set (M1 := wbytes M (zw (H + 16)) (Z_to_le_bytes 4 xf)) in HM1, MS2, RI2.
      pose proof (lmemA_hrec v C RNG _ hb g M1 20 (Z_to_le_bytes 4 os) HM1 HCg Himg AmH
                    ltac:(intros y Hy; unfold M1; apply wbytes_grows, WH; lia) ltac:(lia) ltac:(cbn; lia) Hput) as HM2.
      set (M2 := wbytes M1 (zw (H + 20)) (Z_to_le_bytes 4 os)) in HM2, MS2, RI2.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2. apply (ck_tabs_rec M1 (H + 20) 60); [unfold amem_rng in *; lia | lia | cbn; lia |].
        unfold M1. apply (ck_tabs_rec M (H + 16) 64); [unfold amem_rng in *; lia | lia | cbn; lia | exact T]. }
      assert (C488_2 : cell s6a_segs M2 (FA + 488) 8 (Z.shiftr (S + 108) 3)).
      { unfold M2, M1. apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (C504_2 : cell s6a_segs M2 (FA + 504) 8 (Z.shiftr (S + 56) 3)).
      { unfold M2, M1. apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504n | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (MF2 : MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M2).
      { eapply MFRAMEAH_trans;
          [exact MF0
          | unfold M2, M1;
            apply (mfah_rec v hb g0 _ M _ 20 (Z_to_le_bytes 4 os));
              [apply (mfah_rec v hb g0 _ M M 16 (Z_to_le_bytes 4 xf));
                 [apply MFRAMEAH_of; apply MFRAMEA_refl | lia | cbn; lia | lia | lia]
              | lia | cbn; lia | lia | lia]
          | intros x Hx; exact Hx]. }
      destruct (os_crcG s c r1 n0 R2 M2 T2 HM2 C488_2 C504_2 HX RG Hck
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact G24) ltac:(iaA_keepr; exact G26)
                  ltac:(iaA_keepr; exact G30))
        as (R3 & Mx & MS3 & Tx & HMx & C488x & C504x & HF3 & A21 & A24 & A30 & A19 & MFx).
      pose proof (recinv_mf v C RNG hb g0 _ M2 Mx (ir_put r1) RI2 Hput1 (MFx (ir_put r1))) as RIx.
      destruct (os_modeX_h w0 M0 hb g0 (gzh_set_os (gzh_set_xflags g xf) os) (InflGzOsM.os_s1 s (ir_hold r1)) c r1 n0
                  R3 Mx Tx HH0
                  ltac:(unfold InflGzOsM.os_s1; destruct (hcrc_on s); exact Hm)
                  RIx HMx C488x
                  ltac:(unfold InflGzOsM.os_s1; destruct (hcrc_on s); exact HX)
                  HF3
                  ltac:(unfold InflGzOsM.os_s1; destruct (hcrc_on s); exact RG)
                  A21 A24 A30 C504x A19 PIe
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA, InflGzOsM.os_s1; destruct (hcrc_on s);
                        cbn [iset_check is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  (mfah_step v hb g0 _ _ M0 M2 Mx MF2 (MFx (ir_put r1))) N4)
        as (R4 & M4 & pc4 & MS4 & POST).
      exists R4, M4, pc4. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)).
    Qed.

    (** OS's loop entry +0x95c with the record (bits <= 15; zlib 1.4: as InflGzOsA5.os_fromQ) *)
    Lemma os_fromQ_h : forall (w0 : iw) (M0 : word -> option byte) hb g0 g s c r n0 R M,
      Ck6aStmt.ck_tabs_shz0 M -> H <> 0 -> is_mode s = OS -> RECINV v RNG hb g0 g M ->
      LMEMA v (mkW s c (irset_next r n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
      LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R -> cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
      pinvc NI NO WN TOT0 (mkW s c r) -> ir_bits r <= 15 ->
      same_blocksA (w_s w0) s -> MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r) M0 M ->
      0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw ios_Q) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ harm_postA v w0 hb g0 M0 (harm_OS (mkW (iset_head s H) c r, g)) R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s c r n0 R M T HH0 Hm RI HM C504 HX HF HV H1 PI B15 SB0 MF0 N4.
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
      destruct (ios_pre RNG M R (I0 + ir_next r) (ir_bits r) V21 V19 ltac:(lia) ltac:(lia))
        as (R1 & MS1 & A11 & A13 & A14 & FR1).
      assert (HT1 : osh v (mkW s c r) R1).
      { unfold osh. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
        split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
        split; [exact A11|]. split; [exact A13|]. split; [exact A14|].
        split; [iaA_keepr; exact F31|].
        split; [exact RG | exact B15]. }
      destruct (ios_loopn v C RNG FP s c r n0 R1 M HM HT1)
        as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
      - rewrite (InflHdOs2.harm_OS_run_h s c r g H HH0 r1 HN).
        pose proof (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M HM eq_refl Ep Eo Er) as HM1.
        cbn [wset_r] in HM1.
        assert (Hck : 0 <= is_check s < 2 ^ 64).
        { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
          pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
          unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HCk & _). exact HCk. }
        destruct (os_tailG_h w0 M0 hb g0 g s c r1 n0 R2 M T HH0 Hm RI HM1 C504 H1
                    (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) HE2
                    (pinvc_os_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN) Hck SB0
                    ltac:(rewrite Ep; exact MF0) ltac:(InflNb6a.a7nb_in HE2))
          as (R3 & M3 & pc3 & MS3 & POST).
        exists R3, M3, pc3. split; [| exact POST].
        exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
      - rewrite (InflHdOs2.harm_OS_leave_h s c r g H (mkW s c r1) HN).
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
End P20.

Theorem harm_OS_simAT_of : harm_EXTRA_coreAT -> harm_stmtAT OS.
Proof.
  intros XCh. unfold harm_stmtAT. intros v RNG w R M hb g T C FP HH0 HC Hm HE PI HR.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_OS' (ca_flush v) s c r g (ca_hd v) Hm).
  pose proof (recinv_init v RNG hb g M HC HR) as RI.
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504 & C504n).
  (* zlib 1.4 (driver world): next past the pad is pinvc's own bound (InflArmN6a.NPA_of_pinvc) *)
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ PI) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  pose proof (InflHdLoop.pinvc_head0 _ _ _ _ _ PI) as Hhd0. cbn [w_s] in Hhd0.
  destruct (ios_nb v C RNG FP s c r R M HM HF HV RG)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  - rewrite (InflHdOs2.harm_OS_run_h s c r g (ca_hd v) HH0 r1 HN).
    pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er) as HM1.
    cbn [wset_r] in HM1.
    assert (NI32 : 0 <= ca_NI v < 2 ^ 32).
    { pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). lia. }
    assert (NO32 : 0 <= ca_NO v < 2 ^ 32).
    { pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). lia. }
    assert (Hck : 0 <= is_check s < 2 ^ 64).
    { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
      pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
      unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HCk & _). exact HCk. }
    destruct (os_tailG_h v C RNG FP XCh (mkW s c r) M hb g g s c r1 (ir_next r) R1 M T HH0 Hm RI HM1 C504 C504n
                (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) HH
                (pinvc_os_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN) Hck ltac:(cbn [w_s]; apply sbA_refl)
                ltac:(cbn [w_r]; rewrite Ep; apply MFRAMEAH_of; apply MFRAMEA_refl)
                ltac:(InflNb6a.a7nb_in HH))
      as (R2 & M2 & pc2 & MS2 & POST).
    exists R2, M2, pc2. split; [| exact POST].
    rewrite ios_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2).
  - rewrite (InflHdOs2.harm_OS_leave_h s c r g (ca_hd v) (mkW s c r1) HN).
    assert (HP : arm_postA v (mkW s c r) M (ALeave (mkW s c r1)) R1 M pca_leave).
    { cbn [arm_postA]. split; [reflexivity|].
      split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
      unfold loop_postA.
      split; [exact (lmemAn_N v _ _ (lmemAn_rset v (mkW s c r) r1 M (lmemAn_of v _ _ HM C504) Ep Eo Er))|].
      split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
      split; [apply sbA_refl | exact LR]. }
    exists R1, M, pca_leave. split; [rewrite ios_A_eq; exact MS1|].
    exact (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r1)) M R1 M pca_leave HC
             ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP).
Qed.
End FXG.
