(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 1 theorem(s) renamed _N with the lead's statements given back: stored_armA *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (4) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_StA2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G3 (       ,           ;          ): STORED on the walk relation, part 2: the arm statement
   (InflA_LenWa.arm_stmtA_L STORED, hence InflCtx6a.arm_stmtA STORED), the twin of                                ,
   over J6U's stored_B / arm_STORED_run / arm_STORED_leave and InflA_St2a's walks:
   - stored_BA: the check, from +0x1184 with frame 496 stale: failed: ist_bad, then lmemA_next / lmemA_msg /
     lmemA_upd_mode and ia_head_entryN; passed: length and mode := COPY_ (lmemA_upd_length, lmemA_upd_mode), then
     flush = Z_TREES: ist_okT to inf_leave (arm_postA's ALeave), else ist_okC into InflA_CpA2a.copyu_coreA;
   - stored_coreA: InflA_StA1a.ist_nb (BYTEBITS, NEEDBITS(32)), then stored_BA or the dry leave;
   - stored_armA_L / stored_armA_N, under IbMcF6a.asan_memcpy_run6aM (COPY's, a Section hypothesis). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflArms6 InflA_Stored.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cp1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_CpA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_St1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_St2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StA1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import IvA.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* SD := J6U/InflA_Stored, from InflA_StA1a *)

(* a fact hidden from lia *)
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

(** J6U/InflA_Stored's check and length, restated (they sit in a Section there) *)
Lemma st_chk : forall h, 0 <= h ->
  (Z.land h 65535 =? Z.lxor (Z.shiftr h 16) 65535) = (Z.lxor (h / 2 ^ 16) (h mod 2 ^ 16) =? 65535).
Proof.
  intros h Hh.
  change 65535 with (Z.ones 16) at 1. rewrite Z.land_ones by lia. change (Z.ones 16) with 65535.
  rewrite Z.shiftr_div_pow2 by lia.
  set (hi := h / 2 ^ 16). set (lo := h mod 2 ^ 16).
  destruct (Z.eqb_spec lo (Z.lxor hi 65535)) as [E|N]; destruct (Z.eqb_spec (Z.lxor hi lo) 65535) as [E'|N'];
    try reflexivity; exfalso.
  - apply N'. rewrite E. rewrite <- Z.lxor_assoc. rewrite Z.lxor_nilpotent. rewrite Z.lxor_0_l. reflexivity.
  - apply N. rewrite <- E'. rewrite <- Z.lxor_assoc. rewrite Z.lxor_nilpotent. rewrite Z.lxor_0_l. reflexivity.
Qed.
Lemma st_len : forall h, 0 <= h -> Z.land (wrap32 h) 65535 = h mod 2 ^ 16.
Proof.
  intros h Hh. rewrite wrap32_mod. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  apply InflateInvRun.mod_pow2_le. lia.
Qed.

Section StArm.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Hypothesis AMEMCPY : asan_memcpy_run6aM.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Lemma rga_of_inv : forall s c r, RINV NI NO r -> CINV NI NO c -> 0 <= ir_next r -> RGA v (mkW s c r).
  Proof using.
    intros s c r RI CI N4. InflArmLib6.open_rinv RI. InflArmLib6.open_cinv CI.
    unfold RGA. cbv zeta. cbn [w_s w_c w_r].
    refine (conj N4 (conj Rhv0 (conj Rnh (conj Rbits (conj Rhold (conj _ (conj _ Cinb))))))); lia.
  Qed.

  (** the check, from +0x1184, frame 496 stale *)
  Lemma stored_BA : forall s c r1 n0 R M,
    is_mode s = STORED -> RINV NI NO r1 -> CINV NI NO c ->
    LMEMA v (mkW s c (irset_next r1 n0)) M -> LXA v (mkW s c r1) -> sse v (mkW s c r1) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ist_X) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r1) M (SD.stored_B (ca_flush v) (mkW s c r1)) R' M' pc'
      /\ res_frameN v (mkW s c r1) M (SD.stored_B (ca_flush v) (mkW s c r1)) M'.
  Proof using C FP AMEMCPY.
    intros s c r1 n0 R M Hm RI CI HM HX HE C504.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS.
    destruct HE as (HF & G21 & G24 & G26 & G19 & G30 & RG & B32). cbn [w_r] in G21, G24, G26, G19, G30, B32.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RI as RI0. InflArmLib6.open_rinv RI0.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_flush v C) as Hfl.
    assert (Hput : 0 <= ir_put r1 <= NO) by lia.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)). lia. }
    assert (H22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    assert (C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48)) by fsl FS.
    assert (C232 : cell s6a_segs M (FA + 232) 8 (ca_flush v)) by fsl FS.
    assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
    assert (C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
      by (rewrite <- shadow_of_div; fsl FS).
    assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r1 mod 2 ^ 64)).
    { apply (cell_mod s6a_segs M _ 8 (ir_ret r1)); [exact (la_retc _ _ _ HM) |].
      change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
    assert (Hret : 0 <= ir_ret r1 mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    assert (W496 : forall x : word, FA + 496 <= bv_unsigned x < FA + 504 -> M x <> None)
      by (intros x Hx; apply WW; left; lia).
    assert (W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros x Hx; apply WW; right; right; lia).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros x Hx; apply WW; right; left; lia).
    assert (W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None)
      by (intros x Hx; apply WW; right; left; lia).
    assert (HS2 : 0 < S < 2 ^ 47) by lia.
    assert (HZ2 : 0 < ZP < 2 ^ 47) by lia.
    assert (Hnx : 0 <= I0 + ir_next r1 < 2 ^ 64) by lia.
    assert (Hfl63 : 0 <= ca_flush v < 2 ^ 63) by lia.
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    unfold SD.stored_B. cbn [w_s w_c w_r]. rewrite st_chk by lia. rewrite st_len by lia.
    destruct (Z.eqb_spec (Z.lxor (ir_hold r1 / 2 ^ 16) (ir_hold r1 mod 2 ^ 16)) 65535) as [EQ|NE]; cbn [negb].
    - set (L := ir_hold r1 mod 2 ^ 16).
      assert (HL : 0 <= L < 65536) by (subst L; apply Z.mod_pos_bound; lia).
      set (s2 := iset_mode (iset_length s L) COPY_).
      set (r2 := irset_bits (irset_hold r1 0) 0).
      set (M2 := wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 L)) (zw (S + 8)) (Z_to_le_bytes 4 COPY_)).
      pose proof (lmemA_upd_length v (mkW s c (irset_next r1 n0)) M L C HM ltac:(cbn [w_r ir_put irset_next]; lia))
        as K1.
      cbn [wset_s w_s] in K1.
      pose proof (lmemA_upd_mode v (mkW (iset_length s L) c (irset_next r1 n0)) _ COPY_ C K1
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
      cbn [wset_s w_s] in K2.
      pose proof (lmemA_rset v (mkW s2 c (irset_next r1 n0)) (irset_next r2 n0) M2 K2 eq_refl eq_refl eq_refl eq_refl)
        as K3.
      cbn [wset_r] in K3.
      assert (HMN2 : LMEMAN v (mkW s2 c r2) M2) by (exists n0; exact K3).
      assert (HX2 : LXA v (mkW s2 c r2)).
      { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r1 _ c r2 HXu); subst s2 r2;
          cbn [is_mode iset_mode iset_length is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret irset_bits
               irset_hold];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret | exact Xmsg | unfold STORED, HEAD; discriminate
                   | unfold STORED, BAD; discriminate | unfold InflCtx6.live_mode, COPY_, SYNC; discriminate
                   | unfold InflCtx6.bk_ok, COPY_, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (SB2 : same_blocksA s s2) by (subst s2; split; [reflexivity | split; reflexivity]).
      assert (MFN2 : MFRAMEAN v (ir_put r1) (ir_put r2) M M2).
      { subst M2 r2. cbn [ir_put irset_bits irset_hold].
        apply (MFRAMEAN_trans v _ (ir_put r1) _ _ (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 L))); mfw. }
      destruct (Z.eqb_spec (ca_flush v) Z_TREES) as [F6|F6].
      + (* Z_TREES: to inf_leave *)
        destruct (ist_okT M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ca_flush v) (ir_ret r1 mod 2 ^ 64) RNG F9 F7 H22'
                    F25 F28 G21 G26 FA0 HS2 HZ2 Hnx Hh64 Hfl63 Hret DSF DZF DZS AmF AmS AmZ ZS ZZ C232 C296 C368 C488
                    C504 W8 W92 Rf Rs Rsh Rz Rzsh EQ ltac:(rewrite F6; reflexivity))
          as (R1 & Ms1 & T26 & T19 & T27 & Tfr).
        unfold st_ok_mem in Ms1. replace (BAD + -15) with COPY_ in Ms1 by (unfold COPY_, BAD; reflexivity).
        exists R1, M2, pca_leave. split; [exact Ms1|].
        split.
        * cbn [arm_postA]. split; [reflexivity|]. split.
          -- unfold loop_postA. split; [exact HMN2|]. split; [exact HX2|]. split; [exact SB2|].
             unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; rewrite !Tfr by reflexivity; exact HF|].
             split.
             ++ unfold LVARSA. subst r2. cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold].
                split; [rewrite Tfr by reflexivity; exact G21|]. split; [rewrite Tfr by reflexivity; exact G24|].
                split; [exact T26|]. split; [exact T19 | rewrite Tfr by reflexivity; exact G30].
             ++ subst r2. cbn [w_r ir_ret irset_bits irset_hold]. rewrite T27. apply zw_neg_mod.
          -- cbn [w_r]. exact (MFRAMEAN_of v _ _ _ _ MFN2).
        * cbn [res_frameN w_r]. exact MFN2.
      + (* on into COPY_ *)
        destruct (ist_okC M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ca_flush v) RNG F9 F7 H22'
                    F25 F28 G21 G26 FA0 HS2 HZ2 Hnx Hh64 Hfl63 DSF DZF DZS AmF AmS AmZ ZS ZZ C232
                    C488 C504 W8 W92 Rf Rs Rsh Rz Rzsh EQ ltac:(intros E; apply F6; rewrite E; reflexivity))
          as (R1 & Ms1 & U26 & U19 & Ufr).
        unfold st_ok_mem in Ms1. replace (BAD + -15) with COPY_ in Ms1 by (unfold COPY_, BAD; reflexivity).
        assert (HF1 : LFIXA v R1) by (unfold LFIXA; rewrite !Ufr by reflexivity; exact HF).
        assert (HV1 : LVARSA v (mkW s2 c r2) R1).
        { unfold LVARSA. subst r2. cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold].
          split; [rewrite Ufr by reflexivity; exact G21|]. split; [rewrite Ufr by reflexivity; exact G24|].
          split; [exact U26|]. split; [exact U19 | rewrite Ufr by reflexivity; exact G30]. }
        assert (RI2 : RINV NI NO r2).
        { subst r2. unfold RINV in *.
          cbn [ir_next ir_have ir_put ir_left ir_in ir_out ir_bits ir_hold irset_bits irset_hold].
          change (2 ^ 0) with 1. lia. }
        assert (C504' : cell s6a_segs M2 (FA + 488) 8 (Z.shiftr (S + 108) 3)).
        { subst M2. pose proof DSF as DSF'. unfold mhd in DSF'.
          apply cell_write_other;
            [| lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia].
          apply cell_write_other; [exact C504 | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                  | rewrite length_Z_to_le_bytes; lia]. }
        destruct (copyu_coreA v C RNG FP AMEMCPY s2 c r2 R1 M2 ltac:(subst s2; destruct s; reflexivity)
                    ltac:(subst s2 L; destruct s; cbn; lia)
                    RI2 CI HMN2 HX2 HF1 HV1 C504'
                    ltac:(subst r2; cbn [ir_next irset_bits irset_hold]; exact (proj1 RG)))   (* HNE-2 A7 *)
          as (R' & M' & pc' & Ms2 & HPOST & HRF).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        split.
        * exact (arm_postA_chainD v (mkW s c r1) (mkW s2 c r2) M M2 _ R' M' pc' HPOST SB2 (MFRAMEAN_of v _ _ _ _ MFN2)).
        * exact (res_frameN_chain v (mkW s c r1) (mkW s2 c r2) M M2 _ M' HRF MFN2).
    - (* failed: msg, mode := BAD, the head *)
      destruct (ist_bad M R FA S ZP (I0 + ir_next r1) (ir_hold r1) RNG F9 F7 H22'
                  F25 F28 G21 G26 FA0 HS2 HZ2 Hnx Hh64 DSF DZF DZS AmF AmS AmZ ZS ZZ C224
                  C488 C504 W496 W48 W8 Rf Rs Rsh Rz Rzsh NE)
        as (R1 & Ms1 & B7 & Bfr).
      unfold st_bad_mem in Ms1.
      pose proof (lmemA_next v (mkW s c (irset_next r1 n0)) r1 M C HM eq_refl eq_refl eq_refl
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
      cbn [wset_r] in K1.
      pose proof (lmemA_msg v (mkW s c r1) _ MSG_invalid_stored_block_lengths IA_MSG_SB C K1
                    ltac:(cbn [w_r]; lia) ltac:(right; vm_compute; left; reflexivity)) as K2.
      cbn [wset_c w_s w_c w_r] in K2.
      pose proof (lmemA_upd_mode v (mkW s (icset_msg c MSG_invalid_stored_block_lengths) r1) _ BAD C K2
                    ltac:(cbn [w_r]; lia)) as K3.
      cbn [wset_s w_s w_c w_r] in K3.
      assert (HX1 : LXA v (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_stored_block_lengths) r1)).
      { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r1 _ _ r1 HXu);
          cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_mode ic_msg icset_msg];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret
                   | lazymatch goal with |- (-1 <= _ <= 27) => unfold MSG_invalid_stored_block_lengths; lia end
                   | unfold STORED, HEAD; discriminate | unfold STORED, BAD; discriminate
                   | unfold InflCtx6.live_mode, BAD, SYNC; discriminate
                   | unfold InflCtx6.bk_ok, BAD, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXA v R1).
      { unfold LFIXA. repeat split.
        all: first [ exact B7 | rewrite Bfr by reflexivity; assumption ]. }
      destruct (ia_head_entryN v C RNG (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_stored_block_lengths) r1)
                  R1 _ FP K3 HX1 HF1
                  ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact G24)
                  ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact G26)
                  ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact G19)
                  ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact G30)
                  ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                  ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
        as (R2 & M2 & Ms2 & HE2 & MF2).
      assert (MFN : MFRAMEAN v (ir_put r1) (ir_put r1) M M2).
      { eapply MFRAMEAN_trans; [| exact MF2].
        apply (MFRAMEAN_trans v _ (ir_put r1) _ _
                 (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))) (zw (ZP + 48))
                         (Z_to_le_bytes 8 IA_MSG_SB))); [| mfw].
        apply (MFRAMEAN_trans v _ (ir_put r1) _ _ (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))));
          mfw. }
      exists R2, M2, (pca_arm (is_mode (iset_mode s BAD))).
      split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + cbn [arm_postA w_s w_r]. split; [reflexivity|]. split; [exact HE2|].
        split; [split; [reflexivity | split; reflexivity]|]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN w_r]. exact MFN.
  Qed.

  (** STORED's core, from its arm (+0xae4) *)
  Lemma stored_coreA : forall s c r R M,
    is_mode s = STORED -> RINV NI NO r -> CINV NI NO c ->
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm STORED)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_STORED ivar_16 (ca_flush v) (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_STORED ivar_16 (ca_flush v) (mkW s c r)) M'.
  Proof using C FP AMEMCPY.
    intros s c r R M Hm RI CI HM HX HF HV C504 N4.
    pose proof RI as RI0. InflArmLib6.open_rinv RI0.
    destruct (ist_nb v C RNG FP s c r R M HM HF HV (rga_of_inv s c r RI CI N4))
      as (R1 & r1 & [(HN & Ms1 & HE1) | (HN & Ms1 & LR1)] & Ep & Eo & Er & Ei & El).
    - iv16; rewrite (SD.arm_STORED_run (ca_flush v) s c r s c r1 HN).
      pose proof HE1 as (_ & _ & _ & _ & _ & _ & RG1 & _).
      pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & _). cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1.
      assert (RI1 : RINV NI NO r1) by (unfold RINV; repeat split; lia).
      pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl
                    ltac:(cbn [w_r ir_put irset_next]; exact Ep) ltac:(cbn [w_r ir_out irset_next]; exact Eo)
                    ltac:(cbn [w_r ir_ret irset_next]; exact Er)) as HM1.
      cbn [wset_r] in HM1.
      pose proof (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) as HX1. cbn [wset_r] in HX1.
      destruct (stored_BA s c r1 (ir_next r) R1 M Hm RI1 CI HM1 HX1 HE1 C504) as (R' & M' & pc' & Ms2 & HPOST & HRF).
      exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + apply (arm_postA_chainD v (mkW s c r) (mkW s c r1) M M _ R' M' pc' HPOST (same_blocksA_refl s)).
        cbn [w_r]. rewrite Ep. exact (MFRAMEA_refl v _ M).
      + apply (res_frameN_chain v (mkW s c r) (mkW s c r1) M M _ M' HRF). cbn [w_r]. rewrite Ep.
        exact (MFRAMEAN_refl v _ M).
    - iv16; rewrite (SD.arm_STORED_leave (ca_flush v) s c r _ HN).
      pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl
                    ltac:(cbn [w_r ir_put irset_next]; exact Ep) ltac:(cbn [w_r ir_out irset_next]; exact Eo)
                    ltac:(cbn [w_r ir_ret irset_next]; exact Er)) as HM1.
      cbn [wset_r] in HM1.
      pose proof (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) as HX1. cbn [wset_r] in HX1.
      (* an LMEMAN term, so that a stop post stated over LMEMANS (InflCtx6a r12) takes it through the coercion *)
      assert (HMN1 : LMEMAN v (mkW s c r1) M) by (exists (ir_next r); exact HM1).
      exists R1, M, pca_leave. split; [exact Ms1|].
      split.
      + cbn [arm_postA]. split; [reflexivity|]. split.
        * unfold loop_postA. split; [exact HMN1|]. split; [exact HX1|].
          split; [exact (same_blocksA_refl s) | exact LR1].
        * cbn [w_r]. rewrite Ep. exact (MFRAMEA_refl v _ M).
      + cbn [res_frameN w_r]. rewrite Ep. exact (MFRAMEAN_refl v _ M).
  Qed.
End StArm.

Section Arms.
  Hypothesis AMEMCPY : asan_memcpy_run6aM.

  Theorem stored_armA_L : arm_stmtA_LN STORED.   (* HNE-2 A7: the N-form *)
  Proof using AMEMCPY.
    intros v RNG w R M NPw C FP Hm HE HP. pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
    destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
    rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
    change (InflArmLib6.arm_for ivar_16 (ca_flush v) STORED) with (arm_STORED ivar_16 (ca_flush v)).
    pose proof HP as HP0. InflArmLib6.open_pinv HP0.
    destruct HE as (HM & HX & HF & HV & C504).
    exact (stored_coreA v C RNG FP AMEMCPY s c r R M Hm RI CI HM HX HF HV C504 N4).
  Qed.

  Theorem stored_armA_N : InflArmN6a.arm_stmtAN STORED.   (* HNE-2 A7: the N-form *)
  Proof using AMEMCPY. exact (arm_stmtAN_of_LN STORED stored_armA_L). Qed.
  (*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
  Theorem stored_armA : InflCtx6a.arm_stmtA STORED.
  Proof. exact (InflArmN6a.arm_stmtA_of_N STORED stored_armA_N). Qed.
End Arms.
End FXG.
