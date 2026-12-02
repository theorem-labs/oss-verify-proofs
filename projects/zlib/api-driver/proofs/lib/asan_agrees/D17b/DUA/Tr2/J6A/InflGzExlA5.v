(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (3 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExlA5.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): EXLEN over the relation, part 1. The seam into EXTRA: EXLEN falls
   into +0x1ff0 with s11 stale and frame 496 stale (next stays in s5), so EXTRA's core takes LMEMAn and leaves s11 free
   (arm_EXTRA_coreAT, the        text to        ; a hypothesis here). exl_X: from +0x1fd8 (mode := EXTRA) through that
   core to arm_postA at the arm's entry (       's arm_postA_chain). The kit: frame 16 (an arm temporary, EXLEN's saved
   ra) keeps LMEMA; LXA across EXLEN's fields. exl_noextP: FEXTRA clear, no record.
   zlib 1.4 (mmap-port           ): arm_EXTRA_coreAT and exl_X take ENTRYA's frame-504 cell (S + 56) >> 3 where the
   1.3.1 text had x22; FEXTRA clear reads it (InflGzExlA2.iex_noext0 at 1.4); InflA_LlLib in place of
   InflA_ClR11a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzExlM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA4.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** EXTRA's core: ENTRYA with s11 free and frame 496 stale (LMEMAn), in the crc tables' T-form *)
Definition arm_EXTRA_coreAT : Prop :=
  forall (v : icvA) (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
         (M : word -> option byte),
    Ck6aStmt.ck_tabs_shz0 M -> ictxA v -> IAFP v RNG -> ca_hd v = 0 -> is_mode s = EXTRA ->
    LMEMAn v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    (* zlib 1.4 (mmap-port           ): ENTRYA's frame-504 cell, where 1.3.1 had x22 *)
    cell s6a_segs M (fa_ofA (ca_sp v) + 504) 8 (Z.shiftr (ca_S v + 56) 3) ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) (mkW s c r) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm EXTRA)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_EXTRA (mkW s c r)) R' M' pc'.

Lemma disp_EXLEN : forall flush w, is_mode (w_s w) = EXLEN -> dispatch ivar_16 flush w = arm_EXLEN w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma iex_A_eq : pca_arm EXLEN = iex_A.
Proof. reflexivity. Qed.

Lemma iex_E_eq : pca_arm EXTRA = iex_E.
Proof. reflexivity. Qed.

Section P7.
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
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (* zlib 1.4 (mmap-port           ): the 1.3.1 text's ia_rd_f16 / lmemA_ftmp (frame 16 as EXLEN's saved-ra temporary)
     are gone: at 1.4 frame 16 is ia_fslots' S + 32 cell, which LMEMA reads, and no header arm saves ra there. *)

  (** LXA across EXLEN's fields (length, check) into EXTRA *)
  Lemma LXA_exlX : forall s c r s' r', LXA v (mkW s c r) -> is_mode s = EXLEN ->
    is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_flags s' = is_flags s -> is_havedict s' = is_havedict s ->
    ir_in r' = ir_in r -> ir_ret r' = ir_ret r -> LXA v (mkW (iset_mode s' EXTRA) c r').
  Proof.
    intros s c r s' r' HX Hm E1 E2 E3 E4 Ei Er.
    pose proof HX as (_ & _ & _ & _ & _ & X6 & X7 & _). cbn [w_s w_c w_r] in X6, X7.
    apply (LXA_chg v s c r (iset_mode s' EXTRA) c r' HX); cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict
                                                               is_back w_s w_c w_r];
      try rewrite Hm; try assumption.
    - unfold EXLEN, HEAD. discriminate.
    - unfold EXLEN, BAD. discriminate.
    - unfold live_modeA, EXTRA, SYNC. lia.
    - unfold bk_okA, EXTRA, LENEXT, DIST. split; intros E; discriminate E.
    - unfold EXTRA, FLAGS. discriminate.
    - rewrite Er. exact X6.
  Qed.

  Section X.
    Hypothesis XC : arm_EXTRA_coreAT.

    (** from +0x1fd8: mode := EXTRA, then EXTRA's core *)
    Lemma exl_X : forall (w0 : iw) (M0 : word -> option byte) s1 c r1 n0 R M,
      Ck6aStmt.ck_tabs_shz0 M -> ca_hd v = 0 ->
      LMEMA v (mkW s1 c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
      LXA v (mkW (iset_mode s1 EXTRA) c r1) -> LFIXA v R -> LVARSA v (mkW s1 c r1) R ->
      cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
      pinvc NI NO WN TOT0 (mkW (iset_mode s1 EXTRA) c r1) ->
      same_blocksA (w_s w0) s1 -> MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M -> 0 <= ir_put r1 <= NO ->
      0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw iex_D) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w0 M0 (arm_EXTRA (mkW (iset_mode s1 EXTRA) c r1)) R' M' pc'.
    Proof using C FP XC.
      intros w0 M0 s1 c r1 n0 R M T HD0 HM C504 HX HF HV H1 PI SB MF Hput N4.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
      pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
      pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      destruct (iex_mode M R FA S F9 F7 F22' HFA HS HSa AmS Zs C488 ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs)
        as (R1 & MS1 & FR1).
      set (M1 := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16185)).
      pose proof (lmemA_upd_mode v (mkW s1 c (irset_next r1 n0)) M EXTRA C HM ltac:(cbn [w_r]; exact Hput)) as HM1.
      cbn [wset_s w_s] in HM1.
      assert (HMn1 : LMEMAn v (mkW (iset_mode s1 EXTRA) c r1) M1).
      { split; [exists n0; exact HM1|]. unfold M1.
        apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      pose proof (ck_tabs_w v C M (S + 8) (Z_to_le_bytes 4 16185) T ltac:(lia) ltac:(cbn; lia)
                    ltac:(intros x Hx; cbn in Hx; right; right; right; lia)) as T1.
      destruct (XC v RNG (iset_mode s1 EXTRA) c r1 R1 M1 T1 C FP HD0 eq_refl HMn1 HX
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(pose proof HV as (V21 & V24 & V26 & V19 & V30); cbn [w_r] in *; unfold LVARSA; cbn [w_r];
                        iaA_keepr; repeat split; assumption)
                  ltac:(unfold M1; apply cell_write_other; [exact H1 | lia | cbn; lia | lia | cbn; lia | cbn; lia])
                  PI ltac:(InflArmN6a.a7nb))
        as (R2 & M2 & pc2 & MS2 & POST).
      exists R2, M2, pc2.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      apply (arm_postA_chain v w0 (mkW (iset_mode s1 EXTRA) c r1) M0 M1 _ R2 M2 pc2); [| | exact POST].
      - cbn [w_s]. eapply sbA_trans; [exact SB|].
        unfold same_blocksA. cbn [iset_mode is_self_blk is_window_blk is_wbits]. repeat split; reflexivity.
      - cbn [w_r]. eapply mfA_trans; [exact MF|].
        apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia].
    Qed.

    (** FEXTRA clear, no record: +0xa88 -> +0xaa8 -> +0x1fd8 -> EXTRA *)
    Lemma exl_noextP : forall s c r R M,
      Ck6aStmt.ck_tabs_shz0 M -> ca_hd v = 0 -> is_mode s = EXLEN -> ENTRYA v (mkW s c r) R M ->
      pinvc NI NO WN TOT0 (mkW s c r) -> Z.land (is_flags s) 1024 = 0 ->
      0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm EXLEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v (mkW s c r) M (arm_EXTRA (mkW (iset_mode s EXTRA) c r)) R' M' pc'.
    Proof using C FP XC.
      intros s c r R M T HD0 Hm HE PI Hf N4.
      pose proof HE as (HM & HX & (HF & HV & _ & _) & C504 & H1).
      pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
      pose proof (RGA_of_pinvc v _ PI N4) as RG.
      pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
      pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (la_sc _ _ _ HM) as Sc.
      pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as CF. cbn [is_flags iset_head w_s] in CF.
      assert (Cf : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
      { eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
      assert (Hf32 : Z.land (is_flags s mod 2 ^ 32) 1024 = 0)
        by (rewrite land_mod32 by first [lia | reflexivity]; exact Hf).
      pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as C48. cbn [is_head iset_head w_s] in C48.
      rewrite HD0 in C48.
      pose proof (ia_fpF v RNG FP C) as FpF.
      pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      assert (H1' : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact H1).
      (*           r2 port fix (proof only): the placed r2 InflGzExlA1.iex_noext's closed form drops the unused Section
         variables bits / x and hypotheses H19 / H21 / Hx (About, round b7t0): no x argument, no Hx proof *)
      destruct (iex_noext M R S (is_flags s mod 2 ^ 32) F29 F25 HS HSa AmS Zs Cf
                  ltac:(apply Z.mod_pos_bound; lia) RNG FpS FpSs Hf32) as (R1 & MS1 & A12 & FR1).
      destruct (iex_noext0 M R1 FA S ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact F31)
                  HFA HS HSa AmS Zs H1' RNG FpF FpS FpSs C48) as (R2 & MS2 & FR2).
      pose proof (lmemA_rset v (mkW s c r) (irset_next r (ir_next r)) M HM eq_refl eq_refl eq_refl eq_refl) as HM0.
      cbn [wset_r] in HM0.
      assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
      destruct (exl_X (mkW s c r) M s c r (ir_next r) R2 M T HD0 HM0 C504
                  (LXA_exlX s c r s r HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  H1
                  (InflGzExlA4.pinvc_exl_skip NI NO WN TOT0 NI32 NO32 s c r PI Hm Hf)
                  ltac:(cbn [w_s]; apply sbA_refl) ltac:(cbn [w_r]; apply mfA_refl) ltac:(lia) ltac:(InflArmN6a.a7nb))
        as (R3 & M3 & pc3 & MS3 & POST).
      exists R3, M3, pc3. split; [|exact POST].
      rewrite iex_A_eq.
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
    Qed.
  End X.
End P7.
End FXG.
