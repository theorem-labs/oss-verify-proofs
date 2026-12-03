(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: ivar_ref -> ivar_16 (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA9.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD over the relation, part 2: the raw path (wrap = 0: mode :=
   TYPEDO, then the dispatch to TYPEDO's arm by g-residue's InflHead6a.ia_head_entry) and NEEDBITS(16)'s leave, each
   against U's model lemmas (J6U/InflA_Head3a: arm_HEAD_raw / arm_HEAD_leave) in arm_postA's form.
   zlib 1.4 (mmap-port           ): imports InflA_LlLib for RGA_of_pinvc in place of InflA_ClR11a (red at 1.4). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_Head3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma disp_HEAD : forall flush w, is_mode (w_s w) = HEAD -> dispatch ivar_16 flush w = arm_HEAD ivar_16 w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma ihd_A_eq : pca_arm HEAD = ihd_A.
Proof. reflexivity. Qed.

Section P2.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** the raw path *)
  Lemma hd_rawP : forall s c r R M,
    ENTRYA v (mkW s c r) R M -> pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) (mkW s c r) -> is_wrap s = 0 ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (ARun tt (mkW (iset_mode s TYPEDO) c r)) R' M' pc'.
  Proof using C FP.
    intros s c r R M HE PI Hw N4.
    destruct HE as (HM & HX & (HF & HV & _) & C504 & _).   (*             C504 names the 488 cell; frame 504 unused *)
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof (RGA_of_pinvc v _ PI N4) as RG.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as Cw. cbn [is_wrap iset_head w_s] in Cw.
    rewrite Hw in Cw.
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    destruct (ihd_raw M R FA S F9 F25 F7 F22' HFA HS HSa AmS Zs C400 Cw C488
                ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs) as (R1 & MS1 & FR1).
    set (M1 := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPEDO)).
    assert (HM1 : LMEMA v (mkW (iset_mode s TYPEDO) c r) M1).
    { exact (lmemA_upd_mode v (mkW s c r) M TYPEDO C HM ltac:(cbn [w_r]; lia)). }
    assert (HX1 : LXA v (mkW (iset_mode s TYPEDO) c r)).
    { unfold LXA in *. cbn [w_s w_c w_r iset_mode is_wrap is_wbits is_mode is_flags is_havedict is_back] in *.
      destruct HX as (X1 & (X2a & X2b) & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
      assert (W8 : 8 <= is_wbits s) by (rewrite Hw in X1; lia).
      split; [exact X1|]. split; [split; [right; lia | exact X2b]|].
      split; [unfold live_modeA, TYPEDO, SYNC; lia|].
      split; [destruct X4 as [F|[(F & _ & _)|[F|F]]];
              [left; exact F | right; right; left; split; [exact F | exact Hw]
              | right; right; left; exact F | right; right; right; exact F]|].
      split; [exact X5|]. split; [exact X6|]. split; [exact X7|]. split; [exact X8|].
      split; [unfold bk_okA, TYPEDO, LENEXT, DIST; split; intros E; discriminate E
             | unfold TYPEDO, FLAGS; intros E; discriminate E]. }
    assert (HF1 : LFIXA v R1).
    { unfold LFIXA. iaA_keepr. repeat split; assumption. }
    destruct (ia_head_entry v C RNG (mkW (iset_mode s TYPEDO) c r) R1 M1 FP HM1 HX1 HF1
                ltac:(iaA_keepr; exact V24) ltac:(iaA_keepr; exact V26)
                ltac:(iaA_keepr; exact V19) ltac:(iaA_keepr; exact V30)
                ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, TYPEDO, MEM; lia) ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (R2 & M2 & MS2 & HE2 & MF2).
    exists R2, M2, (pca_arm TYPEDO).
    split; [rewrite ihd_A_eq; exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbn [arm_postA w_s is_mode iset_mode]. split; [reflexivity|]. split; [exact HE2|].
    split; [unfold same_blocksA; cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity|].
    cbn [w_r]. eapply MFRAMEA_trans; [| exact MF2].
    apply MFRAMEA_w; [lia| cbn; lia| intros x Hx; cbn in Hx; right; right; right; left; lia].
  Qed.

  (** every path that breaks back to the dispatch: ia_head_entry finishes it as arm_postA's ARun *)
  Lemma hd_disp : forall (w w' : iw) R M R1 M1,
    mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R1 (zw pca_disp) M1 s6a_rom) ->
    LMEMA v w' M1 -> LXA v w' -> LFIXA v R1 ->
    getr R1 27 = zw (ir_have (w_r w')) -> getr R1 20 = zw (ir_hold (w_r w')) -> getr R1 19 = zw (ir_bits (w_r w')) ->
    getr R1 29 = zw (ir_left (w_r w')) ->
    HEAD <= is_mode (w_s w') <= MEM -> 0 <= ir_put (w_r w') <= NO -> 0 <= ir_next (w_r w') <= NI ->
    same_blocksA (w_s w) (w_s w') -> ir_put (w_r w') = ir_put (w_r w) -> MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w)) M M1 ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (ARun tt w') R' M' pc'.
  Proof using C FP.
    intros w w' R M R1 M1 MS1 HM1 HX1 HF1 G24 G26 G19 G30 Hmd Hput Hnx SB Ep MF1.
    destruct (ia_head_entry v C RNG w' R1 M1 FP HM1 HX1 HF1 G24 G26 G19 G30 Hmd Hput Hnx) as (R2 & M2 & MS2 & HE2 & MF2).
    exists R2, M2, (pca_arm (is_mode (w_s w'))).
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbn [arm_postA]. split; [reflexivity|]. split; [exact HE2|]. split; [exact SB|].
    rewrite Ep. eapply MFRAMEA_trans; [exact MF1 | rewrite <- Ep; exact MF2].
  Qed.

  (** NEEDBITS(16)'s leave (ihd_nb's second case), as arm_postA's ALeave (       's TABLE leave case) *)
  Lemma hd_leaveP : forall s c r r1 R M R1,
    ENTRYA v (mkW s c r) R M ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R1 (zw pca_leave) M s6a_rom) ->
    LREGA_leave v (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (ALeave (mkW s c r1)) R' M' pc'.
  Proof using C.
    intros s c r r1 R M R1 HE MS1 LR1 Ep Eo Er Ei El.
    destruct HE as (HM & HX & _ & C504 & _).   (*             C504 names the 488 cell *)
    exists R1, M, pca_leave.
    split; [rewrite ihd_A_eq; exact MS1|].
    cbn [arm_postA]. split; [reflexivity|].
    split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
    unfold loop_postA.
    split; [exact (lmemAn_N v _ _ (lmemAn_rset v (mkW s c r) r1 M (lmemAn_of v _ _ HM C504) Ep Eo Er))|].
    split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
    split; [apply sbA_refl | exact LR1].
  Qed.
End P2.
End FXG.
