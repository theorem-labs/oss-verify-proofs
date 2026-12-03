(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 0 theorem(s) renamed _N with the lead's statements given back: - *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzTmA4.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): TIME without a record, over EXTRA's core:
   arm_TIME_simAT_of : arm_EXTRA_coreAT -> InflArmT6a.arm_stmtA0T TIME.
   - tm_modeX: +0x93c, mode := OS, into OS's loop entry (InflGzOsA5.os_fromQ), frame 496 stale;
   - tm_tailG: +0x838 after NEEDBITS(32), head = NULL (itm_t0), the header crc off (itm_hc_off / itm_hc_w0) or on
     (itm_hc_on, crc32(check, hbuf, 4) by InflGzExlA6.gz_crc_callA2, itm_hc_ret), then tm_modeX;
   - the model steps are U's InflGzTmM.arm_TIME_run / _leave; the state handed to OS keeps pinvc (InflGzTmA3). 
   zlib 1.4 (mmap-port           ): tm_modeX and tm_tailG take ENTRYA's frame-504 cell (S + 56) >> 3 where the 1.3.1
   text had x22; InflGzTmA1's 1.4 walks (itm_t0 reads frame 504 and loads a3 := S + 16 for the crc test; CRC4 saves
   nothing in frame 16 and links ra; the return reloads t5 from frame 448); InflA_LlLib in place of InflA_ClR11a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzOsM InflGzTmM InflGzLib InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA3.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require InflNb6a.   (* HNE-2 A7 *)
Import ListNotations.
Local Open Scope Z_scope.
(*           (writer): #[local] (                   class A: new ports #[local] from the start) *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*                      (writer,              hand-over;      speed, proof only): [dlia] = lia first WITHOUT the context's
   disjunctions, iffs and (non-negation) implications, plain lia the fallback (         's      method): every goal lia
   proved is still proved. b9_speed2 (b9p3): Hh64 runs lia on Rb / Rhold first, Hw on X1 (LXA's wrap case list) first *)
Local Ltac clear_disj :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : ?A -> ?B |- _ =>
             lazymatch B with False => fail | _ => idtac end;
             lazymatch type of A with Prop => idtac | _ => fail end;
             lazymatch type of B with Prop => idtac | _ => fail end;
             clear H
         end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma disp_TIME : forall flush w, is_mode (w_s w) = TIME -> dispatch ivar_16 flush w = arm_TIME w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma itm_A_eq : pca_arm TIME = itm_A.
Proof. reflexivity. Qed.

Section P14.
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

  (** LXA across TIME's fields into OS *)
  Lemma LXA_tmX : forall s c r s' r', LXA v (mkW s c r) -> is_mode s = TIME ->
    is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_flags s' = is_flags s -> is_havedict s' = is_havedict s ->
    ir_in r' = ir_in r -> ir_ret r' = ir_ret r -> LXA v (mkW (iset_mode s' OS) c r').
  Proof.
    intros s c r s' r' HX Hm E1 E2 E3 E4 Ei Er.
    pose proof HX as (_ & _ & _ & _ & _ & X6 & X7 & _). cbn [w_s w_c w_r] in X6, X7.
    apply (LXA_chg v s c r (iset_mode s' OS) c r' HX); cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict
                                                            is_back w_s w_c w_r];
      try rewrite Hm; try assumption.
    - unfold TIME, HEAD. discriminate.
    - unfold TIME, BAD. discriminate.
    - unfold live_modeA, OS, SYNC. lia.
    - unfold bk_okA, OS, LENEXT, DIST. split; intros E; discriminate E.
    - unfold OS, FLAGS. discriminate.
    - rewrite Er. exact X6.
  Qed.

  (** from +0x93c: mode := OS, then OS's loop entry *)
  Lemma tm_modeX : forall (w0 : iw) (M0 : word -> option byte) s1 c r1 n0 R M,
    Ck6aStmt.ck_tabs_shz0 M -> ca_hd v = 0 -> is_mode s1 = TIME ->
    LMEMA v (mkW s1 c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    LXA v (mkW s1 c r1) -> LFIXA v R -> RGA v (mkW s1 c r1) ->
    getr R 26 = zw (I0 + ir_next r1) -> getr R 27 = zw (ir_have r1) -> getr R 29 = zw (ir_left r1) ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    pinvc NI NO WN TOT0 (mkW (iset_mode s1 OS) c (irset_bits (irset_hold r1 0) 0)) ->
    same_blocksA (w_s w0) s1 -> MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M -> 0 <= ir_put (w_r w0) ->
    0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw itm_F) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (arm_OS (mkW (iset_mode s1 OS) c (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof using C FP XC.
    intros w0 M0 s1 c r1 n0 R M T HD0 Hm HM C504 HX HF RG G21 G24 G30 G1 PIe SB0 MF0 Hp0 N4.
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
    destruct (itm_mode M R FA S F9 F7 F22' HFA HS HSa AmS Zs C488 ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs)
      as (R2 & MS2 & B19 & B26 & FR2).
    assert (Hput1 : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (lmemA_upd_mode v (mkW s1 c (irset_next r1 n0)) M OS C HM Hput1) as HM1.
    cbn [wset_s w_s] in HM1.
    pose proof (lmemA_rset v (mkW (iset_mode s1 OS) c (irset_next r1 n0))
                  (irset_next (irset_bits (irset_hold r1 0) 0) n0) _ HM1 eq_refl eq_refl eq_refl eq_refl) as HM2.
    cbn [wset_r] in HM2.
    set (M1 := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16183)) in *.
    assert (T1 : ck_tabs_shz0 M1)
      by (exact (ck_tabs_w v C M (S + 8) (Z_to_le_bytes 4 16183) T ltac:(lia) ltac:(cbn; lia)
                   ltac:(intros x Hx; cbn in Hx; right; right; right; lia))).
    assert (C504_1 : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3))
      by (unfold M1; apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (C504n_1 : cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3))
      by (unfold M1; apply cell_write_other; [exact G1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (MF1 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M1).
    { eapply MFRAMEA_trans; [exact MF0 |].
      apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]. }
    destruct (os_fromQ v C RNG FP XC w0 M0 (iset_mode s1 OS) c (irset_bits (irset_hold r1 0) 0) n0 R2 M1
                T1 HD0 eq_refl HM2 C504_1
                (LXA_tmX s1 c r1 s1 _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold];
                      iaA_keepr; repeat split; assumption)
                C504n_1 PIe ltac:(cbn [ir_bits irset_bits]; lia)
                ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
                      cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) Hp0 ltac:(InflArmN6a.a7nb))
      as (R3 & M3 & pc3 & MS3 & POST).
    exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
  Qed.

  (** from +0x838 after NEEDBITS(32), no record *)
  Lemma tm_tailG : forall (w0 : iw) (M0 : word -> option byte) s c r1 n0 R1 M,
    Ck6aStmt.ck_tabs_shz0 M -> ca_hd v = 0 -> is_mode s = TIME ->
    LMEMA v (mkW s c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    LXA v (mkW s c r1) -> tse v (mkW s c r1) R1 ->
    pinvc NI NO WN TOT0 (mkW (iset_mode (InflGzTmM.tm_s1 s (ir_hold r1)) OS) c (irset_bits (irset_hold r1 0) 0)) ->
    0 <= is_check s < 2 ^ 64 ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M -> 0 <= ir_put (w_r w0) ->
    0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R1 (zw itm_X) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0
           (arm_OS (mkW (iset_mode (InflGzTmM.tm_s1 s (ir_hold r1)) OS) c (irset_bits (irset_hold r1 0) 0)))
           R' M' pc'.
  Proof using C FP XC.
    intros w0 M0 s c r1 n0 R1 M T HD0 Hm HM C504 C504n HX HH PIe Hck SB0 MF0 Hp0 N4.
    pose proof HX as (X1 & _). cbn [w_s] in X1.
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G1 & RG & B32).
    cbn [w_r] in G21, G24, G26, G19, G30, B32.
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
      by (first [ solve [ clear - Rb Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ]
                | pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(dlia)); dlia ]).
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
    assert (Hw : 0 <= is_wrap s < 8) by (first [ solve [ clear - X1; lia ] | dlia ]).
    assert (C504n' : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504n).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C384.
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 44).
    { pose proof AmS as AmS2. unfold LayoutA.amem_rng, SHB in AmS2.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44).
    { pose proof AmS as AmS2. unfold LayoutA.amem_rng, SHB in AmS2.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as C48. cbn [is_head iset_head w_s] in C48.
    rewrite HD0 in C48.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    (* head = NULL *)
    destruct (itm_t0 M R1 FA S F9 F25 F31 HFA HS HSa AmS Zs C504n' C384 RNG FpF FpS FpSs C48) as (R2 & MS2 & A13 & FR2).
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
    { unfold fb. rewrite fb_512. rewrite land_mod32 by first [reflexivity | dlia]. reflexivity. }
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as CW4.
    cbn [is_wrap iset_head w_s] in CW4.
    assert (Cw : cell s6a_segs M (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    clear X1 DZF' DSF' DZS' DNZ DZS DZF.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [H512|H512];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
    3: {
      (* the header crc on *)
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8);
                                         wrap8 (Z.shiftr (ir_hold r1) 16); wrap8 (Z.shiftr (ir_hold r1) 24)]).
      assert (Etm : InflGzTmM.tm_s1 s (ir_hold r1) = iset_check s c1)
        by (unfold InflGzTmM.tm_s1, hcrc_on;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Etm. rewrite Etm in PIe.
      assert (W8 : forall z, 0 <= wrap8 z < 256)
        by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
      assert (Hc1 : 0 <= c1 < 2 ^ 64)
        by (unfold c1; apply InflateInvRun.icrc32_upd_range;
            constructor; [apply W8 | constructor; [apply W8 | constructor; [apply W8 | constructor; [apply W8 | constructor]]]]).
      pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as Cck.
      cbn [is_check iset_head w_s] in Cck.
      pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
      pose proof (ia_fs v _ _ 56 _ HM ltac:(unfold ia_fslots; ia_inl)) as C56.
      pose proof (la_map_f _ _ _ HM) as MF'. unfold mapped in MF'.
      pose proof (la_map_N _ _ _ HM) as MN. unfold mapped, IA_NFR in MN.
      assert (Hx : 0 <= I0 + ir_next r1 < 2 ^ 64) by dlia.
      assert (Hl : 0 <= ir_left r1 < 2 ^ 64) by lia.
      destruct (itm_hc_on M R2 FA S fb (is_wrap s) ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25)
                  ltac:(iaA_keepr; exact F29) A13 HFA HFAa HS HSa Hfb Hw DS AmS AmF Zs Cfb Cw RNG FpF FpS FpSs
                  NF (ir_hold r1) (ir_left r1) (is_check s)
                  ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G30) Hh64 Hl Hck ltac:(lia) ltac:(lia) DNS ltac:(lia)
                  C416 C56 Cck ltac:(intros y Hy; apply MN; lia) Rnf Am_N
                  ltac:(intros E; apply H512; apply E512; exact E) H4)
        as (R3 & MS3 & K1 & K10 & K11 & K12 & K20 & K19 & K22 & FR3).
      set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8) ++
                Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 16) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 24)).
      assert (Hput1' : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HM ltac:(lia) ltac:(cbn; lia) Hput1')
        as K2b.
      pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                    Hput1') as K2c.
      pose proof (lmemA_hole v C _ _ (NF + 34) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 16)) K2c ltac:(lia) ltac:(cbn; lia)
                    Hput1') as K2d.
      pose proof (lmemA_hole v C _ _ (NF + 35) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 24)) K2d ltac:(lia) ltac:(cbn; lia)
                    Hput1') as HM2.
      set (M2 := wbytes (wbytes (wbytes (wbytes M (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1)))
                                        (zw (NF + 33)) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)))
                                (zw (NF + 34)) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 16)))
                        (zw (NF + 35)) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 24)))
        in HM2, MS3.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2.
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [exact T | lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      assert (Hrdn : rdn s6a_segs M2 (zw (NF + 32)) 4 = Some d).
      { unfold d. apply rdn4_cellsA; [lia | lia | | | |].
        - unfold M2.
          apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | left; cbn; lia].
          apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | left; cbn; lia].
          apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | left; cbn; lia].
          apply cell_write_same; [lia | cbn; lia].
        - unfold M2. replace (NF + 32 + 1) with (NF + 33) by lia.
          apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | left; cbn; lia].
          apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | left; cbn; lia].
          apply cell_write_same; [lia | cbn; lia].
        - unfold M2. replace (NF + 32 + 2) with (NF + 34) by lia.
          apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | left; cbn; lia].
          apply cell_write_same; [lia | cbn; lia].
        - unfold M2. replace (NF + 32 + 3) with (NF + 35) by lia. apply cell_write_same; [lia | cbn; lia]. }
      destruct (gz_crc_callA2 v C RNG FP _ R3 M2 d itm_K (is_check s) T2 HM2 Hput1'
                  ltac:(apply ret_ok_even; reflexivity) Hck ltac:(unfold d; cbn; lia) Hrdn K1 ltac:(iaA_keepr; exact F2)
                  K10 K11 K12)
        as (R4 & M3 & MS4 & A10 & A2 & FR4 & HM3 & MF3 & T3 & AG).
      assert (A10' : getr R4 10 = zw c1).
      { rewrite A10. unfold c1, d. do 2 f_equal. rewrite !wrap8_mod, !Z.shiftr_div_pow2 by lia.
        exact (InflGzLib.bytes4_val _ _ _ _). }
      pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
      pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C424.
      pose proof (ia_fs v _ _ 416 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C432.
      pose proof (ia_fs v _ _ 456 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C440.
      pose proof (ia_fs v _ _ 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C456.
      rewrite ShadowSym.shadow_of_div in C456. unfold SHB in C456.
      pose proof (ia_fs v _ _ 464 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C472.
      pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
      destruct (itm_hc_ret M3 R4 FA S FK c1 (ir_left r1)
                  ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) A10' ltac:(iaA_keepr; exact K19)
                  ltac:(iaA_keepr; exact K20) ltac:(iaA_keepr; exact K22)
                  HFA HS HSa (ia_FK _ C) Hc1 Hl DS AmS Zs3 C424 C432 C440 C456 C472 C480
                  ltac:(intros y Hy; apply MS3'; lia) RNG FpF FpS FpSs)
        as (R5 & MS5 & B10 & B7 & B30 & B29 & B28 & B31 & B22 & FR5).
      pose proof (lmemA_upd_check v _ M3 c1 C HM3 Hput1') as HM4. cbn [wset_s w_s] in HM4.
      pose proof (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                    ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia)) as T4.
      assert (C504_4 : cell s6a_segs (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (FA + 488) 8 (Z.shiftr (S + 108) 3)).
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 488 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (C504n_4 : cell s6a_segs (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (FA + 504) 8 (Z.shiftr (S + 56) 3)).
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 504 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504n | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (MF4 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1))).
      { eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
        eapply MFRAMEA_trans; [| exact (MF3 (ir_put r1))].
        eapply MFRAMEA_trans; [exact MF0 |]. unfold M2.
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
        apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      destruct (tm_modeX w0 M0 (iset_check s c1) c r1 n0 R5 _ T4 HD0 ltac:(cbn [is_mode iset_check]; exact Hm) HM4
                  C504_4 ltac:(exact HX)
                  ltac:(apply (LFIXA_rest v R1 R5 HF);
                        first [assumption | (iaA_keepr; reflexivity) | (iaA_keepr; assumption)])
                  ltac:(exact RG)
                  ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact G24) B30 C504n_4
                  PIe
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
                        cbn [iset_check is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  MF4 Hp0 ltac:(InflArmN6a.a7nb))
        as (R6 & M6 & pc6 & MS6 & POST).
      exists R6, M6, pc6. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS2
               (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                 (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)))). }
    all: assert (Etm : InflGzTmM.tm_s1 s (ir_hold r1) = s)
           by (unfold InflGzTmM.tm_s1, hcrc_on;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: rewrite Etm; rewrite Etm in PIe.
    all: assert (MS3 : exists R3, mstepsF s6a_segs RNG (mkst R2 (zw itm_C) M s6a_rom) (mkst R3 (zw itm_F) M s6a_rom)
                         /\ (forall q, reg_in q [11; 13]%bv = false -> getr R3 q = getr R2 q)).
    1: { destruct (itm_hc_off M R2 FA S fb (is_wrap s) ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact F29)
                     HS HSa Hfb Hw AmS Zs Cfb RNG FpS FpSs ltac:(apply E512; exact H512)) as (R3 & MS3 & FR3).
         exists R3. split; [exact MS3|].
         intros q Hq. apply FR3. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    2: { destruct (itm_hc_w0 M R2 FA S fb (is_wrap s) ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact F29) A13
                     HS HSa Hfb Hw AmS Zs Cfb Cw RNG FpS FpSs ltac:(intros E; apply H512; apply E512; exact E) H4)
           as (R3 & MS3 & FR3).
         exists R3. split; [exact MS3|].
         intros q Hq. apply FR3. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    all: destruct MS3 as (R3 & MS3 & FR3).
    all: destruct (tm_modeX w0 M0 s c r1 n0 R3 M T HD0 Hm HM C504 HX
                     ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption) RG
                     ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact G24) ltac:(iaA_keepr; exact G30)
                     C504n PIe SB0 MF0 Hp0 ltac:(InflArmN6a.a7nb))
           as (R4 & M4 & pc4 & MS4 & POST).
    all: exists R4, M4, pc4.
    all: split; [| exact POST].
    all: exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)).
  Qed.
End P14.

Theorem arm_TIME_simAT_of : arm_EXTRA_coreAT -> InflArmN6a.arm_stmtA0TN TIME.
Proof.
  intros XC. unfold InflArmN6a.arm_stmtA0TN. intros v RNG w R M NPw T HD0 C FP Hm HE PI.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.   (* HNE-2 A7 *)
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_TIME (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H27 & _) & C504 & C504n).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  destruct (itm_nb v C RNG FP s c r R M HM HF HV RG)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  - rewrite (InflGzTmM.arm_TIME_run s c r r1 HN).
    pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er) as HM1.
    cbn [wset_r] in HM1.
    assert (NI32 : 0 <= ca_NI v < 2 ^ 32).
    { pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). lia. }
    assert (NO32 : 0 <= ca_NO v < 2 ^ 32).
    { pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). lia. }
    assert (Hck : 0 <= is_check s < 2 ^ 64).
    { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
      pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
      unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HC & _). exact HC. }
    destruct (tm_tailG v C RNG FP XC (mkW s c r) M s c r1 (ir_next r) R1 M T HD0 Hm HM1 C504 C504n
                (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) HH
                (pinvc_tm_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN) Hck ltac:(cbn [w_s]; apply sbA_refl)
                ltac:(cbn [w_r]; rewrite Ep; apply mfA_refl) ltac:(cbn [w_r]; lia) ltac:(InflNb6a.a7nb_in HH))
      as (R2 & M2 & pc2 & MS2 & POST).
    exists R2, M2, pc2. split; [| exact POST].
    rewrite itm_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2).
  - rewrite (InflGzTmM.arm_TIME_leave s c r (mkW s c r1) HN).
    destruct HE as (HM' & HX' & _ & C504' & _).
    exists R1, M, pca_leave.
    split; [rewrite itm_A_eq; exact MS1|].
    cbn [arm_postA]. split; [reflexivity|].
    split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
    unfold loop_postA.
    split; [exact (lmemAn_N v _ _ (lmemAn_rset v (mkW s c r) r1 M (lmemAn_of v _ _ HM' C504') Ep Eo Er))|].
    split; [exact (LXA_rset v (mkW s c r) r1 HX' Ei Er Eo El)|].
    split; [apply sbA_refl | exact LR].
Qed.
End FXG.
