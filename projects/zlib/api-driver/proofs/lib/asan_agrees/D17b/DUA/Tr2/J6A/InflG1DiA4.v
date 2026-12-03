(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the N-forms back: 2 `proj1 NPw` (the driver's NPA is the bound itself); 2 RGA_of_pinvc applications at the lead's three arguments; 4 theorem(s) renamed _N with the lead's statements given back: arm_DICT_simA, arm_DICT_simAT, arm_DICTID_simA, arm_DICTID_simAT *)
(*                           driver world,        (b) for J6A: the need-dictionary return's memory record is InflCallC.lfix's (J6U's InflA_Dict2.ndfix_dict / dict_cm), in place of my world's tin_wA / dtinA *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (9) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1DiA4.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): DICT and DICTID, part 4: the arms.
   arm_DICT_simA_N : arm_stmtA DICT, arm_DICTID_simA_N : arm_stmtA DICTID, and their T-forms.
   - dict_core: DICT's code from +0xef4 for a state in mode DICT with frame 496 possibly stale (DICTID falls in there,
     a0 not yet FK: DREGA is LFIXA without a0 / t2 / t3 / t4 / t6, which DICT's code reloads):
     havedict = 0: RESTORE and return Z_NEED_DICT (InflG1DiA2.idc_nd, InflA_LenF4a.lmemA_restore);
     havedict <> 0: adler32(0, Z_NULL, 0) (D6A/CkNullPfA's contract, as InflGzHdA12), check := strm->adler := 1,
     mode := TYPE, TYPE's code (InflG1TdA6.ity_core);
   - DICTID: NEEDBITS(32) (InflG1DiA3.idi_nb), check := strm->adler := ZSWAP32(hold), INITBITS, mode := DICT
     (InflG1DiA1.idi_tail), dict_core; or NEEDBITS's leave.
   The model steps: arm_DICT_run0 / arm_DICTID_runD / arm_DICTID_leave here, J6U's InflDict6h.arm_DICT_run1.
   zlib 1.4 (                     , after               and              S6 for the Both image):
   - DICT's code (+0xed4) stores nothing to frame 496 (next stays in s10), so dict_core keeps frame 496 stale (n0)
     on both ways and the need-dictionary branch uses InflA_LenF4a.lmemA_restoreN;
   - before Z_NEED_DICT the arm adds in - avail_in to strm->total_in (inflate.c l.709-712,
     spec/zmodel/InflateArms.arm_DICT [14]): arm_DICT_run0 is J6U/InflArms6.InflA_Dict2.arm_DICT_run, the walk
     InflG1DiA2.idc_nd stores total_in + zext32 ((NI - 4) - have) (the binary runs on the padded record), lmemA_tin
     here, and loop_postA states the memory at tin_wA (InflCtx6a.lmem_stopA_dict, dtinA_arm); dict_core takes
     total_in's range;
   - idi_nb (InflG1DiA3) has no s6 premise; ENTRYA has five conjuncts (frames 488 and 504). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (*            11-15 AddrAStr not ported (                 ) *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AdlNullF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkNullPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflArmLib6b InflDict6h.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenF4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1TdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1TdA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1DiA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1DiA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1DiA3.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArms6.   (* zlib 1.4: arm_DICT_run, dict_c *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LvR1a.   (* zlib 1.4: lmemA_zw, for total_in *)
Import ListNotations.
Local Open Scope Z_scope.
(*           (writer): #[local] (                   class A: new ports #[local] from the start) *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac mst lem := rewrite abind_run; rewrite lem; cbv beta iota.

(** the model. zlib 1.4: before the Z_NEED_DICT return the arm also adds in - avail_in to strm->total_in; the
    step is J6U/InflArms6's arm_DICT_run, its icall dict_c. 1.3.1: ARet Z_NEED_DICT (RESTORE (mkW s c r)) *)
Lemma arm_DICT_run0 : forall iv fl s c r, is_havedict s = 0 ->
  arm_DICT iv fl (mkW s c r)
  = ARet Z_NEED_DICT (mkW (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) (InflArms6.InflA_Dict2.dict_c c r) r).
Proof. exact InflArms6.InflA_Dict2.arm_DICT_run. Qed.

Lemma arm_DICTID_runD : forall iv fl s c r r1, NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_DICTID iv fl (mkW s c r)
  = arm_DICT iv fl (mkW (iset_mode (iset_check s (ZSWAP32 (ir_hold r1))) DICT) (icset_adler c (ZSWAP32 (ir_hold r1)))
                        (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros iv fl s c r r1 HN. unfold arm_DICTID. rewrite abind_run, HN. cbv beta iota.
  mst InflArmLib6.HOLD_eq. mst InflArmLib6.set_adler_check_eq. mst InflArmLib6.INITBITS_eq.
  mst InflArmLib6.set_mode_eq. reflexivity.
Qed.

Lemma arm_DICTID_leave : forall iv fl s c r w1, NEEDBITS 32 (mkW s c r) = ALeave w1 ->
  arm_DICTID iv fl (mkW s c r) = ALeave w1.
Proof. intros iv fl s c r w1 HN. unfold arm_DICTID. rewrite abind_run, HN. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma disp_DICT : forall flush w, is_mode (w_s w) = DICT -> dispatch ivar_16 flush w = arm_DICT ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma disp_DICTID : forall flush w, is_mode (w_s w) = DICTID -> dispatch ivar_16 flush w = arm_DICTID ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma idc_A_eq : pca_arm DICT = idc_A. Proof. reflexivity. Qed.
Lemma idi_A_eq : pca_arm DICTID = idi_A. Proof. reflexivity. Qed.

Local Ltac mfw :=
  first [ apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]
        | apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; left; lia]
        | apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; right; lia] ].

Section P4.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation flush := (ca_flush v).

  (** the fixed registers DICT's code needs at +0xed4: LFIXA but a0, ra, t2, t3, t6 (zlib 1.4: reloaded after
      adler32; t5 is reloaded too, its conjunct is kept so that the statement stays) *)
  Definition DREGA (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF) /\ getr R 30 = zw (shadow_of (S + 8))
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
  Lemma DREGA_of : forall R, LFIXA v R -> DREGA R.
  Proof.
    intros R (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    repeat split; assumption.
  Qed.

  Local Ltac cwo := apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                             | rewrite length_Z_to_le_bytes'; cbn; lia].

  (** zlib 1.4: strm->total_in := x (             S6's lemma for the Both image, as InflG1ChA6.lmemA_tout) *)
  Lemma lmemA_tin : forall s c r (M : word -> option byte) (x : Z), LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO ->
    0 <= x < 2 ^ 64 ->
    LMEMA v (mkW s (icset_total_in c x) r) (wbytes M (zw (ZP + 16)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros s c r M x HM Hput Hx.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (la_zs _ _ _ HM) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    set (M' := wbytes M (zw (ZP + 16)) (Z_to_le_bytes 8 x)).
    assert (HZ : izsA v M' (icset_total_in c x)).
    { unfold izsA. subst M'. destruct c.
      cbn [icset_total_in] in *.
      split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [apply cell_write_same; [lia | cbn; lia]|].
      split; [cwo; exact Y24|]. split; [cwo; exact Y32|]. split; [cwo; exact Y40|].
      split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
      split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
      split; [cwo; exact Y96 | cwo; exact Y88]. }
    pose proof (InflA_LvR1a.lmemA_zw v (mkW s c r) (icset_total_in c x) M M' C HM
                  ltac:(intros y Hy; subst M'; rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia);
                        reflexivity)
                  ltac:(intros y Hy; subst M'; apply wbytes_grows; exact Hy)
                  ltac:(cbn [w_r]; exact Hput) ltac:(destruct c; reflexivity) ltac:(destruct c; reflexivity) HZ) as K.
    cbn [wset_c] in K. exact K.
  Qed.

  (* zlib 1.4: dict_core takes total_in's range (the need-dictionary return stores total_in) *)
  Lemma dict_core : forall (w0 : iw) (M0 : word -> option byte) s c r n0 R M,
    LMEMA v (mkW s c (irset_next r n0)) M -> LXA v (mkW s c r) -> RGA v (mkW s c r) -> is_mode s = DICT ->
    - 2 ^ 31 <= is_last s < 2 ^ 31 -> 0 <= ic_total_in c < 2 ^ 64 -> DREGA R -> LVARSA v (mkW s c r) R ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0 M -> ir_put r = ir_put (w_r w0) ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw idc_A) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (arm_DICT ivar_16 flush (mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 s c r n0 R M HM HX RG Hm HL Htin HD HV SB0 MF0 Ep0.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HD as (D2 & D8 & D9 & D18 & D25 & D23 & D20 & D22 & D3 & D4).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof HX as (_ & _ & _ & _ & Xin & Xret & Xmsg & Xhd & _). cbn [w_s w_c w_r] in Xin, Xret, Xmsg, Xhd.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r) 64 ltac:(lia) ltac:(lia)); lia).
    (* zlib 1.4: no frame 496 store; frame 496 stays stale (n0) *)
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (isl_havedict s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C20.
    cbn [is_havedict iset_head w_s] in C20.
    pose proof (ia_fs v _ _ 104 _ HM ltac:(unfold ia_fslots; ia_inl)) as C96.
    pose proof (ia_fs v _ _ 344 _ HM ltac:(unfold ia_fslots; ia_inl)) as C360.
    pose proof (la_map_f _ _ _ HM) as MF. unfold mapped in MF.
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (la_map_Z _ _ _ HM) as MZ. unfold mapped in MZ.
    destruct Xhd as [Hd0 | Hd1].
    - (* havedict = 0: RESTORE, return Z_NEED_DICT *)
      rewrite (arm_DICT_run0 ivar_16 flush s c r Hd0).
      rewrite Hd0 in C20.
      pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
      pose proof (ia_fs v _ _ 272 _ HM ltac:(unfold ia_fslots; ia_inl)) as C280.
      pose proof (ia_fs v _ _ 304 _ HM ltac:(unfold ia_fslots; ia_inl)) as C312.
      pose proof (ia_fs v _ _ 328 _ HM ltac:(unfold ia_fslots; ia_inl)) as C336.
      pose proof (ia_fs v _ _ 312 _ HM ltac:(unfold ia_fslots; ia_inl)) as C320.
      pose proof (ia_fs v _ _ 280 _ HM ltac:(unfold ia_fslots; ia_inl)) as C288.
      pose proof (ia_fs v _ _ 320 _ HM ltac:(unfold ia_fslots; ia_inl)) as C328.
      pose proof (ia_fs v _ _ 264 _ HM ltac:(unfold ia_fslots; ia_inl)) as C272.
      pose proof (ia_fs v _ _ 368 _ HM ltac:(unfold ia_fslots; ia_inl)) as C384.
      pose proof (ia_fs v _ _ 376 _ HM ltac:(unfold ia_fslots; ia_inl)) as C392.
      pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C432.
      pose proof (la_putc _ _ _ HM) as C448. cbn [w_r ir_put irset_next] in C448.
      (* zlib 1.4: idc_nd also takes total_in (the cell ZP + 16) and in (frame 336 = NI - 4: the padded record) and
         stores total_in + zext32 (in - have) *)
      pose proof (ia_fs v _ _ 336 _ HM ltac:(unfold ia_fslots; ia_inl)) as Cin.
      pose proof (la_zs _ _ _ HM) as (_ & _ & Z16 & _). cbn [w_c] in Z16.
      destruct (idc_nd M R FA ZP S FK (P0 + ir_put r) (ir_left r) (I0 + ir_next r) (ir_have r) (ir_hold r) (ir_bits r)
                  (ic_total_in c) (NI - 4)
                  RNG D9 D18 D25 V30 V21 V24 V26 V19 HFA HFAa HZ HZa HS HSa (ia_FK _ C) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Hh64 ltac:(lia) Htin ltac:(lia) DZF DS DZS AmF AmZ AmS Zz Zs C96 C20 C360
                  C368 C280 C448 C312 C336 C320 C288 C328 C272 C384 C392 Z16 Cin C432
                  ltac:(intros x Hx; apply MZ; lia) ltac:(intros x Hx; apply MS; lia)
                  FpF FpZ FpS FpZs FpSs)
        as (R1 & MS1 & R1_27 & R1_10 & FR1).
      pose proof (lmemA_restoreN v s c r n0 M C HM Hput ltac:(lia) ltac:(lia) ltac:(lia)) as HM2.
      unfold RESTORE in HM2. cbv zeta in HM2. cbn [w_s w_c w_r wset_r] in HM2.
      (* what the binary stores at strm->total_in *)
      set (tin' := wrap64 (ic_total_in c + wrap32 (NI - 4 - ir_have r))).
      assert (Htin' : 0 <= tin' < 2 ^ 64).
      { unfold tin', wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
        apply Z.mod_pos_bound. lia. }
      assert (B1 : Z_to_le_bytes 8 (ic_total_in c + (NI - 4 - ir_have r) mod 2 ^ 32) = Z_to_le_bytes 8 tin').
      { unfold tin', wrap64, wrap32. change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
        rewrite !Z.land_ones by lia. rewrite Z_to_le_bytes_mod64 by lia. reflexivity. }
      rewrite B1 in MS1.
      pose proof (lmemA_tin _ _ (irset_next r n0) _ tin' HM2 Hput Htin') as HM3.
      (* driver world (ruling (b), J6A): the record memory holds at this return is InflCallC.ndfix's, which is
         J6U's InflA_Dict2.dict_cm (ndfix_dict): total_in + zext32 (in - 4 - have), the record of HM3 (next aside) *)
      assert (Ew : InflCallC.lfix (SRet Z_NEED_DICT)
                     (mkW (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) (InflArms6.InflA_Dict2.dict_c c r) r)
                   = mkW (iset_bits (iset_hold s (ir_hold r)) (ir_bits r))
                         (icset_total_in (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r))
                                                                           (ir_left r)) (ir_next r)) (ir_have r)) tin') r).
      { cbn [InflCallC.lfix]. rewrite InflArms6.InflA_Dict2.ndfix_dict.
        unfold InflArms6.InflA_Dict2.dict_cm, InflArms6.InflA_Dict2.restore_c. subst tin'.
        rewrite Xin. reflexivity. }
      exists R1, (wbytes (lf_mem1 M ZP S (I0 + ir_next r) (ir_have r) (P0 + ir_put r) (ir_left r) (ir_hold r) (ir_bits r))
                         (zw (ZP + 16)) (Z_to_le_bytes 8 tin')),
        pca_ret.
      split; [exact MS1|].
      cbn [arm_postA]. split; [reflexivity|].
      split.
      + unfold loop_postA.
        split; [rewrite Ew; apply LMEMANS_of; unfold LMEMAN; exists n0; exact HM3|].
        unfold InflArms6.InflA_Dict2.dict_c, InflArms6.InflA_Dict2.restore_c.
        split.
        { cbn [w_s w_c w_r].
          apply (LXA_chg v s c r _ _ r HX ltac:(rewrite Hm; unfold DICT, HEAD; lia) ltac:(rewrite Hm; unfold DICT, BAD; lia));
            cbn [iset_bits iset_hold is_wrap is_wbits is_flags is_havedict is_mode is_back icset_avail_in icset_next_in
                 icset_avail_out icset_next_out icset_total_in ic_msg];
            try reflexivity.
          - rewrite Hm. unfold live_modeA, DICT, SYNC. lia.
          - rewrite Hm. unfold bk_okA, DICT, LENEXT, DIST. split; intros E; discriminate E.
          - rewrite Hm. unfold DICT, FLAGS. discriminate.
          - exact Xret.
          - exact Xmsg. }
        split.
        { eapply sbA_trans; [exact SB0|]. unfold same_blocksA.
          cbn [w_s iset_bits iset_hold is_self_blk is_window_blk is_wbits]. repeat split; reflexivity. }
        cbn [w_s w_c w_r ic_next_out icset_avail_in icset_next_in icset_avail_out icset_next_out icset_total_in].
        split; [unfold LREGA_ret; iaA_keepr; repeat split; first [exact R1_27 | exact R1_10 | assumption]|].
        split; [unfold Z_NEED_DICT, Z_OK; lia|].
        split; [unfold Z_NEED_DICT; lia | reflexivity].
      + cbn [w_r].
        eapply MFRAMEA_trans; [exact MF0|].
        unfold lf_mem1.
        do 6 (eapply MFRAMEA_trans; [| mfw]).
        mfw.
    - (* havedict <> 0: adler32(0, Z_NULL, 0), TYPE's code *)
      assert (Hd1' : is_havedict s <> 0) by lia.
      rewrite (InflDict6h.arm_DICT_run1 ivar_16 flush s c r Hd1').
      rewrite Hd1 in C20.
      (* zlib 1.4: s6 := left, s7 := &strm->adler, ra := +0xf10; no frame 496 store *)
      destruct (idc_hd M R FA ZP S (ir_left r) RNG D9 D25 V30 HFA HFAa HZ HS HSa ltac:(lia)
                  DS AmF AmS Zs C96 C20 C360 FpF FpS FpSs)
        as (R1 & MS1 & B1 & B10 & B11 & B12 & B22 & B23 & FR1).
      (* adler32(0, Z_NULL, 0) = 1 *)
      assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
      assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
      destruct (CkNullPfA.adler32_null_run6aF_ok RNG M R1 CSP (zw idc_RA)
                  ltac:(unfold ADLER_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                  ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold ADLER_FR6A, IA_CSTK in *; lia)
                  (la_inv _ _ _ HM) (proj1 (la_rt _ _ _ HM))
                  ltac:(unfold ADLER_FR6A; exact (proj2 (stkk_split M CSP 20 Hm8 H16 ltac:(lia) Stk)))
                  ltac:(apply ret_ok_even; reflexivity) B1
                  ltac:(change (reg_get R1 2) with (getr R1 2); iaA_keepr; exact D2) B11 B12 Rimg
                  ltac:(eapply rng_sub; [exact Rcs | unfold ADLER_FR6A, IA_CSTK in *; lia
                                        | unfold ADLER_FR6A, IA_CSTK in *; lia]))
        as (R2 & M2 & MS2 & A10 & A2 & FR2 & AG2 & GR2 & INV2 & STK2).
      pose proof (lmemA_stk v (mkW s c (irset_next r n0)) M M2 20 C HM ltac:(lia) AG2 GR2 INV2 STK2 Hput) as HM2.
      pose proof (mfA_stk v C (ir_put r) M M2 20 ltac:(lia) AG2 GR2) as MF2.
      (* check := 1, strm->adler := 1, mode := TYPE, TYPE's code *)
      pose proof (la_sh _ _ _ HM2) as (Zs2 & Zz2 & _).
      pose proof (ia_fs v _ _ 392 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C416.
      pose proof (ia_fs v _ _ 408 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C424.
      pose proof (ia_fs v _ _ 416 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C432.
      pose proof (ia_fs v _ _ 448 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C448.
      rewrite ShadowSym.shadow_of_div in C448. unfold SHB in C448.
      pose proof (ia_fs v _ _ 456 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C440.
      pose proof (ia_fs v _ _ 464 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C472.
      pose proof (ia_fs v _ _ 480 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (ia_fs v _ _ 472 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C488.
      pose proof (la_map_S _ _ _ HM2) as MS2'. unfold mapped in MS2'.
      pose proof (la_map_Z _ _ _ HM2) as MZ2. unfold mapped in MZ2.
      destruct (idc_after M2 R2 FA S ZP FK (ir_left r) RNG
                  ltac:(iaA_keepr; exact D9) ltac:(iaA_keepr; exact D25)
                  ltac:(change (getr R2 10) with (reg_get R2 10); exact A10)
                  ltac:(iaA_keepr; exact B23) ltac:(iaA_keepr; exact B22)
                  HFA HFAa HS HSa HZ HZa (ia_FK _ C) ltac:(lia) DS DZS DZF AmS AmF AmZ Zs2 Zz2
                  C416 C424 C432 C448 C440 C472 C480 C488
                  ltac:(intros y Hy; apply MS2'; lia) ltac:(intros y Hy; apply MZ2; lia) FpF FpS FpSs FpZ FpZs)
        as (R3 & MS3 & E1 & E10 & E30 & E31 & E28 & E29 & E7 & FR3).
      pose proof (lmemA_ck1 v C s c (irset_next r n0) M2 HM2 Hput) as K1.
      pose proof (lmemA_upd_mode v (mkW (iset_check s 1) (icset_adler c 1) (irset_next r n0)) _ TYPE C K1 Hput) as K2.
      cbn [wset_s w_s] in K2. unfold lv_memK in K2.
      set (s' := iset_mode (iset_check s iadler32_init) TYPE).
      set (c' := icset_adler c iadler32_init).
      set (M3 := wbytes (wbytes (wbytes M2 (zw (S + 40)) (Z_to_le_bytes 8 1)) (zw (ZP + 96)) (Z_to_le_bytes 8 1))
                        (zw (S + 8)) (Z_to_le_bytes 4 16191)) in MS3.
      assert (HM3 : LMEMA v (mkW s' c' (irset_next r n0)) M3) by exact K2.
      assert (HX3 : LXA v (mkW s' c' r)).
      { apply (LXA_chg v s c r s' c' r HX ltac:(rewrite Hm; unfold DICT, HEAD; lia)
                 ltac:(rewrite Hm; unfold DICT, BAD; lia));
          subst s' c'; cbn [iset_mode iset_check is_wrap is_wbits is_flags is_havedict is_mode is_back icset_adler ic_msg];
          try reflexivity.
        - unfold live_modeA, TYPE, SYNC. lia.
        - unfold bk_okA, TYPE, LENEXT, DIST. split; intros E; discriminate E.
        - unfold TYPE, FLAGS. discriminate.
        - exact Xret.
        - exact Xmsg. }
      assert (RG3 : RGA v (mkW s' c' r)).
      { exact RG. }
      assert (HF3 : LFIXA v R3).
      { assert (E30' : getr R3 30 = zw (shadow_of (S + 8)))
          by (rewrite E30, ShadowSym.shadow_of_div; unfold SHB; reflexivity).
        unfold LFIXA. rewrite E1, E10, E30', E31, E28, E7.
        split; [iaA_keepr; first [exact A2 | exact D2]|].
        iaA_keepr. repeat split; first [assumption | reflexivity]. }
      assert (HV3 : LVARSA v (mkW s' c' r) R3).
      { unfold LVARSA. cbv zeta. cbn [w_r]. rewrite E29.
        iaA_keepr. repeat split; first [assumption | reflexivity]. }
      destruct (ity_core v C RNG FP w0 M0 s' c' r n0 R3 M3 HM3 HX3 RG3 eq_refl HL HF3 HV3
                  ltac:(eapply sbA_trans; [exact SB0|]; unfold same_blocksA; subst s';
                        cbn [iset_mode iset_check is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  ltac:(eapply MFRAMEA_trans; [exact MF0|]; subst M3;
                        eapply MFRAMEA_trans; [| mfw]; eapply MFRAMEA_trans; [| mfw];
                        eapply MFRAMEA_trans; [exact MF2 | mfw])
                  Ep0)
        as (R4 & M4 & pc4 & MS4 & POST).
      exists R4, M4, pc4. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
               (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))).
  Qed.
End P4.

Theorem arm_DICT_simA_N : InflArmN6a.arm_stmtAN DICT.
Proof.
  unfold InflArmN6a.arm_stmtAN. intros v RNG w R M NPw C FP Hm HE PI.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.   (* HNE-2 A7 *)
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_DICT (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H23 & H12) & E488 & E504).
  pose proof (RGA_of_pinvc v _ PI) as RG.
  assert (HL : - 2 ^ 31 <= is_last s < 2 ^ 31).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & Hl & _). exact Hl. }
  (* zlib 1.4: total_in's range (CINV's eleventh conjunct), for the need-dictionary return *)
  assert (Htin : 0 <= ic_total_in c < 2 ^ 64).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (_ & CI & _).
    unfold CINV in CI. cbn [w_c] in CI. destruct CI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ht & _). exact Ht. }
  rewrite idc_A_eq.
  exact (dict_core v C RNG FP (mkW s c r) M s c r (ir_next r) R M
           ltac:(destruct r; exact HM) HX RG Hm HL Htin (DREGA_of v R HF) HV (sbA_refl s) (mfA_refl v _ M) eq_refl).
Qed.

Theorem arm_DICT_simAT_N : InflArmN6a.arm_stmtATN DICT.   (* HNE-2 A7: the N-form *)
Proof. exact (InflArmN6a.arm_stmtATN_of_N DICT arm_DICT_simA_N). Qed.

Theorem arm_DICTID_simA_N : InflArmN6a.arm_stmtAN DICTID.
Proof.
  unfold InflArmN6a.arm_stmtAN. intros v RNG w R M NPw C FP Hm HE PI.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.   (* HNE-2 A7 *)
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_DICTID (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H23 & H12) & E488 & E504).
  pose proof (RGA_of_pinvc v _ PI) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  assert (HL : - 2 ^ 31 <= is_last s < 2 ^ 31).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & Hl & _). exact Hl. }
  (* zlib 1.4: total_in's range, for dict_core's need-dictionary return *)
  assert (Htin : 0 <= ic_total_in c < 2 ^ 64).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (_ & CI & _).
    unfold CINV in CI. cbn [w_c] in CI. destruct CI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ht & _). exact Ht. }
  destruct (idi_nb v C RNG FP s c r R M HM HF HV RG)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  - rewrite (arm_DICTID_runD ivar_16 (ca_flush v) s c r r1 HN).
    destruct HH as ((HF1 & G21 & G24 & G26 & G19 & G30 & G1 & RG1 & B32) & G16).
    cbn [w_r] in G21, G24, G26, G19, G30, B32.
    pose proof RG1 as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput1 & Rin). cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput1, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF1 as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hput : 0 <= ir_put r <= ca_NO v) by lia.
    pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er) as HM1.
    cbn [wset_r] in HM1.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (la_map_Z _ _ _ HM) as MZ. unfold mapped in MZ.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    destruct (idi_tail M R1 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ir_hold r1) F9 F25 G16 G26 F22' F7 HFA HFAa HS HSa
                HZ HZa Hh64 DS DZS DZF AmS AmZ AmF Zs Zz C416 C488
                ltac:(intros y Hy; apply MS; lia) ltac:(intros y Hy; apply MZ; lia) RNG FpF FpS FpSs FpZ FpZs)
      as (R2 & MS2 & E26 & E19 & FR2).
    set (Zc := ZSWAP32 (ir_hold r1)).
    assert (HZc : 0 <= Zc < 2 ^ 64).
    { subst Zc. rewrite <- (InflArmLib6b.zswap_exec (ir_hold r1)).
      pose proof (Z.mod_pos_bound (Z.lor (Z.lor (ir_hold r1 * 2 ^ 24) (Z.land (ir_hold r1) 65280 * 2 ^ 8))
                                         (Z.lor (Z.land (ir_hold r1 / 2 ^ 8) 65280) (ir_hold r1 mod 2 ^ 32 / 2 ^ 24)))
                    (2 ^ 32) ltac:(lia)). lia. }
    pose proof (lmemA_ckad v C s c (irset_next r1 (ir_next r)) M Zc HM1 ltac:(cbn [ir_put irset_next]; lia) HZc) as K1.
    pose proof (lmemA_upd_mode v (mkW (iset_check s Zc) (icset_adler c Zc) (irset_next r1 (ir_next r))) _ DICT C K1
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
    cbn [wset_s w_s] in K2. unfold lv_memK in K2.
    set (r2 := irset_bits (irset_hold r1 0) 0).
    pose proof (lmemA_rset v _ (irset_next r2 (ir_next r)) _ K2 eq_refl eq_refl eq_refl eq_refl) as K3.
    cbn [wset_r] in K3.
    set (s1 := iset_mode (iset_check s Zc) DICT) in K3. set (c1 := icset_adler c Zc) in K3.
    assert (HX1 : LXA v (mkW s1 c1 r2)).
    { apply (LXA_chg v s c r s1 c1 r2 HX ltac:(rewrite Hm; unfold DICTID, HEAD; lia)
               ltac:(rewrite Hm; unfold DICTID, BAD; lia));
        subst s1 c1 r2; cbn [iset_mode iset_check is_wrap is_wbits is_flags is_havedict is_mode is_back icset_adler ic_msg
                             irset_bits irset_hold ir_in ir_ret];
        try reflexivity.
      - unfold live_modeA, DICT, SYNC. lia.
      - unfold bk_okA, DICT, LENEXT, DIST. split; intros E; discriminate E.
      - unfold DICT, FLAGS. discriminate.
      - exact Ei.
      - pose proof HX as (_ & _ & _ & _ & _ & Xret & _). cbn [w_r] in Xret. rewrite Er. exact Xret.
      - pose proof HX as (_ & _ & _ & _ & _ & _ & Xmsg & _). cbn [w_c] in Xmsg. exact Xmsg. }
    assert (RG2 : RGA v (mkW s1 c1 r2)).
    { pose proof RG1 as RG1'. unfold RGA in RG1' |- *. cbv zeta in RG1' |- *. subst c1 r2.
      cbn [w_r w_c icset_adler ic_input irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put] in RG1' |- *.
      destruct RG1' as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      refine (conj A1 (conj A2 (conj A3 (conj _ (conj _ (conj A6 (conj A7 A8))))))); change (2 ^ 0) with 1; lia. }
    assert (Htin1 : 0 <= ic_total_in c1 < 2 ^ 64) by (subst c1; destruct c; exact Htin).
    destruct (dict_core v C RNG FP (mkW s c r) M s1 c1 r2 (ir_next r) R2 _ K3 HX1 RG2 eq_refl HL Htin1
                ltac:(unfold DREGA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbv zeta; subst r2; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits
                                                                irset_hold];
                      rewrite E26, E19; iaA_keepr; repeat split; assumption)
                ltac:(cbn [w_s]; unfold same_blocksA; subst s1; cbn [iset_mode iset_check is_self_blk is_window_blk is_wbits];
                      repeat split; reflexivity)
                ltac:(cbn [w_r]; subst r2; cbn [ir_put irset_bits irset_hold]; rewrite Ep;
                      eapply MFRAMEA_trans; [| mfw]; eapply MFRAMEA_trans; [| mfw]; mfw)
                ltac:(cbn [w_r]; subst r2; cbn [ir_put irset_bits irset_hold]; exact Ep))
      as (R3 & M3 & pc3 & MS3 & POST).
    exists R3, M3, pc3. split; [| exact POST].
    rewrite idi_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
  - rewrite (arm_DICTID_leave ivar_16 (ca_flush v) s c r (mkW s c r1) HN).
    destruct HE as (HM' & HX' & _ & C488' & _).
    exists R1, M, pca_leave.
    split; [rewrite idi_A_eq; exact MS1|].
    cbn [arm_postA]. split; [reflexivity|].
    split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
    unfold loop_postA.
    split; [exact (LMEMANS_of v _ _
                     (lmemAn_N v _ _ (lmemAn_rset v (mkW s c r) r1 M (lmemAn_of v _ _ HM' C488') Ep Eo Er)))|].
    split; [exact (LXA_rset v (mkW s c r) r1 HX' Ei Er Eo El)|].
    split; [apply sbA_refl | exact LR].
Qed.

Theorem arm_DICTID_simAT_N : InflArmN6a.arm_stmtATN DICTID.   (* HNE-2 A7: the N-form *)
Proof. exact (InflArmN6a.arm_stmtATN_of_N DICTID arm_DICTID_simA_N). Qed.
(*                  , driver world: the     's statements back (HNE-2 A7's bound NPA is pinvc's own here; InflArmN6a's _of_N lifts) *)
Theorem arm_DICT_simA : InflCtx6a.arm_stmtA DICT.
Proof. exact (InflArmN6a.arm_stmtA_of_N DICT arm_DICT_simA_N). Qed.
Theorem arm_DICT_simAT : InflArmT6a.arm_stmtAT DICT.
Proof. exact (InflArmN6a.arm_stmtAT_of_N DICT arm_DICT_simAT_N). Qed.
Theorem arm_DICTID_simA : InflCtx6a.arm_stmtA DICTID.
Proof. exact (InflArmN6a.arm_stmtA_of_N DICTID arm_DICTID_simA_N). Qed.
Theorem arm_DICTID_simAT : InflArmT6a.arm_stmtAT DICTID.
Proof. exact (InflArmN6a.arm_stmtAT_of_N DICTID arm_DICTID_simAT_N). Qed.
End FXG.
