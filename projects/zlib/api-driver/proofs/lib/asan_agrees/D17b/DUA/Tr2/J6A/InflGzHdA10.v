(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA10.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD over the relation, part 3: the zlib path's shared prefix
   (NEEDBITS(16)'s tail, ihd_t0_z2 / ihd_t0_zm: frame 496 := next, ihd_zh0: no record) as hd_zpre; every BAD exit's
   bookkeeping (       's InflA_G4Lb.lmemA_bad3, LXA_hbad, hd_disp) as hd_badP; and "incorrect header check"
   (ihd_z1_w when wrap & 1 = 0, ihd_z1_bad when 31 does not divide the header, then ihd_bh) as hd_bhP. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section P3.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** a BAD state with any message keeps LXA *)
  Lemma LXA_hbad : forall s c r m, LXA v (mkW s c r) -> -1 <= m <= 27 ->
    LXA v (mkW (iset_mode s BAD) (icset_msg c m) r).
  Proof.
    intros s c r m HX Hm. unfold LXA in *.
    cbn [w_s w_c w_r iset_mode icset_msg is_wrap is_wbits is_mode is_flags is_havedict is_back ic_msg] in *.
    destruct HX as (X1 & (X2a & X2b) & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
    split; [exact X1|].
    split; [split; [destruct X2a as [(W0 & _)|W]; [left; split; [exact W0 | right; reflexivity] | right; exact W] | exact X2b]|].
    split; [unfold live_modeA, BAD, SYNC; lia|].
    split; [destruct X4 as [F|[(F & _ & Fo)|[F|F]]];
            [left; exact F | right; left; split; [exact F | split; [right; reflexivity | exact Fo]]
            | right; right; left; exact F | right; right; right; exact F]|].
    split; [exact X5|]. split; [exact X6|]. split; [exact Hm|]. split; [exact X8|].
    split; [unfold bk_okA, BAD, LENEXT, DIST; split; intros E; discriminate E
           | unfold BAD, FLAGS; intros E; discriminate E].
  Qed.

  (** LFIXA back after a walk that reloads a0 / s6 / t2 / t4 / t3 / t6 (the reloads of +0x3bc4 / +0x3d24) *)
  Lemma LFIXA_rest : forall Ra Rz, LFIXA v Ra ->
    getr Rz 2 = getr Ra 2 -> getr Rz 8 = getr Ra 8 -> getr Rz 9 = getr Ra 9 -> getr Rz 18 = getr Ra 18 ->
    getr Rz 21 = getr Ra 21 -> getr Rz 25 = getr Ra 25 -> getr Rz 24 = getr Ra 24 -> getr Rz 3 = getr Ra 3 ->
    getr Rz 4 = getr Ra 4 ->
    getr Rz 10 = zw FK -> getr Rz 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) -> getr Rz 1 = zw (S + 8) ->
    getr Rz 28 = zw (S + 28) -> getr Rz 31 = zw (S + 108) -> getr Rz 7 = zw (S + 56) -> LFIXA v Rz.
  Proof.
    intros Ra Rz (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10)
      E2 E8 E9 E18 E25 E23 E20 E3 E4 A10 A22 A7 A29 A28 A31.
    unfold LFIXA. rewrite E2, E8, E9, E18, E25, E23, E20, E3, E4, A10, A22, A7, A29, A28, A31.
    rewrite (ShadowSym.shadow_of_div (S + 8)).
    repeat split; first [assumption | reflexivity].
  Qed.

  (** the zlib path's shared prefix: from NEEDBITS(16)'s tail (ihd_nb's first case), frame 496 := next, no record:
      to the check at +0x1ee0, with walk state r1's memory *)
  Lemma hd_zpre : forall s c r r1 R M R1,
    ca_hd v = 0 -> ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 ->
    (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R1 (zw ihd_T) M s6a_rom) ->
    hde v (is_wrap s) (mkW s c r1) R1 -> ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r ->
    exists R3, mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom)
                 (mkst R3 (zw ihd_Z1) (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))) s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R3 q = getr R1 q)
      /\ LMEMA v (mkW s c r1) (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))).
  Proof using C FP.
    intros s c r r1 R M R1 HD0 HE Hw Hng MS1 HH Ep Eo Er.
    pose proof HE as (HM & HX & _ & C488 & C504).   (*             ENTRYA's 5th conjunct, frame 504 *)
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (lmemA_next v (mkW s c r) r1 M C HM Ep Eo Er Hput) as HM1. cbn [wset_r] in HM1.
    pose proof (la_map_f _ _ _ HM) as MF0. unfold mapped in MF0.
    pose proof (la_sh _ _ _ HM1) as (Zs & _).
    pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM1)) as C48.
    cbn [is_head iset_head w_s] in C48. rewrite HD0 in C48.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    (* frame 496 := next, to the zlib path *)
    assert (MS2 : exists R2, mstepsF s6a_segs RNG (mkst R1 (zw ihd_T) M s6a_rom)
                    (mkst R2 (zw ihd_Z) (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))) s6a_rom)
                  /\ (forall q, reg_in q [11]%bv = false -> getr R2 q = getr R1 q)).
    { destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [W2|W2].
      - exact (ihd_t0_z2 M R1 FA (is_wrap s) (I0 + ir_next r1) (ir_hold r1) F9 G12 G21 G26 HFA Hw ltac:(lia) Hh64
                 ltac:(intros y Hy; apply MF0; lia) RNG FpF W2).
      - destruct Hng as [Hng|Hng]; [contradiction|].
        exact (ihd_t0_zm M R1 FA (is_wrap s) (I0 + ir_next r1) (ir_hold r1) F9 G12 G21 G26 HFA Hw ltac:(lia) Hh64
                 ltac:(intros y Hy; apply MF0; lia) RNG FpF W2 Hng). }
    destruct MS2 as (R2 & MS2 & FR2).
    (* no record: on to the check *)
    (* zlib 1.4: the record check reloads (S + 56) >> 3 from frame 504, which the 496 store leaves alone *)
    assert (C504' : cell s6a_segs (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))) (FA + 504) 8
                      ((S + 56) / 2 ^ 3)).
    { rewrite <- Z.shiftr_div_pow2 by lia.
      apply cell_write_other; [exact C504 | lia | lia | lia | rewrite length_Z_to_le_bytes'; lia
                              | rewrite length_Z_to_le_bytes'; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
    destruct (ihd_zh0 _ R2 S FA ltac:(iaA_keepr; exact F9) C504' HFA
                ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact F31) HS HSa AmS Zs RNG FpF FpS FpSs C48)
      as (R3 & MS3 & FR3).
    exists R3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
    split; [intros q Hq; rewrite (FR3 q Hq); exact (FR2 q Hq) | exact HM1].
  Qed.

  (** the zlib path at the dispatch, before the arm's post: the run from the arm's start, the state w' with its
      registers, and the stores after the prefix memory M1 (the record form adds the record's store to M1) *)
  Definition hd_pre (w w' : iw) (R : bvmap 5 word) (M M1 : word -> option byte) (R' : bvmap 5 word)
             (M' : word -> option byte) : Prop :=
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R' (zw pca_disp) M' s6a_rom)
    /\ LMEMA v w' M' /\ LXA v w' /\ LFIXA v R'
    /\ getr R' 27 = zw (ir_have (w_r w')) /\ getr R' 20 = zw (ir_hold (w_r w')) /\ getr R' 19 = zw (ir_bits (w_r w'))
    /\ getr R' 29 = zw (ir_left (w_r w'))
    /\ HEAD <= is_mode (w_s w') <= MEM /\ 0 <= ir_put (w_r w') <= NO /\ 0 <= ir_next (w_r w') <= NI
    /\ same_blocksA (w_s w) (w_s w') /\ ir_put (w_r w') = ir_put (w_r w)
    /\ MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w)) M1 M'.

  (** without a record: the prefix is one of MFRAMEA's, and hd_disp finishes *)
  Lemma hd_pre_post : forall w w' R M M1 R' M', hd_pre w w' R M M1 R' M' ->
    MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w)) M M1 ->
    exists R'' M'' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R'' (zw pc') M'' s6a_rom)
      /\ arm_postA v w M (ARun tt w') R'' M'' pc'.
  Proof using C FP.
    intros w w' R M M1 R' M' (MS & HM' & HX' & HF' & G24 & G26 & G19 & G30 & Hmd & Hput & Hnx & SB & Ep & MF1) MF0.
    exact (hd_disp v C RNG FP w w' R M R' M' MS HM' HX' HF' G24 G26 G19 G30 Hmd Hput Hnx SB Ep
             (MFRAMEA_trans v _ _ _ _ _ _ MF0 MF1)).
  Qed.

  (** every BAD exit of the zlib path: strm->msg := a, mode := BAD after the prefix memory M1 *)
  Lemma hd_badC : forall s c r r1 R M M1 R5 m a,
    LXA v (mkW s c r) -> RGA v (mkW s c r1) -> LMEMA v (mkW s c r1) M1 ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom)
      (mkst R5 (zw ihd_D) (wbytes (wbytes M1 (zw (ZP + 48)) (Z_to_le_bytes 8 a)) (zw (S + 8)) (Z_to_le_bytes 4 16209))
            s6a_rom) ->
    LFIXA v R5 -> getr R5 27 = zw (ir_have r1) -> getr R5 20 = zw (ir_hold r1) -> getr R5 19 = zw (ir_bits r1) ->
    getr R5 29 = zw (ir_left r1) ->
    MsgA.msgA_ok m a -> -1 <= m <= 27 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M', hd_pre (mkW s c r) (mkW (iset_mode s BAD) (icset_msg c m) r1) R M M1 R' M'.
  Proof using C.
    intros s c r r1 R M M1 R5 m a HX RG HM1 MS HF5 G24 G26 G19 G30 OK Hm Ep Eo Er Ei El.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (lmemA_msg v (mkW s c r1) M1 m a C HM1 ltac:(cbn [w_r]; lia) OK) as K1. cbn [wset_c w_c] in K1.
    pose proof (lmemA_upd_mode v (mkW s (icset_msg c m) r1) _ BAD C K1 ltac:(cbn [w_r]; lia)) as K2.
    cbn [wset_s w_s] in K2.
    pose proof (LXA_hbad s c r1 m (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) Hm) as HX5.
    exists R5, (wbytes (wbytes M1 (zw (ZP + 48)) (Z_to_le_bytes 8 a)) (zw (S + 8)) (Z_to_le_bytes 4 16209)).
    split; [exact MS|]. split; [exact K2|]. split; [exact HX5|]. split; [exact HF5|].
    split; [exact G24|]. split; [exact G26|]. split; [exact G19|]. split; [exact G30|].
    split; [cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia|].
    split; [cbn [w_r]; lia|]. split; [cbn [w_r]; lia|].
    split; [unfold same_blocksA; cbn [w_s iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity|].
    split; [exact Ep|].
    cbn [w_r].
    eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]].
    apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; right; lia].
  Qed.

  (** "incorrect header check" after any prefix to +0x1ee0 (frame [11; 13] from NEEDBITS's tail) *)
  Lemma hd_bhC : forall s c r r1 R M R1 R3 M1,
    ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 ->
    (Z.land (is_wrap s) 1 = 0 \/ InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 <> 0) ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R3 (zw ihd_Z1) M1 s6a_rom) ->
    (forall q, reg_in q [11; 13]%bv = false -> getr R3 q = getr R1 q) ->
    LMEMA v (mkW s c r1) M1 ->
    hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M',
      hd_pre (mkW s c r) (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1) R M M1 R' M'.
  Proof using C FP.
    intros s c r r1 R M R1 R3 M1 HE Hw Hbd MS3 FR3 HM1 HH Ep Eo Er Ei El.
    pose proof HE as (HM & HX & _).
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    pose proof (la_sh _ _ _ HM1) as (Zs & Zz & _).
    pose proof (ia_fs v _ _ 224 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 472 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_map_S _ _ _ HM1) as MS. unfold mapped in MS.
    pose proof (la_map_Z _ _ _ HM1) as MZ. unfold mapped in MZ.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    (* to the bad-header path *)
    assert (MS4 : exists R4, mstepsF s6a_segs RNG (mkst R3 (zw ihd_Z1) M1 s6a_rom) (mkst R4 (zw ihd_BH) M1 s6a_rom)
                    /\ (forall q, reg_in q [11; 12; 13; 14]%bv = false -> getr R4 q = getr R3 q)).
    { destruct (Z.eq_dec (Z.land (is_wrap s) 1) 0) as [W1|W1].
      - destruct (ihd_z1_w M1 R3 (is_wrap s) (ir_hold r1) ltac:(iaA_keepr; exact G12) ltac:(iaA_keepr; exact G26)
                    Hw Hh64 RNG W1) as (R4 & MS4 & FR4).
        exists R4. split; [exact MS4|]. intros q Hq. apply FR4. eapply reg_in_sub; [| exact Hq]; reflexivity.
      - destruct Hbd as [Hbd|Hbd]; [contradiction|].
        exact (ihd_z1_bad M1 R3 (is_wrap s) (ir_hold r1) ltac:(iaA_keepr; exact G12) ltac:(iaA_keepr; exact G26)
                 Hw Hh64 (la_rod _ _ _ HM1) RNG (fa_img _ _ FP) W1 Hbd). }
    destruct MS4 as (R4 & MS4 & FR4).
    (* msg, mode := BAD, the dispatch *)
    destruct (ihd_bh M1 R4 FA S ZP ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact F7)
                ltac:(iaA_keepr; exact F22') HFA HFAa HS HSa HZ HZa DS DZS DZF AmS AmZ Zs Zz C224 C488
                ltac:(intros y Hy; apply MS; lia) ltac:(intros y Hy; apply MZ; lia) RNG FpF FpS FpSs FpZ FpZs)
      as (R5 & MS5 & FR5).
    apply (hd_badC s c r r1 R M M1 R5 MSG_incorrect_header_check AddrA.d_inflate____str__1 HX RG HM1).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5)).
    - unfold LFIXA. iaA_keepr. repeat split; assumption.
    - iaA_keepr. exact G24.
    - iaA_keepr. exact G26.
    - iaA_keepr. exact G19.
    - iaA_keepr. exact G30.
    - right. vm_compute. left. reflexivity.
    - unfold MSG_incorrect_header_check. lia.
    - exact Ep.
    - exact Eo.
    - exact Er.
    - exact Ei.
    - exact El.
  Qed.

  (** "incorrect header check", no record *)
  Lemma hd_bhP : forall s c r r1 R M R1,
    ca_hd v = 0 -> ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 ->
    (Z.land (is_wrap s) 1 = 0 \/ InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 <> 0) ->
    (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R1 (zw ihd_T) M s6a_rom) ->
    hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1)) R' M' pc'.
  Proof using C FP.
    intros s c r r1 R M R1 HD0 HE Hw Hbd Hng MS1 HH Ep Eo Er Ei El.
    destruct (hd_zpre s c r r1 R M R1 HD0 HE Hw Hng MS1 HH Ep Eo Er) as (R3 & MS3 & FR3 & HM1).
    destruct (hd_bhC s c r r1 R M R1 R3 _ HE Hw Hbd MS3
                ltac:(intros q Hq; apply FR3; eapply reg_in_sub; [| exact Hq]; reflexivity) HM1 HH Ep Eo Er Ei El)
      as (R' & M' & HP).
    apply (hd_pre_post _ _ R M _ R' M' HP).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & _).
    apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia].
  Qed.
End P3.
End FXG.
