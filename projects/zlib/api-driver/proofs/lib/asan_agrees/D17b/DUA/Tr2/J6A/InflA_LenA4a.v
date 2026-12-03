(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenA4a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's arm on the slow path (have < 6 or left < 258) over the walk
   relation: InflA_LenA1a's len1A (back := 0, DECODE1), InflA_LenA2a's len2A_term / len2A_link (here, DECODE2) and
   InflA_LenA3a's len3A (the ends), against the model's arm_LEN (J6U/InflA_LenF's arm_LEN_dec1', J6U/InflA_Len3's
   len_after1 / len_res). The memory side takes        's InflMemS6a lemmas, KMSG and the distance half's two
   statements as Section hypotheses. The post adds the arm's frame without the runtime's scratch ranges
   (InflFr6a.res_frameN), as InflA_LenWa.arm_stmtA_L asks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateArms Inflate
  InflateInv InflateInvC InflateInvRun InflateInvTab InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflNeed6 InflDec6 InflA_Dist3 InflA_Len3
  InflA_LenF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import IvA.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section L4.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v).
  Local Abbreviation I0 := (ca_I0 v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Hypothesis KNEXT : forall (w : iw) (r' : iregs) (M : word -> option byte),
    ictxA v -> LMEMA v w M -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
    ir_ret r' = ir_ret (w_r w) -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_r w r') (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r'))).
  Hypothesis KMODE : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_mode (w_s w) x)) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 x)).
  Hypothesis KBACK : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_back (w_s w) x)) (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 x)).
  Hypothesis KLEN : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_length (w_s w) x)) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 x)).
  Hypothesis KEXTRA : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_extra (w_s w) x)) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 x)).
  Hypothesis KMSG : forall (w : iw) (M : word -> option byte) (m p : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_ok m p ->   (* r8 *)
    LMEMA v (wset_c w (icset_msg (w_c w) m)) (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 p)).
  Hypothesis LNZ : lenext_nzA.
  Hypothesis LZT : lenext_ztailA.

  Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                    let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                    cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
  (* MFRAMEAN across a chain of stores *)
  Local Ltac mfchain :=
    lazymatch goal with
    | |- MFRAMEAN ?v ?p ?p ?M0 ?M0 => apply MFRAMEAN_refl
    | |- MFRAMEAN ?v ?p ?p ?M0 (wbytes ?M1 ?a ?bs) =>
        apply (MFRAMEAN_trans v p p p M0 M1 (wbytes M1 a bs)); [mfchain | mfw]
    end.
  (* a cell no store of a chain touches *)
  Local Ltac cwo :=
    lazymatch goal with
    | |- cell _ (wbytes _ _ _) _ _ _ =>
        apply cell_write_other; [cwo | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                | rewrite length_Z_to_le_bytes; lia]
    | |- cell _ _ _ _ _ => assumption
    end.

  Lemma len_slowA : forall s c r R M,
    is_mode s = LEN -> (ir_have r < 6 \/ ir_left r < 258 \/ 8 <= ir_bits r) ->                       
    pinvc NI NO (ca_WN v) (ca_TOT0 v) (mkW s c r) ->
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA7 v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm LEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) M'.
  Proof using C FP KNEXT KMODE KBACK KLEN KEXTRA KMSG LNZ LZT.
    intros s c r R M Hmode Hslow HP HM HX HF HV C504 N4.
    pose proof (InflA_Len3.len_facts_of_pinv (iaU v) s c r Hmode HP) as HD.
    InflArmLib6.open_pinv HP.
    iv16; rewrite (InflA_LenF.arm_LEN_dec1' s c r Hslow).
    pose proof HD as HD0.
    destruct HD0 as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI' & (extL & TL & HextL) & Hlofs & _).
    pose proof (tab_ok_root _ _ _ _ TL) as (Rt1 & Rt2 & Rt3).
    pose proof RI as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] _ DSF _ _ AmF AmS _ ZS _ FS WW Rf Rs Rsh _ _].
    set (M1 := wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 0)).
    pose proof (KBACK (mkW s c r) M 0 C HM ltac:(cbn [w_r]; lia)) as HM1. cbn [wset_s w_s w_c w_r] in HM1.
    fold M1 in HM1.
    assert (C504' : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (subst M1; cwo).
    pose proof (len1A v C RNG FP KBACK s c r R M Hmode Hslow HD RI HM HX HF HV N4) as P1. fold M1 in P1.
    destruct (DECODE1 (is_lencode s) (is_lenbits s) (mkW (iset_back s 0) c r)) as [last w1 | w1 | rc w1];
      [| | contradiction].
    - destruct P1 as (r1 & R1 & -> & Ms1 & HL1 & Eh & Hb & RI1 & S5 & T5 & N41).
      assert (Hi : 0 <= BITSv (ir_hold r1) (is_lenbits s) < 2 ^ is_lenbits s) by (apply BITSv_bound; lia).
      pose proof (tab_root_entry LENS _ _ _ _ TL Hi) as (Bcb & _ & _ & TE).
      rewrite <- code_at_cat in Bcb, TE.
      change (code_at s (is_lencode s) (BITSv (ir_hold r1) (is_lenbits s)))
        with (code_at (iset_back s 0) (is_lencode s) (BITSv (ir_hold r1) (is_lenbits s))) in Bcb, TE.
      rewrite <- Eh in Bcb, TE.
      destruct (negb (code_op last =? 0) && (Z.land (code_op last) 240 =? 0)) eqn:Hop.
      + (* a link: the second level *)
        pose proof (len2A_link v C RNG FP KBACK KLEN s c r r1 R R1 M1 last Hmode HD RI1 RI S5 HM1 HX HF HV C504' HL1
                      Eh Hb Hop N41) as P2.
        destruct (DECODE2 (is_lencode (iset_back s 0)) last (mkW (iset_back s 0) c r1)) as [here2 w2 | w2 | rc w2];
          [| | contradiction].
        * destruct P2 as (r2 & -> & Ela & (R2 & Ms2 & L2 & HM2) & RI2 & S52 & TM2 & Hsum & N42).
          rewrite Ela.
          pose proof RI2 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
          pose proof (code_bits_range here2) as Rb2.
          pose proof (InflateInvRun.RINV_drop NI NO ltac:(lia) ltac:(lia) r2 (code_bits last) RI2 ltac:(lia))
            as (EW & RIx).
          assert (RI2' : RINV NI NO (InflA_Dist3.rdrop r2 (code_bits last)))
            by (unfold InflA_Dist3.rdrop; rewrite EW; exact RIx).
          assert (S5' : same5 r (InflA_Dist3.rdrop r2 (code_bits last))) by exact S52.
          assert (HM2' : LMEMA v (mkW (iset_length (iset_back (iset_back s 0)
                                   (swrap32 (is_back (iset_back s 0) + code_bits last + code_bits here2)))
                                   (code_val here2)) c r) (jn_mem (e2_mem M1 S (code_bits last)) S (code_bits here2)
                                                              (code_val here2) (code_bits last))).
          { change (is_back (iset_back s 0)) with 0.
            rewrite InflA_Dist3.swrap32_smallv by (pose proof (code_bits_range here2); lia).
            replace (0 + code_bits last + code_bits here2) with (code_bits last + code_bits here2) by lia.
            rewrite <- (InflA_Dist3.iset_back_back (iset_back s 0) (code_bits last)). exact HM2. }
          (*     (         ): len3A applied in stages, the same arguments in the same order (was one 2.1 s sentence) *)
          pose proof (len3A v C RNG FP KNEXT KMODE KBACK KEXTRA KMSG LNZ LZT s c r (InflA_Dist3.rdrop r2 (code_bits last))
                      R R2 M _ here2 (is_back (iset_back s 0) + code_bits last) (15 - code_bits last)
                      Hmode HD RI2' RI S5' HX HF HV HM2') as IL3.
          specialize (IL3 ltac:(unfold jn_mem, e2_mem; subst M1; cwo)).
          specialize (IL3 ltac:(unfold jn_mem, e2_mem; subst M1; mfchain) L2).
          destruct (IL3 ltac:(unfold InflA_Dist3.rdrop; cbn [ir_bits irset_bits irset_hold]; rewrite EW; lia)
                      TM2 ltac:(lia) ltac:(change (is_back (iset_back s 0)) with 0; lia) ltac:(try unfold InflA_Dist3.rdrop; InflArmN6a.a7nb))
            as (R' & M' & pc' & Ms3 & HPost).
          exists R', M', pc'.
          split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]] | exact HPost].
        * destruct P2 as (Ela & R2 & Ms2 & HLP & Ep2). rewrite Ela.
          exists R2, M1, pca_leave. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
          assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M1) by (subst M1; mfchain).
          split; [cbn [arm_postA]; split; [reflexivity|]; split; [exact HLP|]; rewrite Ep2; cbn [w_r];
                  exact (MFRAMEAN_of v _ _ _ _ MFN)
                 | cbn [res_frameN]; rewrite Ep2; cbn [w_r]; exact MFN].
      + (* not a link *)
        destruct (len2A_term v C RNG FP KBACK KLEN s c r r1 R R1 M1 last HD RI1 RI S5 HM1 HF C504' HL1 Eh Hb Hop)
          as (Ela & R2 & Ms2 & L2 & HM2).
        rewrite Ela.
        assert (TM : term_ok LENS (is_lenbits s) last = true).
        { destruct TE as [(_ & TM) | (Lop & _)]; [exact TM|].
          exfalso. pose proof (op_link_tests (code_op last) ltac:(lia)) as (_ & _ & E240 & N0).
          rewrite (proj2 (Z.eqb_neq _ _) N0), E240 in Hop. discriminate Hop. }
        assert (HM2' : LMEMA v (mkW (iset_length (iset_back (iset_back s 0)
                                 (swrap32 (is_back (iset_back s 0) + code_bits last))) (code_val last)) c r)
                         (jn_mem M1 S (code_bits last) (code_val last) 0)).
        { change (is_back (iset_back s 0)) with 0.
          rewrite InflA_Dist3.swrap32_smallv by lia. exact HM2. }
        destruct (len3A v C RNG FP KNEXT KMODE KBACK KEXTRA KMSG LNZ LZT s c r r1 R R2 M _ last
                    (is_back (iset_back s 0)) (is_lenbits s) Hmode HD RI1 RI S5 HX HF HV HM2'
                    ltac:(unfold jn_mem; subst M1; cwo) ltac:(unfold jn_mem; subst M1; mfchain) L2 Hb TM
                    ltac:(lia) ltac:(change (is_back (iset_back s 0)) with 0; lia) ltac:(try unfold InflA_Dist3.rdrop; InflArmN6a.a7nb))
          as (R' & M' & pc' & Ms3 & HPost).
        exists R', M', pc'.
        split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]] | exact HPost].
    - destruct P1 as (R1 & Ms1 & HLP & Ep1).
      exists R1, M1, pca_leave. split; [exact Ms1|].
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M1) by (subst M1; mfchain).
      split; [cbn [arm_postA]; split; [reflexivity|]; split; [exact HLP|]; rewrite Ep1; cbn [w_r];
              exact (MFRAMEAN_of v _ _ _ _ MFN)
             | cbn [res_frameN]; rewrite Ep1; cbn [w_r]; exact MFN].
  Qed.
End L4.
End FXG.
