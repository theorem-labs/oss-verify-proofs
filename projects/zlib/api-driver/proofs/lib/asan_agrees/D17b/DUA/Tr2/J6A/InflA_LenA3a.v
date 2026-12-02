(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenA3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's slow path over the walk relation, part 3: from the op
   dispatch ials_E (InflA_LenA2a's L2REG) to the arm's ends, against J6U/InflA_Len3's len_res:
   - LIT / TYPE / BAD: InflA_LenS5a's exits to the dispatch head (next back to frame 496, mode, back := -1 or the
     message), then InflHead6a.ia_head_entryN to the new mode's arm: arm_postA's ARun;
   - LENEXT: InflA_LenS5a's iaex_lenext / iaex_lenext0 to LENEXT's code, then the distance half's statements
     (InflA_LenXa.lenext_nzA / lenext_ztailA, Section hypotheses).
   arm_postA_chain moves an arm_postA from a world inside the arm back to the arm's entry (InflFr6a.res_frameN_chain
   the frame without the scratch ranges, MFRAMEAN). The memory side takes
          's InflMemS6a lemmas as Section hypotheses (KNEXT = lmemA_next, KMODE / KBACK / KEXTRA = lmemA_upd_mode / _back / _extra) and
   KMSG (the strm->msg store, asked of         at       ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflNeed6 InflDec6 InflA_Dist3 InflA_Len3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA2a.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** an arm's post from a world inside the arm, moved back to the arm's entry *)
Lemma arm_postA_chain : forall v w0 w1 M0 M1 res R' M' pc',
  arm_postA v w1 M1 res R' M' pc' -> same_blocksA (w_s w0) (w_s w1) ->
  MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w1)) M0 M1 -> arm_postA v w0 M0 res R' M' pc'.
Proof.
  intros v w0 w1 M0 M1 res R' M' pc' HP SB MF. destruct res as [u w' | w' | rc w']; cbn in HP |- *.
  - destruct HP as (Hpc & HE & SB' & MF'). split; [exact Hpc|]. split; [exact HE|].
    split; [exact (same_blocksA_trans _ _ _ SB SB') | exact (MFRAMEA_trans v _ _ _ _ _ _ MF MF')].
  - destruct HP as (Hpc & (HM & HX & SB' & HS) & MF'). split; [exact Hpc|].
    split; [split; [exact HM|]; split; [exact HX|]; split; [exact (same_blocksA_trans _ _ _ SB SB') | exact HS]|].
    exact (MFRAMEA_trans v _ _ _ _ _ _ MF MF').
  - destruct HP as (Hpc & (HM & HX & SB' & HS) & MF'). split; [exact Hpc|].
    split; [split; [exact HM|]; split; [exact HX|]; split; [exact (same_blocksA_trans _ _ _ SB SB') | exact HS]|].
    exact (MFRAMEA_trans v _ _ _ _ _ _ MF MF').
Qed.

Section L3.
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
  Hypothesis KEXTRA : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_extra (w_s w) x)) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 x)).
  Hypothesis KMSG : forall (w : iw) (M : word -> option byte) (m p : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_ok m p ->   (* r8 *)
    LMEMA v (wset_c w (icset_msg (w_c w) m)) (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 p)).
  Hypothesis LNZ : lenext_nzA.
  Hypothesis LZT : lenext_ztailA.

  (*     (         ): the closed slot list walked first (tauto searched the whole context: 3-10 s per assert) *)
  Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In];
    first [ solve [repeat (first [left; reflexivity | right])] | tauto ].
  (*     (         ): lia without the context's disjunctions first (the frame-offset goals need none), then plain lia *)
  Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
  Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                    let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                    cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

  Lemma len3A : forall s c r0 r2 R0 R M0 M here BK mb,
    is_mode s = LEN -> InflA_Len3.len_facts (iaU v) s c -> RINV NI NO r2 -> RINV NI NO r0 -> same5 r0 r2 ->
    LXA v (mkW s c r0) -> LFIXA7 v R0 -> LVARSA v (mkW s c r0) R0 ->
    LMEMA v (mkW (iset_length (iset_back (iset_back s 0) (swrap32 (BK + code_bits here))) (code_val here)) c r0) M ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    MFRAMEAN v (ir_put r0) (ir_put r0) M0 M ->
    L2REG v r2 here R0 R ->
    code_bits here <= ir_bits r2 -> term_ok LENS mb here = true -> mb <= 15 -> 0 <= BK <= 15 ->
    0 <= ir_next r2 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ials_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r0) M0 (InflA_Len3.len_res here BK (iset_back s 0) c r2) R' M' pc'
      /\ res_frameN v (mkW s c r0) M0 (InflA_Len3.len_res here BK (iset_back s 0) c r2) M'.
  Proof using C FP KNEXT KMODE KBACK KEXTRA KMSG LNZ LZT.
    intros s c r0 r2 R0 R M0 M here BK mb Hmode HD RI2 RI0 S5 HX HF HV HM C504 MF0 HL Hb TM Hmb HBK N4.
    pose proof HD as HD0.
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & TLx & Hlofs & TDx & Hdofs).
    pose proof RI2 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
    pose proof RI0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
    pose proof S5 as (S5a & S5b & S5c & S5d & S5e).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    pose proof HF as HF0. pose proof HV as HV0.
    destruct HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F3 & F4 & F10).
    destruct HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    destruct HL as (L11 & L21 & L24 & L26 & L19 & L1 & L14 & L28 & L29 & L31 & L30 & L22 & L23 & LF).
    (*            1.4: every exit of the op dispatch reloads t2 := frame 480 = S + 56 *)
    assert (C480 : cell s6a_segs M (FA + 480) 8 (S + 56)) by fsl FS.
    assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
    assert (C248 : cell s6a_segs M (FA + 240) 8 (S + 7164)) by fsl FS.
    assert (C200 : cell s6a_segs M (FA + 216) 8 (S + 116)) by fsl FS.
    assert (C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48)) by fsl FS.
    assert (H25 : getr R 21 = zw SHB) by (rewrite LF by reflexivity; exact F25).
    assert (H9 : getr R 9 = zw FA) by (rewrite LF by reflexivity; exact F9).
    assert (H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite L22, F22, shadow_of_div; reflexivity).
    pose proof (code_op_range here) as Hopr. pose proof (code_bits_range here) as Hbr.
    pose proof (code_val_range here) as Hvr.
    unfold InflA_Len3.len_res. cbv zeta.
    set (r' := InflA_Dist3.rdrop r2 (code_bits here)) in *.
    set (s2 := iset_length (iset_back (iset_back s 0) (swrap32 (BK + code_bits here))) (code_val here)) in *.
    assert (Er' : ir_put r' = ir_put r0 /\ ir_out r' = ir_out r0 /\ ir_ret r' = ir_ret r0 /\ ir_next r' = ir_next r2
                  /\ ir_have r' = ir_have r2 /\ ir_left r' = ir_left r0 /\ ir_in r' = ir_in r0
                  /\ ir_hold r' = Z.shiftr (ir_hold r2) (code_bits here) /\ ir_bits r' = ir_bits r2 - code_bits here).
    { subst r'. unfold InflA_Dist3.rdrop. cbn [ir_put ir_out ir_ret ir_next ir_have ir_left ir_in ir_hold ir_bits
                                              irset_bits irset_hold].
      rewrite wrap32_id by lia. repeat split; first [assumption | lia]. }
    destruct Er' as (Ep & Eo & Er & En & Eh & El & Ei & Ehd & Ebt).
    assert (SB : same_blocksA s s2) by (subst s2; split; [reflexivity | split; reflexivity]).
    destruct (term_ok_LENS _ _ TM) as (Bh & [(O0 & V0) | [(O16 & V3 & VX & O21) | (O64 & O16')]]).
    - (* LIT *)
      replace (code_op here =? 0) with true by (symmetry; apply Z.eqb_eq; exact O0).
      destruct (iaex_lit M R FA S ZP (I0 + ir_next r2) (code_op here) RNG H9 L11 L1 L23 C480 L21 H22 L14 H25
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hopr DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
                  ltac:(intros x Hx; apply WW; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                  ltac:(intros x Hx; apply WW; right; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                  ltac:(intros x Hx; apply WW; right; right; lia) Rf Rs Rsh Rz Rzsh O0) as (R1 & Ms1 & P7 & Pf).
      unfold lit_mem in Ms1. replace (BAD + -4) with LIT in Ms1 by (unfold LIT, BAD; reflexivity).
      pose proof (KNEXT (mkW s2 c r0) r' M C HM Ep Eo Er ltac:(cbn [w_r]; lia)) as K1.
      cbn [wset_r w_s w_c] in K1. rewrite En in K1.
      pose proof (KMODE (mkW s2 c r') _ LIT C K1 ltac:(cbn [w_r]; lia)) as K2. cbn [wset_s w_s w_c w_r] in K2.
      assert (HX1 : LXA v (mkW (iset_mode s2 LIT) c r')).
      { pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
        cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
        apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r0 _ c r' HX'); subst s2;
          cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_back iset_length iset_mode];
          try reflexivity; rewrite ?Hmode.
        all: first [ rewrite Ei; reflexivity | rewrite Er; exact HXr | exact HXm
                   | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                   | unfold InflCtx6.live_mode, LIT, SYNC; discriminate
                   | unfold InflCtx6.bk_ok, LIT, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXA v R1).
      { unfold LFIXA. repeat split.
        all: first [ exact P7 | rewrite Pf by reflexivity;
                     first [ exact L1 | exact L28 | exact L29 | rewrite L22; exact F22
                           | rewrite LF by reflexivity; assumption ] ]. }
      destruct (ia_head_entryN v C RNG (mkW (iset_mode s2 LIT) c r') R1 _ FP K2 HX1 HF1
                  ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Eh; exact L24)
                  ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ehd; exact L26)
                  ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ebt; exact L19)
                  ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite L30, El; exact V30)
                  ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, LIT, MEM; lia)
                  ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)) as (R2 & M2 & Ms2 & HE & MF2).
      exists R2, M2, (pca_arm LIT). split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      cbn [w_r] in MF2. rewrite Ep in MF2.
      assert (MFN : MFRAMEAN v (ir_put r0) (ir_put r0) M0 M2).
      { eapply MFRAMEAN_trans; [exact MF0|]. eapply MFRAMEAN_trans; [| exact MF2].
        apply (MFRAMEAN_trans v _ (ir_put r0) _ _ (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r2)))); mfw. }
      split; [| cbn [res_frameN w_r]; rewrite Ep; exact MFN].
      cbn [arm_postA w_s w_r is_mode iset_mode].
      split; [reflexivity|]. split; [exact HE|]. split; [subst s2; split; [reflexivity | split; reflexivity]|].
      rewrite Ep. exact (MFRAMEAN_of v _ _ _ _ MFN).
    - (* a length base: LENEXT *)
      destruct (op_base_tests _ O16) as (L16 & L64 & L32 & L240 & L15 & N0).
      replace (code_op here =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
      assert (E32 : (Z.land (code_op here) 32 =? 0) = true) by (apply Z.eqb_eq; exact L32).
      assert (E64 : (Z.land (code_op here) 64 =? 0) = true) by (apply Z.eqb_eq; exact L64).
      rewrite E32, E64. cbn [negb].
      pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
      cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
      pose proof (InflateInvRun.RINV_drop NI NO ltac:(lia) ltac:(lia) r2 (code_bits here) RI2 ltac:(lia)) as (EW & RIx).
      assert (RI' : RINV NI NO r') by (subst r'; unfold InflA_Dist3.rdrop; rewrite EW; exact RIx).
      set (x := Z.land (code_op here) 15) in *.
      pose proof (KEXTRA (mkW s2 c r0) M x C HM ltac:(cbn [w_r]; lia)) as K1. cbn [wset_s w_s w_c w_r] in K1.
      pose proof (KMODE (mkW (iset_extra s2 x) c r0) _ LENEXT C K1 ltac:(cbn [w_r]; lia)) as K2.
      cbn [wset_s w_s w_c w_r] in K2.
      set (s3 := iset_mode (iset_extra s2 x) LENEXT) in *.
      set (M3 := wbytes (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 x)) (zw (S + 8)) (Z_to_le_bytes 4 LENEXT)) in *.
      assert (HX3 : LXA v (mkW s3 c r')).
      { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r0 _ c r' HX'); subst s3 s2;
          cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_back iset_length iset_mode iset_extra];
          try reflexivity; rewrite ?Hmode.
        all: first [ rewrite Ei; reflexivity | rewrite Er; exact HXr | exact HXm
                   | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                   | unfold InflCtx6.live_mode, LENEXT, SYNC; discriminate
                   | unfold InflCtx6.bk_ok; split; [intros _; rewrite InflA_Dist3.swrap32_smallv by lia; lia
                                                    | unfold LENEXT, DIST; intros Hc; discriminate Hc] ]. }
      assert (HLF : lenext_factsA NI NO (ca_WN v) s3 c).
      { assert (EX : x = code_op here - 16) by (subst x; exact L15).
        assert (P1 : 1 <= Z.shiftl 1 x) by (rewrite Z.shiftl_1_l; pose proof (Z.pow_pos_nonneg 2 x ltac:(lia) ltac:(lia)); lia). rewrite EX in P1.
        unfold lenext_factsA, dist_factsA; subst s3 s2;
          cbn [is_length is_extra is_sane is_back is_whave is_wsize is_wnext is_window is_codes is_distcode
               is_distbits iset_mode iset_extra iset_length iset_back].
        rewrite InflA_Dist3.swrap32_smallv by lia.
        split; [lia|]. split; [lia|]. split; [rewrite EX; exact VX|].
        split; [exact Hsane|]. split; [lia|]. split; [lia|].
        split; [exact Hwh|]. split; [exact Hwn|]. split; [exact Hwl|]. split; [exact Hws|]. split; [exact Hwb|].
        split; [exact CI|]. split; [exact TDx | exact Hdofs]. }
      assert (HF1 : forall R1, getr R1 7 = zw (S + 56) ->
                      (forall q, reg_in q [5; 7; 11; 12; 13; 14]%bv = false -> getr R1 q = getr R q) -> LFIXA v R1).
      { intros R1 P7 Pf. unfold LFIXA. repeat split.
        all: first [ exact P7 | rewrite Pf by reflexivity;
                     first [ exact L1 | exact L28 | exact L29 | rewrite L22; exact F22
                           | rewrite LF by reflexivity; assumption ] ]. }
      assert (HV1 : forall R1, (forall q, reg_in q [5; 7; 11; 12; 13; 14]%bv = false -> getr R1 q = getr R q) ->
                      LVARSA v (mkW s3 c r') R1).
      { intros R1 Pf. unfold LVARSA; cbn [w_r].
        split; [rewrite Pf by reflexivity; rewrite En; exact L21|].
        split; [rewrite Pf by reflexivity; rewrite Eh; exact L24|].
        split; [rewrite Pf by reflexivity; rewrite Ehd; exact L26|].
        split; [rewrite Pf by reflexivity; rewrite Ebt; exact L19|].
        rewrite Pf by reflexivity. rewrite L30, El. exact V30. }
      assert (C504' : cell s6a_segs M3 (FA + 488) 8 (Z.shiftr (S + 108) 3)).
      { (*     (         ): each cell_write_other premise one sentence (was two 3 s sentences) *)
        subst M3. apply cell_write_other.
        6: (rewrite length_Z_to_le_bytes; first [ clear - DSF FA0 FA1 S0 S1; lia | lia_nd ]). 5: (rewrite length_Z_to_le_bytes; first [ clear - DSF FA0 FA1 S0 S1; lia | lia_nd ]).
        4: lia_nd. 3: lia_nd. 2: lia_nd.
        apply cell_write_other. 1: exact C504.
        5: (rewrite length_Z_to_le_bytes; first [ clear - DSF FA0 FA1 S0 S1; lia | lia_nd ]). 4: (rewrite length_Z_to_le_bytes; first [ clear - DSF FA0 FA1 S0 S1; lia | lia_nd ]).
        3: lia_nd. 2: lia_nd. 1: lia_nd. }
      assert (HMN : LMEMAN v (mkW s3 c r') M3).
      { exists (ir_next r0).
        exact (lmemA_rset0 v (mkW s3 c r0) (irset_next r' (ir_next r0)) M3 K2 eq_refl
                 ltac:(cbn [ir_put irset_next w_r]; exact Ep) ltac:(cbn [ir_out irset_next w_r]; exact Eo)
                 ltac:(cbn [ir_ret irset_next w_r]; exact Er)). }
      assert (MF3 : MFRAMEAN v (ir_put (w_r (mkW s c r0))) (ir_put (w_r (mkW s3 c r'))) M0 M3).
      { cbn [w_r]. rewrite Ep. eapply MFRAMEAN_trans; [exact MF0|]. subst M3.
        apply (MFRAMEAN_trans v _ (ir_put r0) _ _ (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 x))); mfw. }
      assert (SB3 : same_blocksA (w_s (mkW s c r0)) (w_s (mkW s3 c r')))
        by (cbn [w_s]; subst s3 s2; split; [reflexivity | split; reflexivity]).
      assert (Hx15 : 0 <= x <= 15) by lia.
      destruct (Z.eq_dec x 0) as [Z15|N15].
      + destruct (iaex_lenext0 M R FA S ZP (I0 + ir_next r2) (code_op here) RNG H9 L11 L1 L23 C480 L21 H22 L14 H25
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hopr DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
                    ltac:(intros y Hy; apply WW; left; lia) ltac:(intros y Hy; apply WW; right; left; lia)
                    ltac:(intros y Hy; apply WW; right; left; lia) ltac:(intros y Hy; apply WW; right; left; lia)
                    ltac:(intros y Hy; apply WW; right; right; lia) Rf Rs Rsh Rz Rzsh N0 L32 L64 Z15)
          as (R1 & Ms1 & P7 & P13 & P5 & Pf).
        unfold lenext_mem in Ms1. replace (BAD + -8) with LENEXT in Ms1 by (unfold LENEXT, BAD; reflexivity).
        fold x in Ms1. fold M3 in Ms1.
        destruct (LZT v RNG s3 c r' R1 M3 C FP ltac:(reflexivity) HLF RI' ltac:(exact Z15)
                    ltac:(unfold LXREGA; split; [exact HMN|]; split; [exact HX3|]; split; [exact (HF1 R1 P7 Pf)|];
                          split; [exact (HV1 R1 Pf)|]; split; [exact C504' | exact P5]) ltac:(unfold r'; InflArmN6a.a7nb))
          as (R' & M' & pc' & Ms2 & HP & HFN).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        split; [exact (arm_postA_chain v (mkW s c r0) (mkW s3 c r') M0 M3 _ R' M' pc' HP SB3 (MFRAMEAN_of v _ _ _ _ MF3))
               | exact (res_frameN_chain v (mkW s c r0) (mkW s3 c r') M0 M3 _ M' HFN MF3)].
      + destruct (iaex_lenext M R FA S ZP (I0 + ir_next r2) (code_op here) RNG H9 L11 L1 L23 C480 L21 H22 L14 H25
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hopr DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
                    ltac:(intros y Hy; apply WW; left; lia) ltac:(intros y Hy; apply WW; right; left; lia)
                    ltac:(intros y Hy; apply WW; right; left; lia) ltac:(intros y Hy; apply WW; right; left; lia)
                    ltac:(intros y Hy; apply WW; right; right; lia) Rf Rs Rsh Rz Rzsh N0 L32 L64 N15)
          as (R1 & Ms1 & P7 & P13 & P5 & Pf).
        unfold lenext_mem in Ms1. replace (BAD + -8) with LENEXT in Ms1 by (unfold LENEXT, BAD; reflexivity).
        fold x in Ms1. fold M3 in Ms1.
        destruct (LNZ v RNG s3 c r' R1 M3 C FP ltac:(reflexivity) HLF RI' ltac:(exact N15)
                    ltac:(unfold LXREGA; split; [exact HMN|]; split; [exact HX3|]; split; [exact (HF1 R1 P7 Pf)|];
                          split; [exact (HV1 R1 Pf)|]; split; [exact C504' | exact P5])
                    P13 ltac:(unfold r'; InflArmN6a.a7nb))
          as (R' & M' & pc' & Ms2 & HP & HFN).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        split; [exact (arm_postA_chain v (mkW s c r0) (mkW s3 c r') M0 M3 _ R' M' pc' HP SB3 (MFRAMEAN_of v _ _ _ _ MF3))
               | exact (res_frameN_chain v (mkW s c r0) (mkW s3 c r') M0 M3 _ M' HFN MF3)].
    - (* op & 64: TYPE (op & 32) or BAD *)
      assert (N0 : code_op here <> 0) by (intros E; rewrite E in O64; exact (O64 eq_refl)).
      replace (code_op here =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
      pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
      cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
      pose proof (KNEXT (mkW s2 c r0) r' M C HM Ep Eo Er ltac:(cbn [w_r]; lia)) as K1.
      cbn [wset_r w_s w_c] in K1. rewrite En in K1.
      destruct (Z.eqb_spec (Z.land (code_op here) 32) 0) as [Z32|N32]; cbn [negb].
      + (* BAD *)
        replace (negb (Z.land (code_op here) 64 =? 0)) with true
          by (symmetry; apply negb_true_iff, Z.eqb_neq; exact O64).
        destruct (iaex_bad M R FA S ZP (I0 + ir_next r2) (code_op here) RNG H9 L11 L1 L23 C480 L21 H22 L14 H25
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hopr DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
                    ltac:(intros x Hx; apply WW; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                    ltac:(intros x Hx; apply WW; right; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                    ltac:(intros x Hx; apply WW; right; right; lia) Rf Rs Rsh Rz Rzsh N0 Z32 O64)
          as (R1 & Ms1 & P7 & Pf).
        unfold bad_mem in Ms1.
        pose proof (KMSG (mkW s2 c r') _ MSG_invalid_literal_length_code IA_MSG_LL C K1 ltac:(cbn [w_r]; lia)
                      ltac:(right; vm_compute; left; reflexivity)) as K2.
        cbn [wset_c w_s w_c w_r] in K2.
        pose proof (KMODE (mkW s2 (icset_msg c MSG_invalid_literal_length_code) r') _ BAD C K2
                      ltac:(cbn [w_r]; lia)) as K3.
        cbn [wset_s w_s w_c w_r] in K3.
        assert (HX1 : LXA v (mkW (iset_mode s2 BAD) (icset_msg c MSG_invalid_literal_length_code) r')).
        { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r0 _ _ r' HX'); subst s2;
            cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_back iset_length iset_mode ic_msg icset_msg];
            try reflexivity; rewrite ?Hmode.
          all: first [ rewrite Ei; reflexivity | rewrite Er; exact HXr
                     | lazymatch goal with |- (-1 <= _ <= 27) => unfold MSG_invalid_literal_length_code; lia end
                     | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                     | unfold InflCtx6.live_mode, BAD, SYNC; discriminate
                     | unfold InflCtx6.bk_ok, BAD, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
        assert (HF1 : LFIXA v R1).
        { unfold LFIXA. repeat split.
          all: first [ exact P7 | rewrite Pf by reflexivity;
                       first [ exact L1 | exact L28 | exact L29 | rewrite L22; exact F22
                             | rewrite LF by reflexivity; assumption ] ]. }
        destruct (ia_head_entryN v C RNG (mkW (iset_mode s2 BAD) (icset_msg c MSG_invalid_literal_length_code) r') R1 _
                    FP K3 HX1 HF1
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Eh; exact L24)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ehd; exact L26)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ebt; exact L19)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite L30, El; exact V30)
                    ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                    ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)) as (R2 & M2 & Ms2 & HE & MF2).
        exists R2, M2, (pca_arm BAD). split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        cbn [w_r] in MF2. rewrite Ep in MF2.
        assert (MFN : MFRAMEAN v (ir_put r0) (ir_put r0) M0 M2).
        { eapply MFRAMEAN_trans; [exact MF0|]. eapply MFRAMEAN_trans; [| exact MF2].
          apply (MFRAMEAN_trans v _ (ir_put r0) _ _
                   (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r2))) (zw (ZP + 48))
                           (Z_to_le_bytes 8 IA_MSG_LL))); [|mfw].
          apply (MFRAMEAN_trans v _ (ir_put r0) _ _ (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r2)))); mfw. }
        split; [| cbn [res_frameN w_r]; rewrite Ep; exact MFN].
        cbn [arm_postA w_s w_r is_mode iset_mode].
        split; [reflexivity|]. split; [exact HE|]. split; [subst s2; split; [reflexivity | split; reflexivity]|].
        rewrite Ep. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + (* TYPE *)
        destruct (iaex_type M R FA S ZP (I0 + ir_next r2) (code_op here) RNG H9 L11 L1 L23 C480 L21 H22 L14 H25
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hopr DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
                    ltac:(intros x Hx; apply WW; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                    ltac:(intros x Hx; apply WW; right; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                    ltac:(intros x Hx; apply WW; right; right; lia) Rf Rs Rsh Rz Rzsh N0 N32)
          as (R1 & Ms1 & P7 & Pf).
        unfold type_mem in Ms1. replace (BAD + -18) with TYPE in Ms1 by (unfold TYPE, BAD; reflexivity).
        pose proof (KBACK (mkW s2 c r') _ (-1) C K1 ltac:(cbn [w_r]; lia)) as K2. cbn [wset_s w_s w_c w_r] in K2.
        pose proof (KMODE (mkW (iset_back s2 (-1)) c r') _ TYPE C K2 ltac:(cbn [w_r]; lia)) as K3.
        cbn [wset_s w_s w_c w_r] in K3.
        assert (HX1 : LXA v (mkW (iset_mode (iset_back s2 (-1)) TYPE) c r')).
        { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r0 _ c r' HX'); subst s2;
            cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_back iset_length iset_mode];
            try reflexivity; rewrite ?Hmode.
          all: first [ rewrite Ei; reflexivity | rewrite Er; exact HXr | exact HXm
                     | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                     | unfold InflCtx6.live_mode, TYPE, SYNC; discriminate
                     | unfold InflCtx6.bk_ok, TYPE, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
        assert (HF1 : LFIXA v R1).
        { unfold LFIXA. repeat split.
          all: first [ exact P7 | rewrite Pf by reflexivity;
                       first [ exact L1 | exact L28 | exact L29 | rewrite L22; exact F22
                             | rewrite LF by reflexivity; assumption ] ]. }
        destruct (ia_head_entryN v C RNG (mkW (iset_mode (iset_back s2 (-1)) TYPE) c r') R1 _ FP K3 HX1 HF1
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Eh; exact L24)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ehd; exact L26)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ebt; exact L19)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite L30, El; exact V30)
                    ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, TYPE, MEM; lia)
                    ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)) as (R2 & M2 & Ms2 & HE & MF2).
        exists R2, M2, (pca_arm TYPE). split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        cbn [w_r] in MF2. rewrite Ep in MF2.
        assert (MFN : MFRAMEAN v (ir_put r0) (ir_put r0) M0 M2).
        { eapply MFRAMEAN_trans; [exact MF0|]. eapply MFRAMEAN_trans; [| exact MF2].
          apply (MFRAMEAN_trans v _ (ir_put r0) _ _
                   (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r2))) (zw (S + 7164))
                           (Z_to_le_bytes 4 (-1)))); [|mfw].
          apply (MFRAMEAN_trans v _ (ir_put r0) _ _ (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r2)))); mfw. }
        split; [| cbn [res_frameN w_r]; rewrite Ep; exact MFN].
        cbn [arm_postA w_s w_r is_mode iset_mode].
        split; [reflexivity|]. split; [exact HE|]. split; [subst s2; split; [reflexivity | split; reflexivity]|].
        rewrite Ep. exact (MFRAMEAN_of v _ _ _ _ MFN).
  Qed.
End L3.
End FXG.
