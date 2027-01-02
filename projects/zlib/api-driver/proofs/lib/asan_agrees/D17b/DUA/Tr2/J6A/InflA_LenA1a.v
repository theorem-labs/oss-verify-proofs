(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fifth pass: the input guard 4 < NI -> 0 < NI *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenA1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's slow path over the walk relation, part 1: from LEN's arm
   (have < 6 or left < 258) through state->back := 0 and the length code's first-level decode, against the model's
   DECODE1 at iset_back s 0 (J6U/InflA_LenF's arm_LEN_dec1'): either here's decode point ials_B with the registers of
   L1REG, or (the input ran out) inf_leave with loop_postA's SLeave. The machine side is InflA_LenS1a (slow path,
   entry), InflA_LenS3a (the loop) and InflA_LenS9a (the dry fix-up); the memory side re-opens LMEMA after the back
   store (KBACK,        's InflMemS6a.lmemA_upd_back, a Section hypothesis until it is filed). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflNeed6 InflDec6 InflA_Len3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS9a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_G4La.   (* HNE-2 A7: ia_fpI4 / ia_fpIsh4 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Abbreviation pull1 := InflNeed6.pull1.

Section L1.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v).
  Local Abbreviation I0 := (ca_I0 v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Hypothesis KBACK : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_back (w_s w) x)) (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 x)).

  (** new C locals with next, put, out, ret kept: LMEMA holds (it reads no other local) *)
  Lemma lmemA_rset0 : forall (w : iw) (r' : iregs) (M : word -> option byte),
    LMEMA v w M -> ir_next r' = ir_next (w_r w) -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
    ir_ret r' = ir_ret (w_r w) -> LMEMA v (wset_r w r') M.
  Proof.
    intros w r' M HM En Ep Eo Er. destruct HM.
    constructor; cbn [wset_r w_s w_c w_r];
      first [assumption | rewrite En; assumption | rewrite Ep; assumption | rewrite Eo; assumption
            | rewrite Er; assumption].
  Qed.

  (** the registers at here's decode point (both from the entry's hit and from the loop) *)
  Definition L1REG (s1 : inflate_state) (r1 : iregs) (here : Z) (R R1 : bvmap 5 word) : Prop :=
    getr R1 11 = zw (ctab6a v (is_lencode s1) + 4 * BITSv (ir_hold r1) (is_lenbits s1))
    /\ getr R1 17 = zw (code_bits here)
    /\ getr R1 5 = zw (I0 + ir_next r1) /\ getr R1 6 = zw (ir_have r1) /\ getr R1 15 = zw (ir_bits r1)
    /\ getr R1 20 = zw (ir_hold r1) /\ getr R1 16 = zw (ctab6a v (is_lencode s1)) /\ getr R1 1 = zw (S + 8)
    /\ getr R1 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880) /\ getr R1 31 = zw (S + 108) /\ getr R1 28 = zw (S + 28)
    (*            1.4: ra keeps S + 8; the slow entry also loads s7 := &extra (InflA_LenS5a reads it) *)
    /\ getr R1 23 = zw (S + 116)
    /\ (forall q, reg_in q [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 20; 23; 28; 31]%bv = false -> getr R1 q = getr R q).

  Lemma cell8_mod : forall (M : word -> option byte) a x, cell s6a_segs M a 8 x -> cell s6a_segs M a 8 (x mod 2 ^ 64).
  Proof. intros M a x H. unfold cell in *. rewrite Z_to_le_bytes_mod64 by lia. exact H. Qed.

  Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; tauto.
  Local Ltac kr Pf JF Qf G F := rewrite Pf by reflexivity; rewrite JF by reflexivity; rewrite Qf by reflexivity;
                               rewrite G by reflexivity; exact F.

  Lemma len1A : forall s c r R M,
    is_mode s = LEN -> (ir_have r < 6 \/ ir_left r < 258 \/ 8 <= ir_bits r) -> InflA_Len3.len_facts (iaU v) s c ->
    RINV NI NO r -> LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA7 v R -> LVARSA v (mkW s c r) R ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    match DECODE1 (is_lencode s) (is_lenbits s) (mkW (iset_back s 0) c r) with
    | ARun here w1 => exists r1 R1, w1 = mkW (iset_back s 0) c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw (pca_arm LEN)) M s6a_rom)
             (mkst R1 (zw ials_B) (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 0)) s6a_rom)
        /\ L1REG (iset_back s 0) r1 here R R1
        /\ here = code_at (iset_back s 0) (is_lencode s) (BITSv (ir_hold r1) (is_lenbits s))
        /\ code_bits here <= ir_bits r1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1
        /\ 0 <= ir_next r1   (* HNE-2 A7 *)
    | ALeave w1 => exists R1,
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm LEN)) M s6a_rom)
          (mkst R1 (zw pca_leave) (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 0)) s6a_rom)
        /\ loop_postA v (mkW s c r) SLeave w1 R1 (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 0))
        /\ ir_put (w_r w1) = ir_put r
    | ARet _ _ => False
    end.
  Proof using C FP KBACK.
    intros s c r R M Hmode Hslow HD RI HM HX HF HV N4.
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extL & TL & HextL) & Hlofs & _).
    cbn [InflCtx6.cv_NI InflCtx6.cv_NO InflCtx6.cv_WN iaU] in *.
    pose proof RI as (R1' & R2' & R3' & R4' & R5' & R6' & R7' & R8' & R9' & R10' & R11').
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (ia_open v RNG (mkW s c r) M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] _ DSF _ _ AmF AmS _ ZS _ FS WW Rf Rs Rsh _ _].
    pose proof (tab_ok_root _ _ _ _ TL) as (Rt1 & Rt2 & Rt3).
    assert (Hn0 : 0 < cext (is_lencode s)) by (pose proof (Z.pow_pos_nonneg 2 (is_lenbits s) ltac:(lia) ltac:(lia)); lia).
    pose proof (ctab6a_cells v (mkW s c r) M (is_lencode s) HM Hlofs) as TAB. cbn [w_s] in TAB.
    pose proof (ia_tab_sh v C RNG (mkW s c r) M (is_lencode s) FP HM Hlofs Hn0)
      as (A0 & An & AmA & ZA & RA & RAsh & DAF & DAB).
    destruct HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F3 & F4 & F10).
    destruct HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    assert (C248 : cell s6a_segs M (FA + 240) 8 (S + 7164))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C192 : cell s6a_segs M (FA + 184) 8 (S + 120))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C176 : cell s6a_segs M (FA + 176) 8 (S + 136))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C216 : cell s6a_segs M (FA + 216) 8 (S + 116))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    pose proof (isl_lencode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as C104.
    pose proof (isl_lenbits s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as C120.
    cbn [is_lencode is_lenbits iset_head w_s] in C104, C120.
    assert (WB : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None)
      by (intros x Hx; apply WW; right; left; lia).
    assert (Hix : BITSv (ir_hold r) (is_lenbits s) < cext (is_lencode s))
      by (pose proof (BITSv_bound (ir_hold r) (is_lenbits s) ltac:(lia)); lia).
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r)); [lia | apply Z.pow_le_mono_r; lia]).
    destruct (ials_slow RNG M R (ir_have r) (ir_left r) (ir_bits r) V24 V30 V19 ltac:(lia) ltac:(lia) ltac:(lia) Hslow)
      as (R0 & Ms0 & Fr0).
    assert (G : forall q, reg_in q [11]%bv = false -> getr R0 q = getr R q) by exact Fr0.
    assert (H9 : getr R0 9 = zw FA) by (rewrite G by reflexivity; exact F9).
    assert (H26 : getr R0 20 = zw (ir_hold r)) by (rewrite G by reflexivity; exact V26).
    assert (H19 : getr R0 19 = zw (ir_bits r)) by (rewrite G by reflexivity; exact V19).
    assert (H7 : getr R0 1 = zw (S + 8)) by (rewrite G by reflexivity; exact F7).
    assert (H21 : getr R0 26 = zw (I0 + ir_next r)) by (rewrite G by reflexivity; exact V21).
    assert (H24 : getr R0 27 = zw (ir_have r)) by (rewrite G by reflexivity; exact V24).
    assert (H25 : getr R0 21 = zw SHB) by (rewrite G by reflexivity; exact F25).
    pose proof (KBACK (mkW s c r) M 0 C HM ltac:(cbn [w_r]; lia)) as HM1. cbn [wset_s w_s] in HM1.
    unfold DECODE1. rewrite InflDec6.DECODE_k_S.
    cbv beta.
    assert (TABc : cells s6a_segs M (ctab6a v (is_lencode s)) 4 4 (cext (is_lencode s))
                     (code_at (iset_back s 0) (is_lencode s))) by (intros i Hi; rewrite code_at_cat; exact (TAB i Hi)).
    destruct (Z.leb_spec (code_bits (code_at (iset_back s 0) (is_lencode s) (BITSv (ir_hold r) (is_lenbits s))))
                         (ir_bits r)) as [Hcb|Hcb].
    - (* the entry's lookup hits *)
      destruct (ials_entry_hit M R0 FA S (ctab6a v (is_lencode s)) (cext (is_lencode s)) (ir_hold r) (ir_bits r)
                  (is_lenbits s) (I0 + ir_next r) (ir_have r) (code_at (iset_back s 0) (is_lencode s)) RNG
                  H9 H26 H19 H7 H21 H24 H25 ltac:(lia) ltac:(lia) A0 An Hh64 ltac:(lia) Rt1 Hix ltac:(lia) ltac:(lia)
                  DSF DAF DAB AmF AmS AmA ZS ZA C248 C192 C176 C216 C104 C120 TABc WB Rf Rs Rsh RA RAsh Hcb)
        as (R1 & Ms1 & Q11 & Q17 & Q16 & Q1 & Q7 & Q5 & Q6 & Q15 & Q14 & Q23 & Qf).
      unfold ials_mem in Ms1.
      exists r, R1. split; [reflexivity|]. split; [eapply mstepsF_trans; [exact Ms0 | exact Ms1]|].
      split.
      + unfold L1REG; cbn [is_lencode is_lenbits iset_back].
        split; [exact Q11|]. split; [exact Q17|]. split; [exact Q5|]. split; [exact Q6|]. split; [exact Q15|].
        split; [rewrite Qf by reflexivity; exact H26|]. split; [exact Q16|]. split; [exact Q1|]. split; [exact Q14|].
        split; [rewrite Qf by reflexivity; rewrite G by reflexivity; exact F28|].
        split; [rewrite Qf by reflexivity; rewrite G by reflexivity; exact F29|].
        split; [exact Q23|].
        intros q Hq. rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
        apply G. eapply reg_in_sub; [| exact Hq]; reflexivity.
      + split; [reflexivity|]. split; [exact Hcb|]. split; [exact RI|]. split; [apply same5_refl | split; [apply tcons_refl | exact N4]].
    - (* it misses: the loop *)
      destruct (ials_entry_miss M R0 FA S (ctab6a v (is_lencode s)) (cext (is_lencode s)) (ir_hold r) (ir_bits r)
                  (is_lenbits s) (I0 + ir_next r) (ir_have r) (code_at (iset_back s 0) (is_lencode s)) RNG
                  H9 H26 H19 H7 H21 H24 H25 ltac:(lia) ltac:(lia) A0 An Hh64 ltac:(lia) Rt1 Hix ltac:(lia) ltac:(lia)
                  DSF DAF DAB AmF AmS AmA ZS ZA C248 C192 C176 C216 C104 C120 TABc WB Rf Rs Rsh RA RAsh Hcb)
        as (R1 & Ms1 & Q11 & Q17 & Q16 & Q1 & Q7 & Q12 & Q5 & Q6 & Q15 & Q28 & Q14 & Q23 & Qf).
      unfold ials_mem in Ms1.
      set (M1 := wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 0)) in *.
      set (s1 := iset_back s 0) in *.
      pose proof (ia_open v RNG (mkW s1 c r) M1 C FP HM1) as OP1.
      destruct OP1 as [_ _ ZPb _ _ DZS1 _ _ AmZ1 _ ZZ1 FS1 WW1 Rf1 _ _ Rz1 Rzsh1].
      assert (C440 : cell s6a_segs M1 (FA + 456) 8 (S + 28))
        by (apply FS1; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
      assert (C472 : cell s6a_segs M1 (FA + 464) 8 (S + 108))
        by (apply FS1; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
      assert (C368 : cell s6a_segs M1 (FA + 360) 8 (shadow_of (ZP + 24)))
        by (apply FS1; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
      pose proof (cell8_mod _ _ _ (la_retc _ _ _ HM1)) as C296. cbn [w_r] in C296.
      pose proof (ctab6a_cells v (mkW s1 c r) M1 (is_lencode s) HM1 Hlofs) as TAB1. cbn [w_s] in TAB1.
      assert (TAB1c : cells s6a_segs M1 (ctab6a v (is_lencode s)) 4 4 (cext (is_lencode s)) (code_at s1 (is_lencode s)))
        by (intros i Hi; rewrite code_at_cat; exact (TAB1 i Hi)).
      pose proof (ia_tab_sh v C RNG (mkW s1 c r) M1 (is_lencode s) FP HM1 Hlofs Hn0)
        as (_ & _ & AmA1 & ZA1 & _ & _ & _ & _).
      pose proof (la_in _ _ _ HM1) as IN1. cbn [w_c] in IN1.
      pose proof (la_sh _ _ _ HM1) as (_ & _ & ZI1 & _).
      pose proof (fun H4 : 0 < NI => InflA_G4La.ia_fpI4 v RNG FP C H4) as RIn.      (* A7 *)
      pose proof (fun H4 : 0 < NI => InflA_G4La.ia_fpIsh4 v RNG FP C H4) as RIsh.
      assert (HNEED : forall i, 0 <= i < 2 ^ is_lenbits s -> code_bits (code_at s1 (is_lencode s) i) <= 15).
      { intros i Hi. rewrite code_at_cat. subst s1. cbn [iset_back is_codes].
        pose proof (tab_root_entry LENS _ _ _ i TL Hi) as (B & _). lia. }
      assert (K9 : getr R1 9 = zw FA) by (rewrite Qf by reflexivity; exact H9).
      assert (K25 : getr R1 21 = zw SHB) by (rewrite Qf by reflexivity; exact H25).
      assert (K7 : getr R1 7 = zw (Z.ones (is_lenbits s))) by (rewrite Q7; apply ia_mask_ones; lia).
      assert (IJS0 : IJS R1 S I0 r R1).
      { unfold IJS, ia_frame. split; [exact N4|]. split; [exact Q5|]. split; [exact Q12|]. split; [exact Q6|].
        split; [exact Q28|].
        split; [exact Q15|]. split; [rewrite Qf by reflexivity; exact H26|].
        (*            1.4: the loop head wants t6 = S + 108 (LFIXA), not t3 *)
        split; [rewrite Qf by reflexivity; rewrite G by reflexivity; exact F28|]. intros q _. reflexivity. }
      pose proof (ia_len1_loop M1 RNG R1 FA S (ctab6a v (is_lencode s)) (cext (is_lencode s)) (is_lenbits s) I0 NI NO s1
                    (is_lencode s) c K9 K25 K7 Q16 ltac:(lia) ltac:(lia) A0 An Rt1 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(lia) CI HNEED AmA1 ZA1 TAB1c IN1 ZI1 C440 C472 Rf1 RIn RIsh RA RAsh
                    7%nat r R1 IJS0 RI Hcb ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as LP.
      destruct ((PULLBYTE ;; DECODE_k 7 (is_lencode s) (fun hold => BITSv hold (is_lenbits s)) code_bits)%am
                  (mkW s1 c r)) as [here w1 | w1 | rc w1]; [| | exact LP].
      + destruct LP as (r1 & R2 & -> & Ms2 & HJE & RI1 & S5 & T5 & Eh & Hb1).
        destruct HJE as (N41 & E5 & E12 & E6 & E28 & E15 & E26 & E11 & E17 & E29 & EF). unfold ia_frame in EF.
        exists r1, R2. split; [reflexivity|].
        split; [eapply mstepsF_trans; [exact Ms0 | eapply mstepsF_trans; [exact Ms1 | exact Ms2]]|].
        split.
        * unfold L1REG; subst s1; cbn [is_lencode is_lenbits iset_back].
          split; [exact E11|]. split; [rewrite Eh; exact E17|]. split; [exact E5|]. split; [exact E6|].
          split; [exact E15|]. split; [exact E26|]. split; [rewrite EF by reflexivity; exact Q16|].
          split; [rewrite EF by reflexivity; exact Q1|]. split; [rewrite EF by reflexivity; exact Q14|].
          split; [exact E28|]. split; [exact E29|].
          split; [rewrite EF by reflexivity; exact Q23|].
          intros q Hq. rewrite EF by (eapply reg_in_sub; [| exact Hq]; reflexivity).
          rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
          apply G. eapply reg_in_sub; [| exact Hq]; reflexivity.
        * split; [exact Eh|]. split; [lia|]. split; [exact RI1|]. split; [exact S5 | split; [exact T5 | exact N41]].
      + destruct LP as (r1 & R2 & -> & Ms2 & HJS & RI1 & S5 & T5 & Hz & Hb1).
        destruct HJS as (_ & J5 & J12 & J6 & J28 & J15 & J26 & J29 & JF). unfold ia_frame in JF.
        pose proof RI1 as (Q1'' & Q2'' & Q3'' & Q4'' & Q5'' & Q6'' & Q7'' & Q8'' & Q9'' & Q10'' & Q11'').
        destruct S5 as (S5a & S5b & S5c & S5d & S5e). unfold tcons in T5.
        assert (D24 : getr R2 27 = zw (ir_have r)) by (rewrite JF by reflexivity; rewrite Qf by reflexivity; exact H24).
        assert (D19 : getr R2 19 = zw (ir_bits r)) by (rewrite JF by reflexivity; rewrite Qf by reflexivity; exact H19).
        assert (D21 : getr R2 26 = zw (I0 + ir_next r))
          by (rewrite JF by reflexivity; rewrite Qf by reflexivity; exact H21).
        assert (D1 : getr R2 1 = zw (S + 8)) by (rewrite JF by reflexivity; exact Q1).
        assert (D9 : getr R2 9 = zw FA) by (rewrite JF by reflexivity; exact K9).
        (*            1.4: LEN's own dry fix-up (+0x4948), which also reloads t3 := S + 28 *)
        destruct (iadry1L M1 R2 FA S ZP (ir_have r) (ir_bits r) (I0 + ir_next r) (ir_left r) (ir_ret r mod 2 ^ 64) RNG
                    D9 D1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(apply Z.mod_pos_bound; lia) AmF AmZ1 ZZ1 C296 C368 C440 Rf1 Rz1 Rzsh1 D24 D19 D21)
          as (R3 & Ms3 & P19 & P21 & P24 & P27 & P7 & P28 & Pf).
        exists R3.
        split; [eapply mstepsF_trans; [exact Ms0 | eapply mstepsF_trans;
                  [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]]|].
        split; [|cbn [w_r]; exact S5a].
        pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
        cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
        unfold loop_postA. split; [|split; [|split]].
        * apply LMEMANS_of. exists (ir_next r).
          exact (lmemA_rset0 (mkW s1 c r) (irset_next r1 (ir_next r)) M1 HM1 eq_refl S5a S5d S5e).
        * apply LXA_U.
          apply (InflArmLib6.LX_step0 (iaU v) s c r s1 c r1 HX'); subst s1; cbn [is_mode is_wrap is_wbits is_flags
                   is_havedict is_back iset_back]; try reflexivity; rewrite ?Hmode.
          all: first [ exact S5c | rewrite S5e; exact HXr | exact HXm | unfold LEN, HEAD; discriminate
                     | unfold LEN, BAD; discriminate | unfold InflCtx6.live_mode, LEN, SYNC; discriminate
                     | unfold InflCtx6.bk_ok, LEN, LENEXT, DIST; split; intros Hc; discriminate Hc ].
        * subst s1. split; [reflexivity | split; reflexivity].
        * unfold LREGA_leave, LFIXLA, LVARSA; cbn [w_r].
          split; [|split].
          -- split; [kr Pf JF Qf G F2|]. split; [kr Pf JF Qf G F8|]. split; [kr Pf JF Qf G F9|].
             split; [kr Pf JF Qf G F18|]. split; [kr Pf JF Qf G F25|]. split; [kr Pf JF Qf G F23|].
             split; [kr Pf JF Qf G F20|]. split; [exact P7|]. split; [kr Pf JF Qf G F22|].
             split; [exact P28|]. split; [kr Pf JF Qf G F3|].
             split; [kr Pf JF Qf G F4 | kr Pf JF Qf G F10].
          -- split; [rewrite P21; f_equal; clear - Q3'' R3' Hz; lia|]. split; [rewrite P24, Hz; reflexivity|].
             split; [rewrite Pf by reflexivity; exact J26|]. split; [rewrite P19; f_equal; clear - T5 Hz; lia|].
             rewrite S5b. kr Pf JF Qf G V30.
          -- rewrite P27, S5e. apply zw_eqm. rewrite Zmod_mod. reflexivity.
  Qed.
End L1.
End FXG.
