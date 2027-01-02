(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fifth pass: the input guard 4 < NI -> 0 < NI *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenA2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's slow path over the walk relation, part 2: from here's decode
   point ials_B (InflA_LenA1a's L1REG) to the op dispatch ials_E, against J6U/InflA_Len3's len_after1 / len_res:
   - len2A_term: here not a link: InflA_LenS4a's iadec_term and iajoin (back += here.bits, length := val); the model
     is len_res here (is_back s1) s1 c r1 (InflA_Len3.len_after1_term);
   the memory side through KBACK / KLEN (       's InflMemS6a.lmemA_upd_back / _length, Section hypotheses until
   filed). LMEMA keeps next from the arm's entry (r0): LEN writes frame 496 back only at its ends. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.   (*                  , driver world: the      tree's J6BP text again (J6S/IbA_LenSym2_free is absent there) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflNeed6 InflDec6 InflA_Dist3 InflA_Len3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenL2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_G4La.   (* HNE-2 A7 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section L2.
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
  Hypothesis KLEN : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_length (w_s w) x)) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 x)).

  (*     (         ): the closed slot list walked first (tauto searched the whole context: 3-10 s per assert) *)
  Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In];
    first [ solve [repeat (first [left; reflexivity | right])] | tauto ].

  (** the registers at the op dispatch *)
  Definition L2REG (r2 : iregs) (here : Z) (R0 R2 : bvmap 5 word) : Prop :=
    getr R2 11 = zw (code_op here) /\ getr R2 26 = zw (I0 + ir_next r2) /\ getr R2 27 = zw (ir_have r2)
    /\ getr R2 20 = zw (Z.shiftr (ir_hold r2) (code_bits here)) /\ getr R2 19 = zw (ir_bits r2 - code_bits here)
    (*            1.4: ra keeps S + 8; t2 holds here.val at the op dispatch (it reloads t2 := S + 56 itself) *)
    /\ getr R2 1 = zw (S + 8) /\ getr R2 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880) /\ getr R2 31 = zw (S + 108)
    /\ getr R2 28 = zw (S + 28) /\ getr R2 7 = zw (code_val here) /\ getr R2 29 = getr R0 29 /\ getr R2 30 = getr R0 30
    /\ getr R2 23 = zw (S + 116)   (*            1.4: s7 = &extra since the slow entry; the op dispatch stores extra through it *)
    /\ (forall q, reg_in q [22; 5; 6; 1; 11; 12; 13; 14; 15; 16; 17; 19; 26; 30; 27; 20; 23; 31; 28; 29; 7]%bv = false ->
                  getr R2 q = getr R0 q).

  Lemma op_term_of : forall op, 0 <= op < 256 -> (negb (op =? 0) && (Z.land op 240 =? 0)) = false ->
    op = 0 \/ 16 <= op.
  Proof.
    intros op Hop H. destruct (Z.eqb_spec op 0) as [E|E]; [left; exact E|right].
    destruct (Z.lt_ge_cases op 16) as [L|L]; [|exact L]. exfalso.
    assert (E' : op = 1 \/ op = 2 \/ op = 3 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7 \/ op = 8 \/ op = 9 \/ op = 10
                 \/ op = 11 \/ op = 12 \/ op = 13 \/ op = 14 \/ op = 15) by lia.
    destruct E' as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]]; discriminate H.
  Qed.

  (** here not a link *)
  Lemma len2A_term : forall s c r0 r1 R0 R M here,
    InflA_Len3.len_facts (iaU v) s c -> RINV NI NO r1 -> RINV NI NO r0 -> same5 r0 r1 ->
    LMEMA v (mkW (iset_back s 0) c r0) M -> LFIXA7 v R0 -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    L1REG v (iset_back s 0) r1 here R0 R ->
    here = code_at (iset_back s 0) (is_lencode s) (BITSv (ir_hold r1) (is_lenbits s)) -> code_bits here <= ir_bits r1 ->
    (negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0)) = false ->
    InflA_Len3.len_after1 (iset_back s 0) here (mkW (iset_back s 0) c r1)
      = InflA_Len3.len_res here (is_back (iset_back s 0)) (iset_back s 0) c r1
    /\ exists R2,
         mstepsF s6a_segs RNG (mkst R (zw ials_B) M s6a_rom)
           (mkst R2 (zw ials_E) (jn_mem M S (code_bits here) (code_val here) 0) s6a_rom)
         /\ L2REG r1 here R0 R2
         /\ LMEMA v (mkW (iset_length (iset_back (iset_back s 0) (0 + code_bits here)) (code_val here)) c r0)
                  (jn_mem M S (code_bits here) (code_val here) 0).
  Proof using C FP KBACK KLEN.
    intros s c r0 r1 R0 R M here HD RI1 RI0 S5 HM HF C504 HL Eh Hb Hop.
    split; [apply InflA_Len3.len_after1_term; exact Hop|].
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extL & TL & HextL) & Hlofs & _).
    pose proof RI1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
    pose proof RI0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] _ DSF _ _ AmF AmS _ ZS _ FS WW Rf Rs Rsh _ _].
    pose proof (tab_ok_root _ _ _ _ TL) as (Rt1 & Rt2 & Rt3).
    assert (Hn0 : 0 < cext (is_lencode s)) by (pose proof (Z.pow_pos_nonneg 2 (is_lenbits s) ltac:(lia) ltac:(lia)); lia).
    pose proof (ctab6a_cells v (mkW (iset_back s 0) c r0) M (is_lencode s) HM Hlofs) as TAB. cbn [w_s] in TAB.
    assert (TABc : cells s6a_segs M (ctab6a v (is_lencode s)) 4 4 (cext (is_lencode s))
                     (code_at (iset_back s 0) (is_lencode s))) by (intros i Hi; rewrite code_at_cat; exact (TAB i Hi)).
    pose proof (ia_tab_sh v C RNG (mkW (iset_back s 0) c r0) M (is_lencode s) FP HM Hlofs Hn0)
      as (A0 & An & AmA & ZA & RA & RAsh & _ & _).
    destruct HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F3 & F4 & F10).
    destruct HL as (L11 & L17 & L5 & L6 & L15 & L26 & L16 & L1 & L14 & L28 & L29 & L23 & LF).
    cbn [is_lencode is_lenbits iset_back] in L11, L16.
    set (i := BITSv (ir_hold r1) (is_lenbits s)) in *.
    assert (Hi : 0 <= i < cext (is_lencode s)) by (pose proof (BITSv_bound (ir_hold r1) (is_lenbits s) ltac:(lia)); lia).
    pose proof (tab_root_entry LENS _ _ _ i TL ltac:(pose proof (BITSv_bound (ir_hold r1) (is_lenbits s)
                  ltac:(lia)); lia)) as (Bh & _).
    rewrite <- code_at_cat in Bh. change (code_at s (is_lencode s) i) with (code_at (iset_back s 0) (is_lencode s) i) in Bh.
    rewrite <- Eh in Bh.
    pose proof (code_op_range here) as Hopr. pose proof (code_val_range here) as Hvr.
    pose proof (op_term_of (code_op here) Hopr Hop) as Hop'.
    rewrite Eh in L17, Hop'.
    assert (H25 : getr R 21 = zw SHB) by (rewrite LF by reflexivity; exact F25).
    destruct (iadec_term M R (ctab6a v (is_lencode s)) (cext (is_lencode s)) i (I0 + ir_next r1) (ir_have r1)
                (code_at (iset_back s 0) (is_lencode s)) RNG L11 L17 L5 L6 H25 A0 An Hi ltac:(lia) ltac:(lia)
                AmA ZA TABc RA RAsh Hop') as (R1 & Ms1 & T21 & T24 & T13 & T7 & T11 & Tf).
    rewrite <- Eh in T13, T7, T11.
    assert (J9 : getr R1 9 = zw FA) by (rewrite Tf by reflexivity; rewrite LF by reflexivity; exact F9).
    assert (J14 : getr R1 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880)) by (rewrite Tf by reflexivity; exact L14).
    assert (J26 : getr R1 20 = zw (ir_hold r1)) by (rewrite Tf by reflexivity; exact L26).
    assert (J15 : getr R1 15 = zw (ir_bits r1)) by (rewrite Tf by reflexivity; exact L15).
    assert (J28 : getr R1 31 = zw (S + 108)) by (rewrite Tf by reflexivity; exact L28).
    assert (J25 : getr R1 21 = zw SHB) by (rewrite Tf by reflexivity; exact H25).
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as CB.
    cbn [is_back iset_head iset_back w_s] in CB.
    assert (C248 : cell s6a_segs M (FA + 240) 8 (S + 7164)) by fsl FS.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r1)); [lia | apply Z.pow_le_mono_r; lia]).
    destruct (iajoin M R1 FA S (code_bits here) (ir_hold r1) (ir_bits r1) (code_val here) 0 RNG
                J9 J14 T13 J26 J15 T7 J28 J25 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hh64 Hvr ltac:(lia)
                DSF AmS ZS C248 C504 CB ltac:(intros x Hx; apply WW; right; left; lia)
                ltac:(intros x Hx; apply WW; right; left; lia) Rf Rs Rsh ltac:(lia))
      as (R2 & Ms2 & N26 & N19 & N16 & Nf).
    exists R2. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|]. split.
    - unfold L2REG.
      split; [rewrite Nf by reflexivity; exact T11|]. split; [rewrite Nf by reflexivity; exact T21|].
      split; [rewrite Nf by reflexivity; exact T24|]. split; [rewrite N26, Z.shiftr_div_pow2 by lia; reflexivity|].
      split; [exact N19|].
      split; [rewrite Nf, Tf by reflexivity; exact L1|]. split; [rewrite Nf by reflexivity; exact J14|].
      split; [rewrite Nf by reflexivity; exact J28|]. split; [rewrite Nf, Tf by reflexivity; exact L29|].
      split; [rewrite Nf by reflexivity; exact T7|]. split; [rewrite Nf, Tf, LF by reflexivity; reflexivity|].
      split; [rewrite Nf, Tf, LF by reflexivity; reflexivity|].
      split; [rewrite Nf, Tf by reflexivity; exact L23|].
      intros q Hq. rewrite Nf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      rewrite Tf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply LF. eapply reg_in_sub; [| exact Hq]; reflexivity.
    - unfold jn_mem.
      pose proof (KBACK (mkW (iset_back s 0) c r0) M (0 + code_bits here) C HM ltac:(cbn [w_r]; lia)) as K1.
      cbn [wset_s w_s] in K1.
      exact (KLEN (mkW (iset_back (iset_back s 0) (0 + code_bits here)) c r0) _ (code_val here) C K1
               ltac:(cbn [w_r]; lia)).
  Qed.

  (** the second-level facts of a link at the root *)
  Lemma link_facts : forall s i, (exists ext, tab_ok LENS (cat (is_codes s) (is_lencode s)) (is_lenbits s) ext = true
                                              /\ ext <= cext (is_lencode s)) ->
    0 <= i < 2 ^ is_lenbits s -> 1 <= code_op (code_at s (is_lencode s) i) <= 15 ->
    let lc := code_at s (is_lencode s) i in
    code_bits lc = is_lenbits s /\ code_bits lc + code_op lc <= 15
    /\ (forall h, 0 <= h -> code_bits (code_at s (is_lencode s) (ls_idx2 lc h)) <= 15 - code_bits lc
                         /\ ls_idx2 lc h < cext (is_lencode s)
                         /\ term_ok LENS (15 - code_bits lc) (code_at s (is_lencode s) (ls_idx2 lc h)) = true).
  Proof.
    intros s i (ext & TL & Hext) Hi Hop lc. subst lc. rewrite !code_at_cat in *.
    destruct (tab_root_entry LENS _ _ _ i TL Hi) as (B & R1 & R2 & [(L & _) | (L & Bl & Vl & Xl & SUB)]).
    { apply is_linkop_false in L. lia. }
    split; [exact Bl|]. split; [lia|].
    intros h Hh. pose proof (shiftr_BITSv_sub h (code_bits (cat (is_codes s) (is_lencode s) i))
                               (code_op (cat (is_codes s) (is_lencode s) i)) ltac:(lia) ltac:(lia)) as J.
    destruct (SUB _ J) as (_ & TM). unfold ls_idx2. rewrite !code_at_cat.
    pose proof (term_ok_bits _ _ _ TM) as K. rewrite Bl in K, J, TM |- *.
    split; [lia|]. split; [lia | exact TM].
  Qed.

  (** a root entry the link test passes is a link: the table rules out the other ops *)
  Lemma link_op_of : forall s i, (exists ext, tab_ok LENS (cat (is_codes s) (is_lencode s)) (is_lenbits s) ext = true
                                              /\ ext <= cext (is_lencode s)) ->
    0 <= i < 2 ^ is_lenbits s ->
    (negb (code_op (code_at s (is_lencode s) i) =? 0) && (Z.land (code_op (code_at s (is_lencode s) i)) 240 =? 0))
      = true ->
    1 <= code_op (code_at s (is_lencode s) i) <= 15.
  Proof.
    intros s i (ext & TL & Hext) Hi H. rewrite code_at_cat in *.
    apply andb_prop in H as (H1 & H2). apply negb_true_iff, Z.eqb_neq in H1. apply Z.eqb_eq in H2.
    destruct (tab_root_entry LENS _ _ _ i TL Hi) as (_ & Rt & _ & [(L & TM) | (L & _)]); [|lia].
    exfalso. destruct (term_ok_LENS _ _ TM) as (_ & [(O0 & _) | [(O16 & _) | (O64 & _)]]).
    - exact (H1 O0).
    - pose proof (op_base_tests _ (conj (proj1 O16) (proj2 O16))) as (_ & _ & _ & E & _). congruence.
    - exact (land64_240 _ O64 H2).
  Qed.

  (** from the second level's end ials_C2 to the op dispatch: iaend2 then iajoin *)
  Lemma len2A_end : forall s c r0 r2 R0 R M here here2 j,
    InflA_Len3.len_facts (iaU v) s c -> RINV NI NO r2 -> RINV NI NO r0 -> same5 r0 r2 ->
    LMEMA v (mkW (iset_back s 0) c r0) M -> LFIXA7 v R0 -> LVARSA v (mkW s c r0) R0 ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    getr R 11 = zw (ctab6a v (is_lencode s) + 4 * j) -> getr R 17 = zw (code_bits here) ->
    (*            1.4: np in s10, left saved in s6, the bits copy in t3, ra = S + 8; t5 is reloaded by iaend2 *)
    getr R 26 = zw (I0 + ir_next r2) -> getr R 22 = zw (ir_left r0) -> getr R 20 = zw (ir_hold r2) ->
    getr R 28 = zw (ir_bits r2) -> getr R 13 = zw (code_bits here2) -> getr R 27 = zw (ir_have r2) ->
    getr R 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880) -> getr R 1 = zw (S + 8) -> getr R 23 = zw (S + 116) ->
    (forall q, reg_in q [22; 5; 6; 1; 11; 12; 13; 14; 15; 16; 17; 19; 26; 30; 27; 20; 23; 31; 28; 29; 7]%bv = false ->
               getr R q = getr R0 q) ->
    0 <= j < cext (is_lencode s) -> here2 = code_at (iset_back s 0) (is_lencode s) j ->
    1 <= code_bits here <= 15 -> code_bits here2 <= 15 - code_bits here ->
    code_bits here + code_bits here2 <= ir_bits r2 ->
    exists R2,
      mstepsF s6a_segs RNG (mkst R (zw ials_C2) M s6a_rom)
        (mkst R2 (zw ials_E) (jn_mem (e2_mem M S (code_bits here)) S (code_bits here2) (code_val here2) (code_bits here))
              s6a_rom)
      /\ L2REG (InflA_Dist3.rdrop r2 (code_bits here)) here2 R0 R2
      /\ LMEMA v (mkW (iset_length (iset_back (iset_back (iset_back s 0) (code_bits here))
                                      (code_bits here + code_bits here2)) (code_val here2)) c r0)
               (jn_mem (e2_mem M S (code_bits here)) S (code_bits here2) (code_val here2) (code_bits here)).
  Proof using C FP KBACK KLEN.
    intros s c r0 r2 R0 R M here here2 j HD RI2 RI0 S5 HM HF HV C504 G11 G17 G19 G21 G26 G28 G13 G24 G14 G1 G23 GF
           Hj Eh2 Hcb Hcb2 Hsum.
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extL & TL & HextL) & Hlofs & _).
    pose proof RI2 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
    pose proof RI0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] _ DSF _ _ AmF AmS _ ZS _ FS WW Rf Rs Rsh _ _].
    pose proof (tab_ok_root _ _ _ _ TL) as (Rt1 & Rt2 & Rt3).
    assert (Hn0 : 0 < cext (is_lencode s)) by lia.
    pose proof (ctab6a_cells v (mkW (iset_back s 0) c r0) M (is_lencode s) HM Hlofs) as TAB. cbn [w_s] in TAB.
    assert (TABc : cells s6a_segs M (ctab6a v (is_lencode s)) 4 4 (cext (is_lencode s))
                     (code_at (iset_back s 0) (is_lencode s))) by (intros i Hi; rewrite code_at_cat; exact (TAB i Hi)).
    pose proof (ia_tab_sh v C RNG (mkW (iset_back s 0) c r0) M (is_lencode s) FP HM Hlofs Hn0)
      as (A0 & An & AmA & ZA & RA & RAsh & _ & _).
    destruct HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F3 & F4 & F10).
    destruct HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    assert (C440 : cell s6a_segs M (FA + 456) 8 (S + 28)) by fsl FS.
    assert (C480 : cell s6a_segs M (FA + 480) 8 (S + 56)) by fsl FS.
    assert (C248 : cell s6a_segs M (FA + 240) 8 (S + 7164)) by fsl FS.
    assert (C472 : cell s6a_segs M (FA + 464) 8 (S + 108)) by fsl FS.
    assert (C448 : cell s6a_segs M (FA + 448) 8 (shadow_of (S + 8))) by fsl FS.
    assert (H9 : getr R 9 = zw FA) by (rewrite GF by reflexivity; exact F9).
    assert (H25 : getr R 21 = zw SHB) by (rewrite GF by reflexivity; exact F25).
    pose proof (code_val_range here2) as Hv2. pose proof (code_bits_range here2) as Hb2.
    assert (Hh64 : 0 <= ir_hold r2 < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r2)); [lia | apply Z.pow_le_mono_r; lia]).
    destruct (iaend2 M R FA S (ctab6a v (is_lencode s)) (cext (is_lencode s)) j (ir_hold r2) (ir_bits r2)
                (I0 + ir_next r2) (ir_left r0) (code_bits here) (code_at (iset_back s 0) (is_lencode s)) RNG
                H9 G11 G17 G19 G21 G26 G28 C448 G14 H25 ltac:(lia) ltac:(lia) A0 An Hj ltac:(lia) ltac:(lia) ltac:(lia) Hh64
                ltac:(lia) ltac:(lia) DSF AmF AmS AmA ZS ZA TABc C440 C480 C248 C472
                ltac:(intros x Hx; apply WW; right; left; lia) Rf Rs Rsh RA RAsh)
      as (R1 & Ms1 & Q7 & Q30 & Q29 & Q31 & Q11 & Q21 & Q26 & Q15 & Q28 & Qf).
    rewrite <- Eh2 in Q7, Q11.
    unfold e2_mem in Ms1.
    set (e2 := wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 (code_bits here))) in *.
    pose proof (KBACK (mkW (iset_back s 0) c r0) M (code_bits here) C HM ltac:(cbn [w_r]; lia)) as HM1.
    cbn [wset_s w_s] in HM1. fold e2 in HM1.
    pose proof (ia_open v RNG _ e2 C FP HM1) as OP1.
    destruct OP1 as [_ _ _ _ _ _ _ _ _ ZS1 _ FS1 WW1 _ _ _ _ _].
    assert (C248' : cell s6a_segs e2 (FA + 240) 8 (S + 7164)) by fsl FS1.
    assert (C504' : cell s6a_segs e2 (FA + 488) 8 (Z.shiftr (S + 108) 3)).
    { subst e2. apply cell_write_other; [exact C504 | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                        | rewrite length_Z_to_le_bytes; lia]. }
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX e2 S _ _ (la_sc _ _ _ HM1)) as CB1.
    cbn [is_back iset_head iset_back w_s] in CB1.
    assert (J9 : getr R1 9 = zw FA) by (rewrite Qf by reflexivity; exact H9).
    assert (J14 : getr R1 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880)) by (rewrite Qf by reflexivity; exact G14).
    assert (J13 : getr R1 13 = zw (code_bits here2)) by (rewrite Qf by reflexivity; exact G13).
    assert (J25 : getr R1 21 = zw SHB) by (rewrite Qf by reflexivity; exact H25).
    assert (Hhd : 0 <= ir_hold r2 / 2 ^ code_bits here < 2 ^ 64).
    { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]|].
      apply (Z.le_lt_trans _ (ir_hold r2)); [apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|] | lia].
      pose proof (Z.pow_pos_nonneg 2 (code_bits here) ltac:(lia) ltac:(lia)). nia. }
    destruct (iajoin e2 R1 FA S (code_bits here2) (ir_hold r2 / 2 ^ code_bits here) (ir_bits r2 - code_bits here)
                (code_val here2) (code_bits here) RNG J9 J14 J13 Q26 Q15 Q7 Q28 J25 ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) Hhd Hv2 ltac:(lia) DSF AmS ZS1 C248' C504' CB1
                ltac:(intros x Hx; apply WW1; right; left; lia) ltac:(intros x Hx; apply WW1; right; left; lia)
                Rf Rs Rsh ltac:(lia))
      as (R2 & Ms2 & N26 & N19 & N16 & Nf).
    exists R2. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|]. split.
    - unfold L2REG, InflA_Dist3.rdrop; cbn [ir_next ir_have ir_hold ir_bits irset_bits irset_hold].
      split; [rewrite Nf by reflexivity; exact Q11|]. split; [rewrite Nf by reflexivity; exact Q21|].
      split; [rewrite Nf, Qf by reflexivity; exact G24|].
      split; [rewrite N26, !Z.shiftr_div_pow2 by lia; reflexivity|].
      split; [rewrite N19, wrap32_id by lia; reflexivity|].
      split; [rewrite Nf, Qf by reflexivity; exact G1|]. split; [rewrite Nf by reflexivity; exact J14|].
      split; [rewrite Nf by reflexivity; exact Q28|]. split; [rewrite Nf by reflexivity; exact Q29|].
      split; [rewrite Nf by reflexivity; exact Q7|]. split; [rewrite Nf by reflexivity; rewrite Q30, V30; reflexivity|].
      split; [rewrite Nf by reflexivity; rewrite Q31, F22; reflexivity|].
      split; [rewrite Nf, Qf by reflexivity; exact G23|].
      intros q Hq. rewrite Nf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity). apply GF. exact Hq.
    - unfold jn_mem.
      pose proof (KBACK (mkW (iset_back (iset_back s 0) (code_bits here)) c r0) e2 (code_bits here + code_bits here2)
                    C HM1 ltac:(cbn [w_r]; lia)) as K1.
      cbn [wset_s w_s] in K1.
      exact (KLEN (mkW (iset_back (iset_back (iset_back s 0) (code_bits here)) (code_bits here + code_bits here2)) c r0)
               _ (code_val here2) C K1 ltac:(cbn [w_r]; lia)).
  Qed.

  Local Ltac kr Pf JF Qf G F := rewrite Pf by reflexivity; rewrite JF by reflexivity; rewrite Qf by reflexivity;
                               rewrite G by reflexivity; exact F.

  (** here a link: DECODE2 *)
  Lemma len2A_link : forall s c r0 r1 R0 R M here,
    is_mode s = LEN -> InflA_Len3.len_facts (iaU v) s c -> RINV NI NO r1 -> RINV NI NO r0 -> same5 r0 r1 ->
    LMEMA v (mkW (iset_back s 0) c r0) M -> LXA v (mkW s c r0) -> LFIXA7 v R0 -> LVARSA v (mkW s c r0) R0 ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    L1REG v (iset_back s 0) r1 here R0 R ->
    here = code_at (iset_back s 0) (is_lencode s) (BITSv (ir_hold r1) (is_lenbits s)) -> code_bits here <= ir_bits r1 ->
    (negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0)) = true ->
    0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    match DECODE2 (is_lencode (iset_back s 0)) here (mkW (iset_back s 0) c r1) with
    | ARun here2 w2 => exists r2, w2 = mkW (iset_back s 0) c r2
        /\ InflA_Len3.len_after1 (iset_back s 0) here (mkW (iset_back s 0) c r1)
             = InflA_Len3.len_res here2 (is_back (iset_back s 0) + code_bits here) (iset_back s 0) c
                 (InflA_Dist3.rdrop r2 (code_bits here))
        /\ (exists R2,
              mstepsF s6a_segs RNG (mkst R (zw ials_B) M s6a_rom)
                (mkst R2 (zw ials_E) (jn_mem (e2_mem M S (code_bits here)) S (code_bits here2) (code_val here2)
                                       (code_bits here)) s6a_rom)
              /\ L2REG (InflA_Dist3.rdrop r2 (code_bits here)) here2 R0 R2
              /\ LMEMA v (mkW (iset_length (iset_back (iset_back (iset_back s 0) (code_bits here))
                                              (code_bits here + code_bits here2)) (code_val here2)) c r0)
                       (jn_mem (e2_mem M S (code_bits here)) S (code_bits here2) (code_val here2) (code_bits here)))
        /\ RINV NI NO r2 /\ same5 r0 r2
        /\ term_ok LENS (15 - code_bits here) here2 = true /\ code_bits here + code_bits here2 <= ir_bits r2
        /\ 0 <= ir_next r2   (* HNE-2 A7 *)
    | ALeave w2 => InflA_Len3.len_after1 (iset_back s 0) here (mkW (iset_back s 0) c r1) = ALeave w2
        /\ exists R2, mstepsF s6a_segs RNG (mkst R (zw ials_B) M s6a_rom) (mkst R2 (zw pca_leave) M s6a_rom)
                      /\ loop_postA v (mkW s c r0) SLeave w2 R2 M /\ ir_put (w_r w2) = ir_put r0
    | ARet _ _ => False
    end.
  Proof using C FP KBACK KLEN.
    intros s c r0 r1 R0 R M here Hmode HD RI1 RI0 S5 HM HX HF HV C504 HL Eh Hb Hop N41.
    pose proof HD as HD0.
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & TLx & Hlofs & _).
    pose proof TLx as (extL & TL & HextL).
    pose proof RI1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
    pose proof RI0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF _ _ AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    pose proof (tab_ok_root _ _ _ _ TL) as (Rt1 & Rt2 & Rt3).
    assert (Hn0 : 0 < cext (is_lencode s)) by (pose proof (Z.pow_pos_nonneg 2 (is_lenbits s) ltac:(lia) ltac:(lia)); lia).
    pose proof (ctab6a_cells v (mkW (iset_back s 0) c r0) M (is_lencode s) HM Hlofs) as TAB. cbn [w_s] in TAB.
    assert (TABc : cells s6a_segs M (ctab6a v (is_lencode s)) 4 4 (cext (is_lencode s))
                     (code_at (iset_back s 0) (is_lencode s))) by (intros i Hi; rewrite code_at_cat; exact (TAB i Hi)).
    pose proof (ia_tab_sh v C RNG (mkW (iset_back s 0) c r0) M (is_lencode s) FP HM Hlofs Hn0)
      as (A0 & An & AmA & ZA & RA & RAsh & _ & _).
    pose proof HF as HF0. pose proof HV as HV0.
    destruct HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F3 & F4 & F10).
    destruct HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    destruct HL as (L11 & L17 & L5 & L6 & L15 & L26 & L16 & L1 & L14 & L28 & L29 & L23 & LF).
    cbn [is_lencode is_lenbits iset_back] in L11, L16.
    set (s1 := iset_back s 0) in *.
    set (i := BITSv (ir_hold r1) (is_lenbits s)) in *.
    assert (Hi2 : 0 <= i < 2 ^ is_lenbits s) by (subst i; apply BITSv_bound; lia).
    assert (TL1 : exists ext, tab_ok LENS (cat (is_codes s1) (is_lencode s1)) (is_lenbits s1) ext = true
                              /\ ext <= cext (is_lencode s1)) by exact TLx.
    pose proof (code_op_range here) as Hopr. rewrite Eh in Hop, Hopr.
    pose proof (link_op_of s1 i TL1 Hi2 Hop) as Hop1.
    pose proof (link_facts s1 i TL1 Hi2 Hop1) as (Lb & Lbo & LSUB). cbv zeta in Lb, Lbo, LSUB.
    pose proof (tab_root_entry LENS _ _ _ i TL Hi2) as (Hcb0 & _).
    rewrite <- code_at_cat in Hcb0. change (code_at s (is_lencode s) i) with (code_at s1 (is_lencode s) i) in Hcb0.
    change (is_lencode s1) with (is_lencode s) in Lb, Lbo, LSUB |- *. change (is_lenbits s1) with (is_lenbits s) in Lb.
    subst here.
    assert (H25 : getr R 21 = zw SHB) by (rewrite LF by reflexivity; exact F25).
    assert (H30 : getr R 29 = zw (ir_left r0)) by (rewrite LF by reflexivity; exact V30).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r1)); [lia | apply Z.pow_le_mono_r; lia]).
    set (lc := code_at s1 (is_lencode s) i) in *.
    assert (E2 : DECODE2 (is_lencode s) lc (mkW s1 c r1)
                 = if wrap32 (code_bits lc + code_bits (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1))))
                        <=? ir_bits r1
                   then ARun (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1))) (mkW s1 c r1)
                   else (PULLBYTE ;; DECODE_k 7 (is_lencode s) (ls_idx2 lc)
                                      (fun here => wrap32 (code_bits lc + code_bits here)))%am (mkW s1 c r1))
      by (unfold DECODE2; apply InflDec6.DECODE_k_S).
    pose proof (LSUB (ir_hold r1) ltac:(lia)) as (Hb2 & Hix & TM2).
    pose proof (code_bits_range (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1)))) as Rb2.
    rewrite wrap32_id in E2 by lia.
    rewrite E2.
    destruct (Z.leb_spec (code_bits lc + code_bits (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1))))
                         (ir_bits r1)) as [Hhit|Hmiss].
    - (* the second-level entry needs no byte *)
      assert (ED : DECODE2 (is_lencode s) lc (mkW s1 c r1)
                   = ARun (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1))) (mkW s1 c r1))
        by (rewrite E2; reflexivity).
      exists r1. split; [reflexivity|].
      split; [exact (InflA_Len3.len_after1_link s1 lc c r1 _ r1 Hop ED)|].
      pose proof (ls_idx2_nonneg lc (ir_hold r1)) as Hj0.
      destruct (ialink M R (ctab6a v (is_lencode s)) (cext (is_lencode s)) i (ir_hold r1) (ir_bits r1)
                  (I0 + ir_next r1) (ir_have r1) (ir_left r0) (code_at s1 (is_lencode s)) RNG
                  L11 L17 L26 L15 L16 L5 L6 H30 H25 A0 An ltac:(lia) Hop1 Lbo Hh64 ltac:(split; [exact Hb | lia]) Hix ltac:(lia) ltac:(lia)
                  ltac:(lia) AmA ZA TABc RA RAsh true Hhit)
        as (R1 & Ms1 & Q11 & Q13 & Q29 & Q7 & Q21 & Q19 & Q24 & Q28 & _ & Qf).
      split.
      + destruct (len2A_end s c r0 r1 R0 R1 M lc (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1)))
                    (ls_idx2 lc (ir_hold r1)) HD0 RI1 RI0 S5 HM HF0 HV0 C504 Q11
                    ltac:(rewrite Qf by reflexivity; exact L17) Q19 Q21 ltac:(rewrite Qf by reflexivity; exact L26)
                    Q28 Q13 Q24 ltac:(rewrite Qf by reflexivity; exact L14) ltac:(rewrite Qf by reflexivity; exact L1)
                    ltac:(rewrite Qf by reflexivity; exact L23)
                    ltac:(intros q Hq; rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                          apply LF; eapply reg_in_sub; [| exact Hq]; reflexivity)
                    ltac:(lia) eq_refl ltac:(lia) Hb2 Hhit) as (R2 & Ms2 & L2 & HM2).
        exists R2. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|]. split; [exact L2 | exact HM2].
      + split; [exact RI1|]. split; [exact S5|]. split; [exact TM2 | split; [exact Hhit | exact N41]].
    - (* the second loop *)
      destruct (ialink M R (ctab6a v (is_lencode s)) (cext (is_lencode s)) i (ir_hold r1) (ir_bits r1)
                  (I0 + ir_next r1) (ir_have r1) (ir_left r0) (code_at s1 (is_lencode s)) RNG
                  L11 L17 L26 L15 L16 L5 L6 H30 H25 A0 An ltac:(lia) Hop1 Lbo Hh64 ltac:(split; [exact Hb | lia]) Hix
                  ltac:(lia) ltac:(lia) ltac:(lia) AmA ZA TABc RA RAsh false Hmiss)
        as (R1 & Ms1 & Q11 & Q13 & Q29 & Q7 & Q21 & Q19 & Q24 & Q28 & Q12x & Qf).
      destruct (Q12x eq_refl) as (Q12 & Q30).
      assert (HNI0 : 0 < NI) by lia.
      pose proof (la_in _ _ _ HM) as IN. cbn [w_c] in IN.
      pose proof (la_sh _ _ _ HM) as (_ & _ & ZI & _).
      pose proof (fun H4 : 0 < NI => InflA_G4La.ia_fpI4 v RNG FP C H4) as RIn.    (* A7 *)
      pose proof (fun H4 : 0 < NI => InflA_G4La.ia_fpIs4 v RNG FP C H4) as RIsh.
      pose proof (fun H4 : 0 < NI => proj1 (proj2 (InflA_G4La.ia_in4 v RNG FP C _ M HM H4))) as AmI4.
      (*            1.4: the value the second loop keeps untouched (sv) is the saved left in s6 *)
      assert (IJS0 : IJS2 R1 (ir_left r0) I0 r1 R1).
      { unfold IJS2, ia2_frame. split; [exact N41|]. split; [exact Q12|]. split; [exact Q19|]. split; [exact Q30|]. split; [exact Q28|].
        split; [exact Q24|]. split; [rewrite Qf by reflexivity; exact L26|].
        split; [exact Q21|]. intros q _. reflexivity. }
      pose proof (ia_len2_loop M RNG R1 (ctab6a v (is_lencode s)) (cext (is_lencode s)) i (ir_left r0) I0 NI NO
                    s1 (is_lencode s) c ltac:(rewrite Qf by reflexivity; exact L17) Q7 Q29
                    ltac:(rewrite Qf by reflexivity; exact L16) ltac:(rewrite Qf by reflexivity; exact H25)
                    A0 An Hop1 Lbo ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) CI
                    ltac:(intros h Hh; destruct (LSUB h Hh) as (Q & _ & _); pose proof (code_bits_range lc);
                          apply (Z.le_trans _ _ _ Q); lia) ltac:(intros h Hh; exact (proj1 (proj2 (LSUB h Hh))))
                    AmA AmI4 ZA TABc IN ZI RIn RIsh RA RAsh 7%nat r1 R1 IJS0 RI1
                    ltac:(cbv beta; match goal with |- context [wrap32 (code_bits ?a + code_bits ?b)] =>
                            pose proof (code_bits_range a); pose proof (code_bits_range b) end;
                          rewrite wrap32_id by lia; exact Hmiss)
                    ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as LP.
      fold lc in LP.
      destruct ((PULLBYTE ;; DECODE_k 7 (is_lencode s) (ls_idx2 lc)
                   (fun here => wrap32 (code_bits lc + code_bits here)))%am (mkW s1 c r1))
        as [here2 w2 | w2 | rc w2] eqn:EP; [| | exact LP].
      + destruct LP as (r2 & R2 & -> & Ms2 & HJE & RI2 & S52 & T52 & Eh2 & Hb22).
        destruct HJE as (N42 & E11 & E13 & E19 & E28 & E24 & E26 & E22 & EF). unfold ia2_frame in EF.
        assert (ED : DECODE2 (is_lencode s) lc (mkW s1 c r1) = ARun here2 (mkW s1 c r2)) by (rewrite E2; first [reflexivity | exact EP]).
        exists r2. split; [reflexivity|].
        split; [exact (InflA_Len3.len_after1_link s1 lc c r1 _ r2 Hop ED)|].
        pose proof RI2 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
        pose proof (LSUB (ir_hold r2) ltac:(lia)) as (Hb2' & Hix' & TM2').
        pose proof (ls_idx2_nonneg lc (ir_hold r2)) as Hj0.
        rewrite <- Eh2 in Hb2', TM2'.
        cbv beta in Hb22. rewrite wrap32_id in Hb22 by (pose proof (code_bits_range here2); pose proof (code_bits_range lc); lia).
        destruct S52 as (S5a & S5b & S5c & S5d & S5e).
        assert (S50 : same5 r0 r2) by (exact (same5_trans _ _ _ S5 (conj S5a (conj S5b (conj S5c (conj S5d S5e)))))).
        split.
        * destruct (len2A_end s c r0 r2 R0 R2 M lc here2 (ls_idx2 lc (ir_hold r2)) HD0 RI2 RI0 S50 HM HF0 HV0 C504
                      E11 ltac:(rewrite EF, Qf by reflexivity; exact L17) E19
                      ltac:(rewrite EF by reflexivity; exact Q21) E26 E28 ltac:(rewrite Eh2; exact E13) E24
                      ltac:(rewrite EF, Qf by reflexivity; exact L14) ltac:(rewrite EF, Qf by reflexivity; exact L1)
                      ltac:(rewrite EF, Qf by reflexivity; exact L23)
                      ltac:(intros q Hq; rewrite EF by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                            rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                            apply LF; eapply reg_in_sub; [| exact Hq]; reflexivity)
                      ltac:(lia) Eh2 ltac:(lia) Hb2' ltac:(lia)) as (R3 & Ms3 & L3 & HM3).
          exists R3. split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
          split; [exact L3 | exact HM3].
        * split; [exact RI2|]. split; [exact S50|]. split; [exact TM2' | split; [lia | exact N42]].
      + destruct LP as (r2 & R2 & -> & Ms2 & HJS & RI2 & S52 & T52 & Hz & Hb22).
        destruct HJS as (_ & J12 & J19 & J30 & J28 & J24 & J26 & J22 & JF). unfold ia2_frame in JF.
        assert (ED : DECODE2 (is_lencode s) lc (mkW s1 c r1) = ALeave (mkW s1 c r2)) by (rewrite E2; first [reflexivity | exact EP]).
        split; [exact (InflA_Len3.len_after1_leave2 s1 lc c r1 _ Hop ED)|].
        pose proof RI2 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
        destruct S52 as (S5a & S5b & S5c & S5d & S5e). unfold tcons in T52.
        pose proof S5 as (S50a & S50b & S50c & S50d & S50e).
        pose proof (cell8_mod _ _ _ (la_retc _ _ _ HM)) as C296. cbn [w_r] in C296.
        assert (C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (ZP + 24))) by fsl FS.
        assert (C440 : cell s6a_segs M (FA + 456) 8 (S + 28)) by fsl FS.
        assert (C448 : cell s6a_segs M (FA + 448) 8 (shadow_of (S + 8))) by fsl FS.
        assert (D9 : getr R2 9 = zw FA) by (rewrite JF, Qf, LF by reflexivity; exact F9).
        assert (D1 : getr R2 1 = zw (S + 8)) by (rewrite JF, Qf by reflexivity; exact L1).
        assert (D6 : getr R2 6 = zw (ir_have r1)) by (rewrite JF, Qf by reflexivity; exact L6).
        assert (D15 : getr R2 15 = zw (ir_bits r1)) by (rewrite JF, Qf by reflexivity; exact L15).
        assert (D5 : getr R2 5 = zw (I0 + ir_next r1)) by (rewrite JF, Qf by reflexivity; exact L5).
        assert (D21 : getr R2 22 = zw (ir_left r0)) by (rewrite JF by reflexivity; exact Q21).
        destruct (iadry2 M R2 FA S ZP (ir_have r1) (ir_bits r1) (I0 + ir_next r1) (ir_left r0) (ir_ret r0 mod 2 ^ 64)
                    RNG D9 D1 C448 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(apply Z.mod_pos_bound; lia) AmF AmZ ZZ C296 C368 C440 Rf Rz Rzsh D6 D15 D5 D21)
          as (R3 & Ms3 & P19 & P21 & P30 & P27 & P29 & P7 & P30s & Pf).
        exists R3.
        split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
        split; [|cbn [w_r]; rewrite S5a; exact S50a].
        pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
        cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
        unfold loop_postA. split; [|split; [|split]].
        * apply LMEMANS_of. exists (ir_next r0).
          exact (lmemA_rset0 v (mkW s1 c r0) (irset_next r2 (ir_next r0)) M HM eq_refl
                   ltac:(cbn; rewrite S5a; exact S50a) ltac:(cbn; rewrite S5d; exact S50d)
                   ltac:(cbn; rewrite S5e; exact S50e)).
        * apply LXA_U.
          apply (InflArmLib6.LX_step0 (iaU v) s c r0 s1 c r2 HX'); subst s1; cbn [is_mode is_wrap is_wbits is_flags
                   is_havedict is_back iset_back]; try reflexivity; rewrite ?Hmode.
          all: first [ rewrite S5c; exact S50c | rewrite S5e, S50e; exact HXr | exact HXm
                     | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                     | unfold InflCtx6.live_mode, LEN, SYNC; discriminate
                     | unfold InflCtx6.bk_ok, LEN, LENEXT, DIST; split; intros Hc; discriminate Hc ].
        * subst s1. split; [reflexivity | split; reflexivity].
        * unfold LREGA_leave, LFIXLA, LVARSA; cbn [w_r].
          split; [|split].
          -- split; [kr Pf JF Qf LF F2|]. split; [kr Pf JF Qf LF F8|]. split; [kr Pf JF Qf LF F9|].
             split; [kr Pf JF Qf LF F18|]. split; [kr Pf JF Qf LF F25|]. split; [kr Pf JF Qf LF F23|].
             split; [kr Pf JF Qf LF F20|]. split; [exact P7|]. split; [exact P30s|].
             split; [exact P29|]. split; [kr Pf JF Qf LF F3|].
             split; [kr Pf JF Qf LF F4 | kr Pf JF Qf LF F10].
          -- split; [rewrite P21; f_equal; clear - A3 C3 Hz; lia|].
             split; [rewrite Pf by reflexivity; exact J24|].
             split; [rewrite Pf by reflexivity; exact J26|].
             split; [rewrite P19; f_equal; clear - T52 Hz; lia|].
             rewrite S5b, S50b. exact P30.
          -- rewrite P27, S5e, S50e. apply zw_eqm. rewrite Zmod_mod. reflexivity.
  Qed.
End L2.
End FXG.
