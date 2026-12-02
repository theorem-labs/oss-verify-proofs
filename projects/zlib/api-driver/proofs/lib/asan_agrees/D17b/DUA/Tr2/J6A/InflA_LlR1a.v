(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    IbA_Tab9a's two image-free lemmas are taken from J6A/InflA_Pull1Lib (word for word), so this text needs no J6BA order-loop walk *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LlR1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, LENLENS over the relation, part 1 (       ,           ): the order loop, on InflA_Ll1a / Ll2a's
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   walks, against lenlens_while1 (J6U's ll1_step_run / ll1_step_leave / ll1_done, pinvc through InfcLlU.ll1_stepc).
   - The arm's entry (+0xcb0) stores s5 to frame 496, so the loop runs over LMEMA (next is current); s5 then holds
     have's shadow address, a6 = have + 1, a1 = a4 = &order[have], a5 = ncode - have, a3 = ncode, t1 = &have.
   - llr0 / llr: the loop head's relation (ill_H, +0xd0c); llz: the zero fill's entry (ill_Z, +0x13c8) with a6 = have.
   - ll_go: the entry to llr or llz; ll_body: from ill_B (bits >= 3) one length stored, to llr or llz; ll_loop: the
     loop, its three NEEDBITS(3) cases (enough bits; a byte off frame 496's next; nothing to pull: inf_leave). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i InfcLlU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_Pull1Lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma IA_ORD_eq : IA_ORD = IA_ORDER.
Proof. reflexivity. Qed.

(* LENLENS's facts from pinvc *)
Definition llA (s : inflate_state) : Prop :=
  4 <= is_ncode s <= 19 /\ 0 <= is_have s <= 19
  /\ (forall i, 0 <= i < is_have s -> 0 <= arr_get (is_lens s) (arr_get order_a i) <= 7)
  /\ arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ ARRB (is_lens s) (is_work s) (is_codes s).

Lemma llA_of_pinv : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> is_mode (w_s w) = LENLENS -> llA (w_s w).
Proof.
  intros NI NO WN TOT0 w HP Hm. destruct HP as (_ & PL & PS & _).
  destruct PS as (_ & _ & (Al & Aw & Ac) & _ & QLL & _). destruct (QLL Hm) as (_ & _ & QC & QH & QL).
  unfold LRNGq in PL. cbv zeta in PL. destruct PL as (SR & _).
  pose proof SR as X. unfold SRNGq in X. do 26 (destruct X as [_ X]). destruct X as (AB & _).
  unfold llA. split; [lia|]. split; [lia|]. split; [exact QL|].
  split; [exact Al|]. split; [exact Aw|]. split; [exact Ac | exact AB].
Qed.

Lemma ll1_s_eq : forall s h, 0 <= h -> 0 <= is_have s < 2 ^ 31 ->
  ll1_s s h = iset_lens (iset_have s (is_have s + 1)) (arr_set (is_lens s) (arr_get order_a (is_have s)) (h mod 2 ^ 3)).
Proof.
  intros s h Hh Hv. unfold ll1_s. rewrite (InflA_Pull1Lib.bits3_mod h Hh). rewrite (wrap32_id (is_have s + 1)) by lia.
  destruct s. reflexivity.
Qed.

Section LL.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].

  (** lens[i]'s store over LMEMA *)
  Lemma lmemA_lens : forall (w : iw) (M : word -> option byte) (i x : Z), LMEMA v w M -> 0 <= i < 320 ->
    arr_len (is_lens (w_s w)) = 320 -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_lens (w_s w) (arr_set (is_lens (w_s w)) i x)))
      (wbytes M (zw (S + 168 + i * 2 ^ 1)) (Z_to_le_bytes 2 x)).
  Proof using C.
    intros w M i x HM Hi AL Hput.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_lay v C) as (_ & _ & _ & _ & _ & S47 & _).
    replace (S + 168 + i * 2 ^ 1) with (S + 168 + 2 * i) by lia.
    apply (lmemA_sw v w _ M _ _ C HM);
      [lia | rewrite length_Z_to_le_bytes'; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | | | | | intros _; reflexivity
      | exact Hput].
    - exact (isl_scalars_lens_cell s6a_segs IA_LENFIX IA_DISTFIX M S (ISP ZP WB) (iset_head (w_s w) (ca_hd v)) i x
               (la_sc _ _ _ HM) ltac:(lia) ltac:(unfold isl_SIZE; lia) Hi).
    - pose proof (cells_write_cell s6a_segs M (S + 168) 2 2 320 _ i x (la_lens _ _ _ HM)
                    ltac:(cbn; lia) Hi ltac:(lia) ltac:(lia)) as H.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.InflA_LlLib.cells_ext _ _ _ _ _ _ _ _ H). intros j Hj. cbn [iset_lens is_lens wset_r w_s].
      destruct (Z.eq_dec j i) as [E|Hne].
      + subst j. rewrite Z.eqb_refl. rewrite arr_get_set_same by lia. reflexivity.
      + rewrite (proj2 (Z.eqb_neq j i) Hne). rewrite arr_get_set_other by lia. reflexivity.
    - apply cells_write_other;
        [exact (la_work _ _ _ HM) | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
        | rewrite length_Z_to_le_bytes'; cbn; lia].
    - apply cells_write_other;
        [exact (la_codes _ _ _ HM) | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
        | rewrite length_Z_to_le_bytes'; cbn; lia].
  Qed.

  (** the image's order[] and its shadow in the footprint *)
  Lemma ia_fpO : rng RNG (addr! AddrA.d_inflate__order) 38 /\ rng RNG ((addr! AddrA.d_inflate__order) / 2 ^ 3 + 2147450880) 5.
  Proof using FP.
    split.
    - apply (rng_sub RNG (addr! AddrA.img_lo) (addr! (AddrA.img_hi - AddrA.img_lo))); [exact (fa_img _ _ FP) | lia | lia].
    - pose proof (fa_shimg _ _ FP) as H.
      rewrite (nshz8S (addr! AddrA.img_lo) (addr! (AddrA.img_hi - AddrA.img_lo)) ltac:(lia) eq_refl ltac:(lia) eq_refl) in H.
      rewrite ShadowSym.shadow_of_div in H. change (2 ^ 3) with 8 in *.
      apply (rng_sub RNG _ _ _ _ H); Z.to_euclidean_division_equations; lia.
  Qed.

  (** zlib 1.4 (                 ): LENLENS keeps t2 = S + 168 (the lens base) from the arm's entry on, so LFIXA's
      t2 = S + 56 does not hold inside the arm. LFIXAL is LFIXA with that one conjunct changed (same order, so the
      15-name patterns keep their places; F31 names it). *)
  Definition LFIXAL (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF)
    /\ getr R 1 = zw (S + 8) /\ getr R 30 = zw (shadow_of (S + 8))
    /\ getr R 31 = zw (S + 108) /\ getr R 28 = zw (S + 28) /\ getr R 7 = zw (S + 168)
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 10 = zw (ca_FK v).
  (** 1.4: the memory relation of the loop is LMEMAN (LMEMA with frame 496 holding SOME next): the 1.4 arm never stores
      next to frame 496 (it stays in s10, stated next to the other loop registers), and the arm is entered with LMEMAn
      already (ll_go). w0 is kept as a parameter so the relations keep their shape. *)
  Definition llmem (w0 w : iw) (M : word -> option byte) : Prop := LMEMAN v w M.

  (** the loop head's relation, without pinvc *)
  Definition llr0 (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s w in let r := w_r w in
    llmem w0 w M /\ MFRAMEA0 v (ir_put r) (ir_put r) M0 M /\ LXA v w /\ RGA v w /\ clkeep w0 w /\ LFIXAL R
    /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r)
    /\ getr R 29 = zw (ir_left r) /\ getr R 26 = zw (I0 + ir_next r)
    /\ getr R 16 = zw (is_have s + 1) /\ getr R 14 = zw (IA_ORD + 2 * is_have s)
    /\ getr R 11 = zw (IA_ORD + 2 * is_have s) /\ getr R 15 = zw (is_ncode s - is_have s)
    /\ getr R 13 = zw (is_ncode s) /\ getr R 6 = zw (S + 156) /\ getr R 23 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ is_mode s = LENLENS /\ is_have s < is_ncode s.
  Definition llr (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    llr0 w0 M0 w R M /\ pinvc NI NO WN TOT0 w.

  (** the zero fill's entry: a6 = have *)
  Definition llz (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s w in let r := w_r w in
    llmem w0 w M /\ MFRAMEA0 v (ir_put r) (ir_put r) M0 M /\ LXA v w /\ RGA v w /\ clkeep w0 w /\ LFIXAL R
    /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r)
    /\ getr R 29 = zw (ir_left r) /\ getr R 26 = zw (I0 + ir_next r)
    /\ getr R 16 = zw (is_have s) /\ getr R 6 = zw (S + 156) /\ getr R 23 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ is_mode s = LENLENS /\ is_ncode s <= is_have s /\ pinvc NI NO WN TOT0 w.

  (** one length stored: from ill_B with bits >= 3 to the loop's head or the zero fill's entry *)
  Lemma ll_body : forall (w0 : iw) (M0 : word -> option byte) (s : inflate_state) (c : icall) (r r1 : iregs)
                         (R : bvmap 5 word) (M : word -> option byte),
    pinvc NI NO WN TOT0 (mkW s c r) -> NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r1) -> 3 <= ir_bits r1 ->
    llr0 w0 M0 (mkW s c r1) R M ->
    exists R' M',
      (is_have (ll1_s s (ir_hold r1)) < is_ncode (ll1_s s (ir_hold r1))
       /\ mstepsF s6a_segs RNG (mkst R (zw ill_B) M s6a_rom) (mkst R' (zw ill_H) M' s6a_rom)
       /\ llr w0 M0 (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) R' M')
      \/ (is_ncode (ll1_s s (ir_hold r1)) <= is_have (ll1_s s (ir_hold r1))
          /\ mstepsF s6a_segs RNG (mkst R (zw ill_B) M s6a_rom) (mkst R' (zw ill_Z) M' s6a_rom)
          /\ llz w0 M0 (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)) R' M').
  Proof using C FP.
    intros w0 M0 s c r r1 R M PI HN Hb3 HL.
    destruct HL as (HM & MF & HX & RG & KP & HF & G26 & G19 & G24 & G30 & G21n & G16 & G14 & G11 & G15 & G13 & G6 & G21
                    & C504 & Hm & Hlt).
    unfold llmem in HM. destruct HM as (n0 & HM).
    cbn [w_s w_r w_c wset_r] in *.
    set (r1n := irset_next r1 n0) in HM.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (llA_of_pinv _ _ _ _ _ PI Hm) as (QC & QH & QL & Al & Aw & Ac & AB). cbn [w_s] in QC, QH, QL, Al, Aw, Ac, AB.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    destruct ia_fpO as (FpO & FpOs).
    pose proof (la_sh _ _ _ HM) as (Zs & _ & _ & _ & _ & _ & _ & Zo & _).
    rewrite <- IA_ORD_eq in Zo.
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AmO & _). rewrite <- IA_ORD_eq in AmO.
    pose proof (ia_o_S v C) as HSi.
    pose proof (ia_fs v _ _ 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C408.
    assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    pose proof (InfcLlU.ll1_stepc NI NO WN TOT0 ltac:(pose proof (ia_I0 v C); lia) ltac:(pose proof (ia_P0 v C); lia)
                  s c r r1 PI Hm Hlt HN) as (PI2 & _).
    pose proof (ia_order_range (is_have s) ltac:(lia)) as Hov.
    (* the state after the trip, as the walk's two stores make it *)
    set (h := ir_hold r1) in *.
    assert (E1 : ll1_s s h = iset_lens (iset_have s (is_have s + 1))
                                       (arr_set (is_lens s) (arr_get order_a (is_have s)) (h mod 2 ^ 3)))
      by (apply ll1_s_eq; lia).
    pose proof (lmemA_upd_have v (mkW s c r1n) M (is_have s + 1) C HM Rput) as HMa. cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_lens (mkW (iset_have s (is_have s + 1)) c r1n) _ (arr_get order_a (is_have s)) (h mod 2 ^ 3) HMa
                  ltac:(lia) Al Rput) as HMb.
    cbn [wset_s w_s w_c w_r] in HMb.
    (* 1.4: LMEMA at the arm's entry next (llmem), carried through the trip's two state stores *)
    assert (HMc : forall M', M' = wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have s + 1)))
                                         (zw (S + 168 + arr_get order_a (is_have s) * 2 ^ 1)) (Z_to_le_bytes 2 (h mod 2 ^ 3)) ->
                         llmem w0 (mkW (ll1_s s h) c (cdrop r1 3)) M').
    { intros M' ->. unfold llmem, LMEMAN. exists n0. cbn [w_s w_c w_r wset_r]. rewrite E1.
      apply (lmemA_rset v (mkW (iset_lens (iset_have s (is_have s + 1))
                                          (arr_set (is_lens s) (arr_get order_a (is_have s)) (h mod 2 ^ 3))) c r1n)
                        (irset_next (cdrop r1 3) n0));
        [exact HMb | reflexivity | reflexivity | reflexivity | reflexivity]. }
    assert (MF2 : forall M', M' = wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have s + 1)))
                                         (zw (S + 168 + arr_get order_a (is_have s) * 2 ^ 1)) (Z_to_le_bytes 2 (h mod 2 ^ 3)) ->
                         MFRAMEA0 v (ir_put r1) (ir_put r1) M0 M').
    { intros M' ->. apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [exact MF | lia | rewrite length_Z_to_le_bytes'; zg]. }
    assert (HX2 : LXA v (mkW (ll1_s s h) c (cdrop r1 3))).
    { pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
      apply (LXA_chg v s c r1 _ _ _ HX); try reflexivity.
      - rewrite Hm. unfold LENLENS, HEAD. lia.
      - rewrite Hm. unfold LENLENS, BAD. lia.
      - cbn [is_mode ll1_s iset_have iset_lens]. rewrite Hm. unfold live_modeA, LENLENS, SYNC. lia.
      - cbn [is_mode ll1_s iset_have iset_lens]. rewrite Hm. unfold bk_okA, LENLENS, LENEXT, DIST.
        split; intros X; discriminate X.
      - cbn [is_mode ll1_s iset_have iset_lens]. rewrite Hm. unfold LENLENS, FLAGS. lia.
      - exact Xret.
      - exact Xmsg. }
    assert (RG2 : RGA v (mkW (ll1_s s h) c (cdrop r1 3))).
    { unfold RGA. cbn [w_s w_c w_r cdrop irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put].
      pose proof (shiftr_lt h (ir_bits r1) 3 ltac:(lia) Rhold) as SH.
      rewrite (wrap32_id (ir_bits r1 - 3)) by lia.
      refine (conj Rn (conj Rh (conj Rnh (conj _ (conj SH (conj Rlf (conj Rput Rin))))))). lia. }
    assert (KP2 : clkeep w0 (mkW (ll1_s s h) c (cdrop r1 3))).
    { destruct KP as (K1 & K2 & K3 & K4 & K5 & K6). unfold clkeep. cbn [w_s w_c w_r cdrop irset_bits irset_hold] in *.
      split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [exact K4|]. split; [exact K5|].
      apply (sbA_trans _ s); [exact K6 | split; [reflexivity | split; reflexivity]]. }
    assert (Ehv : is_have (ll1_s s h) = is_have s + 1) by (rewrite E1; reflexivity).
    assert (Enc : is_ncode (ll1_s s h) = is_ncode s) by (rewrite E1; reflexivity).
    assert (Emd : is_mode (ll1_s s h) = LENLENS) by (rewrite E1; exact Hm).
    destruct (Z_lt_le_dec (is_have s + 1) (is_ncode s)) as [Hl1|Hg1].
    - (* 1.4: the walk's premises fed by name-free search (its Section generalizes only what it uses) *)
      pose proof (la_rod _ _ _ HM) as RC.
      pose proof (ill_body_loop M R FA S h (ir_bits r1) (is_have s) (is_ncode s)) as W. iaA_feed W.
      destruct W as (R' & MS & R'_26 & R'_19 & R'_16 & R'_11 & R'_14 & R'_15 & FR').
      lazymatch type of MS with mstepsF _ _ _ (mkst _ _ ?Mx _) => exists R', Mx end.
      left. split; [rewrite Ehv, Enc; exact Hl1|]. split; [exact MS|].
      split; [| exact PI2].
      unfold llr0. cbv zeta. cbn [w_s w_c w_r].
      split; [exact (HMc _ eq_refl)|]. split; [exact (MF2 _ eq_refl)|]. split; [exact HX2|]. split; [exact RG2|].
      split; [exact KP2|]. split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_26; f_equal; cbn [cdrop irset_bits irset_hold ir_hold]; rewrite Z.shiftr_div_pow2 by lia;
              reflexivity|].
      split; [rewrite R'_19; f_equal; cbn [cdrop irset_bits irset_hold ir_bits]; rewrite wrap32_id by lia; reflexivity|].
      split; [iaA_keepr; exact G24|]. split; [iaA_keepr; exact G30|].
      split; [iaA_keepr; exact G21n|].
      split; [rewrite R'_16, Ehv; f_equal; lia|].
      split; [rewrite R'_14, Ehv; reflexivity|]. split; [rewrite R'_11, Ehv; reflexivity|].
      split; [rewrite R'_15, Ehv, Enc; f_equal; lia|].
      split; [iaA_keepr; rewrite Enc; exact G13|]. split; [iaA_keepr; exact G6|]. split; [iaA_keepr; exact G21|].
      split; [wo|]. split; [exact Emd | rewrite Ehv, Enc; exact Hl1].
    - assert (Heq : is_have s + 1 = is_ncode s) by lia.
      pose proof (la_rod _ _ _ HM) as RC.
      pose proof (ill_body_exit M R FA S h (ir_bits r1) (is_have s) (is_ncode s)) as W. iaA_feed W.
      destruct W as (R1 & MS1 & R1_26 & R1_19 & FR1).
      assert (R1_13 : getr R1 13 = zw (is_ncode s)) by (iaA_keepr; exact G13).
      lazymatch type of MS1 with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
      destruct (izf_x RNG M1 R1 (is_ncode s) R1_13 ltac:(lia)) as (R' & MS2 & R'_16 & FR').
      exists R', M1.
      right. split; [rewrite Ehv, Enc; lia|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      unfold llz. cbv zeta. cbn [w_s w_c w_r].
      split; [exact (HMc _ eq_refl)|]. split; [exact (MF2 _ eq_refl)|]. split; [exact HX2|]. split; [exact RG2|].
      split; [exact KP2|]. split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; rewrite R1_26; f_equal; cbn [cdrop irset_bits irset_hold ir_hold];
              rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
      split; [iaA_keepr; rewrite R1_19; f_equal; cbn [cdrop irset_bits irset_hold ir_bits]; rewrite wrap32_id by lia;
              reflexivity|].
      split; [iaA_keepr; exact G24|]. split; [iaA_keepr; exact G30|].
      split; [iaA_keepr; exact G21n|].
      split; [rewrite R'_16, Ehv; f_equal; lia|].
      split; [iaA_keepr; exact G6|]. split; [iaA_keepr; exact G21|].
      split; [unfold M1; wo|]. split; [exact Emd|]. split; [rewrite Ehv, Enc; lia | exact PI2].
  Qed.
End LL.
End FXG.
