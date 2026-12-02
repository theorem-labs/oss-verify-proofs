(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3: itc_at's frame range at the laid InflA_G4Sa.itcall_ia's literal (7144 - 792 = 7160 - 808 = 6352) (2) *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 0 index) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LlLib.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4 at zlib 1.4 (                 ): LENLENS's copies of the generic relation lemmas it used
   from CODELENS's texts, so that LENLENS does not import CODELENS's walks (those texts are           's since
         ). Byte copies with their Section heads (the generalized statements are the same): InflA_ClR3a's
   cells_ext, shiftr_lt, mfa0_S / mfa0_F / mfa0_trans / mfa0_refl; InflA_ClR4a's mfa0_Z; InflA_ClR11a's
   RGA_of_pinvc, res_put_of_apostc; InflA_ClR9a's cell_frame, itc_at, bad_head. One change: itc_at's return
   address is ra (x1), as G4Sa's itcall_ia at 1.4. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma cells_ext : forall segs (M : word -> option byte) P st (w : nat) n f g,
  cells segs M P st w n f -> (forall i, 0 <= i < n -> f i = g i) -> cells segs M P st w n g.
Proof. intros segs M P st w n f g H E i Hi. rewrite <- (E i Hi). exact (H i Hi). Qed.

Lemma shiftr_lt : forall h b c, 0 <= c <= b -> 0 <= h < 2 ^ b -> 0 <= Z.shiftr h c < 2 ^ (b - c).
Proof.
  intros h b c Hc Hh. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 c ltac:(lia) ltac:(lia)).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  rewrite <- Z.pow_add_r by lia. replace (c + (b - c)) with b by lia. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Sto.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).


  (** a store into the state block is one of MFRAMEA0's *)
  Lemma mfa0_S : forall p M0 M a bs, MFRAMEA0 v p p M0 M -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    MFRAMEA0 v p p M0 (wbytes M (zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2. pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A5. lia.
  Qed.

  (** a store into one of the frame's slots or temporaries is one of MFRAMEA0's *)
  Lemma mfa0_F : forall p M0 M a bs, MFRAMEA0 v p p M0 M -> FA <= a -> a + Z.of_nat (length bs) <= sp ->
    MFRAMEA0 v p p M0 (wbytes M (zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    unfold IA_SAVE in *.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A1. lia.
  Qed.

  Lemma mfa0_trans : forall p M0 M1 M2, MFRAMEA0 v p p M0 M1 -> MFRAMEA0 v p p M1 M2 -> MFRAMEA0 v p p M0 M2.
  Proof using.
    intros p M0 M1 M2 (Hp & G1 & E1) (_ & G2 & E2). split; [exact Hp|]. split; [intros x Hx; apply G2, G1, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite (E2 x A1 A2 A3 A4 A5 A6 A7). exact (E1 x A1 A2 A3 A4 A5 A6 A7).
  Qed.

  Lemma mfa0_refl : forall p M, MFRAMEA0 v p p M M.
  Proof using. intros p M. split; [lia|]. split; [intros x Hx; exact Hx | intros; reflexivity]. Qed.

  (** a store into the z_stream is one of MFRAMEA0's *)
  Lemma mfa0_Z : forall p M0 M a bs, MFRAMEA0 v p p M0 M -> ZP <= a -> a + Z.of_nat (length bs) <= ZP + 112 ->
    MFRAMEA0 v p p M0 (wbytes M (zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2. pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A6. lia.
  Qed.
End Sto.

Section Go.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).


  (** the C locals' and the input's bounds, from pinvc (HNE-2 A7: next past the pad, from the arm's entry) *)
  Lemma RGA_of_pinvc : forall w, pinvc NI NO WN TOT0 w -> 0 <= ir_next (w_r w) -> RGA v w.
  Proof using.
    intros w P N4. destruct P as (_ & LR & _). unfold LRNGq in LR. cbv zeta in LR.
    destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & Rb
                    & Rho & Rin & _).
    unfold RGA. cbv zeta.
    refine (conj N4 (conj Rh (conj Rnh (conj Rb (conj Rho (conj _ (conj _ Rin))))))); lia.
  Qed.

  (** put's bound at an arm's result, from apostc *)
  Lemma res_put_of_apostc : forall w res, apostc NI NO WN TOT0 w res -> res_put_le NO res.
  Proof using.
    assert (K : forall w, LRNGq NI NO WN TOT0 w -> ir_put (w_r w) <= NO).
    { intros w LR. unfold LRNGq in LR. cbv zeta in LR.
      repeat match goal with H : _ /\ _ |- _ => destruct H end. lia. }
    intros w res H. destruct res as [u w'|w'|rc w']; cbn [apostc res_put_le] in *.
    - destruct H as ((_ & LR & _) & _). exact (K w' LR).
    - destruct H as (LR & _). exact (K w' LR).
    - destruct H as (LR & _). exact (K w' LR).
  Qed.

End Go.

Section End.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Variable HPv : (word -> option byte) -> Prop.
  Hypothesis HPmf : forall put0 put1 M M', HPv M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v ->
                    HPv M'.
  Hypothesis ITC : itcall_ia v HPv RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  (* a cell across stores that miss it, down to its own store or an assumption *)
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].

  (** a cell inside the frame, across a change that keeps the frame *)
  Lemma cell_frame : forall (M M' : word -> option byte) (a : Z) (n : nat) (y : Z),
    (forall x : word, FA <= bv_unsigned x < sp -> M' x = M x) -> FA <= a -> a + Z.of_nat n <= sp ->
    cell s6a_segs M a n y -> cell s6a_segs M' a n y.
  Proof using C.
    intros M M' a n y HK H1 H2 Hc. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    apply (cell_agree_out s6a_segs [(0, FA); (sp, 2 ^ 64)] M M' a n y); [| | lia | lia | exact Hc].
    - intros x Hx. apply HK. pose proof (bv_unsigned_in_range _ x) as Hb.
      change (bv_modulus 64) with (2 ^ 64) in Hb. cbn [in_franges] in Hx. lia.
    - intros x Hx Hin. cbn [in_franges] in Hin. lia.
  Qed.

  (** ITC for a named result t *)
  Lemma itc_at : forall (w : iw) (M : word -> option byte) (R : bvmap 5 word) (ty : codetype) (lo codes nx bits pb : Z)
                        (ra : word) (t : Z * arr * Z * Z * arr),
    t = inflate_table ty (is_lens (w_s w)) lo codes (is_codes (w_s w)) nx bits (is_work (w_s w)) ->
    LMEMA v w M -> HPv M -> 0 <= ir_put (w_r w) <= NO ->
    arr_len (is_lens (w_s w)) = 320 -> arr_len (is_codes (w_s w)) = 1444 -> arr_len (is_work (w_s w)) = 288 ->
    ARRB (is_lens (w_s w)) (is_work (w_s w)) (is_codes (w_s w)) ->
    getr R 2 = zw CSP -> getr R 4 = getr R0 4 ->
    getr R 10 = zw (Callee6i.cty6 ty) -> getr R 11 = zw (S + 168 + 2 * lo) -> getr R 12 = zw codes ->
    getr R 13 = zw (S + 160) -> getr R 14 = zw pb -> getr R 15 = zw (S + 808) -> getr R 1 = ra -> ret_ok ra ->
    (pb = S + 136 /\ is_lenbits (w_s w) = bits \/ pb = S + 140 /\ is_distbits (w_s w) = bits) ->
    is_next (w_s w) = nx ->
    0 <= lo -> lo + codes <= 320 -> 0 <= codes <= 288 ->
    (forall s, 0 <= s < codes -> arr_get (is_lens (w_s w)) (lo + s) <= 15) ->
    (ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get (is_lens (w_s w)) (lo + s) <= 7)) ->
    (ty = DISTS -> codes <= 32) ->
    (ty = LENS -> codes <= 286) ->   (* zlib 1.4: itcall_ia's new premise (G4Sa) *)
    1 <= bits <= 15 -> 0 <= nx -> nx + InftreesCoverage.it_room ty <= 1444 ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw AddrA.f_inflate_table) M s6a_rom) (mkst R' ra M' s6a_rom)
      /\ getr R' 10 = zw (Callee6i.it_ret t)
      /\ (Callee6i.it_ret t = 0 \/ Callee6i.it_ret t = 1 \/ Callee6i.it_ret t = -1)
      /\ (forall rg : reg, reg_in rg it_clob_ia = false -> getr R' rg = getr R rg)
      /\ LMEMA v (wset_s w (it_state (w_s w) (pb =? S + 136) t)) M'
      /\ HPv M'
      /\ (Callee6i.it_ret t = 0 ->
          1 <= Callee6i.it_bits t <= 15 /\ nx + 2 <= Callee6i.it_table t <= nx + InftreesCoverage.it_room ty)
      /\ arr_len (Callee6i.it_tbl t) = 1444 /\ arr_len (Callee6i.it_work t) = 288
      /\ ARRB (is_lens (w_s w)) (Callee6i.it_work t) (Callee6i.it_tbl t)
      /\ (forall x : word, M x <> None -> M' x <> None)
      /\ (forall x : word, FA <= bv_unsigned x < sp -> M' x = M x)
      /\ (forall x : word, ~ in_franges (ca_SCR v) (bv_unsigned x) -> ~ (CS <= bv_unsigned x < CSP)
            -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
            -> ~ in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x)
         (* r2 (KEEP, g-residue): itcall_ia's keepA conjunct *)
         /\ (forall x : word, keepA v (bv_unsigned x)
               -> ~ in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x).
  Proof using ITC.
    intros w M R ty lo codes nx bits pb ra t Et. subst t. intros.
    (* driver world: the laid InflA_G4Sa.itcall_ia takes no `ty = LENS -> codes <= 286` premise; it is unused here *)
    apply (ITC w M R ty lo codes nx bits pb ra); assumption.
  Qed.

  (** from the dispatch head to BAD's arm, with HP *)
  Lemma bad_head : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v w M -> LXA v w -> LFIXA v R -> getr R 27 = zw (ir_have (w_r w)) -> getr R 20 = zw (ir_hold (w_r w)) ->
    getr R 19 = zw (ir_bits (w_r w)) -> getr R 29 = zw (ir_left (w_r w)) ->
    is_mode (w_s w) = BAD -> 0 <= ir_put (w_r w) <= NO -> 0 <= ir_next (w_r w) <= NI ->
    HPv M -> MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w)) M0 M -> same_blocksA (w_s w0) (w_s w) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ arm_postA v w0 M0 (ARun tt w) R' M' (pca_arm BAD) /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 w R M HM HX HF G24 G26 G19 G30 Hm Hput Hnx HP MF SB.
    destruct (ia_head_entry0 v C RNG w R M FP HM HX HF G24 G26 G19 G30 ltac:(rewrite Hm; unfold HEAD, BAD, MEM; lia)
                Hput Hnx) as (R' & M' & MS & HE & MF0).
    rewrite Hm in MS. exists R', M'. split; [exact MS|].
    split; [cbn [arm_postA]; split; [rewrite Hm; reflexivity|]; split; [exact HE|];
            split; [exact SB | exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF0))]|].
    exact (HPmf _ _ _ _ HP MF0 ltac:(lia) ltac:(lia)).
  Qed.
End End.
End FXG.
