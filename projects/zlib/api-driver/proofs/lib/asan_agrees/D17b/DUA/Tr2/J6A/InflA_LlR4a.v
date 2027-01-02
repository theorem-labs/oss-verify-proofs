(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LlR4a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, LENLENS over the relation, part 4 (       ,           ): from the zero fill's entry to the CODES
   call site with llc (ll_fill: InflA_Ll3a's izf_go / izf_skip, InflA_LlR3a.fill_loopL, izf_end), and
   inflate_table(CODES) through ITC (ll_codes: InflA_Ll4a.icd_call) to its return icd_R with lcr. The call's result
   stays a variable (remember), as in InflA_ClR10a.
   zlib 1.4 (                 ): the memory relation is LMEMAN (llmem; frame 496 stale, next in s10); the call site
   is +0x152c with four stores (next, distcode, lencode := codes; lenbits := 7) and s6 := left; the state after
   the call is J6U's ll_S1; the return keeps the callee-saved registers only (s6 = left, s7 = have's shadow byte,
   s10 = next). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcArms5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i InfcLlU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR3a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* zlib 1.4: LENLENS sets distcode with lencode before the call (J6U's ll_S1) *)
Lemma it_state_LS1 : forall s r1 b,
  it_state (iset_lenbits (iset_lencode (iset_distcode (iset_next s 0) (CDyn 0)) (CDyn 0)) b) true r1 = ll_S1 s r1.
Proof. intros s r1 b. destruct s. reflexivity. Qed.

Lemma iset_lens_self : forall s, iset_lens s (is_lens s) = s.
Proof. intros s. destruct s. reflexivity. Qed.

(* every code length is at most 7 once have = 19 (InfcArms5.order_cover) *)
Lemma lens7_19 : forall s, (forall i, 0 <= i < 19 -> 0 <= arr_get (is_lens s) (arr_get order_a i) <= 7) ->
  forall j, 0 <= j < 19 -> 0 <= arr_get (is_lens s) j <= 7.
Proof.
  intros s H j Hj. destruct (InfcArms5.order_cover j Hj) as (i & Hi & <-). exact (H i Hi).
Qed.

Section LL.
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
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].

  (** at the CODES call site +0x152c (zlib 1.4): LMEMAN (frame 496 stale, next in s10), the loop's registers in
      their 1.4 homes (s10 next, s7 have's shadow byte), and the call's arguments a0 = S + 128, a1 = S + 120,
      a3 = S + 160, t0 = S + 1384, t2 = S + 168 *)
  Definition llc (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s w in let r := w_r w in
    llmem v w0 w M /\ MFRAMEA0 v (ir_put r) (ir_put r) M0 M /\ LXA v w /\ RGA v w /\ clkeep w0 w
    /\ getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF) /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
    /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r)
    /\ getr R 29 = zw (ir_left r) /\ getr R 26 = zw (I0 + ir_next r)
    /\ getr R 23 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 10 = zw (S + 128) /\ getr R 11 = zw (S + 120) /\ getr R 7 = zw (S + 168) /\ getr R 5 = zw (S + 1384)
    /\ getr R 13 = zw (S + 160)
    /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ is_mode s = LENLENS /\ is_have s = 19 /\ pinvc NI NO WN TOT0 w.

  (** from the zero fill's entry to the CODES call site *)
  Lemma ll_fill : forall (w0 : iw) (M0 : word -> option byte) (s : inflate_state) (c : icall) (r : iregs)
                         (R : bvmap 5 word) (M : word -> option byte),
    llz v w0 M0 (mkW s c r) R M ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw ill_Z) M s6a_rom) (mkst R' (zw izf_C) M' s6a_rom)
      /\ llc w0 M0 (mkW (iset_have (iset_lens s (fillo (is_lens s) (is_have s) (Z.to_nat (19 - is_have s)))) 19) c r)
             R' M'.
  Proof using C FP.
    intros w0 M0 s c r R M HL.
    destruct HL as (HMn & MF & HX & RG & KP & HF & G26 & G19 & G24 & G30 & G21n & G16 & G6 & G21 & C504 & Hm & Hge
                    & PI).
    cbn [w_s w_r w_c] in *.
    (* the memory relation opened at a stale next n0 (no store touches frame 496 on this path) *)
    pose proof HMn as HMo. unfold llmem, LMEMAN in HMo. destruct HMo as (n0 & HM). cbn [wset_r w_r] in HM.
    set (rn := irset_next r n0) in HM.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    assert (Hputn : 0 <= ir_put rn <= NO) by exact Rput.
    pose proof (llA_of_pinv _ _ _ _ _ PI Hm) as (QC & QH & QL & Al & Aw & Ac & AB).
    cbn [w_s] in QC, QH, QL, Al, Aw, Ac, AB.
    pose proof (InfcLlU.ll2c NI NO WN TOT0 ltac:(pose proof (ia_I0 v C); lia) ltac:(pose proof (ia_P0 v C); lia)
                  s c r PI Hm QH) as PI2.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (ia_fs v _ _ 184 _ HM ltac:(unfold ia_fslots; ia_inl)) as C192.
    pose proof (ia_fs v _ _ 192 _ HM ltac:(unfold ia_fslots; ia_inl)) as C176.
    pose proof (ia_fs v _ _ 96 _ HM ltac:(unfold ia_fslots; ia_inl)) as C88.
    pose proof (ia_fs v _ _ 80 _ HM ltac:(unfold ia_fslots; ia_inl)) as C72.
    destruct (Z_lt_le_dec (is_have s) 19) as [Hlt|Hge19].
    - pose proof (izf_go M R FA S (is_have s)) as W. iaA_feed W.
      destruct W as (R1 & MS1 & R1_10 & R1_17 & R1_14 & R1_12 & R1_7 & R1_5 & R1_13 & R1_11 & FR1).
      assert (HM0 : LMEMA v (mkW (iset_lens s (is_lens s)) c rn) M) by (rewrite iset_lens_self; exact HM).
      destruct (fill_loopL v C RNG FP (Z.to_nat (18 - is_have s)) s c rn (is_lens s) (is_have s) R1 M ltac:(lia)
                  ltac:(lia) HM0 Al Hputn ltac:(iaA_keepr; exact F25) R1_10 R1_17 R1_14 R1_12 R1_7)
        as (R2 & M2 & MS2 & HM2 & MF2 & FR2 & CF2).
      pose proof (la_sh _ _ _ HM2) as (Zs2 & _).
      pose proof (ia_fs v _ _ 184 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C192'.
      pose proof (ia_fs v _ _ 192 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C176'.
      assert (WS2 : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M2 x <> None)
        by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
      destruct (izf_end RNG M2 R2 FA S ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact G21)
                  ltac:(iaA_keepr; exact G6) HFA HS HSa DS AmS Zs2 C192' C176' WS2 FpF FpS FpSs)
        as (R3 & MS3 & R3_10 & R3_11 & FR3).
      pose proof (lmemA_upd_have v _ M2 19 C HM2 Hputn) as HM3. cbn [wset_s w_s w_c w_r] in HM3.
      replace (Z.to_nat (19 - is_have s)) with (Datatypes.S (Z.to_nat (18 - is_have s))) by lia.
      exists R3, (wbytes M2 (zw (S + 156)) (Z_to_le_bytes 4 19)).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      unfold llc. cbv zeta. cbn [w_s w_c w_r].
      split; [unfold llmem, LMEMAN; exists n0; exact HM3|].
      split; [apply (mfa0_S v C); [exact (mfa0_trans v _ _ _ _ MF MF2) | lia | rewrite length_Z_to_le_bytes'; zg]|].
      split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [iaA_keepr; exact F2|]. split; [iaA_keepr; exact F8|]. split; [iaA_keepr; exact F9|].
      split; [iaA_keepr; exact F18|]. split; [iaA_keepr; exact F25|]. split; [iaA_keepr; exact F23|].
      split; [iaA_keepr; exact F20|]. split; [iaA_keepr; exact F3|]. split; [iaA_keepr; exact F4|].
      split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G19|]. split; [iaA_keepr; exact G24|].
      split; [iaA_keepr; exact G30|]. split; [iaA_keepr; exact G21n|]. split; [iaA_keepr; exact G21|].
      split; [exact R3_10|]. split; [exact R3_11|]. split; [iaA_keepr; first [exact R1_7 | exact F31]|].
      split; [iaA_keepr; exact R1_5|].
      split; [iaA_keepr; exact R1_13|].
      split; [apply cell_write_other; [exact (CF2 (FA + 488) 8%nat _ ltac:(lia) ltac:(zg) C504) | lia | zg | lia
                                       | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg]|].
      split; [exact Hm|]. split; [reflexivity|].
      replace (Datatypes.S (Z.to_nat (18 - is_have s))) with (Z.to_nat (19 - is_have s)) by lia. exact PI2.
    - assert (H19 : is_have s = 19) by lia.
      pose proof (izf_skip M R FA S (is_have s)) as W. iaA_feed W.
      destruct W as (R1 & MS1 & R1_10 & R1_7 & R1_5 & R1_13 & R1_11 & FR1).
      assert (Es : iset_have (iset_lens s (fillo (is_lens s) (is_have s) (Z.to_nat (19 - is_have s)))) 19 = s).
      { rewrite H19. replace (19 - 19) with 0 by lia. cbn [Z.to_nat fillo].
        destruct s; simpl in H19; subst; reflexivity. }
      pose proof PI2 as PI2'. rewrite Es in PI2' |- *.
      exists R1, M. split; [exact MS1|].
      unfold llc. cbv zeta. cbn [w_s w_c w_r].
      split; [exact HMn|]. split; [exact MF|]. split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [iaA_keepr; exact F2|]. split; [iaA_keepr; exact F8|]. split; [iaA_keepr; exact F9|].
      split; [iaA_keepr; exact F18|]. split; [iaA_keepr; exact F25|]. split; [iaA_keepr; exact F23|].
      split; [iaA_keepr; exact F20|]. split; [iaA_keepr; exact F3|]. split; [iaA_keepr; exact F4|].
      split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G19|]. split; [iaA_keepr; exact G24|].
      split; [iaA_keepr; exact G30|]. split; [iaA_keepr; exact G21n|]. split; [iaA_keepr; exact G21|].
      split; [exact R1_10|]. split; [exact R1_11|]. split; [exact R1_7|]. split; [exact R1_5|].
      split; [exact R1_13|]. split; [exact C504|]. split; [exact Hm|]. split; [exact H19 | exact PI2'].
  Qed.

  (** at CODES's return icd_R (zlib 1.4): the fill's end state s2, the call's result t. LMEMAN for ll_S1 (J6U's 1.4
      state after the call: lencode = distcode = codes), the callee-saved registers (s6 = left, s7 = have's shadow
      byte, s10 = next), a0 = the result *)
  Definition lcr (w0 : iw) (M0 : word -> option byte) (s2 : inflate_state) (c : icall) (r : iregs)
             (t : Z * arr * Z * Z * arr) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    llmem v w0 (mkW (ll_S1 s2 t) c r) M /\ HPv M /\ MFRAMEA v (ir_put r) (ir_put r) M0 M
    /\ LXA v (mkW s2 c r) /\ RGA v (mkW s2 c r) /\ clkeep w0 (mkW s2 c r)
    /\ getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF) /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
    /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r)
    /\ getr R 22 = zw (ir_left r) /\ getr R 26 = zw (I0 + ir_next r)
    /\ getr R 23 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 10 = zw (Callee6i.it_ret t)
    /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ is_mode s2 = LENLENS /\ is_have s2 = 19 /\ pinvc NI NO WN TOT0 (mkW s2 c r)
    /\ (Callee6i.it_ret t = 0 \/ Callee6i.it_ret t = 1 \/ Callee6i.it_ret t = -1).

  (** inflate_table(CODES), to its return *)
  Lemma ll_codes : forall (w0 : iw) (M0 : word -> option byte) (s2 : inflate_state) (c : icall) (r : iregs)
                          (R : bvmap 5 word) (M : word -> option byte) (t : Z * arr * Z * Z * arr),
    llc w0 M0 (mkW s2 c r) R M -> HPv M0 -> t = ll_call s2 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw izf_C) M s6a_rom) (mkst R' (zw icd_R) M' s6a_rom)
      /\ lcr w0 M0 s2 c r t R' M'.
  Proof using C FP HPmf ITC.
    intros w0 M0 s2 c r R M t HL HP0 Et.
    destruct HL as (HMn & MF & HX & RG & KP & L2 & L8 & L9 & L18 & L25 & L23 & L20 & L3 & L4 & L26 & L19 & L24
                    & L30 & L21n & L21 & L10 & L11 & L7 & L5 & L13 & C504 & Hm & H19 & PI).
    cbn [w_s w_r w_c] in *.
    pose proof HMn as HMo. unfold llmem, LMEMAN in HMo. destruct HMo as (n0 & HM). cbn [wset_r w_r] in HM.
    set (rn := irset_next r n0) in HM.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    assert (Hputn : 0 <= ir_put rn <= NO) by exact Rput.
    pose proof (llA_of_pinv _ _ _ _ _ PI Hm) as (QC & QH & QL & Al & Aw & Ac & AB).
    cbn [w_s] in QC, QH, QL, Al, Aw, Ac, AB. rewrite H19 in QL.
    pose proof (lens7_19 s2 QL) as L7s.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (ia_fs v _ _ 88 _ HM ltac:(unfold ia_fslots; ia_inl)) as C80.
    pose proof (ia_fs v _ _ 176 _ HM ltac:(unfold ia_fslots; ia_inl)) as C176.
    assert (WS : forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof (icd_call M R FA S (ir_left r)) as W. iaA_feed W.
    destruct W as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & R1_22 & FR1).
    lazymatch type of MS1 with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
    (* the four stores, in the code's order: next, distcode, lencode (all := codes), lenbits := 7 *)
    pose proof (lmemA_upd_next v (mkW s2 c rn) M 0 C HM Hputn) as HMa. cbn [wset_s w_s w_c w_r] in HMa.
    replace (S + 1384 + 4 * 0) with (S + 1384) in HMa by lia.
    pose proof (lmemA_upd_distcode v _ _ (CDyn 0) C HMa Hputn) as HMb.
    cbn [wset_s w_s w_c w_r codeptr_addr] in HMb.
    replace (S + 1384 + 4 * 0) with (S + 1384) in HMb by lia.
    pose proof (lmemA_upd_lencode v _ _ (CDyn 0) C HMb Hputn) as HMb2.
    cbn [wset_s w_s w_c w_r codeptr_addr] in HMb2.
    replace (S + 1384 + 4 * 0) with (S + 1384) in HMb2 by lia.
    pose proof (lmemA_upd_lenbits v _ _ 7 C HMb2 Hputn) as HMc. cbn [wset_s w_s w_c w_r] in HMc.
    set (sP := iset_lenbits (iset_lencode (iset_distcode (iset_next s2 0) (CDyn 0)) (CDyn 0)) 7) in *.
    assert (HMP : LMEMA v (mkW sP c rn) M1) by exact HMc.
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP0 (mfa0_trans v _ _ _ _ MF MF1) ltac:(lia) ltac:(lia)) as HP1.
    pose proof icd_ret_ok as RCD.
    assert (R1_11' : getr R1 11 = zw (S + 168 + 2 * 0)) by (rewrite R1_11; f_equal; lia).
    assert (R1_2 : getr R1 2 = zw CSP) by (iaA_keepr; exact L2).
    assert (R1_4 : getr R1 4 = getr R0 4) by (iaA_keepr; exact L4).
    assert (Gpb : S + 136 = S + 136 /\ is_lenbits (w_s (mkW sP c rn)) = 7
                  \/ S + 136 = S + 140 /\ is_distbits (w_s (mkW sP c rn)) = 7) by (left; split; reflexivity).
    assert (Gnx : is_next (w_s (mkW sP c rn)) = 0) by reflexivity.
    assert (GL15 : forall i, 0 <= i < 19 -> arr_get (is_lens (w_s (mkW sP c rn))) (0 + i) <= 15).
    { intros i Hi. rewrite Z.add_0_l. pose proof (L7s i Hi) as Q. refine (Z.le_trans _ 7 _ (proj2 Q) _). lia. }
    assert (GtyC : CODES = CODES -> 19 <= 19 /\ 7 = 7
                   /\ (forall i, 0 <= i < 19 -> arr_get (is_lens (w_s (mkW sP c rn))) (0 + i) <= 7)).
    { intros _. split; [lia|]. split; [reflexivity|]. intros i Hi. rewrite Z.add_0_l. exact (proj2 (L7s i Hi)). }
    assert (GtyD : CODES = DISTS -> 19 <= 32) by (intros X; discriminate X).
    assert (GtyL : CODES = LENS -> 19 <= 286) by (intros X; discriminate X).   (* zlib 1.4: itcall_ia's new premise *)
    assert (Groom : 0 + InftreesCoverage.it_room CODES <= 1444) by (cbn [InftreesCoverage.it_room]; lia).
    assert (Al' : arr_len (is_lens (w_s (mkW sP c rn))) = 320) by exact Al.
    assert (Ac' : arr_len (is_codes (w_s (mkW sP c rn))) = 1444) by exact Ac.
    assert (Aw' : arr_len (is_work (w_s (mkW sP c rn))) = 288) by exact Aw.
    assert (AB' : ARRB (is_lens (w_s (mkW sP c rn))) (is_work (w_s (mkW sP c rn))) (is_codes (w_s (mkW sP c rn))))
      by exact AB.
    assert (Et' : t = inflate_table CODES (is_lens (w_s (mkW sP c rn))) 0 19 (is_codes (w_s (mkW sP c rn))) 0 7
                        (is_work (w_s (mkW sP c rn)))).
    { rewrite Et. unfold ll_call. reflexivity. }
    assert (R1_10' : getr R1 10 = zw (Callee6i.cty6 CODES)) by exact R1_10.
    pose proof (itc_at v RNG HPv ITC (mkW sP c rn) M1 R1 CODES 0 19 0 7 (S + 136) (zw icd_R) t Et') as P.
    specialize (P HMP HP1 Hputn Al' Ac' Aw' AB' R1_2 R1_4 R1_10' R1_11' R1_12 R1_13 R1_14 R1_15 R1_1 RCD Gpb Gnx).
    specialize (P ltac:(lia) ltac:(lia) ltac:(lia) GL15 GtyC GtyD GtyL ltac:(lia) ltac:(lia) Groom).
    destruct P as (R2 & M2 & MS2 & R2_10 & Hret & R2k & HM2 & HP2 & Hok & Lt2 & Lw2 & ABt2 & HG2 & HK2 & HE2).
    assert (HM2' : LMEMA v (mkW (ll_S1 s2 t) c rn) M2).
    { rewrite <- (it_state_LS1 s2 t 7). rewrite Z.eqb_refl in HM2. exact HM2. }
    assert (C504a : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (unfold M1; wo).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    split; [unfold llmem, LMEMAN; exists n0; exact HM2'|]. split; [exact HP2|].
    split; [exact (mfA_trans v _ _ _ _ _ _ (MFRAMEA_of0 v _ _ _ _ (mfa0_trans v _ _ _ _ MF MF1))
                     (mfA_itc v (ir_put r) M1 M2 (S + 136) HG2 HE2 ltac:(lia) ltac:(lia)))|].
    split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
    split; [iaA_keepr; exact L2|]. split; [iaA_keepr; exact L8|]. split; [iaA_keepr; exact L9|].
    split; [iaA_keepr; exact L18|]. split; [iaA_keepr; exact L25|]. split; [iaA_keepr; exact L23|].
    split; [iaA_keepr; exact L20|]. split; [iaA_keepr; exact L3|]. split; [iaA_keepr; exact L4|].
    split; [iaA_keepr; exact L26|]. split; [iaA_keepr; exact L19|]. split; [iaA_keepr; exact L24|].
    split; [iaA_keepr; exact R1_22|]. split; [iaA_keepr; exact L21n|]. split; [iaA_keepr; exact L21|].
    split; [exact R2_10|].
    split; [exact (cell_frame v C M1 M2 (FA + 488) 8 _ HK2 ltac:(lia) ltac:(zg) C504a)|].
    split; [exact Hm|]. split; [exact H19|]. split; [exact PI | exact Hret].
  Qed.
End LL.
End FXG.
