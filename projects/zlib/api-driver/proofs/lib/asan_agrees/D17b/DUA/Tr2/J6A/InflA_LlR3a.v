(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LlR3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, LENLENS over the relation, part 3 (       ,           ): the zero fill, on InflA_Ll3a's walks,
   against lenlens_while2 (J6U's ll2_fill, pinvc through InfcLlU.ll2c). The C keeps the old have at state + 140 while it
   fills and stores 19 at the end (+0x1474), so the fill runs over LMEMA for the state with the filled lens and the
   old have (fill_loopL), and ll_fill ends at the CODES call site (izf_C, +0x148c) with llc. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma iset_lens_twice : forall s L L', iset_lens (iset_lens s L) L' = iset_lens s L'.
Proof. intros s L L'. destruct s. reflexivity. Qed.

Lemma fillo_len : forall (n : nat) (L : arr) (i : Z), (forall j, 0 <= j < 19 -> 0 <= arr_get order_a j < 19) ->
  0 <= i -> i + Z.of_nat n <= 19 -> arr_len L = 320 -> arr_len (fillo L i n) = 320.
Proof.
  induction n as [|n IH]; intros L i Ho Hi Hn AL; cbn [fillo]; [exact AL|].
  apply IH; [exact Ho | lia | lia |]. rewrite arr_len_set. exact AL.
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

  (** the fill from order[i] on, over the state with lens L and the old have *)
  Lemma fill_loopL : forall (n : nat) (s : inflate_state) (c : icall) (r : iregs) (L : arr) (i : Z)
                            (R : bvmap 5 word) (M : word -> option byte),
    i + Z.of_nat (Datatypes.S n) = 19 -> 0 <= i ->
    LMEMA v (mkW (iset_lens s L) c r) M -> arr_len L = 320 -> 0 <= ir_put r <= NO ->
    (* zlib 1.4 (                 ): Ll3a's trip at 1.4: a7 (x17) walks the order table, a4 (x14) counts, t2 (x7)
       = S + 168 *)
    getr R 21 = zw SHB -> getr R 10 = zw (IA_ORD + 2 * i) -> getr R 17 = zw (IA_ORD + 2 * i) ->
    getr R 14 = zw (i + 1) -> getr R 12 = zw (2 ^ 32 - 1) -> getr R 7 = zw (S + 168) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw izf_H) M s6a_rom) (mkst R' (zw izf_E) M' s6a_rom)
      /\ LMEMA v (mkW (iset_lens s (fillo L i (Datatypes.S n))) c r) M'
      /\ MFRAMEA0 v (ir_put r) (ir_put r) M M'
      /\ (forall q, reg_in q [10; 11; 14; 15; 17]%bv = false -> getr R' q = getr R q)
      /\ (forall a (k : nat) y, FA <= a -> a + Z.of_nat k <= sp -> cell s6a_segs M a k y -> cell s6a_segs M' a k y).
  Proof using C FP.
    induction n as [|n IH]; intros s c r L i R M Hn Hi0 HM AL Hput H25 H10 H5 H17 H12 H7.
    all: pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF
                                     & AmZ & HI0 & I47 & HNI & AmI).
    all: pose proof (ia_fpS v RNG FP) as FpS; pose proof (ia_fpSs v RNG FP C) as FpSs.
    all: destruct (ia_fpO v RNG FP) as (FpO & FpOs).
    all: pose proof (la_sh _ _ _ HM) as (Zs & _ & _ & _ & _ & _ & _ & Zo & _); rewrite <- IA_ORD_eq in Zo.
    all: pose proof (ia_am v C) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AmO & _); rewrite <- IA_ORD_eq in AmO.
    all: pose proof (ia_o_S v C) as HSi.
    all: assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None)
           by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    all: pose proof (ia_order_range i ltac:(cbn [Z.of_nat Pos.of_succ_nat] in Hn; lia)) as Hov.
    all: pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    all: pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2); unfold IA_SAVE in *.
    all: pose proof (lmemA_lens v C (mkW (iset_lens s L) c r) M (arr_get order_a i) 0 HM ltac:(lia) AL Hput) as HM1.
    all: cbn [wset_s w_s w_c w_r] in HM1; rewrite iset_lens_twice in HM1.
    all: assert (DSF : S + 7176 <= FA \/ FA + (sp - FA) <= S)
           by (apply (ptw_iv S 7176 FA (sp - FA)); [lia | lia |];
               intros x Hx Hc; apply (proj1 (proj2 (ia_d_sS v C x Hx))); lia).
    all: assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M
                          (wbytes M (zw (S + 168 + arr_get order_a i * 2 ^ 1)) (Z_to_le_bytes 2 0)))
           by (apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]).
    all: assert (CF1 : forall a (k : nat) y, FA <= a -> a + Z.of_nat k <= sp -> cell s6a_segs M a k y ->
                         cell s6a_segs (wbytes M (zw (S + 168 + arr_get order_a i * 2 ^ 1)) (Z_to_le_bytes 2 0)) a k y)
           by (intros a k y Ha1 Ha2 Cy; apply cell_write_other; [exact Cy | lia | lia | lia
               | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg]).
    - (* the last store *)
      cbn [Z.of_nat Pos.of_succ_nat] in Hn.
      destruct (izf_trip M R S i H25 H10 H5 H17 H12 H7 HS HSa HSi ltac:(lia) AmS Zs Zo (la_rod _ _ _ HM) WL RNG
                  FpS FpSs FpO FpOs false ltac:(replace (i + 1) with 19 by lia; reflexivity))
        as (R1 & MS1 & R1_10 & R1_5 & R1_17 & FR1).
      exists R1, (wbytes M (zw (S + 168 + arr_get order_a i * 2 ^ 1)) (Z_to_le_bytes 2 0)).
      split; [exact MS1|]. split; [cbn [fillo]; exact HM1|].
      split; [exact MF1|]. split; [exact FR1 | exact CF1].
    - destruct (izf_trip M R S i H25 H10 H5 H17 H12 H7 HS HSa HSi ltac:(cbn [Z.of_nat Pos.of_succ_nat] in Hn; lia)
                  AmS Zs Zo (la_rod _ _ _ HM) WL RNG FpS FpSs FpO FpOs true
                  ltac:(symmetry; apply negb_true_iff, Z.eqb_neq; lia))
        as (R1 & MS1 & R1_10 & R1_5 & R1_17 & FR1).
      assert (AL1 : arr_len (arr_set L (arr_get order_a i) 0) = 320) by (rewrite arr_len_set; exact AL).
      destruct (IH s c r (arr_set L (arr_get order_a i) 0) (i + 1) R1
                  (wbytes M (zw (S + 168 + arr_get order_a i * 2 ^ 1)) (Z_to_le_bytes 2 0)) ltac:(lia) ltac:(lia) HM1 AL1 Hput
                  ltac:(iaA_keepr; exact H25) ltac:(rewrite R1_10; f_equal; lia) ltac:(rewrite R1_5; f_equal; lia)
                  ltac:(rewrite R1_17; f_equal; lia) ltac:(iaA_keepr; exact H12) ltac:(iaA_keepr; exact H7))
        as (R2 & M2 & MS2 & HM2 & MF2 & FR2 & CF2).
      exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [cbn [fillo]; exact HM2|].
      split; [exact (mfa0_trans v _ _ _ _ MF1 MF2)|].
      split; [intros q Hq; rewrite (FR2 q Hq); exact (FR1 q Hq)|].
      intros a k y Ha1 Ha2 Cy. exact (CF2 a k y Ha1 Ha2 (CF1 a k y Ha1 Ha2 Cy)).
  Qed.
End LL.
End FXG.
