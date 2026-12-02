(*                      (                  ; the     's        rule (b)): 4 Section lemma(s) pinned with `Proof using`, the exact lists Rocq's Suggest Proof Using reported for the current proofs (      round zsug1). *)
(*                       Both-route DECIMAL check (                   rule):                                      (image upper bounds included) over this text: 0 hits, so no 11-15 image / shadow / .got value remains. *)
(*                      (                   ,     , proof text only, no statement line changed): {'DPC': 2}; AMF / SWEEP / DPC carry          's      edits of the placed ASan r2 twin (cleared-context lia first, the old
   tactic as the last alternative; the sweep as do 15 x3 + repeat); SAVED = ia_saved's sweep as do 5 x2 + repeat. *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               3 border Require(s) re-pointed at the twin's D17b/ texts, 24 line(s) changed; nothing else differs *)
(* A2 (             )            (RELEASE work,             's cut                                 ): the BOTH image's
   twin of                   (template         ), a MIDDLE text (no machine step of its own: it composes
   Both/J6A/InflA_Lv2a's four walks, the callees' contracts, InflA_Lv3a.ia_lv3c and InflA_LvR2a.lv_T3A).
   WHAT CHANGES AGAINST THE TEMPLATE (the OLD / NEW rows are in my note for this text):
   - the Requires of bound texts take `.Both.`;
   - NUMBERS: adler32's frame is 176 bytes on the both image (ADLER_FR6A; the template's 160): the window is 8 * 22
     (the template's 8 * 20) and the output's separation reads `CSP - 176`; crc32's frame stays 144 (8 * 18);
   - lv_T2A_adl / lv_T2A_crc: MOVED REGISTERS: &flags = S + 28 is in a3 (x13; the template: t3 = x28); have is in a7
     (x17) and the call saves it in s6 (the template carried left in t4 = x29): `getr R 17 = zw (ir_have r)` with
     the bound `0 <= ir_have r < 2 ^ 31` stands where the template had `getr R 29 = zw (ir_left r)`; FK is in ra
     (`getr R 1 = zw FK`; the template: `getr R 10 = zw FK`); the posts give `getr R' 1 = zw FK` and `getr R' 17 =
     zw (ir_have r)`;
   - REGISTERS THAT BECAME FRAME CELLS: &mode = S + 8 and its shadow address (the template's x1, x30 premises and
     post conjuncts) and left (x29) are gone: InflA_LvR3a.lv_T4A reads the frame cells 480 / 504 and left is LMEMA's
     la_leftc;
   - the frame cells: &check FA + 352 (template 392), put FA + 464, out FA + 424, left FA + 496; the slot area is
     IA_SLOTS.
   lv2_frameA (the list), adler32_run6aF_any (the both AUB21 contract without its adler_canon premise),
   amem_rng_sub, amem_rng_hi, sh_rng_sub are the template's, word for word.
   WHERE THE RULED PREMISES OF MY RE-WALKS ARE DISCHARGED:
   - `HpN : out - left < PUT` (InflA_Lv2a's two call lemmas; UBSan's pointer check; ruled          ): HERE, in both
     lemmas, at the application of ia_lv2_adler / ia_lv2_crc: PUT = P0 + ir_put r (LMEMA's la_putc), the premise
     `ir_out r - ir_left r <= ir_put r` (the template's own) and `0 < P0` (ia_P0, the both context);
   - `have` (InflA_Lv2a's H17 / Hhv, InflA_LvR2a.lv_T3A's x22): handed on: the two lemmas take `getr R 17 = zw
     (ir_have r)` and `0 <= ir_have r < 2 ^ 31` (InflA_LvR6a.lv_preA supplies them from the both LVARSA at pca_leave
     through lv_T1A's frame); x22 = have at the callee's return comes from InflA_Lv2a's call post and the callee's
     kept registers. *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR5a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): inf_leave's check over the relation, the twin of the CALL block of
   J6U/Infl6C.lv_tail: from lv1_A (after the totals) to lv2_K with LMEMA for the model's UPDATE_CHECK (J6U's noupd /
   ckA): the skip walks, or the walk to adler32 / crc32, the callee's contract, ia_lv3c for crc32's extra jump, and
   lv_T3A's stores. The callees enter as Section hypotheses: crc32 by        's AUB21/Ck6aStmtF.crc32_run6aF, adler32
   by adler32_run6aF_any, that contract without its adler_canon premise (inflate's check need not be canonical; note
   adler-canon-1549). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate AdlerModel
  DeflateLz InflAdlerExact InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Check2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Transparent iadler32_upd icrc32_upd crc32_upd UPDATE_CHECK_bytes.

(* client-memory facts by sub-range, without unfolding every amem_rng in a context (each is a disjunction) *)
Lemma amem_rng_sub : forall P L P' L', amem_rng P L -> P <= P' -> 0 <= L' -> P' + L' <= P + L -> amem_rng P' L'.
Proof. intros P L P' L' H H1 H2 H3. unfold amem_rng in *. lia. Qed.
Lemma amem_rng_hi : forall P L, amem_rng P L -> 0 <= P /\ P + L <= 2 ^ 47.
Proof. intros P L H. unfold amem_rng, SHB, HIGHMEM_LO in H. lia. Qed.

(* the both image (A2           ): the registers the check may change, lv1_A -> lv2_K: InflA_Lv2a's call walk
   [1; 10; 11; 12; 13; 14; 19; 22] (its skips [10; 12]), the callee's ck_clob6a, and InflA_Lv3a's
   [1; 10; 11; 12; 13; 17]: every one is in the template's list, which stands. s4 (x20, out - left) is not in it. *)
Definition lv2_frameA : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 22; 28; 29; 30; 31]%bv.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(**        's adler32_run6aF without the adler_canon premise *)
Definition adler32_run6aF_any : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (adler P : Z) (d : list byte) (usp : Z)
         (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= adler < 2 ^ 64 -> 1 <= P -> Z.of_nat (length d) < 2 ^ 32 ->
    HIGHMEM_LO + ADLER_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - ADLER_FR6A) ADLER_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - ADLER_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> stk_shz0 s6a_segs mem usp ADLER_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw adler -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    rng RNG IMG6A_RLO IMG6A_RLEN -> rng RNG (usp - ADLER_FR6A) ADLER_FR6A -> rng RNG P (Z.of_nat (length d)) ->
    (1 <= Z.of_nat (length d) -> rng RNG (shadow_of P) (Z.of_nat (nshz P (Z.of_nat (length d))))) ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_ADLER32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (adler32_z_spec adler P d)
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp ADLER_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp ADLER_FR6A.

Lemma adler32_run6aF_any_of : adler32_run6aF_any -> adler32_run6aF.
Proof using.
  intros H RNG mem regs adler P d usp ra H1 H2 _. exact (H RNG mem regs adler P d usp ra H1 H2).
Qed.

(* the shadow of a sub-range lies in the shadow of the range *)
Lemma sh_rng_sub : forall RNG P L P' L', 0 <= P -> P <= P' -> 0 < L' -> P' + L' <= P + L ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P L)) -> rng RNG (shadow_of P') (Z.of_nat (nshz P' L')).
Proof using.
  intros RNG P L P' L' H0 H1 H2 H3 H. eapply rng_sub; [exact H| |].
  - unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  - unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia.
    rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Section LvR5.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Hypothesis ADLER : adler32_run6aF_any.

  Local Ltac fs Fsl := apply Fsl; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac frw Fr := first [exact Fr | intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].

  (** the check when it is skipped or computed by adler32 (flags = 0) *)
  Lemma lv_T2A_adl : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                            (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r < 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s = 0) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
    (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c) i < 256) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r < 2 ^ 31 ->
    (* the both image (A2           ): a4 = &wrap, a3 = &flags, s4 = a1 = out - left (lv_T1A's post); a7 = have
       (LVARSA); ra = FK comes from LFIXLA and the skip paths keep it; left is read from the frame cell 496 *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 28) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv1a.lv1_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv2a.lv2_K) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r then s else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r))
                       (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r then c else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r)) r) M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q lv2_frameA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ++ [(ZP, 112); (S, 7176)]) M M' /\ (forall x, M x <> None -> M' x <> None).
  Proof using ADLER.
    intros RNG s c r R M C FP HM Hput Hlo Hn Hout Hw Hf0 Hck Hob Hhv G9 G21 G14 G13 G17 G20 G11 G2 G1.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_CShi v C) as CHi.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _ & ShP & _ & _ & _ & _ & _ & Stk).
    pose proof (la_putc _ _ _ HM) as C464. cbn [w_r] in C464.
    pose proof (la_outc _ _ _ HM) as C424. cbn [w_r] in C424.
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r] in C496.
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_wrap _ _ _ _ _ _ _ Sc) as CW4. pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF.
    pose proof (isl_check _ _ _ _ _ _ _ Sc) as CK.
    assert (CW : cell s6a_segs M (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA IA_SLOTS)
      by exact (amem_rng_sub FA (sp - FA) FA IA_SLOTS AmFr ltac:(lia) ltac:(lia) ltac:(lia)).
    assert (C352 : cell s6a_segs M (FA + 352) 8 (S + 40)) by (fs Fsl).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    (* HpN, the both image's one premise new in kind (UBSan's pointer check before the call; ruled          ), is
       discharged HERE: PUT = P0 + ir_put r (la_putc), `ir_out r - ir_left r <= ir_put r` (Hn) and `0 < P0` (ia_P0) *)
    assert (HpN : ir_out r - ir_left r < P0 + ir_put r) by lia.
    (* the walks' common premises, applied once (InflA_Lv2a: the skips take neither have nor HpN) *)
    pose proof (ia_lv2_skipw M R FA S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wrap s) (is_flags s mod 2 ^ 32)
                  (is_check s) RNG G9 G21 G14 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(apply Z.mod_pos_bound; lia) Hck ltac:(lia) AmF Am_S ZS CW (la_map_S _ _ _ HM) Rf Rs Rsh) as Lw.
    pose proof (ia_lv2_skipo M R FA S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wrap s) (is_flags s mod 2 ^ 32)
                  (is_check s) RNG G9 G21 G14 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(apply Z.mod_pos_bound; lia) Hck ltac:(lia) AmF Am_S ZS CW C424 C496 (la_map_S _ _ _ HM) Rf Rs
                  Rsh)
      as Lo.
    pose proof (ia_lv2_adler M R FA S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wrap s) (is_flags s mod 2 ^ 32)
                  (is_check s) (ir_have r) RNG G9 G21 G14 G13 G17 G20 G11 ltac:(lia) ltac:(lia) ltac:(lia) HpN
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply Z.mod_pos_bound; lia) Hck Hhv ltac:(lia) AmF Am_S ZS CW
                  CF32 CK C352 C464 C424 C496 (la_map_S _ _ _ HM) Rf Rs Rsh) as La.
    destruct (Z.eqb_spec (Z.land (is_wrap s) 4) 0) as [W0|W4].
    - (* wrap & 4 = 0: no check *)
      assert (NU : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r = true)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd; rewrite (proj2 (Z.eqb_eq _ _) W0); apply orb_true_r).
      rewrite NU. destruct (Lw W0) as (R' & MS & Fr).
      exists R', M. split; [exact MS|]. split; [exact HM|].
      split; [rewrite (Fr 1%bv eq_refl); exact G1|]. split; [rewrite (Fr 17%bv eq_refl); exact G17|].
      split; [frw Fr|].
      split; [apply agree_out_refl | intros x Hx; exact Hx].
    - destruct (Z.eqb_spec (ir_out r) (ir_left r)) as [OL|OL].
      + (* out = left: no check *)
        assert (NU : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r = true).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd. rewrite (proj2 (Z.eqb_eq (ir_out r - ir_left r) 0) ltac:(lia)). reflexivity. }
        rewrite NU. destruct (Lo W4 OL) as (R' & MS & Fr).
        exists R', M. split; [exact MS|]. split; [exact HM|].
        split; [rewrite (Fr 1%bv eq_refl); exact G1|]. split; [rewrite (Fr 17%bv eq_refl); exact G17|].
        split; [frw Fr|].
        split; [apply agree_out_refl | intros x Hx; exact Hx].
      + (* adler32 over the output's last out - left bytes *)
        assert (NU : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r = false).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd. rewrite (proj2 (Z.eqb_neq (ir_out r - ir_left r) 0) ltac:(lia)).
          rewrite (proj2 (Z.eqb_neq _ _) W4). reflexivity. }
        rewrite NU.
        destruct (La W4 OL ltac:(rewrite (Hf0 NU); reflexivity)) as (R1 & MS1 & B1 & B10 & B11 & B12 & B22 & B19 & Fr1).
        remember (ir_out r - ir_left r) as n eqn:En.
        remember (ir_put r - n) as so eqn:Eso.
        set (d := InflMem.cbytes (arr_get (ic_outbuf c)) so (Z.to_nat n)).
        assert (Hlen : length d = Z.to_nat n) by (apply InflMem.cbytes_length).
        pose proof (la_out _ _ _ HM) as Mout. cbn [w_r w_c] in Mout.
        assert (Hrdn : rdn s6a_segs M (zw (P0 + so)) (length d) = Some d).
        { rewrite Hlen. apply (InflMem.cells_rdn_bytes s6a_segs M P0 (ir_put r) _ so (Z.to_nat n) Mout); lia. }
        assert (Hn0 : 0 < n) by lia.
        assert (HnL : Z.of_nat (length d) = n) by (rewrite Hlen; lia).
        assert (HNO : 0 < NO) by lia. pose proof (fa_out v RNG FP HNO) as RO.
        pose proof (fa_sh v RNG FP P0 NO (or_intror (or_intror (or_introl (conj eq_refl HNO))))) as ROs.
        pose proof (ia_d_sP v C) as DPC.
        (* the both image: adler32's frame is 176 bytes (ADLER_FR6A; the template's 160): the window is 8 * 22 *)
        assert (DPS : P0 + so + n <= CSP - 176 \/ CSP <= P0 + so).
        { destruct (Z_le_gt_dec (P0 + so + n) (CSP - 176)) as [L|L]; [left; exact L | right].
          destruct (Z_le_gt_dec CSP (P0 + so)) as [L'|L']; [exact L'|exfalso].
          destruct (DPC (Z.max (P0 + so) (CSP - 176)) ltac:(first [ (clear - L L'; lia) | lia ])) as (N1 & _). unfold IA_CSTK in N1. first [ (clear - L L' N1; lia) | lia ]. }
        destruct (ADLER RNG M R1 (is_check s) (P0 + so) d CSP (zw lv2_RA) Hrdn Hck ltac:(lia) ltac:(rewrite HnL; lia)
                    ltac:(unfold ADLER_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                    ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold ADLER_FR6A, IA_CSTK in *; lia)
                    ltac:(rewrite HnL; exact (amem_rng_sub P0 NO (P0 + so) n (Am_P HNO) ltac:(lia) ltac:(lia) ltac:(lia))) ltac:(rewrite HnL; unfold ADLER_FR6A; exact DPS)
                    (la_inv _ _ _ HM) (proj1 (la_rt _ _ _ HM))
                    ltac:(unfold ADLER_FR6A; exact (proj2 (stkk_split M CSP 22 Hm8 H16 ltac:(lia) Stk)))
                    ltac:(intros _; rewrite HnL; exact (shz_sub M P0 NO (P0 + so) n ltac:(lia) ltac:(lia) Hn0
                                                   ltac:(lia) ltac:(pose proof (amem_rng_hi P0 NO (Am_P HNO)); lia) (ShP ltac:(lia))))
                    ltac:(apply ret_ok_even; reflexivity) B1
                    ltac:(change (reg_get R1 2) with (getr R1 2); rewrite (Fr1 2%bv eq_refl); exact G2) B10
                    ltac:(change (reg_get R1 11) with (getr R1 11); rewrite B11; f_equal; lia)
                    ltac:(change (reg_get R1 12) with (getr R1 12); rewrite B12, HnL; reflexivity)
                    Rimg ltac:(eapply rng_sub; [exact Rcs | unfold ADLER_FR6A, IA_CSTK in *; lia
                                               | unfold ADLER_FR6A, IA_CSTK in *; lia])
                    ltac:(rewrite HnL; eapply rng_sub; [exact RO | lia | lia])
                    ltac:(intros _; rewrite HnL; exact (sh_rng_sub RNG P0 NO (P0 + so) n ltac:(lia) ltac:(lia) Hn0
                                                          ltac:(lia) ROs)))
          as (R2 & M2 & MS2 & A10 & A2 & Fr2 & AG2 & GR2 & INV2 & STK2).
        assert (EA : adler32_z_spec (is_check s) (P0 + so) d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r).
        { rewrite <- (iadler32_upd_spec (is_check s) (P0 + so) d) by lia.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA, UPDATE_CHECK_bytes. rewrite (Hf0 NU). cbn [Z.eqb negb].
          f_equal. unfold d.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Check2.bZ_cbytes (ic_outbuf c) so (Z.to_nat n)) as HbZ. rewrite Z2Nat.id in HbZ by lia.
          rewrite Eso, En in HbZ. rewrite Eso, En. apply HbZ. intros i Hi. apply Hob. lia. }
        assert (HA : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r < 2 ^ 64).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA, UPDATE_CHECK_bytes. rewrite (Hf0 NU). cbn [Z.eqb negb]. apply iadler32_upd_range. }
        rewrite EA in A10.
        assert (HM2 : LMEMA v (mkW s c r) M2).
        { apply (lmemA_stk v (mkW s c r) M M2 22 C HM ltac:(lia) AG2 GR2 INV2 STK2). cbn [w_r]. lia. }
        (* InflA_LvR2a.lv_T3A: s3 (x19) = &check and s6 (x22) = have are kept by the callee (neither is in
           ck_clob6a) *)
        destruct (lv_T3A v RNG s c r R2 M2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r) C FP HM2 Hput HA Hhv
                    ltac:(rewrite (Fr2 9%bv eq_refl), (Fr1 9%bv eq_refl); exact G9)
                    ltac:(rewrite (Fr2 21%bv eq_refl), (Fr1 21%bv eq_refl); exact G21) A10
                    ltac:(rewrite (Fr2 19%bv eq_refl); exact B19) ltac:(rewrite (Fr2 22%bv eq_refl); exact B22))
          as (R3 & MS3 & HM3 & D1 & D17 & D11 & Fr3).
        exists R3, (lv_memK M2 ZP S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r)).
        split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
        split; [exact HM3|]. split; [exact D1|]. split; [exact D17|].
        split.
        { intros q Hq. rewrite (Fr3 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
          rewrite (Fr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
          apply Fr1. eapply reg_in_sub; [| exact Hq]; reflexivity. }
        split.
        { apply (agree_out_trans _ M M2).
          - apply (agree_out_weaken _ _ _ _ AG2). intros x Hx.
            pose proof (stkk_out_sub CSP 22 x Hm8 H16 ltac:(lia) Hx) as H'. unfold IA_CSTK.
            unfold stk_out in H' |- *. cbn [app in_franges] in H' |- *.
            destruct H' as [H'|[H'|[]]]; [left; exact H' | right; left; exact H'].
          - unfold lv_memK.
            repeat (apply agree_out_wbytes;
                    [| lia | rewrite length_Z_to_le_bytes'; cbn; lia
                     | rewrite length_Z_to_le_bytes'; intros y Hy; unfold stk_out; cbn [app in_franges]; cbn in Hy;
                       lia]).
            apply agree_out_refl. }
        intros x Hx. unfold lv_memK. apply wbytes_grows, wbytes_grows, GR2, Hx.
  Qed.

  Hypothesis CRC : crc32_run6aF.

  (** the check computed by crc32 (flags <> 0, a gzip stream) *)
  Lemma lv_T2A_crc : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                            (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r < 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s <> 0 -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
    Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 4 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c) i < 256) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r < 2 ^ 31 ->
    (* the both image (A2           ): a3 = &flags, a7 = have, as lv_T2A_adl *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 28) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv1a.lv1_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv2a.lv2_K) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r)) r) M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q lv2_frameA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ++ [(ZP, 112); (S, 7176)]) M M' /\ (forall x, M x <> None -> M' x <> None).
  Proof using CRC.
    intros RNG s c r R M C FP HM TABS Hput Hlo Hn Hout Hw Hfn Hfr Hck W4 OL Hob Hhv G9 G21 G14 G13 G17 G20 G11 G2.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_CShi v C) as CHi.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _ & ShP & _ & _ & _ & _ & _ & Stk).
    pose proof (la_putc _ _ _ HM) as C464. cbn [w_r] in C464.
    pose proof (la_outc _ _ _ HM) as C424. cbn [w_r] in C424.
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r] in C496.
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_wrap _ _ _ _ _ _ _ Sc) as CW4. pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF.
    pose proof (isl_check _ _ _ _ _ _ _ Sc) as CK.
    assert (CW : cell s6a_segs M (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA IA_SLOTS)
      by exact (amem_rng_sub FA (sp - FA) FA IA_SLOTS AmFr ltac:(lia) ltac:(lia) ltac:(lia)).
    assert (C352 : cell s6a_segs M (FA + 352) 8 (S + 40)) by (fs Fsl).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    assert (Hf32 : is_flags s mod 2 ^ 32 <> 0) by (Z.div_mod_to_equations; lia).
    (* HpN (UBSan's pointer check before the call; ruled          ) is discharged HERE, as in lv_T2A_adl: PUT = P0 +
       ir_put r (la_putc), `ir_out r - ir_left r <= ir_put r` (Hn) and `0 < P0` (ia_P0) *)
    assert (HpN : ir_out r - ir_left r < P0 + ir_put r) by lia.
    destruct (ia_lv2_crc M R FA S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wrap s) (is_flags s mod 2 ^ 32)
                (is_check s) (ir_have r) RNG G9 G21 G14 G13 G17 G20 G11 ltac:(lia) ltac:(lia) ltac:(lia) HpN
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply Z.mod_pos_bound; lia) Hck Hhv ltac:(lia) AmF Am_S ZS CW
                CF32 CK C352 C464 C424 C496 (la_map_S _ _ _ HM) Rf Rs Rsh W4 OL Hf32)
      as (R1 & MS1 & B1 & B10 & B11 & B12 & B22 & B19 & Fr1).
    remember (ir_out r - ir_left r) as n eqn:En.
    remember (ir_put r - n) as so eqn:Eso.
    set (d := InflMem.cbytes (arr_get (ic_outbuf c)) so (Z.to_nat n)).
    assert (Hlen : length d = Z.to_nat n) by (apply InflMem.cbytes_length).
    pose proof (la_out _ _ _ HM) as Mout. cbn [w_r w_c] in Mout.
    assert (Hrdn : rdn s6a_segs M (zw (P0 + so)) (length d) = Some d).
    { rewrite Hlen. apply (InflMem.cells_rdn_bytes s6a_segs M P0 (ir_put r) _ so (Z.to_nat n) Mout); lia. }
    assert (Hn0 : 0 < n) by lia.
    assert (HnL : Z.of_nat (length d) = n) by (rewrite Hlen; lia).
    assert (HNO : 0 < NO) by lia. pose proof (fa_out v RNG FP HNO) as RO.
    pose proof (fa_sh v RNG FP P0 NO (or_intror (or_intror (or_introl (conj eq_refl HNO))))) as ROs.
    (* the image's shadow, without letting conversion build Z.to_nat        in unary *)
    assert (RIs : rng RNG IMGSH6A_RLO IMGSH6A_RLEN).
    { pose proof (fa_shimg v RNG FP) as K. unfold nshz in K. rewrite Z2Nat.id in K by (compute; discriminate).
      unfold shadow_of, SHB in K. unfold IMGSH6A_RLO, IMGSH6A_RLEN. exact K. }
    pose proof (ia_d_sP v C) as DPC.
    assert (DPS : P0 + so + n <= CSP - 144 \/ CSP <= P0 + so).
    { destruct (Z_le_gt_dec (P0 + so + n) (CSP - 144)) as [L|L]; [left; exact L | right].
      destruct (Z_le_gt_dec CSP (P0 + so)) as [L'|L']; [exact L'|exfalso].
      destruct (DPC (Z.max (P0 + so) (CSP - 144)) ltac:(first [ (clear - L L'; lia) | lia ])) as (N1 & _). unfold IA_CSTK in N1. first [ (clear - L L' N1; lia) | lia ]. }
    destruct (CRC RNG M R1 (is_check s) (P0 + so) d CSP (zw lv2_RC) Hrdn Hck ltac:(lia) ltac:(rewrite HnL; lia)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold CRC_FR6A, IA_CSTK in *; lia)
                ltac:(rewrite HnL; exact (amem_rng_sub P0 NO (P0 + so) n (Am_P HNO) ltac:(lia) ltac:(lia) ltac:(lia)))
                ltac:(rewrite HnL; unfold CRC_FR6A; exact DPS)
                (la_inv _ _ _ HM) (proj1 (la_rt _ _ _ HM)) TABS
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M CSP 18 Hm8 H16 ltac:(lia) Stk)))
                ltac:(intros _; rewrite HnL; exact (shz_sub M P0 NO (P0 + so) n ltac:(lia) ltac:(lia) Hn0
                                               ltac:(lia) ltac:(pose proof (amem_rng_hi P0 NO (Am_P HNO)); lia)
                                               (ShP ltac:(lia))))
                ltac:(apply ret_ok_even; reflexivity) B1
                ltac:(change (reg_get R1 2) with (getr R1 2); rewrite (Fr1 2%bv eq_refl); exact G2) B10
                ltac:(change (reg_get R1 11) with (getr R1 11); rewrite B11; f_equal; lia)
                ltac:(change (reg_get R1 12) with (getr R1 12); rewrite B12, HnL; reflexivity)
                Rimg RIs
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia | unfold CRC_FR6A, IA_CSTK in *; lia])
                ltac:(rewrite HnL; eapply rng_sub; [exact RO | lia | lia])
                ltac:(intros _; rewrite HnL; exact (sh_rng_sub RNG P0 NO (P0 + so) n ltac:(lia) ltac:(lia) Hn0
                                                      ltac:(lia) ROs)))
      as (R2 & M2 & MS2 & A10 & A2 & Fr2 & AG2 & GR2 & INV2 & STK2).
    assert (EA : crc32_upd (is_check s) (map (fun b : byte => bv_unsigned b) d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA, UPDATE_CHECK_bytes. rewrite (proj2 (Z.eqb_neq _ _) Hfn). cbn [negb].
      unfold crc32_upd, icrc32_upd. f_equal. unfold d.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Check2.bZ_cbytes (ic_outbuf c) so (Z.to_nat n)) as HbZ. rewrite Z2Nat.id in HbZ by lia.
      rewrite Eso, En in HbZ. rewrite Eso, En. exact (HbZ ltac:(intros i Hi; apply Hob; lia)). }
    assert (HA : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r < 2 ^ 64).
    { rewrite <- EA.
      assert (Hbm : Forall (fun b => 0 <= b < 256) (map (fun b : byte => bv_unsigned b) d)).
      { apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
        pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry.
        exact Ry. }
      pose proof (icrc32_upd_range (is_check s) _ Hbm) as K. unfold icrc32_upd in K. unfold crc32_upd. lia. }
    rewrite EA in A10.
    assert (HM2 : LMEMA v (mkW s c r) M2).
    { apply (lmemA_stk v (mkW s c r) M M2 18 C HM ltac:(lia) AG2 GR2 INV2 STK2). cbn [w_r]. lia. }
    destruct (ia_lv3c R2 M2 RNG) as (R2' & MS2' & Fr2').
    destruct (lv_T3A v RNG s c r R2' M2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r) C FP HM2 Hput HA Hhv
                ltac:(rewrite (Fr2' 9%bv), (Fr2 9%bv eq_refl), (Fr1 9%bv eq_refl); exact G9)
                ltac:(rewrite (Fr2' 21%bv), (Fr2 21%bv eq_refl), (Fr1 21%bv eq_refl); exact G21)
                ltac:(rewrite (Fr2' 10%bv); exact A10)
                ltac:(rewrite (Fr2' 19%bv), (Fr2 19%bv eq_refl); exact B19)
                ltac:(rewrite (Fr2' 22%bv), (Fr2 22%bv eq_refl); exact B22))
      as (R3 & MS3 & HM3 & D1 & D17 & D11 & Fr3).
    exists R3, (lv_memK M2 ZP S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r)).
    split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2|];
            eapply mstepsF_trans; [exact MS2' | exact MS3]|].
    split; [exact HM3|]. split; [exact D1|]. split; [exact D17|].
    split.
    { intros q Hq. rewrite (Fr3 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      rewrite (Fr2' q). rewrite (Fr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      apply Fr1. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    split.
    { apply (agree_out_trans _ M M2).
      - apply (agree_out_weaken _ _ _ _ AG2). intros x Hx.
        pose proof (stkk_out_sub CSP 18 x Hm8 H16 ltac:(lia) Hx) as H'. unfold IA_CSTK.
        unfold stk_out in H' |- *. cbn [app in_franges] in H' |- *.
        destruct H' as [H'|[H'|[]]]; [left; exact H' | right; left; exact H'].
      - unfold lv_memK.
        repeat (apply agree_out_wbytes;
                [| lia | rewrite length_Z_to_le_bytes'; cbn; lia
                 | rewrite length_Z_to_le_bytes'; intros y Hy; unfold stk_out; cbn [app in_franges]; cbn in Hy;
                   lia]).
        apply agree_out_refl. }
    intros x Hx. unfold lv_memK. apply wbytes_grows, wbytes_grows, GR2, Hx.
  Qed.
End LvR5.

End FXG.
