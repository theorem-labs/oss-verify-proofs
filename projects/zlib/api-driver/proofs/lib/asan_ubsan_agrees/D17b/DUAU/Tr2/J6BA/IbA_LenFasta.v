(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 4 border Require(s) re-pointed at the twin's D17b/ texts, 10 line(s) changed; nothing else differs *)
(* b1 (                ), seat of             ,             the both twin (ASan + UBSan) of                      no
   machine step of its own (the legs are       's laid walks IbA_LenFast2aW.lf_pre_a, through my IbA_LenFast7a, and
   IbA_LenFast3a.lf_post; the call is the contract IfBkSpec6a.inflate_fast_bk_spec6a, a Section hypothesis). What
   the both image changes:
   - len_fast_armA is RE-STATED in its entry premises: the third one is the five-part conjunction of LEN's entry
     on both (x27 = (S + 108) >> 3, x19 = (S + 120) >> 3, x12 = (S + 136) >> 3, x17 = NF + 32, x28 = 2:       's
     laid IbArmL6a.ib_arm_postL and its len_fast_case_stmtA) where the template has x20 = (S + 108) >> 3 and
     x26 = in(); only x17 is used (my lf_pre_anyA); left's frame cell is FA + 376;
   - the conclusions' last conjunct (lf_post_partA, lf_call_postA) is left's cell at FA + 376 (b3's ib_arm_post);
   - lf_call_postA: inflate_fast's frame is CSP - 272 (B l.126821; my IfBkSpec6a);
   - in lf_post_partA's proof: the both leg after the call (lf_post, B l.124010 .. l.124042) makes THREE stores:
     put to its frame cell FA + 328 (IBMEM's bm_put; my IbA_LenFast6a.ibmem_lenfastA asks the cell with its
     value), next, left to FA + 376; it reads the frame cells 160, 472, 248, 304, 256, 152, 168 (b3's ib_fslots);
     its post gives x17, x28, have x24, hold x25, bits x21; the frame below the saves is 504 bytes.
   Comments below are the ASan text's and may name ASan numbers. *)
(* ZIB_A, arm group LEN (g-residue,           ,           (b)): LEN's fast path on the dsl ASan image, proved
   against the statement of inflate_fast's back-mode contract (IfBkSpec6a.inflate_fast_bk_spec6a, a Section
   hypothesis: its proof is        's,           (c)). The twin of                   
   - lf_post_partA: from inflate_fast's return to the dispatch over the call's result X (IbA_LenFast3a.lf_post), with
     IBMEM for back_fast's state (IbA_LenFast6a.ibmem_lenfastA);
   - lf_call_postA: the call (the contract at frame CSP - 240, IbA_LenFast5a.lf_pre_bkA's precondition and
     IbA_LenFast7a.lf_ashA's ASan premises), then lf_post_partA;
   - len_fast_armA: LEN's arm when have >= 6 and left >= 258, from the stores before the call
     (IbA_LenFast7a.lf_pre_anyA). The model is P's (J6BP/IbA_LenFast1p, IbA_LenFastp's inflate_fast_bk_keep). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require IfSpeca.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout IbFastShift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenFast1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IfBkRunp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbA_LenFast3p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbA_LenFastp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfBkSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast7a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* lia with the hidden layout disjunctions (IbA_LenFast2a.lhd) shown one or two at a time *)
Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
(* a cell through stores elsewhere, or the last store's own *)
Local Ltac cw :=
  first [ assumption
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; [lia | lia]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [cw | lia_hd | lia_hd | lia_hd | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia_hd
                                  | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia_hd] ].
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.ib_fslot _ _); [exact Hfr | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac kept := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpeca.if_kept; cbn [In]; repeat (first [left; reflexivity | right]).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Arm.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).

  (** ** From inflate_fast's return to the dispatch, over the call's result X *)
  Lemma lf_post_partA : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R2 : bvmap 5 word) (M M2 : word -> option byte) (u : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.isu) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast7a.lf_factsA v b ->
    0 <= I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) /\ I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_unshift (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) X) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X) <= WN ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s X) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s X) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s X) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s X) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s X) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s X) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s X) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s X) < 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast6a.lfw_FA v) M M2 -> (forall x : word, M x <> None -> M2 x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 W 1 1 WN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 ZP 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (ZP + 8) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (ZP + 24) 8 (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (ZP + 32) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c X)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfwLayout.isl_scalars_w OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX M2 S W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.sfill (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s X) u) ->
    (exists ma, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (ZP + 48) 8 ma) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.LFREGS ZP S R2 ->
    exists R3 M3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_A) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) I0 M3
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) R3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) R3
      (* both: the leg's last store, left to its frame cell *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M3 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))).
  Proof using C FP.
    intros b I0 R2 M M2 u X HM LF Hnx63 Hhv31 EB Ehv' Elf' Hout' Pnin Pnout El Ew Ec Ewn Es Ph Pb
      HA12 HG12 Pout Q0 Q8 Q24 Q32 Pisl Pmsg HF2 HL2.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    (* the layout, each disjunction hidden from lia *)
    assert (DSF : lhd (S + 7176 <= FA \/ FA + 504 <= S)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : lhd (ZP + 112 <= FA \/ FA + 504 <= ZP)).
    { unfold lhd. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DWF : lhd (W + WN <= FA \/ FA + 504 <= W)).
    { unfold lhd. assert (P : forall x, W <= x < W + WN -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sW v C x Hx))) as H. lia. }
      pose proof (ptw_iv W WN FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DNZ : lhd (NF + 40 <= ZP \/ ZP + 112 <= NF + 32)).
    { unfold lhd. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv ZP 112 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNS : lhd (NF + 40 <= S \/ S + 7176 <= NF + 32)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNW : lhd (NF + 40 <= W \/ W + WN <= NF + 32)).
    { unfold lhd. assert (P : forall x, W <= x < W + WN -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sW v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv W WN NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DSc : lhd (S + 7176 <= CSP - 16384 \/ CSP <= S)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sS v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv S 7176 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNF : lhd (NF + 40 <= FA \/ FA + 504 <= NF + 32))
      by (pose proof (bx_d_fN v C) as H; unfold IB_NFR in H; unfold lhd; lia).
    assert (DfC : lhd (CSP <= FA \/ bc_sp v <= CSP - 16384))
      by (pose proof (bx_d_fC v C) as H; unfold IB_CSTK in H; exact H).
    assert (DZS : lhd (ZP + 112 <= S \/ S + 7176 <= ZP)) by exact (bx_d_ZS v C).
    assert (DSW : lhd (S + 7176 <= W \/ W + WN <= S)) by exact (bx_d_SW v C).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof HF2 as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    (* the scalars inflate_fast leaves *)
    pose proof (islw_hold s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qh.
    pose proof (islw_bits s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qb.
    pose proof (islw_mode s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qmd.
    pose proof (islw_last s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qlast.
    pose proof (islw_wsize s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qws.
    pose proof (islw_whave s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qwh.
    pose proof (islw_window s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qwp.
    pose proof (islw_lencode s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qlc.
    pose proof (islw_distcode s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qdc.
    pose proof (islw_lenbits s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qlb.
    pose proof (islw_distbits s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qdb.
    cbn [sfill is_hold is_bits is_mode is_last is_wsize is_whave is_lencode is_distcode is_lenbits is_distbits]
      in Qh, Qb, Qmd, Qlast, Qws, Qwh, Qlc, Qdc, Qlb, Qdb.
    assert (Hh8 : 2 ^ is_bits (w_s X) <= 2 ^ 8) by (clear - Pb; apply Z.pow_le_mono_r; lia).
    (* what the writes miss *)
    (* both: lfw_FA's frame zones are put's cell FA + 328 and left's cell FA + 376 *)
    assert (DjF : forall o, 0 <= o -> o + 8 <= 328 \/ (336 <= o /\ o + 8 <= 376) \/ 384 <= o -> o + 8 <= 504 ->
                  disj_franges (lfw_FA v) (FA + o) 8).
    { intros o O1 O2 O3 x Hx Hin. cbn [in_franges lfw_FA] in Hin.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]; lia_hd. }
    assert (DjS : forall a n, S <= a -> a + n <= S + 7176 ->
                  (a + n <= S + 8 \/ (S + 12 <= a /\ a + n <= S + 76) \/ (S + 80 <= a /\ a + n <= S + 96)
                   \/ S + 108 <= a) -> disj_franges (lfw_FA v) a n).
    { intros a n J1 J2 J3 x Hx Hin. cbn [in_franges lfw_FA] in Hin.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]; lia_hd. }
    assert (DSHW : forall P L, amem_rng P L -> 0 < L -> disj_franges (lfw_FA v) (shadow_of P) (Z.of_nat (nshz P L))).
    { intros P L HP HL x Hx Hin. cbn [in_franges lfw_FA] in Hin.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]].
      - exact (no_shadow_in (CSP - 16384) 16384 P L x Am_C HP HL ltac:(lia) Hx).
      - exact (no_shadow_in ZP 112 P L x Am_Z HP HL ltac:(lia) Hx).
      - exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx).
      - exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx).
      - exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx).
      - exact (no_shadow_in W WN P L x Am_W HP HL ltac:(lia) Hx).
      - exact (no_shadow_in FA (bc_sp v - FA) P L x Am_F HP HL ltac:(lia) Hx).
      - exact (no_shadow_in FA (bc_sp v - FA) P L x Am_F HP HL ltac:(lia) Hx).
      - exact (no_shadow_in NF 64 P L x Am_N HP HL ltac:(lia) Hx). }
    assert (T12 : forall a (w0 : nat) v0, cell s6a_segs M a w0 v0 -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                  disj_franges (lfw_FA v) a (Z.of_nat w0) -> cell s6a_segs M2 a w0 v0).
    { intros a w0 v0 H Ha Haw Hd. exact (cell_agree_out s6a_segs _ _ _ a w0 v0 HA12 Hd Ha Haw H). }
    (* the leg's inputs in M2 *)
    (* both: lf_post's frame cells (b3's ib_fslots): &next_out 160, the address of next 472, next_in's shadow
       address 248, strm 304, &avail_in 256, &hold 152, &bits 168 *)
    assert (C160 : cell s6a_segs M2 (FA + 160) 8 (ZP + 24)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C472 : cell s6a_segs M2 (FA + 472) 8 (NF + 32)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C248 : cell s6a_segs M2 (FA + 248) 8 (shadow_of ZP)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C304 : cell s6a_segs M2 (FA + 304) 8 ZP) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C256 : cell s6a_segs M2 (FA + 256) 8 (ZP + 8)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C152 : cell s6a_segs M2 (FA + 152) 8 (S + 96)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C168 : cell s6a_segs M2 (FA + 168) 8 (S + 104)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    pose proof (shz0_agree s6a_segs (lfw_FA v) M M2 ZP 112 HA12 (DSHW ZP 112 Am_Z ltac:(lia)) ZZ) as ZZ2.
    pose proof (shz0_agree s6a_segs (lfw_FA v) M M2 S 7176 HA12 (DSHW S 7176 Am_S ltac:(lia)) ZS) as ZS2.
    assert (WF328 : forall x : word, FA + 328 <= bv_unsigned x < FA + 336 -> M2 x <> None)
      by (intros x Hx; apply HG12, (bm_map_f _ _ _ _ HM); lia).
    assert (WF376 : forall x : word, FA + 376 <= bv_unsigned x < FA + 384 -> M2 x <> None)
      by (intros x Hx; apply HG12, (bm_map_f _ _ _ _ HM); lia).
    assert (WNx : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M2 x <> None)
      by (intros x Hx; apply HG12, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
    destruct (lf_post RNG M2 R2 FA NF ZP S (W + ic_next_out (w_c X))
                (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) (ic_avail_out (w_c X)) (ic_avail_in (w_c X))
                (is_hold (w_s X)) (is_bits (w_s X))
                F9 F23 HL2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia)
                DZF DSF DNZ DNS DNF AmF Am_Z Am_S Am_N ZZ2 ZS2 C160 C472 C248 C304 C256 C152 C168
                Q24 Q0 Q32 Q8 Qh Qb WNx WF328 WF376
                (fp_frame472 v RNG FP C) (fp_ZP v RNG FP) (fp_S v RNG FP) (fp_shZP v RNG FP C) (fp_shS v RNG FP C)
                (fp_nfslot v RNG FP))
      as (R3 & Hms3 & R3_17 & R3_28 & R3_24 & R3_25 & R3_21 & R3f).
    set (M3 := wbytes (wbytes (wbytes M2 (zw (FA + 328)) (Z_to_le_bytes 8 (W + ic_next_out (w_c X))))
                              (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X))))
                      (zw (FA + 376)) (Z_to_le_bytes 8 (ic_avail_out (w_c X)))) in *.
    set (w' := lf_back (lf_unshift (lf_c (b_w b)) X)) in *.
    (* the three stores after the call: put's frame cell, next's slot, left's frame cell *)
    assert (HA23 : agree_out [(FA + 328, 8); (NF + 32, 8); (FA + 376, 8)] M2 M3).
    { unfold M3.
      apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_refl | lia | | ]
                                                       | lia | | ] | lia | |].
      all: try (rewrite length_Z_to_le_bytes; lia).
      all: intros x Hx; rewrite length_Z_to_le_bytes in Hx; cbn [in_franges]; lia. }
    assert (HA3 : agree_out (lfw_FA v) M M3).
    { unfold M3.
      apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_wbytes; [exact HA12 | lia | | ]
                                                       | lia | | ] | lia | |].
      all: try (rewrite length_Z_to_le_bytes; lia).
      all: intros x Hx; rewrite length_Z_to_le_bytes in Hx; cbn [in_franges lfw_FA]; lia. }
    assert (HG3 : forall x : word, M x <> None -> M3 x <> None)
      by (intros x Hx; unfold M3; repeat apply wbytes_grows; exact (HG12 x Hx)).
    (* the state block and the window, for back_fast's state *)
    pose proof (ibarrs_agree v (lfw_FA v) (w_s (b_w b)) M M2 ltac:(lia) ltac:(lia) HA12
                  ltac:(apply DjS; lia) ltac:(apply DjS; lia) (bm_arrs _ _ _ _ HM)) as Arr2.
    assert (Arr2' : ibarrs v (w_s w') M2)
      by (apply (ibarrs_same v (w_s (b_w b))); [exact El | exact Ew | exact Ec | exact Ewn | exact Es | exact Arr2]).
    assert (SF2 : ib_sfields v (w_s w') M2).
    { unfold ib_sfields.
      split; [exact Qmd|]. split; [exact Qlast|]. split; [exact Qws|]. split; [exact Qwh|]. split; [exact Qwp|].
      split; [exact Pout|].
      split; [|exact Arr2'].
      intros _. rewrite !ib_codeptr_addrA.
      split; [exact Qlc|]. split; [exact Qdc|]. split; [exact Qlb|]. split; [exact Qdb|].
      intros o _. destruct Arr2' as (_ & _ & _ & _ & _ & Cc & _). exact Cc. }
    assert (SF3 : ib_sfields v (w_s w') M3).
    { apply (sf_agree v (w_s w') M2 M3 [(FA + 328, 8); (NF + 32, 8); (FA + 376, 8)] C SF2 HA23).
      intros a n Ha x Hx Hin. cbn [in_franges] in Hin.
      destruct Ha as [Ha|Ha]; destruct Hin as [H|[H|[H|[]]]]; lia_hd. }
    exists R3, M3. split; [exact Hms3|].
    rewrite EB.
    split.
    { split; [exact HG3|]. intros x X1 X2 X3 X4 X5 X6 X7 X8. apply HA3. intros Hin. cbn [in_franges lfw_FA] in Hin.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]];
        [apply X3 | apply X6 | apply X5 | apply X5 | apply X5 | apply X8 | apply X1 | apply X1 | apply X2];
        clear - H Fa1 Fa2; try unfold IB_CSTK; lia. }
    split.
    { apply (ibmem_lenfastA v C b I0 M M3 w' HM HA3 HG3 SF3).
      - change (ir_put (w_r w')) with (ic_next_out (w_c X)). unfold M3. cw.
      - change (ir_next (w_r w')) with (ic_next_in (w_c X) + ir_next (w_r (b_w b))).
        replace (I0 + (ic_next_in (w_c X) + ir_next (w_r (b_w b))))
          with (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) by lia.
        unfold M3. cw.
      - destruct Pmsg as (ma & Cm). exists ma. unfold M3. cw.
      - reflexivity.
      - change (ir_next (w_r w')) with (ic_next_in (w_c X) + ir_next (w_r (b_w b))). lia.
      - change (ir_have (w_r w')) with (ic_avail_in (w_c X)). lia.
      - change (ir_next (w_r w')) with (ic_next_in (w_c X) + ir_next (w_r (b_w b))).
        change (ir_have (w_r w')) with (ic_avail_in (w_c X)). lia. }
    split.
    { split; [|split].
      - unfold IBFIX. rewrite !R3f by reflexivity. exact HF2.
      - exact R3_17.
      - exact R3_28. }
    split.
    { unfold IBVARS. cbv zeta. split; [rewrite R3_25; reflexivity|]. split; [rewrite R3_21; reflexivity|].
      rewrite R3_24; reflexivity. }
    change (ir_left (w_r w')) with (ic_avail_out (w_c X)). unfold M3. apply cell_write_same; lia.
  Qed.

  Hypothesis IFB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfBkSpec6a.inflate_fast_bk_spec6a RNG.

  (** ** From inflate_fast's entry to the dispatch *)
  Lemma lf_call_postA : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R1 : bvmap 5 word) (M M1 : word -> option byte) (u : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.isu),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast7a.lf_factsA v b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    0 <= I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) /\ I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 258 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfBkSpec6a.iff_pre_bkA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_LO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_HI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi M1 (CSP - 272) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_A)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.sfill (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) u) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IbFastShift.ib_normc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ZP S (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast5a.lf_FA v) M M1 -> (forall x : word, M x <> None -> M1 x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.LFREGS ZP S R1 ->
    exists R3 M3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) I0 M3
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) R3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) R3
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M3 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))).
  Proof using C FP IFB.
    intros b I0 R1 M M1 u HM LF Hout Hnx63 Hhv31 Hhv Hlf B HA1 HG1 HF1 R1a R1b R1d HL1.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.lf_s_proj (b_w b)) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13
                                                     & P14 & P15).
    destruct (lf_ashA v C RNG FP b I0 M M1 HM ltac:(lia) HA1)
      as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19
          & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27 & A28).
    assert (Lin : arr_len (ic_input (ib_normc (lf_c (b_w b)))) = ir_have (w_r (b_w b))).
    { unfold ib_normc, lf_c. cbn [ic_input ic_next_in icset_next_in icset_input icset_avail_out icset_next_out
                                   icset_outbuf icset_avail_in]. rewrite arr_len_init. lia. }
    assert (Lout : arr_len (ic_outbuf (ib_normc (lf_c (b_w b)))) = WN).
    { unfold ib_normc, lf_c. cbn [ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
                                   icset_avail_in]. rewrite P5. exact Lwl. }
    pose proof (IFB M1 (CSP - 272) (zw lf_A) (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ZP S (I0 + ir_next (w_r (b_w b))) W R1) as HI.
    rewrite Lin, Lout in HI.
    assert (Hir : 0 <= ir_out (lf_r (b_w b)) < 2 ^ 32) by (cbn [lf_r ir_out irset_out]; rewrite P3; lia).
    assert (H2 : getr R1 2 = zw (CSP - 272 + 272)) by (rewrite (proj1 HF1); f_equal; lia).
    assert (H11 : getr R1 11 = zw (ir_out (lf_r (b_w b)))) by (cbn [lf_r ir_out irset_out]; rewrite P3; exact R1d).
    assert (Hok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IfBkRunp.ff_ok_bk (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) = true)
      by (rewrite ff_ok_bk_sfill; exact Lok).
    destruct (HI B A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25 A26
                A27 A28 Hir R1a H2 R1b H11 Hok)
      as (R2 & M2 & Hms2 & R2sp & R2k & HP).
    clear HI.
    (* the model's facts about the call *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFastp.inflate_fast_bk_keep (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))
      as (K0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14).
    pose proof (inflate_fast_bk_avail_in (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ltac:(cbn [ib_normc lf_c ic_avail_in icset_next_in icset_input icset_avail_out icset_next_out
                             icset_outbuf icset_avail_in]; lia)) as Ain.
    pose proof (inflate_fast_bk_avail_out (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ltac:(cbn [ib_normc lf_c ic_avail_out icset_next_in icset_input icset_avail_out icset_next_out
                             icset_outbuf icset_avail_in]; lia)) as Aout.
    pose proof (back_fast_normc (b_w b)) as EB.
    pose proof (inflate_fast_bk_sfill (lf_s (b_w b)) u (ib_normc (lf_c (b_w b))) (lf_r (b_w b))) as ES.
    (* both results as bound variables (generalize, not remember: remember leaves a let the kernel unfolds) *)
    revert K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13 K14 Ain Aout EB ES HP.
    generalize (inflate_fast_bk (mkW (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))) as W1.
    generalize (inflate_fast_bk (mkW (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))) as X.
    intros X W1 K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13 K14 Ain Aout EB ES HP. subst W1.
    unfold FPOST_bkA in HP. cbv zeta in HP. cbn [w_s w_c w_r] in HP.
    destruct HP as (Er & Ein & _ & Eol & Eob & Pout & Q0 & Q8 & Q24 & Q32 & Pisl & Pmsg & PA & PG & Pnin & Pnout & Ph & Pb).
    rewrite Lout in Eol, Pout, Pnout, PA. rewrite Lin in Pnin.
    cbn [ib_normc lf_c ic_next_in ic_avail_in ic_next_out ic_avail_out icset_next_in icset_input icset_avail_out
         icset_next_out icset_outbuf icset_avail_in] in Ain, Aout.
    assert (Ehv' : ic_avail_in (w_c X) = ir_have (w_r (b_w b)) - ic_next_in (w_c X)).
    { rewrite Ain, Z.add_0_l. apply wrap32_id. lia. }
    assert (Hout' : ic_next_out (w_c X) <= is_wsize (w_s (b_w b))) by (rewrite EB in Hout; exact Hout).
    assert (Elf' : ic_avail_out (w_c X) = ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) - ic_next_out (w_c X)).
    { rewrite Aout. apply wrap32_id. lia. }
    clear Ain Aout.
    rewrite Z.add_0_r in Q0.
    cbn [sfill is_hold is_bits] in Ph, Pb.
    (* the call's writes and the stores before it, as lfw_FA *)
    assert (HA12 : agree_out (lfw_FA v) M M2).
    { apply (agree_out_trans _ M M1 M2).
      - eapply agree_out_weaken; [exact HA1|]. intros x Hx. cbn [in_franges lf_FA] in Hx. cbn [in_franges lfw_FA].
        destruct Hx as [H|[H|[H|[]]]]; [right; left | do 3 right; left | do 4 right; left]; lia.
      - eapply agree_out_weaken; [exact PA|]. intros x Hx. unfold InffastCtxa.FFall in Hx.
        cbn [in_franges] in Hx. cbn [in_franges lfw_FA].
        destruct Hx as [H|[H|[H|[H|[H|[H|[H|[]]]]]]]];
          [left | do 5 right; left | right; left | right; left | right; left | do 2 right; left | do 4 right; left];
          lia. }
    assert (HG12 : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; apply PG, HG1, Hx).
    (* strm->msg: kept, or a stored pointer *)
    assert (Pmsg' : exists ma, cell s6a_segs M2 (ZP + 48) 8 ma).
    { destruct Pmsg as [(_ & Hk) | (p & Cp & _)]; [|exists p; exact Cp].
      destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma.
      pose proof (bx_d_ZS v C) as DZS.
      assert (Cm1 : cell s6a_segs M1 (ZP + 48) 8 ma).
      { eapply cell_agree_out; [exact HA1 | | lia | lia | exact Cm].
        intros x Hx Hin. change (Z.of_nat 8) with 8 in Hx. cbn [in_franges lf_FA] in Hin. lia. }
      eapply (cell_agree_out s6a_segs [(0, ZP + 48); (ZP + 56, 2 ^ 64 - (ZP + 56))]); [ | | lia | lia | exact Cm1].
      - intros x Hx. apply Hk. pose proof (u64_range x). cbn [in_franges] in Hx. lia.
      - intros x Hx Hin. change (Z.of_nat 8) with 8 in Hx. cbn [in_franges] in Hin. lia. }
    assert (HF2 : IBFIXL v R2).
    { destruct HF1 as (F2 & F8 & F9 & F23 & F3 & F4).
      split; [rewrite R2sp; f_equal; lia|].
      rewrite !R2k by kept. repeat split; assumption. }
    assert (HL2 : LFREGS ZP S R2) by (unfold LFREGS; rewrite !R2k by kept; exact HL1).
    assert (Pnin' : 0 <= ic_next_in (w_c X) <= ir_have (w_r (b_w b))) by (clear - Pnin; lia).
    destruct (lf_post_partA b I0 R2 M M2 u X HM LF Hnx63 Hhv31 EB Ehv' Elf' Hout' Pnin' Pnout
                (eq_trans K11 P11) (eq_trans K12 P12) (eq_trans K10 P10) (eq_trans K4 P4) (eq_trans K13 P13) Ph Pb
                HA12 HG12 Pout Q0 Q8 Q24 Q32 Pisl Pmsg' HF2 HL2)
      as (R3 & M3 & Hms3 & HMF & HM3 & HH3 & HV3 & HC3).
    exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ Hms2 Hms3)|].
    split; [exact HMF|]. split; [exact HM3|]. split; [exact HH3|]. split; [exact HV3 | exact HC3].
  Qed.

  (** ** The arm (both): LEN's entry is IbArmL6a.ib_arm_postL's: s11 = (S + 108) >> 3, s3 = (S + 120) >> 3,
      a2 = (S + 136) >> 3, a7 = NF + 32, t3 = 2 (      's len_fast_case_stmtA has this conjunction) *)
  Theorem len_fast_armA : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 108) 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 120) 3)
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 136) 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 258 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast7a.lf_factsA v b ->
    (* the fast path stays in the window's free room (the invariant's preservation over back_fast needs it too) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_fast (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_arm_post v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_step OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out b) M R' M' pc'.
  Proof using C FP IFB.
    intros b I0 R M HM HF (_ & _ & _ & H17 & _) HV Hmd C400 Hhv Hlf LF Hout.
    destruct (lf_pre_anyA v C RNG FP b I0 R M HM HF H17 HV Hmd C400 Hhv Hlf LF)
      as (R1 & M0 & M1 & Hms1 & R1a & R1b & R1d & R1L & R1f & HM0 & MF0 & HA1 & HG1 & C0 & C8 & C24 & C32 & C80 & C88
          & C64 & Hwh1).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof (bm_inrng _ _ _ _ HM) as (Mrng0 & Mrng1).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    assert (Hhv31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    assert (Hnx63 : 0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63)
      by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    destruct (lf_pre_bkA v C b I0 M0 M1 HM0 Hmd ltac:(lia) Hlf Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn
                (proj1 Llb) (proj2 Llb) Lsn Llc Ldc HA1 HG1 C0 C8 C24 C32 C80 C88 C64 Hwh1) as [u B].
    assert (HF1 : IBFIXL v R1).
    { pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
      unfold IBFIXL. rewrite !R1f by reflexivity. repeat split; assumption. }
    (* from the spill's memory M0 on (IBMEM holds there; the spill is a frame store, inside ib_mframe's frame) *)
    destruct (lf_call_postA b I0 R1 M0 M1 u HM0 LF Hout Hnx63 Hhv31 Hhv Hlf B HA1 HG1 HF1 R1a R1b R1d R1L)
      as (R3 & M3 & Hms3 & HMF & HM3 & HH3 & HV3 & HC3).
    exists R3, M3, pcb_disp.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ Hms1 Hms3)|].
    rewrite (back_step_len_fast b Hmd Hhv Hlf). unfold ib_arm_post. cbv beta iota.
    split; [exact (ib_mframe_trans v M M0 M3 MF0 HMF)|]. split; [reflexivity|]. split; [exists I0; exact HM3|].
    cbn [b_w bset_w]. split; [exact HH3|]. split; [exact HV3 | exact HC3].
  Qed.
End Arm.
End FXG.
