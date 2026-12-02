(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (24 patches). The STORED arm composed over the both lemmas: left's cell 392 -> 376 throughout (sto_arm's statement differs by that number only; the lemmas cell400_* keep their names); sto_rerun is RE-STATED (x25 hold, x21 bits, x18 its copy, x19 = (S + 108) >> 3; no premise on a put or in() register); in()'s return legs read frame 472 on the memory after in(); the PULLBYTE's premise 0 < x is met by 0 < INP; the refusal goes through IbIn6aW.ib_in_null_at and the NEW lemma sto_rfn. The header's offsets and register names are the template's and STALE. *)
(* ZIB_A, arm group Stored (g-residue,           ): the STORED arm on the dsl ASan image, every case (the twin of
   J6BP/IbA_Stored5p): one back_step at STORED, from the arm's entry +0x4bc to the dispatch or to inf_leave. BYTEBITS
   (IbA_Sto1a), NEEDBITS(32) (IbA_Sto6a.sto_need); when it runs out of input, in() (IbInS6a.in_served_call,
   IbMem6a.ibmem_pull, IbIn6a.ib_in_null_at) and the model's rerun on the refill (sto_rerun); then the length check,
   the copy loop and the end (IbA_Sto11a.sto_from_chk).
   zlib 1.4 (unit-d           ): the arm is + 0x490 (            's IbA_Sto1a / Sto6a walks): BYTEBITS moves put from
   a2 into s6, so from there on the walks keep IBFIXL and hold / bits / have in registers (IbA_Sto6a.IBVARS3S), with
   s4 = (S + 108) >> 3 and s10 = in() from the arm (IbCtx6a.IBARM); in() at the loop head leaves bits in s3 (1.3.1:
   s8); a refusal goes through STORED's own stub + 0x2750 (IbIn6a.ib_in_null_at2), which reloads s6 = strm. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbInS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto11a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6aW.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.
Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; try unfold IB_CSTK; lia].

Lemma bb_bits4 : forall x, 0 <= x < 32 -> x - Z.land x 7 = 0 \/ x - Z.land x 7 = 8 \/ x - Z.land x 7 = 16
                                            \/ x - Z.land x 7 = 24.
Proof.
  intros x Hx. rewrite <- (Z2Nat.id x) by lia. assert (Hn : (Z.to_nat x < 32)%nat) by lia.
  revert Hn. generalize (Z.to_nat x). intros n Hn.
  do 32 (destruct n as [|n]; [cbv; auto 7 |]). lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis AMEMCPY : asan_memcpy_run6aM.
  Local Abbreviation sp := (bc_sp v).
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation NF := (bc_NF v).
  Local Abbreviation CSP := (bc_CSP v).
  Local Abbreviation INP := (bc_INP v).
  Local Abbreviation W := (bc_W v).

  (** a walk state with other hold / bits (BYTEBITS): IBMEM reads neither *)
  Lemma ibmem_rset : forall (b : ibst) (I0 : Z) (M : word -> option byte) (r' : iregs),
    IBMEM v b I0 M -> ir_next r' = ir_next (w_r (b_w b)) -> ir_have r' = ir_have (w_r (b_w b)) ->
    ir_put r' = ir_put (w_r (b_w b)) -> IBMEM v (bset_w b (wset_r (b_w b) r')) I0 M.
  Proof using.
    intros b I0 M r' HM En Eh Ep. destruct HM.
    constructor; cbn [b_w bset_w b_i b_o w_s w_c w_r wset_r]; rewrite ?En, ?Eh, ?Ep; assumption.
  Qed.

  (* left's frame slot across in()'s served writes (its ra slot, the ctx's served flag, next) *)
  Lemma cell400_in : forall (M : word -> option byte) (lf rav : Z),
    cell s6a_segs M (FA + 376) 8 lf ->
    cell s6a_segs (wbytes (wbytes (wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 rav)) (zw (CP + 12)) (Z_to_le_bytes 4 1))
                          (zw (NF + 32)) (Z_to_le_bytes 8 INP)) (FA + 376) 8 lf.
  Proof using C.
    intros M lf rav CL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    pose proof (bx_d_fN v C) as DfN. pose proof (bx_d_fC v C) as DfC. unfold IB_NFR, IB_CSTK in DfN, DfC.
    assert (DFC : CP + 48 <= FA \/ sp <= CP).
    { assert (P : forall x, CP <= x < CP + 48 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sC v C x Hx))) as H. lia. }
      pose proof (ptw_iv CP 48 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..] | ..];
      rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Qed.

  (* ... and across a store of next *)
  Lemma cell400_nx : forall (M : word -> option byte) (lf x : Z),
    cell s6a_segs M (FA + 376) 8 lf -> cell s6a_segs (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 x)) (FA + 376) 8 lf.
  Proof using C.
    intros M lf x CL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    pose proof (bx_d_fN v C) as DfN. unfold IB_NFR in DfN.
    apply cell_write_other; [exact CL | ..]; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Qed.

  (* ... and across NEEDBITS's pulls (they change only next's slot) *)
  Lemma cell400_ag : forall (M M' : word -> option byte) (lf : Z),
    agree_out [(NF + 32, 8)] M M' -> cell s6a_segs M (FA + 376) 8 lf -> cell s6a_segs M' (FA + 376) 8 lf.
  Proof using C.
    intros M M' lf AG CL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    pose proof (bx_d_fN v C) as DfN. unfold IB_NFR in DfN.
    eapply cell_agree_out; [exact AG | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact CL].
    intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
  Qed.

  (* BOTH (b3), NEW: STORED's return leg when in() answered nothing (IbA_Sto1a.sto_ret_null: a7 reloaded from frame
     472, t3 = 2, to the plain refusal stub + 0x2900), in the form IbIn6aW.ib_in_null_at takes *)
  Lemma sto_rfn : forall (M0 : word -> option byte) (R0 : bvmap 5 word), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M0 (FA + 472) 8 (NF + 32) ->
    exists R0', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto1a.sto_R) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)
                /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 q).
  Proof using C FP.
    intros M0 R0 H10 H9 C472.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    destruct (sto_ret_null RNG M0 R0 FA NF H9 H10 ltac:(lia) ltac:(lia) C472 (fp_frame472 v RNG FP C))
      as (R0' & MS0 & R17 & _ & FR0).
    exists R0'. split; [exact MS0|]. split; [exact R17 | exact FR0].
  Qed.

  (** in() serves its bytes mid-loop: the model re-runs back_stored_am on the refilled input from the start; the C
      keeps the bytes it took in hold and goes on (J6BP/IbA_Stored5p.sto_rerun). The loop then runs out (the check),
      or in() is asked again and answers nothing. *)
  Lemma sto_rerun : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R2 : bvmap 5 word) (M2 : word -> option byte) (w2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (bs : list Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.STORED -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto11a.SA v b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.NEEDBITS_k 8 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto5a.sto_bb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w2 ->
    w2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbPull6a.pulls (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto5a.sto_bb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w2) I0 M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto1a.sto_R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 108) 3) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = 8 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = 16 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = 24) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto5a.sto_bb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) + 8 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto5a.sto_bb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b = (false, bs) -> bs <> [] ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_arm_post v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_step OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out b) M2 R' M' pc'.
  Proof using AMEMCPY C FP.
    intros b I0 R2 M2 w2 bs Hm HA EN E2 HM2 HF2 Hz2 CL2 Q25 Q21 Q10 Q11 Q1 Q18 Q19 Hb42 Hh2 Hbits2
      Hb0 Hbi Hne.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    pose proof HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    rewrite Hbi in A10, A11. cbn [snd] in A10, A11.
    destruct (bm_inp _ _ _ _ HM2 ltac:(cbn [b_i bset_w]; rewrite Hbi; reflexivity)) as [Hlen _].
    cbn [b_i bset_w] in Hlen. rewrite Hbi in Hlen. cbn [snd] in Hlen.
    pose proof HF2 as (F2 & F8 & F9 & F23 & F3 & F4).
    set (have0 := ir_have (w_r (b_w b))) in *.
    assert (Hh03 : 0 <= have0 <= 3) by lia.
    set (h0 := Z.to_nat have0).
    assert (Eh0 : Z.of_nat h0 = have0) by (apply Z2Nat.id; lia).
    set (wr0 := sto_bb (refill (b_w b) bs)).
    set (wr := pulls h0 wr0).
    assert (L1 : 1 <= zlength bs) by (destruct bs as [|y bs']; [contradiction|]; unfold zlength; cbn [length]; lia).
    (* the rerun's state against the C's *)
    assert (Er : erase wr = erase w2).
    { rewrite E2. apply pulls_erase; [reflexivity|]. intros i Hi.
      assert (N0 : ir_next (w_r wr0) = 0) by reflexivity.
      assert (I0r : ic_input (w_c wr0) = ic_input (w_c (refill (b_w b) bs))) by reflexivity.
      rewrite N0, I0r, Z.add_0_l, refill_old by lia. reflexivity. }
    assert (Ewr_have : ir_have (w_r wr) = zlength bs).
    { subst wr. rewrite pulls_have.
      - change (ir_have (w_r wr0)) with (ir_have (w_r (refill (b_w b) bs))). rewrite refill_have by lia. fold have0. lia.
      - change (ir_have (w_r wr0)) with (ir_have (w_r (refill (b_w b) bs))). rewrite refill_have by lia. fold have0. lia. }
    assert (Ewr_next : ir_next (w_r wr) = have0) by (subst wr; rewrite pulls_next; change (ir_next (w_r wr0)) with 0; lia).
    assert (Ewr_input : ic_input (w_c wr) = ic_input (w_c (refill (b_w b) bs))) by (subst wr; rewrite pulls_input; reflexivity).
    assert (Ewr_s : w_s wr = w_s (b_w b)) by (subst wr; rewrite pulls_s; reflexivity).
    assert (Ewr_p : ir_put (w_r wr) = ir_put (w_r (b_w b))) by (subst wr; rewrite pulls_put; reflexivity).
    assert (Ewr_l : ir_left (w_r wr) = ir_left (w_r (b_w b))) by (subst wr; rewrite pulls_left; reflexivity).
    assert (Ewr_h : ir_hold (w_r wr) = ir_hold (w_r w2)) by exact (erase_hold _ _ Er).
    assert (Ewr_b : ir_bits (w_r wr) = ir_bits (w_r w2)) by exact (erase_bits _ _ Er).
    assert (Ewr_byte : forall j, 0 <= j < zlength bs ->
                       arr_get (ic_input (w_c wr)) (ir_next (w_r wr) + j) = arr_get (arr_of_list bs) j).
    { intros j Hj. rewrite Ewr_input, Ewr_next. unfold have0. apply refill_new; lia. }
    (* in() serves bs *)
    destruct bs as [|x bs']; [contradiction|].
    assert (RET : ret_ok (zw sto_R)) by (unfold sto_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (in_served_call v C RNG FP sto_R (bset_w b w2) I0 R2 M2 (x :: bs') RET HM2 F2 Q10 Q11 Q1
                ltac:(cbn [b_i bset_w]; exact Hbi) ltac:(discriminate))
      as (R3 & MS3 & R3_10 & FR3).
    set (M3 := wbytes (wbytes (wbytes M2 (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw sto_R))))
                              (zw (CP + 12)) (Z_to_le_bytes 4 1)) (zw (NF + 32)) (Z_to_le_bytes 8 INP)) in *.
    pose proof (ibmem_pull v (bset_w b w2) I0 M2 (x :: bs') (bv_unsigned (zw sto_R)) C HM2 Hz2
                  ltac:(cbn [b_i bset_w]; exact Hbi) ltac:(discriminate)) as HMp.
    fold M3 in HMp. cbn [b_w bset_w b_o] in HMp.
    assert (HMr : IBMEM v (mkB wr (true, x :: bs') (b_o b)) (INP - have0) M3).
    { pose proof (ibmem_tr v (mkB (refill w2 (x :: bs')) (true, x :: bs') (b_o b)) INP (INP - have0) M3 wr
                    HMp) as P. cbn [b_w bset_w b_i b_o] in P. apply P.
      - rewrite Er. symmetry. apply erase_refill.
      - rewrite Ewr_have, refill_have, Hz2 by lia. lia.
      - rewrite Ewr_next, refill_next. lia.
      - intros j Hj. rewrite refill_have, Hz2 in Hj by lia. rewrite Ewr_byte by lia. rewrite refill_next.
        rewrite <- (Z.add_0_l j) at 2. rewrite <- Hz2 at 1. rewrite refill_new by lia. reflexivity. }
    (* the byte after in() *)
    pose proof (bm_in _ _ _ _ HMr) as Minr. pose proof (bm_next _ _ _ _ HMr) as Mnxr. cbn [b_w] in Minr, Mnxr.
    rewrite Ewr_have in Minr.
    pose proof (Minr 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r in Cby.
    rewrite (Z.add_0_r (INP - have0 + ir_next (w_r wr))), (Z.add_0_r (ir_next (w_r wr))) in Cby.
    assert (Hby : 0 <= arr_get (ic_input (w_c wr)) (ir_next (w_r wr)) < 256).
    { rewrite <- (Z.add_0_r (ir_next (w_r wr))), Ewr_byte by lia. apply A10. }
    assert (Enx : INP - have0 + ir_next (w_r wr) = INP) by (rewrite Ewr_next; lia).
    rewrite Enx in Cby, Mnxr.
    (* the rerun's NEEDBITS(32): the first have0 trips are the pulls the C already did *)
    assert (HNch : NEEDBITS 32 wr0 = NEEDBITS_k (7 - h0) 32 (pull1 wr)).
    { unfold NEEDBITS. replace 8%nat with (h0 + (8 - h0))%nat by lia.
      rewrite (needbits_k_pulls h0 (8 - h0) 32 wr0).
      - fold wr. replace (8 - h0)%nat with (Datatypes.S (7 - h0)) by lia.
        apply needbits_k_pull; [rewrite Ewr_b; lia | rewrite Ewr_have; lia].
      - intros i Hi.
        assert (Bw : ir_bits (w_r wr0) = ir_bits (w_r (sto_bb (b_w b)))) by reflexivity.
        assert (Hw : ir_have (w_r wr0) = have0 + zlength (x :: bs'))
          by (change (ir_have (w_r wr0)) with (ir_have (w_r (refill (b_w b) (x :: bs')))); rewrite refill_have by lia;
              reflexivity).
        rewrite pulls_bits, pulls_have; rewrite ?Bw, ?Hw; lia. }
    assert (SA_r : SA v (mkB wr (true, x :: bs') (b_o b))).
    { unfold SA. cbn [b_w b_i b_o snd]. rewrite Ewr_s, Ewr_p, Ewr_l, Ewr_have.
      split; [lia|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
      split; [exact A6|]. split; [exact A7|]. split; [exact A8|].
      split; [intros j Hj; rewrite Ewr_byte by lia; apply A10|].
      split; [exact A10|]. split; [exact A11|]. split; [exact A12|]. split; [exact A13 | exact A14]. }
    pose proof (ibmem_pull1 v C (mkB wr (true, x :: bs') (b_o b)) (INP - have0) M3 HMr
                  ltac:(cbn [b_w]; rewrite Ewr_have; lia)) as HM4. cbn [b_w] in HM4. rewrite Enx in HM4.
    assert (Ph : ir_hold (w_r (pull1 wr))
                 = ir_hold (w_r wr) + arr_get (ic_input (w_c wr)) (ir_next (w_r wr)) * 2 ^ ir_bits (w_r wr))
      by (apply pull1_hold; [rewrite Ewr_h, Ewr_b; exact Hh2 | rewrite Ewr_b; lia | exact Hby]).
    assert (Pb : ir_bits (w_r (pull1 wr)) = ir_bits (w_r wr) + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; rewrite Ewr_b; lia).
    assert (Pv : ir_have (w_r (pull1 wr)) = zlength (x :: bs') - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; rewrite Ewr_have; apply wrap32_id; lia).
    assert (Ph64 : 0 <= ir_hold (w_r (pull1 wr)) < 2 ^ 64) by (unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
    assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 wr)) ->
                  0 <= arr_get (ic_input (w_c (pull1 wr))) (ir_next (w_r (pull1 wr)) + j) < 256).
    { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
      replace (ir_next (w_r wr) + 1 + j) with (ir_next (w_r wr) + (1 + j)) by lia.
      rewrite Ewr_byte by lia. apply A10. }
    assert (Ph2 : 0 <= ir_hold (w_r (pull1 wr)) < 2 ^ ir_bits (w_r (pull1 wr))).
    { rewrite Ph, Pb. rewrite Ewr_h, Ewr_b.
      pose proof (pull1_lt (ir_hold (w_r w2)) (ir_bits (w_r w2)) (arr_get (ic_input (w_c wr)) (ir_next (w_r wr)))
                    Hh2 ltac:(lia) Hby).
      assert (0 < 2 ^ ir_bits (w_r w2)) by (apply Z.pow_pos_nonneg; lia). nia. }
    assert (Mo : is_mode (w_s (pull1 wr)) = STORED) by (cbn [pull1 w_s wset_r]; rewrite Ewr_s; exact Hm).
    (* in()'s return, have = |bs| *)
    (* BOTH (b3): the return leg reloads a7 from frame 472 (read on the memory after in()) and sets t3 *)
    assert (C472 : cell s6a_segs M3 (FA + 472) 8 (NF + 32))
      by (apply (ib_fslot v M3); [exact (bm_fr _ _ _ _ HMr)
                                | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])]).
    destruct (sto_ret_go RNG M3 R3 FA NF (zlength (x :: bs')) ltac:(rewrite FR3 by reflexivity; exact F9) R3_10
                ltac:(lia) ltac:(lia) ltac:(lia) C472 (fp_frame472 v RNG FP C))
      as (R4 & MS4 & R4_24 & R4_17 & R4_28 & FR4).
    (* the PULLBYTE from in()'s buffer *)
    assert (L0 : 0 < bc_INN v) by lia.
    pose proof (ptw_iv INP (bc_INN v) NF 64 L0 ltac:(lia) (fun y Hy => proj2 (proj2 (bx_d_sI v C y Hy)))) as DIN.
    assert (TI : INP + bc_INN v <= 2 ^ 47) by (clear - Am_I L0 CI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (bm_sh _ _ _ _ HMr) as (_ & _ & _ & _ & _ & _ & ZI & _).
    assert (WN3 : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M3 y <> None)
      by (intros y Hy; apply (bm_map_N _ _ _ _ HMr); unfold IB_NFR; lia).
    assert (CL3 : cell s6a_segs M3 (FA + 376) 8 (ir_left (w_r (b_w b)))) by (subst M3; apply cell400_in; exact CL2).
    assert (MF3 : ib_mframe v M2 M3).
    { subst M3. apply (ib_mframe_trans v _ (wbytes (wbytes M2 (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw sto_R))))
                                                     (zw (CP + 12)) (Z_to_le_bytes 4 1)) _); [|mfr 1].
      apply (ib_mframe_trans v _ (wbytes M2 (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw sto_R)))) _);
        [mfr 2 | mfr 5]. }
    assert (MF4 : ib_mframe v M3 (wbytes M3 (zw (NF + 32)) (Z_to_le_bytes 8 (INP + 1)))) by mfr 1.
    destruct (Z_le_gt_dec (ir_bits (w_r w2)) 16) as [B16|B24].
    - (* back to the loop head *)
      destruct (sto_byte_h RNG M3 R4 NF INP (ir_hold (w_r wr)) (ir_bits (w_r wr)) (zlength (x :: bs'))
                  (arr_get (ic_input (w_c wr)) (ir_next (w_r wr))) INP (bc_INN v)
                  R4_17 ltac:(keepr; exact F23)
                  ltac:(keepr; rewrite Ewr_h; exact Q25) ltac:(keepr; rewrite Ewr_b; exact Q21)
                  ltac:(keepr; rewrite Ewr_b; exact Q18) R4_24 R4_28
                  ltac:(lia) ltac:(rewrite Ewr_h, Ewr_b; exact Hh2) ltac:(rewrite Ewr_b; lia) ltac:(lia) Hby
                  ltac:(lia) L0 TI ltac:(lia) ltac:(lia) Am_I Am_N ltac:(lia) (ZI L0) Mnxr Cby WN3
                  (fp_nfslot v RNG FP) (fp_inp v RNG FP L0) (fp_shINP v RNG FP L0))
        as (R5 & MS5 & R5_25 & R5_21 & R5_10 & R5_24 & FR5).
      assert (HF5 : IBFIXL v R5) by (unfold IBFIXL; keepr; exact HF2).
      assert (HV5 : IBVARS3S (pull1 wr) R5).
      { unfold IBVARS3S. rewrite Ph, Pb, Pv. split; [exact R5_25|]. split; [exact R5_21 | exact R5_24]. }
      pose proof (sto_need v C RNG FP (7 - h0) (bset_w (mkB wr (true, x :: bs') (b_o b)) (pull1 wr)) (INP - have0) R5 _ HM4
                    HF5 HV5 ltac:(cbn [b_w bset_w]; rewrite Pb; exact R5_10)
                    ltac:(keepr; exact R4_17) ltac:(keepr; exact R4_28)
                    ltac:(cbn [b_w bset_w]; rewrite Pb, Ewr_b; lia) Ph2 Pin
                    ltac:(cbn [b_w bset_w]; rewrite Pb, Ewr_b; lia)) as P.
      cbn [b_w bset_w] in P.
      destruct (NEEDBITS_k (7 - h0) 32 (pull1 wr)) as [[] w3 | w3 | rc w3] eqn:EN3; [| | contradiction].
      + destruct P as (R6 & M6 & MS6 & MF6 & AG6 & HM6 & HF6 & HV6 & FR6 & Hh6 & Hb6 & Hin6 & Ks6 & Kp6 & Kl6).
        pose proof (bm_inrng _ _ _ _ HM6) as (Hv0 & Hv1). cbn [b_w bset_w] in Hv0, Hv1.
        assert (HA6 : SA v (bset_w (mkB wr (true, x :: bs') (b_o b)) w3)).
        { apply sa_keep; [exact SA_r | exact Ks6 | exact Kp6 | exact Kl6 | | exact Hin6].
          pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
          destruct Hv1 as [Hv1|[Hv1|Hv1]]; lia. }
        destruct (sto_from_chk v C RNG FP AMEMCPY (mkB wr (true, x :: bs') (b_o b)) w3 (INP - have0) R6 M6 HM6 HF6 HV6
                    ltac:(keepr; exact Q19)
                    ltac:(keepr; exact R4_17) ltac:(keepr; exact R4_28)
                    ltac:(rewrite Kl6; cbn [pull1 w_r wset_r ir_left]; rewrite Ewr_l;
                          apply (cell400_ag _ _ _ AG6); apply cell400_nx; exact CL3)
                    Hh6 ltac:(rewrite Ks6; exact Mo) HA6)
          as (R' & M' & pc' & MS' & POST).
        assert (HN3 : NEEDBITS 32 (sto_bb (refill (b_w b) (x :: bs'))) = ARun tt w3)
          by (fold wr0; rewrite HNch; first [reflexivity | exact EN3]).
        rewrite (sto_back_ok b (mkB wr (true, x :: bs') (b_o b)) w3 Hm
                   (fun E => lift_refill back_stored_am b (x :: bs') w2 true (sto_okw w3) (sto_am_leave (b_w b) w2 EN)
                               Hbi ltac:(discriminate) (sto_am_ok (refill (b_w b) (x :: bs')) w3 HN3 E))
                   (fun E => lift_refill back_stored_am b (x :: bs') w2 false (sto_badw w3) (sto_am_leave (b_w b) w2 EN)
                               Hbi ltac:(discriminate) (sto_am_bad (refill (b_w b) (x :: bs')) w3 HN3 E))).
        exists R', M', pc'.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                         (mstepsF_trans s6a_segs RNG _ _ _ MS5 (mstepsF_trans s6a_segs RNG _ _ _ MS6 MS'))))|].
        unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
        exact (ib_mframe_trans v _ _ _ MF3 (ib_mframe_trans v _ _ _ MF4 (ib_mframe_trans v _ _ _ MF6 MF'))).
      + (* in() asked again: it served already, so it answers nothing *)
        destruct P as (R6 & M6 & MS6 & MF6 & AG6 & HM6 & HF6 & Hz6 & E6 & S27 & S18 & S10 & S11 & S1 & S19 & FR6
                       & Sb4 & Sh & Sbits).
        assert (CL6 : cell s6a_segs M6 (FA + 376) 8 (ir_left (w_r w3))).
        { rewrite E6, pulls_left. cbn [pull1 w_r wset_r ir_left]. rewrite Ewr_l.
          apply (cell400_ag _ _ _ AG6). apply cell400_nx. exact CL3. }
        destruct (ib_in_null_at v C RNG FP sto_R (bset_w (mkB wr (true, x :: bs') (b_o b)) (pull1 wr)) w3 (INP - have0)
                    R6 M6 RET sto_rfn HM6 HF6 Hz6 CL6 S10 S11 S1 eq_refl
                    ltac:(cbn [b_i bset_w snd]; exact A11))
          as (R' & M' & MS' & MF' & HM' & HF' & HV' & C400' & R'19 & R'24).
        assert (HN3 : NEEDBITS 32 (sto_bb (refill (b_w b) (x :: bs'))) = ALeave w3)
          by (fold wr0; rewrite HNch; first [reflexivity | exact EN3]).
        rewrite (sto_back_out b _ Hm (lift_refill_null back_stored_am b (x :: bs') w2 w3 (sto_am_leave (b_w b) w2 EN) Hbi
                                        ltac:(discriminate) (sto_am_leave (refill (b_w b) (x :: bs')) w3 HN3))).
        exists R', M', pcb_leave.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                         (mstepsF_trans s6a_segs RNG _ _ _ MS5 (mstepsF_trans s6a_segs RNG _ _ _ MS6 MS'))))|].
        unfold ib_arm_post.
        split; [exact (ib_mframe_trans v _ _ _ MF3 (ib_mframe_trans v _ _ _ MF4
                         (ib_mframe_trans v _ _ _ MF6 MF')))|].
        split; [reflexivity|].
        split; [exists 0, (ir_put (w_r (b_w (mkB (set_ret (null_in w3) Z_BUF_ERROR) (true, x :: bs') (b_o b)))));
                rewrite bput_id; exact HM'|].
        split; [exact HF'|]. split; [exact HV'|]. split; [exact C400'|]. split; [exact R'19 | exact R'24].
    - (* bits = 24: the byte after in() ends the loop *)
      assert (B24' : ir_bits (w_r wr) = 24) by (rewrite Ewr_b; lia).
      destruct (sto_byte_e RNG M3 R4 NF INP (ir_hold (w_r wr)) (zlength (x :: bs'))
                  (arr_get (ic_input (w_c wr)) (ir_next (w_r wr))) INP (bc_INN v)
                  R4_17 ltac:(keepr; exact F23)
                  ltac:(keepr; rewrite Ewr_h; exact Q25)
                  ltac:(keepr; rewrite Q21, <- Ewr_b, B24'; reflexivity)
                  ltac:(keepr; rewrite Q18, <- Ewr_b, B24'; reflexivity) R4_24 R4_28
                  ltac:(lia) ltac:(rewrite <- B24', Ewr_h, Ewr_b; exact Hh2) ltac:(lia) Hby
                  ltac:(lia) L0 TI ltac:(lia) ltac:(lia) Am_I Am_N ltac:(lia) (ZI L0) Mnxr Cby WN3
                  (fp_nfslot v RNG FP) (fp_inp v RNG FP L0) (fp_shINP v RNG FP L0))
        as (R5 & MS5 & R5_25 & R5_21 & R5_24 & FR5).
      assert (HF5 : IBFIXL v R5) by (unfold IBFIXL; keepr; exact HF2).
      assert (HV5 : IBVARS3S (pull1 wr) R5).
      { unfold IBVARS3S. rewrite Ph, Pb, Pv, B24'. split; [exact R5_25|]. split; [exact R5_21 | exact R5_24]. }
      assert (HA5 : SA v (bset_w (mkB wr (true, x :: bs') (b_o b)) (pull1 wr))).
      { apply sa_keep; [exact SA_r | reflexivity | reflexivity | reflexivity | | exact Pin].
        rewrite Pv. clear - Hlen CI3 L1. lia. }
      destruct (sto_from_chk v C RNG FP AMEMCPY (mkB wr (true, x :: bs') (b_o b)) (pull1 wr) (INP - have0) R5 _ HM4 HF5 HV5
                  ltac:(keepr; exact Q19)
                  ltac:(keepr; exact R4_17) ltac:(keepr; exact R4_28)
                  ltac:(cbn [pull1 w_r wset_r ir_left]; rewrite Ewr_l; apply cell400_nx; exact CL3)
                  Ph64 Mo HA5)
        as (R' & M' & pc' & MS' & POST).
      assert (HN3 : NEEDBITS 32 (sto_bb (refill (b_w b) (x :: bs'))) = ARun tt (pull1 wr))
        by (fold wr0; rewrite HNch; apply needbits_k_done; rewrite Pb, B24'; lia).
      rewrite (sto_back_ok b (mkB wr (true, x :: bs') (b_o b)) (pull1 wr) Hm
                 (fun E => lift_refill back_stored_am b (x :: bs') w2 true (sto_okw (pull1 wr)) (sto_am_leave (b_w b) w2 EN)
                             Hbi ltac:(discriminate) (sto_am_ok (refill (b_w b) (x :: bs')) (pull1 wr) HN3 E))
                 (fun E => lift_refill back_stored_am b (x :: bs') w2 false (sto_badw (pull1 wr)) (sto_am_leave (b_w b) w2 EN)
                             Hbi ltac:(discriminate) (sto_am_bad (refill (b_w b) (x :: bs')) (pull1 wr) HN3 E))).
      exists R', M', pc'.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                       (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS')))|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
      exact (ib_mframe_trans v _ _ _ MF3 (ib_mframe_trans v _ _ _ MF4 MF')).
  Qed.

  (** ** The STORED arm *)
  Lemma sto_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 376) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = STORED ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm STORED)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof using AMEMCPY C FP.
    intros b I0 R M HM HA HV CL Hm Hb Hh HSA.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    (* BOTH (b3): IBARM = IBFIX, x27 = (S + 108) >> 3, x19, x12, x10 = x18 = -2, x17 = NF + 32, x28 = 2; IBVARS =
       hold x25, bits x21, have x24; put is its frame cell *)
    destruct HA as (HF & G27 & G19 & G12 & G10 & G18 & G17 & G28).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    assert (HQ : 0 <= Z.shiftr (S + 108) 3 < 2 ^ 63)
      by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof HSA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    assert (H64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    assert (Hlf : 0 <= ir_left (w_r (b_w b)) < 2 ^ 63) by lia.
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (_ & _ & _ & _ & _ & _ & Am_W & _).
    assert (W47 : W + bc_WN v <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (HP : 0 <= W + ir_put (w_r (b_w b)) < 2 ^ 63) by lia.
    pose proof (IBFIX_L v R HF) as HFL.
    set (bb0 := sto_bb (b_w b)).
    assert (L7 : Z.land (ir_bits (w_r (b_w b))) 7 = ir_bits (w_r (b_w b)) mod 2 ^ 3)
      by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
    pose proof (Z.mod_pos_bound (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia)) as Bm.
    pose proof (Z.mod_le (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia) ltac:(lia)) as Bm2.
    pose proof (Z.div_mod (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia)) as Bdm.
    assert (Bb : ir_bits (w_r bb0) = ir_bits (w_r (b_w b)) - Z.land (ir_bits (w_r (b_w b))) 7)
      by (subst bb0; unfold sto_bb; cbn [w_r wset_r irset_bits ir_bits]; apply wrap32_id; lia).
    assert (Hbh : ir_hold (w_r bb0) = ir_hold (w_r (b_w b)) / 2 ^ (Z.land (ir_bits (w_r (b_w b))) 7)).
    { subst bb0. unfold sto_bb. cbn [w_r wset_r irset_bits irset_hold ir_hold]. apply Z.shiftr_div_pow2. lia. }
    assert (Hbh2 : 0 <= ir_hold (w_r bb0) < 2 ^ ir_bits (w_r bb0)).
    { rewrite Hbh, Bb. split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]|].
      apply shiftr_lt_pow2; lia. }
    assert (Hbh64 : 0 <= ir_hold (w_r bb0) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hbh2|]. apply Z.pow_le_mono_r; lia. }
    assert (HMbb : IBMEM v (bset_w b bb0) I0 M) by exact (ibmem_rset b I0 M (w_r bb0) HM eq_refl eq_refl eq_refl).
    assert (HAbb : SA v (bset_w b bb0)) by (apply sa_keep; [exact HSA | reflexivity | reflexivity | reflexivity | exact A1 | exact A9]).
    destruct (Z_lt_le_dec (ir_bits (w_r (b_w b))) 32) as [B32|B32].
    2:{ (* bits >= 32: no input needed; the check *)
        destruct (sto_bb_big RNG M R FA (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (Z.shiftr (S + 108) 3)
                    F9 V25 V21 G27 ltac:(lia) H64 ltac:(lia) HQ (fp_frame472 v RNG FP C))
          as (R1 & MS1 & R1_25 & R1_21 & R1_19 & FR1).
        assert (HV1 : IBVARS3S bb0 R1).
        { unfold IBVARS3S. rewrite Bb. split; [exact R1_25|]. split; [exact R1_21 | keepr; exact V24]. }
        assert (HN : NEEDBITS 32 (sto_bb (b_w b)) = ARun tt bb0) by (apply needbits_k_done; fold bb0; rewrite Bb; lia).
        destruct (sto_from_chk v C RNG FP AMEMCPY b bb0 I0 R1 M HMbb ltac:(unfold IBFIXL; keepr; exact HFL) HV1
                    R1_19 ltac:(keepr; exact G17) ltac:(keepr; exact G28) CL Hbh64 Hm HAbb)
          as (R' & M' & pc' & MS' & POST).
        rewrite (sto_back_ok b b bb0 Hm
                   (fun E => lift_run back_stored_am b true (sto_okw bb0) (sto_am_ok (b_w b) bb0 HN E))
                   (fun E => lift_run back_stored_am b false (sto_badw bb0) (sto_am_bad (b_w b) bb0 HN E))).
        exists R', M', pc'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS')| exact POST]. }
    (* bits < 32: the loop *)
    destruct (sto_bb_small RNG M R FA (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (Z.shiftr (S + 108) 3)
                F9 V25 V21 G27 ltac:(lia) H64 ltac:(lia) HQ (fp_frame472 v RNG FP C))
      as (R1 & MS1 & R1_25 & R1_21 & R1_10 & R1_19 & FR1).
    assert (HV1 : IBVARS3S bb0 R1).
    { unfold IBVARS3S. rewrite Bb. split; [exact R1_25|]. split; [exact R1_21 | keepr; exact V24]. }
    assert (HF1 : IBFIXL v R1) by (unfold IBFIXL; keepr; exact HFL).
    pose proof (sto_need v C RNG FP 8 (bset_w b bb0) I0 R1 M HMbb HF1 HV1 ltac:(cbn [b_w bset_w]; rewrite Bb; exact R1_10)
                  ltac:(keepr; exact G17) ltac:(keepr; exact G28)
                  ltac:(cbn [b_w bset_w]; rewrite Bb; apply bb_bits4; lia) Hbh2 A9
                  ltac:(cbn [b_w bset_w]; rewrite Bb; lia)) as P.
    cbn [b_w bset_w] in P.
    destruct (NEEDBITS_k 8 32 bb0) as [[] w2 | w2 | rc w2] eqn:EN; [| | contradiction].
    - (* the loop ran: the check *)
      destruct P as (R2 & M2 & MS2 & MF2 & AG2 & HM2 & HF2 & HV2 & FR2 & Hh2 & Hb2 & Hin2 & Ks2 & Kp2 & Kl2).
      pose proof (bm_inrng _ _ _ _ HM2) as (Hv0 & Hv1). cbn [b_w bset_w] in Hv0, Hv1.
      assert (HA2 : SA v (bset_w b w2)).
      { apply sa_keep; [exact HSA | exact Ks2 | exact Kp2 | exact Kl2 | | exact Hin2].
        destruct Hv1 as [Hv1|[Hv1|Hv1]]; lia. }
      destruct (sto_from_chk v C RNG FP AMEMCPY b w2 I0 R2 M2 HM2 HF2 HV2 ltac:(keepr; exact R1_19)
                  ltac:(keepr; exact G17) ltac:(keepr; exact G28)
                  ltac:(rewrite Kl2; exact (cell400_ag _ _ _ AG2 CL)) Hh2 ltac:(rewrite Ks2; exact Hm) HA2)
        as (R' & M' & pc' & MS' & POST).
      rewrite (sto_back_ok b b w2 Hm
                 (fun E => lift_run back_stored_am b true (sto_okw w2) (sto_am_ok (b_w b) w2 EN E))
                 (fun E => lift_run back_stored_am b false (sto_badw w2) (sto_am_bad (b_w b) w2 EN E))).
      exists R', M', pc'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS'))|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [exact (ib_mframe_trans v _ _ _ MF2 MF')|].
      exact POST.
    - (* no input in the loop: in() *)
      destruct P as (R2 & M2 & MS2 & MF2 & AG2 & HM2 & HF2 & Hz2 & E2 & Q25 & Q21 & Q10 & Q11 & Q1 & Q18 & FR2
                     & Hb42 & Hh2 & Hbits2).
      assert (CL2 : cell s6a_segs M2 (FA + 376) 8 (ir_left (w_r (b_w b)))) by exact (cell400_ag _ _ _ AG2 CL).
      assert (RET : ret_ok (zw sto_R)) by (unfold sto_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
      destruct (list_eq_dec Z.eq_dec (snd (ZArmsGen.ib_in (b_i b))) []) as [Hn|Hn].
      + destruct (ib_in_null_at v C RNG FP sto_R b w2 I0 R2 M2 RET sto_rfn HM2 HF2 Hz2
                    ltac:(rewrite E2, pulls_left; exact CL2) Q10 Q11 Q1 Hn A11)
          as (R' & M' & MS' & MF' & HM' & HF' & HV' & C400' & R'19 & R'24).
        rewrite (sto_back_out b _ Hm (lift_null back_stored_am b w2 (sto_am_leave (b_w b) w2 EN) Hn)),
          (ib_in_fst_nil (b_i b) Hn).
        exists R', M', pcb_leave.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS'))|].
        unfold ib_arm_post. split; [exact (ib_mframe_trans v _ _ _ MF2 MF')|].
        split; [reflexivity|].
        split; [exists 0, (ir_put (w_r (b_w (mkB (set_ret (null_in w2) Z_BUF_ERROR) (b_i b) (b_o b)))));
                rewrite bput_id; exact HM'|].
        split; [exact HF'|]. split; [exact HV'|]. split; [exact C400'|]. split; [exact R'19 | exact R'24].
      + (* in() serves its bytes: the rerun *)
        destruct (b_i b) as [served bs] eqn:Ebi.
        destruct served; [cbn in Hn; contradiction|]. destruct bs as [|y bs']; [cbn in Hn; contradiction|].
        destruct (sto_rerun b I0 R2 M2 w2 (y :: bs') Hm HSA EN E2 HM2 HF2 Hz2 CL2 Q25 Q21 Q10 Q11 Q1 Q18
                    ltac:(keepr; exact R1_19)
                    Hb42 Hh2 Hbits2 ltac:(fold bb0; rewrite Bb; lia) Ebi ltac:(discriminate))
          as (R' & M' & pc' & MS' & POST).
        exists R', M', pc'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS'))|].
        unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
        exact (ib_mframe_trans v _ _ _ MF2 MF').
  Qed.
End Arm.
End FXG.
