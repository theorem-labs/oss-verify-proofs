(*         P2-B: J6U/Infl6C's statement layer on P's frame and code (                     J6U renamed + J6P out10's walks, lifted). *)
(* symoff: moved to the 1.4 link (zl14-85kb) *)
(*         P2-B: J6U/Infl6C.v ported to the plain image by renames (                ). *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvLoop.
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflatePadObliv InflatePadOk.   (*        PAD_OBLIV *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require CkModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Common Require CkZAgree.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import CatExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import CatSim.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SeqExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import StoreOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflAdlerExact.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmLib6cp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmLib6dp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflLoop6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflCallC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflWb0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InfcWb0.   (*         (      's U text): win0 over WCL *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateNoUnder.   (* P4c: NU *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflatePad.   (* s1 (1.4): dpad / dict_tin, the exact PADc *)
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
#[local] Transparent iadler32_upd UPDATE_CHECK_bytes.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section UwEnter.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Lemma uw_enter6p : forall s c r R M pend copy,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> cv_WN v <> 0 ->
    getr R 10 = zw (cv_ZP v) -> getr R 11 = zw pend -> getr R 12 = zw copy -> getr R 1 = zw pc6p_uw_ret -> getr R 2 = zw (cv_sp v - INF_FRAME) ->
    0 <= pend < 2 ^ 63 -> 0 <= copy < 2 ^ 31 ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_uw) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom)
      (* s1: this lemma walks updatewindow (its own s0 .. s4), so its register numbers are NOT rotated *)
      /\ JUW v R1 M1 pend copy (bv_unsigned (getr R 8)) (bv_unsigned (getr R 9)) (bv_unsigned (getr R 18)) (bv_unsigned (getr R 19)) (bv_unsigned (getr R 20))
      /\ (forall rg, reg_in rg [2; 8; 9; 10; 12; 18; 19]%bv = false -> getr R1 rg = getr R rg)
      /\ LMEM v (mkW s c r) M1 /\ agree_out (SCR v) M M1 /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c r R M pend copy HM Hput HWN G10 G11 G12 G1 G2 Bpend Bcopy. unfold INF_FRAME in G2. unfold pc6p_uw_ret in G1.
    open_ictx C. pose proof HM as HM0. open_lmem HM. open_zs Mzs. unfold mapped in *.
    assert (HWB : 0 < cv_WB v /\ cv_WN v <= 2 ^ 23) by (clear - CWB HWN; lia).
    pose proof (is6p_window_h _ _ _ _ Msc) as C72. cbn [q_window] in C72.
    symex DPImg.psegs (CFG [] [] [] [pc6p_uwj] []) 20%nat [true]
      [RVal (EVar 33%nat); RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (10, EVar 34%nat); (11, EVar 35%nat); (12, EVar 39%nat); (1, EVar 36%nat)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63); (38%nat, 2 ^ 64); (39%nat, 2 ^ 31)]
      NoRegions [cv_sp v - 224; cv_S v; cv_ZP v; pend; (addr! (AddrP.f_inflate + 0x1c88)); cv_WB v; cv_opq v; copy] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6p_uw) M s6p_rom) R' HR' Hfr Hms.
    all: try (unfold INF_FRAME in *; arm_side).
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTUE" G end.
    match type of Hms with msteps _ _ (mkst _ _ ?Mx _) => exists R', Mx end.
    split; [by_run Hms|].
    symex_reg HR' (8%bv : reg) as Q8. symex_reg HR' (9%bv : reg) as Q9. symex_reg HR' (19%bv : reg) as Q19. symex_reg HR' (2%bv : reg) as Q2. symex_reg HR' (10%bv : reg) as Q10.
    lazymatch type of Hms with msteps _ _ (mkst _ _ ?Mx _) =>
      assert (AG : agree_out (SCR v) M Mx)
        by (unfold INF_FRAME in *; do 6 (apply (agree_scratch_store v C); [| unfold INF_FRAME, INF_SCRATCH; cbn; lia | unfold INF_FRAME, INF_SCRATCH; cbn; lia]); apply agree_out_refl)
    end.
    split.
    { unfold JUW, uw_regs, UWF, INF_FRAME. split; [| split; [exact Q10 | repeat match goal with |- _ /\ _ => split end; tower_cell]].
      rewrite Q8, Q9, Q19, Q2. repeat split; try reflexivity; f_equal; lia. }
    split; [fr_weak Hfr|].
    split; [| split; [exact AG | intros x Hx; repeat apply wbytes_grows; exact Hx]].
    apply (LMEM_agree_scratch v C s c r M _ HM0 Hput AG). intros x Hx; repeat apply wbytes_grows; exact Hx.
  Qed.
End UwEnter.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma bZ_cbytes : forall a so n,
  (forall i, so <= i < so + Z.of_nat n -> 0 <= arr_get a i < 256) ->
  ZChkAdl.bZ (cbytes (arr_get a) so n) = arr_slice a so (Z.of_nat n).
Proof.
  intros a so n. unfold arr_slice. rewrite Nat2Z.id. revert so. induction n as [|n IH]; intros so Hr; [reflexivity|].
  cbn [cbytes arr_slice_nat ZChkAdl.bZ map]. unfold ZChkAdl.bZ in IH. f_equal.
  - rewrite Z_to_bv_small; [reflexivity|]. unfold bv_modulus. cbn. pose proof (Hr so ltac:(lia)). lia.
  - apply IH. intros i Hi. apply Hr. lia.
Qed.

(* s1 (            ) 2026-11-12, zlib 1.4, EXPERIMENT tree p10, route (B) of          ASK 6.
   PADc at 1.4: the padded run ends at the plain run's stop and at the plain final world padded, EXCEPT that on
   SRet Z_NEED_DICT its total_in is the plain one + IPAD (arm_DICT adds `in - avail_in`, and the padded `in` is
   IPAD more). padc14_stmt is a HYPOTHESIS here, as padc_stmt was.
   s1 2026-11-12 (p11, the lead's ruling "PADC route B + spec lemma"): padc14_stmt is now the model layer's EXACT
   equation with NO premise, and spec/zmodel/InflatePad.inf_loop_padc proves it (InflatePad.dpad: on SRet Z_NEED_DICT
   total_in is InflatePad.dict_tin of the plain record; that is the plain total_in + IPAD when `in - have` does not
   wrap, InflatePad.dict_tin_nowrap, which [dict_nowrap_of] below gets from the padded last record's RINV and NU). *)
Definition padc14_stmt : Prop := forall (iv : ivariant) (flush : Z) (w : iw),
  inf_loop iv flush (wpad w)
  = (fst (inf_loop iv flush w), wpad (InflatePad.dpad (fst (inf_loop iv flush w)) (snd (inf_loop iv flush w)))).

(** the plain last record's `in - have` does not wrap: from the padded last record's LRNGq and 4 <= next (NU) *)
Lemma dict_nowrap_of : forall NI NO WN TOT0 pd stop w,
  LRNGq NI NO WN TOT0 (InflatePadObliv.spad pd (wpad (InflatePad.dpad stop w))) -> NI < 2 ^ 32 ->
  4 <= ir_next (w_r (InflatePadObliv.spad pd (wpad (InflatePad.dpad stop w)))) ->
  0 <= ir_in (w_r w) - ir_have (w_r w) /\ ir_in (w_r w) - ir_have (w_r w) + 4 < 2 ^ 32.
Proof.
  intros NI NO WN TOT0 pd stop w LR HN N4.
  assert (ER : w_r (InflatePadObliv.spad pd (wpad (InflatePad.dpad stop w))) = InflatePad.padr (w_r w)).
  { change (w_r (InflatePadObliv.spad pd (wpad (InflatePad.dpad stop w)))) with (InflatePad.padr (w_r (InflatePad.dpad stop w))).
    rewrite InflatePad.dpad_r. reflexivity. }
  rewrite ER in N4.
  assert (RI : RINV NI NO (InflatePad.padr (w_r w))).
  { rewrite <- ER. revert LR. generalize (InflatePadObliv.spad pd (wpad (InflatePad.dpad stop w))). intros [s0 c0 r0] LR.
    exact (LRNGq_R NI NO WN TOT0 s0 c0 r0 LR). }
  unfold RINV in RI. revert RI N4. destruct (w_r w) as [q0 q1 q2 q3 q4 q5 q6 q7 q8].
  cbn [InflatePad.padr irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  intros RI N4. lia.
Qed.

Lemma dict_bytes : forall T, Z_to_le_bytes 8 (wrap64 (wrap64 (T + IPAD) - IPAD)) = Z_to_le_bytes 8 T.
Proof.
  intros T. rewrite !wrap64_mod, Zminus_mod_idemp_l. replace (T + 4 - 4) with T by lia. apply le8_mod64.
Qed.

Section Call.
  Variable v : icv.
  (* [comment removed for export] *)
  Hypothesis C : ictx v.
  Hypothesis MEMCPY : memcpy_run6p.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis ADLER : adler32_any_run6p ROM.
  Hypothesis LOOP : loop_stmt.
  Hypothesis HD0 : cv_hd v = 0.   (* E13 (      ): no gz_header; with one the loop is harm's *)   (* [comment removed for export] *)
  (* E9p (      ): the model facts over pinvc / the padded view, named (       , E9p model part) *)
  Hypothesis DISPATCH : dispatch_okc_stmt.
  Hypothesis ENTRYC : entryc_stmt.
  Hypothesis PADC : padc14_stmt.   (* s1 (1.4, experiment p10): was padc_stmt *)
  Hypothesis PADOBL : InflatePadOk.padobl_stmt.   (*        PAD_OBLIV: the loop over the pad pd *)
  Hypothesis RCC : rcc_stmt.
  (* E9z (      ): the windowBits 0 facts, named (       , E9z model part) *)
  Hypothesis ASKWB : askwb_stmt.
  Hypothesis CRC : crc32_run6pj ROM.   (* E12 (      ): crc32, the gzip check *)

  Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v).
  Local Abbreviation WN := (cv_WN v). Local Abbreviation TOT0 := (cv_TOT0 v).

  (* [comment removed for export] *)
  Lemma call_loop : forall s (c : icall) M,
    CMEM v s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = NI - IPAD -> ic_avail_out c = NO -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    LX v (W1Mp s c) -> pinvc NI NO WN TOT0 (W1Mp s c) ->
    InflateNoUnder.NU (NI - 4) NO WN TOT0 (W1Mp s c) ->   (* P4c: the padded record past the pad (nu_entry) *)
    let '(stop, w') := inf_loop ivar_ref (cv_flush v) (W1Mp s c) in
    exists R2 M2,
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R2 (Z_to_bv 64 (stop_pc stop)) M2 s6p_rom)
      /\ loop_post v (W1Mp s c) stop w' R2 M2
      /\ (forall x, M x <> None -> M2 x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + ir_put (w_r w')) ->
            M2 x = M x).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 HX HP HNU.
    destruct (pro_run v C s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11) as (R1 & M1 & Hms1 & HM1 & HRC1 & HF1 & HV1 & G26 & AG1 & Gr1).
    assert (HE1 : ENTRY v (W1Mp s c) R1 M1).
    { split; [exact HM1|]. split; [exact HRC1|]. split; [exact HX|]. split; [exact HF1|]. split; [exact HV1|]. intros _; exact G26. }
    pose proof (LOOP v (W1Mp s c) R1 M1 C HD0 HE1 HP HNU) as L.
    destruct (inf_loop ivar_ref (cv_flush v) (W1Mp s c)) as [stop w'].
    destruct L as (R2 & M2 & Hms2 & HLP & HMF).
    exists R2, M2. split.
    { eapply msteps_trans; [exact Hms1|]. change (w_s (W1Mp s c)) with (s_entryM s) in Hms2. exact Hms2. }
    split; [exact HLP|].
    destruct HMF as (_ & Hg2 & HE2). split; [intros x Hx; apply Hg2, Gr1, Hx|].
    intros x N1 N2 N3 N4. pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. unfold INF_FRAME, INF_SCRATCH in *.
    rewrite (HE2 x); [| lia | exact N2 | exact N3 | change (ir_put (w_r (W1Mp s c))) with (ic_next_out c); rewrite Hno; lia].
    apply AG1. intros [Hin|[Hin|Hin]]; [cbn in Hin; lia | cbn in Hin; lia | exact Hin].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition ckA (s : inflate_state) (c : icall) (r : iregs) : Z :=   (* E12 (      ): the model's UPDATE_CHECK (crc32 if flags <> 0); was adler32 only *)
    UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)).
  (* [comment removed for export] *)
  Definition sL (s : inflate_state) (c : icall) (r : iregs) : inflate_state :=
    if noupd s r then sT s r else iset_check (sT s r) (ckA s c r).
  Definition cL (s : inflate_state) (c : icall) (r : iregs) : icall :=
    icset_data_type (if noupd s r then cT v c r else icset_adler (cT v c r) (ckA s c r)) (dtv (sL s c r)).

  Lemma sL_fields : forall s c r,
    is_bits (sL s c r) = is_bits s /\ is_last (sL s c r) = is_last s /\ is_mode (sL s c r) = is_mode s
    /\ is_wrap (sL s c r) = is_wrap s /\ is_wbits (sL s c r) = is_wbits s /\ is_flags (sL s c r) = is_flags s
    /\ is_havedict (sL s c r) = is_havedict s /\ is_window (sL s c r) = is_window s /\ is_window_blk (sL s c r) = is_window_blk s
    /\ is_wsize (sL s c r) = is_wsize s.
  Proof. intros s c r. unfold sL, sT. destruct (noupd s r); destruct s; repeat split; reflexivity. Qed.
  Lemma sL_fields2 : forall s c r,
    is_whave (sL s c r) = is_whave s /\ is_wnext (sL s c r) = is_wnext s /\ is_lens (sL s c r) = is_lens s
    /\ is_work (sL s c r) = is_work s /\ is_codes (sL s c r) = is_codes s /\ is_hold (sL s c r) = is_hold s.
  Proof. intros s c r. unfold sL, sT. destruct (noupd s r); destruct s; repeat split; reflexivity. Qed.

  Lemma cL_fields : forall s c r,
    ic_next_out (cL s c r) = ic_next_out c /\ ic_input (cL s c r) = ic_input c /\ ic_msg (cL s c r) = ic_msg c
    /\ ic_next_in (cL s c r) = ic_next_in c /\ ic_avail_in (cL s c r) = ic_avail_in c /\ ic_avail_out (cL s c r) = ic_avail_out c
    /\ ic_outbuf (cL s c r) = ic_outbuf c.
  Proof. intros s c r. unfold cL, cT. destruct (noupd s r); destruct c; repeat split; reflexivity. Qed.

  Lemma CMEM_of_LMEM' : forall s c r M, LMEM v (mkW s c r) M -> ir_put r = ic_next_out c -> CMEM v s c M.
  Proof. intros s c r M HM Hp. destruct HM. cbn [w_s w_c w_r] in *. rewrite Hp in *. constructor; assumption. Qed.

  (* s1 (1.4, experiment p10): the memory relation reads total_in only through its 8 bytes *)
  Lemma LMEM_total_in_bytes : forall s c r M t,
    LMEM v (mkW s (icset_total_in c t) r) M -> Z_to_le_bytes 8 t = Z_to_le_bytes 8 (ic_total_in c) ->
    LMEM v (mkW s c r) M.
  Proof.
    intros s c r M t H E. open_lmem H.
    constructor; cbn [w_s w_c w_r] in *; try assumption.
    all: try (destruct c; assumption).
    pose proof Mzs as Q. unfold izs6p in Q |- *.
    destruct Q as (Q0 & Q8 & Q16 & Q24 & Q32 & Q40 & Q48 & Q56 & Q64 & Q72 & Q80 & Q96 & Q88).
    destruct c as [c_input c_next_in c_avail_in c_outbuf c_next_out c_avail_out c_total_in c_total_out c_adler c_data_type c_msg].
    cbn [ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out ic_msg ic_adler ic_data_type icset_total_in] in *.
    repeat split; try assumption. unfold cell in *. rewrite <- E. exact Q16.
  Qed.

  (* [comment removed for export] *)
  Lemma uw_s1_iset_total : forall s m, uw_s1 (iset_total s m) = iset_total (uw_s1 s) m.
  Proof. intros s m. unfold uw_s1. destruct s. cbn. destruct (_ =? 0); reflexivity. Qed.
  Lemma uw_s1_iset_check : forall s m, uw_s1 (iset_check s m) = iset_check (uw_s1 s) m.
  Proof. intros s m. unfold uw_s1. destruct s. cbn. destruct (_ =? 0); reflexivity. Qed.
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma uwc_big_total : forall s1 (wb : arr) m ws,
    iset_whave (iset_wnext (iset_window (iset_total s1 m) wb) 0) ws = iset_total (iset_whave (iset_wnext (iset_window s1 wb) 0) ws) m.
  Proof. intros s1 wb m ws. destruct s1; reflexivity. Qed.
  Lemma uwc_big_check : forall s1 (wb : arr) m ws,
    iset_whave (iset_wnext (iset_window (iset_check s1 m) wb) 0) ws = iset_check (iset_whave (iset_wnext (iset_window s1 wb) 0) ws) m.
  Proof. intros s1 wb m ws. destruct s1; reflexivity. Qed.
  Lemma uwc_big_fields : forall s1 (wb : arr) ws,
    let s2 := iset_whave (iset_wnext (iset_window s1 wb) 0) ws in
    is_bits s2 = is_bits s1 /\ is_hold s2 = is_hold s1 /\ is_mode s2 = is_mode s1 /\ is_last s2 = is_last s1
    /\ is_wrap s2 = is_wrap s1 /\ is_wbits s2 = is_wbits s1 /\ is_flags s2 = is_flags s1 /\ is_havedict s2 = is_havedict s1
    /\ is_total s2 = is_total s1 /\ is_check s2 = is_check s1 /\ is_window_blk s2 = is_window_blk s1.
  Proof. intros s1 wb ws. destruct s1; repeat split; reflexivity. Qed.
  Lemma uw_s1_fields : forall s,
    let s2 := uw_s1 s in
    is_bits s2 = is_bits s /\ is_hold s2 = is_hold s /\ is_mode s2 = is_mode s /\ is_last s2 = is_last s
    /\ is_wrap s2 = is_wrap s /\ is_wbits s2 = is_wbits s /\ is_flags s2 = is_flags s /\ is_havedict s2 = is_havedict s
    /\ is_total s2 = is_total s /\ is_check s2 = is_check s /\ is_window_blk s2 = is_window_blk s.
  Proof. intros s. unfold uw_s1. destruct (is_wsize s =? 0); destruct s; repeat split; reflexivity. Qed.
  Lemma uwc_iset_total : forall s src e copy m, uwc (iset_total s m) src e copy = iset_total (uwc s src e copy) m.
  Proof.
    intros s src e copy m. unfold uwc, uw_dist. cbv zeta. rewrite uw_s1_iset_total.
    replace (uw_ws (iset_total s m)) with (uw_ws s) by (destruct s; reflexivity).
    generalize (uw_s1 s); intros s1. generalize (uw_ws s); intros ws.
    replace (is_wnext (iset_total s1 m)) with (is_wnext s1) by (destruct s1; reflexivity).
    replace (is_whave (iset_total s1 m)) with (is_whave s1) by (destruct s1; reflexivity).
    replace (is_window (iset_total s1 m)) with (is_window s1) by (destruct s1; reflexivity).
    destruct (ws <=? copy); [apply uwc_big_total|].
    set (dist := if copy <? ws - is_wnext s1 then copy else ws - is_wnext s1).
    replace (is_window (iset_window (iset_total s1 m) (arr_blit (is_window s1) (is_wnext s1) src (e - copy) dist)))
      with (is_window (iset_window s1 (arr_blit (is_window s1) (is_wnext s1) src (e - copy) dist))) by (destruct s1; reflexivity).
    destruct (negb _); [destruct s1; reflexivity|].
    destruct (is_whave s1 <? ws); destruct s1; reflexivity.
  Qed.
  Lemma uwc_iset_check : forall s src e copy m, uwc (iset_check s m) src e copy = iset_check (uwc s src e copy) m.
  Proof.
    intros s src e copy m. unfold uwc, uw_dist. cbv zeta. rewrite uw_s1_iset_check.
    replace (uw_ws (iset_check s m)) with (uw_ws s) by (destruct s; reflexivity).
    generalize (uw_s1 s); intros s1. generalize (uw_ws s); intros ws.
    replace (is_wnext (iset_check s1 m)) with (is_wnext s1) by (destruct s1; reflexivity).
    replace (is_whave (iset_check s1 m)) with (is_whave s1) by (destruct s1; reflexivity).
    replace (is_window (iset_check s1 m)) with (is_window s1) by (destruct s1; reflexivity).
    destruct (ws <=? copy); [apply uwc_big_check|].
    set (dist := if copy <? ws - is_wnext s1 then copy else ws - is_wnext s1).
    replace (is_window (iset_window (iset_check s1 m) (arr_blit (is_window s1) (is_wnext s1) src (e - copy) dist)))
      with (is_window (iset_window s1 (arr_blit (is_window s1) (is_wnext s1) src (e - copy) dist))) by (destruct s1; reflexivity).
    destruct (negb _); [destruct s1; reflexivity|].
    destruct (is_whave s1 <? ws); destruct s1; reflexivity.
  Qed.
  (* [comment removed for export] *)
  Lemma uwc_fields : forall s src e copy,
    let s2 := uwc s src e copy in
    is_bits s2 = is_bits s /\ is_hold s2 = is_hold s /\ is_mode s2 = is_mode s /\ is_last s2 = is_last s
    /\ is_wrap s2 = is_wrap s /\ is_wbits s2 = is_wbits s /\ is_flags s2 = is_flags s /\ is_havedict s2 = is_havedict s
    /\ is_total s2 = is_total s /\ is_check s2 = is_check s /\ is_window_blk s2 = is_window_blk s.
  Proof.
    intros s src e copy. cbv zeta. unfold uwc. cbv zeta.
    destruct (uw_ws s <=? copy).
    { pose proof (uwc_big_fields (uw_s1 s) (arr_blit (is_window (uw_s1 s)) 0 src (e - uw_ws s) (uw_ws s)) (uw_ws s)) as B. cbv zeta in B.
      pose proof (uw_s1_fields s) as A. cbv zeta in A.
      destruct B as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
      destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11. repeat split; assumption. }
    destruct (negb _); [| destruct (is_whave (uw_s1 s) <? uw_ws s)]; unfold uw_s1; destruct (is_wsize s =? 0); destruct s; repeat split; reflexivity.
  Qed.
  Lemma sL_uwc : forall s c r src e copy,
    sL (uwc s src e copy) c r = uwc (sL s c r) src e copy /\ cL (uwc s src e copy) c r = cL s c r.
  Proof.
    intros s c r src e copy.
    pose proof (uwc_fields s src e copy) as U. cbv zeta in U. destruct U as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
    assert (EsT : sT (uwc s src e copy) r = uwc (sT s r) src e copy) by (unfold sT; rewrite U9, uwc_iset_total; reflexivity).
    assert (Eck : ckA (uwc s src e copy) c r = ckA s c r) by (unfold ckA, UPDATE_CHECK_bytes; rewrite U10, U7; reflexivity).
    assert (Enu : noupd (uwc s src e copy) r = noupd s r) by (unfold noupd; rewrite U5; reflexivity).
    assert (EsL : sL (uwc s src e copy) c r = uwc (sL s c r) src e copy).
    { unfold sL. rewrite EsT, Eck, Enu. destruct (noupd s r); [reflexivity | symmetry; apply uwc_iset_check]. }
    split; [exact EsL|].
    unfold cL. rewrite EsL, Eck, Enu.
    pose proof (uwc_fields (sL s c r) src e copy) as W. cbv zeta in W. destruct W as (W1 & W2 & W3 & W4 & _).
    unfold dtv. rewrite W1, W3, W4. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Definition CCUR (cf : icall) : Prop :=
    0 <= ic_next_in cf /\ 0 <= ic_avail_in cf /\ ic_next_in cf + ic_avail_in cf = NI
    /\ 0 <= ic_next_out cf /\ 0 <= ic_avail_out cf /\ ic_next_out cf + ic_avail_out cf = NO
    /\ (forall i, 0 <= i < ic_next_out cf -> 0 <= arr_get (ic_outbuf cf) i < 256).
  Lemma CCUR_cLR : forall s c r, CINV NI NO c -> RINV NI NO r -> CCUR (cL (sR s r) (cR c r) r).
  Proof.
    intros s c r HC HR. pose proof (cL_fields (sR s r) (cR c r) r) as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
    pose proof (cR_fields c r) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    unfold CCUR. rewrite L1, L4, L5, L6, L7, F1, F2, F3, F4, F6. unfold CINV, RINV in *.
    destruct HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Cob & _).
    repeat match goal with |- _ /\ _ => split end; try lia. intros i Hi. apply Cob. lia.
  Qed.

  (* E9p (      ): the leave's pieces on the padded record are the unpadded ones, with the icall padded back (the leave
     never reads the input or next_in / in beyond what cpad / rpad shift) *)
  Lemma W1Mp_wpad : forall s c, W1Mp s (cpad c) = wpad (W1M s c).
  Proof. reflexivity. Qed.
  Lemma sR_rpad : forall s r, sR s (rpad r) = sR s r.
  Proof. reflexivity. Qed.
  Lemma cR_pad : forall c r, cR (cpad c) (rpad r) = cpad (cR c r).
  Proof. intros c r. destruct c; reflexivity. Qed.
  Lemma sL_pad : forall s c r, sL s (cpad c) (rpad r) = sL s c r.
  Proof. reflexivity. Qed.
  Lemma cL_pad : forall s c r, cL s (cpad c) (rpad r) = cpad (cL s c r).
  Proof. intros s c r. unfold cL. rewrite sL_pad. change (noupd s (rpad r)) with (noupd s r). destruct c. destruct (noupd s r); reflexivity. Qed.
  Lemma retv_rpad : forall fl r, retv v fl (rpad r) = retv v fl r.
  Proof. reflexivity. Qed.
  (*        PAD_OBLIV: the same with the pad pd over the 4 bytes (InflatePadObliv.cpad pd): the leave reads no input *)
  Lemma cR_padq : forall pd c r, cR (InflatePadObliv.cpad pd (cpad c)) (rpad r) = InflatePadObliv.cpad pd (cpad (cR c r)).
  Proof. intros pd c r. destruct c; reflexivity. Qed.
  Lemma sL_padq : forall pd s c r, sL s (InflatePadObliv.cpad pd (cpad c)) (rpad r) = sL s c r.
  Proof. reflexivity. Qed.
  Lemma cL_padq : forall pd s c r, cL s (InflatePadObliv.cpad pd (cpad c)) (rpad r) = InflatePadObliv.cpad pd (cpad (cL s c r)).
  Proof.
    intros pd s c r. unfold cL. rewrite sL_padq. change (noupd s (rpad r)) with (noupd s r). destruct c.
    destruct (noupd s r); reflexivity.
  Qed.
  Lemma zret_cunpadq : forall pd c rc, zret_of_icall (cunpad (InflatePadObliv.cpad pd (cpad c))) rc = zret_of_icall c rc.
  Proof. intros pd c rc. destruct c. unfold zret_of_icall, cunpad, cpad, InflatePadObliv.cpad. cbn. f_equal. lia. Qed.

(* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma iset_total_facts : forall s m,
    is_wrap (iset_total s m) = is_wrap s /\ is_flags (iset_total s m) = is_flags s /\ is_check (iset_total s m) = is_check s
    /\ is_bits (iset_total s m) = is_bits s /\ is_last (iset_total s m) = is_last s /\ is_mode (iset_total s m) = is_mode s.
  Proof. intros s m. destruct s; repeat split; reflexivity. Qed.

  Lemma leave_tail_eq : forall flush s (c : icall) r,
    ic_avail_in c = ir_have r -> ic_avail_out c = ir_left r -> ic_next_out c = ir_put r -> ir_in r = NI - IPAD ->
    0 <= ir_out r - ir_left r < 2 ^ 32 ->   (* E12 (      ): any wrap / flags: the update is UPDATE_CHECK on both sides *)
    leave_tail flush s c r = (sL s c r, zret_of_icall (cL s c r) (retv v flush r)).
  Proof.
    intros flush s c r Hai Hao Hno Hin Bout.
    pose proof (iset_total_facts s (wrap64 (is_total s + (ir_out r - ir_left r)))) as (T1 & T2 & T3 & T4 & T5 & T6).
    pose proof (icset_total_in_facts c (wrap64 (ic_total_in c + wrap32 (cv_NI v - IPAD - ir_have r)))) as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
    pose proof (icset_total_out_facts (icset_total_in c (wrap64 (ic_total_in c + wrap32 (cv_NI v - IPAD - ir_have r)))) (wrap64 (ic_total_out c + (ir_out r - ir_left r)))) as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11).
    unfold leave_tail. rewrite Hai, Hao, Hin. rewrite (wrap32_id (ir_out r - ir_left r)) by lia. cbv zeta. rewrite I7. rewrite T1.
    unfold cL; unfold sL; unfold noupd, sT, cT, ckA, retv, dtv.
    destruct (Z.land (is_wrap s) 4 =? 0); cbn [negb andb]; rewrite ?orb_true_r, ?orb_false_r; cbn [andb].
    - reflexivity.
    - destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [E0|E0]; cbn [negb].
      + reflexivity.
      + unfold UPDATE_CHECK_bytes. rewrite T2. rewrite T3, O6, I6, O3, I3, Hno. reflexivity.
  Qed.

  Lemma srng_win : forall s, SRNGq s ->
    0 <= is_wsize s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32 /\ 0 <= is_wnext s < 2 ^ 32
    /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s)
    /\ (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s).
  Proof.
    intros s H. unfold SRNGq in H.
    destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hws & Hwh & Hwn & H).
    do 14 (destruct H as [_ H]). destruct H as (_ & A & B).
    repeat split; try lia; intros; try apply A; try apply B; assumption.
  Qed.


  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma LVCK : forall w w',
    pinvc NI NO WN TOT0 w -> inf_loop ivar_ref (cv_flush v) w = (SLeave, w') ->
    ir_out (w_r w') <> ir_left (w_r w') -> Z.land (is_wrap (w_s w')) 4 <> 0 -> is_flags (w_s w') = 0 ->
    ck_adl (is_check (w_s w')).
  Proof.
    intros w w' PI E. pose proof PI as ((NI32 & NO32) & _).
    exact (inf_loop_leave ivar_ref (cv_flush v) NI NO WN TOT0 NI32 NO32 DISPATCH w w' PI E).
  Qed.

  (* [comment removed for export] *)
  Lemma needv_tail : forall s c r, needv v (sL (sR s r) (cR c r) r) r = needv v s r.
  Proof.
    intros s c r. pose proof (sL_fields (sR s r) (cR c r) r) as (_ & _ & Fm & _ & _ & _ & _ & _ & _ & Fws).
    pose proof (sR_fields s r) as (_ & _ & Y3 & _ & _ & _ & _ & _ & _ & _ & Y11 & _).
    unfold needv. rewrite Fm, Fws, Y3, Y11. reflexivity.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_tail : forall s c r R M,
    LMEM v (mkW s c r) M -> LREG_leave v (mkW s c r) R -> RINV NI NO r -> CINV NI NO c ->
    ir_in r = NI -> (is_wrap s = 5 \/ is_wrap s = 1 \/ is_wrap s = 0 \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) -> (is_wrap s = 5 -> is_flags s = 0 \/ ir_out r = ir_left r) ->
    HEAD <= is_mode s <= MEM -> 0 <= ir_bits r < 64 -> - 2 ^ 31 <= is_last s < 2 ^ 31 ->
    0 <= is_total s < 2 ^ 64 -> 0 <= is_check s < 2 ^ 64 -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    (is_wsize s = 0 \/ is_wsize s = WN) ->
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_leave) M s6p_rom)
                     (mkst R' (Z_to_bv 64 (if needv v s r then pc6p_uw else pc6p_ret)) M' s6p_rom)
      /\ LMEM v (mkW (sL (sR s r) (cR c r) r) (cL (sR s r) (cR c r) r) r) M'
      /\ getr R' 2 = zw (cv_sp v - 224) /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4 /\ getr R' 8 = zw (cv_S v)
      /\ (needv v s r = true ->
            getr R' 10 = zw (cv_ZP v) /\ getr R' 11 = zw (cv_P0 v + ir_put r) /\ getr R' 12 = zw (ir_out r - ir_left r)
            /\ getr R' 1 = zw pc6p_uw_ret /\ getr R' 19 = zw (ir_left r)
            /\ getr R' 9 = zw (ir_ret r) /\ getr R' 18 = zw (ir_have r) /\ getr R' 21 = zw (NI - IPAD) /\ getr R' 25 = zw (ir_out r)
            /\ getr R' 20 = zw (ir_out r - ir_left r))
      /\ (needv v s r = false -> getr R' 21 = zw (retv v (cv_flush v) r))
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> M' x = M x).
  Proof.
    intros s c r R M HM HR RI CI Hin Hw Hf Hmode Hbits Hlast Htot Hck Hret Hflr Hws.
    pose proof (pins_of_leave _ _ _ _ _ HR) as (P2 & P25 & P10 & P11 & P9 & P18 & P1 & P22 & P23 & P26 & P8 & P3 & P4).
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_P0 _ C) as CP0.
    pose proof RI as RI0. open_rinv RI. pose proof CI as CI0. open_cinv CI.
    assert (Hput : 0 <= ir_put r <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hout : 0 <= ir_out r - ir_left r <= ir_put r /\ ir_out r - ir_left r < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    pose proof (sR_fields s r) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    pose proof (cR_fields c r) as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11).
    pose proof (sT_fields (sR s r) r) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11).
    pose proof (cT_fields v (cR c r) r) as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
    rewrite <- (needv_tail s c r).
    (* [comment removed for export] *)
    let Tw := type of Hw in change (@id Prop Tw) in Hw.   (* E12: the 7 wraps, hidden from lia *)
    destruct (lv_T1 v C s c r R M HM HR RI0 CI0 Hin Hw Hf Htot Hck Hret Hflr)
      as (R1 & Hms1 & HM1 & Hfr1 & Q20 & Q24 & Q19 & Q2 & Q8 & Q9 & Q18 & Q25 & Q23 & Q3 & Q4 & Qz & Qnz).
    set (s1 := sT (sR s r) r) in *. set (c1 := cT v (cR c r) r) in *.
    assert (Enu : noupd (sR s r) r = noupd s r) by (unfold noupd; rewrite Y5; reflexivity).
    destruct (Bool.bool_dec (noupd s r) true) as [E0|E0]; [| apply not_true_is_false in E0]; rewrite E0 in Hms1.
    - (* [comment removed for export] *)
      destruct (Qz E0) as (Q10 & Q11 & Q1).
      assert (Esl : sL (sR s r) (cR c r) r = s1) by (unfold sL; rewrite Enu, E0; reflexivity).
      assert (Ecl : cL (sR s r) (cR c r) r = icset_data_type c1 (dtv s1)) by (unfold cL; rewrite Enu, E0, Esl; reflexivity).
      rewrite Esl, Ecl.
      destruct (lv_T3 v C s1 c1 r R1 (MT1 v s c r M) HM1 RI0 ltac:(subst c1; rewrite K1; exact X3)
                  ltac:(subst s1; rewrite T1, Y1; exact Hbits) ltac:(subst s1; rewrite T4, Y4; exact Hlast) ltac:(subst s1; rewrite T3, Y3; exact Hmode)
                  ltac:(subst s1; rewrite T9, Y11; exact Hws)
                  Q2 Q25 Q10 Q11 Q1 ltac:(subst s1; rewrite T1, Y1; exact Q23) Q18 Q19 Q24)
        as (R2 & bs & Hms2 & Hbl & Ebs & Q2' & Hfr2 & QT & QF).
      pose proof (LMEM_store_dt v C s1 c1 r (MT1 v s c r M) (dtv s1) bs HM1 Hput Hbl Ebs) as HM2.
      assert (FT : forall x : word, ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) -> ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) ->
                   wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs x = M x).
      { intros x N2 N3. pose proof (u64_range x). rewrite wbytes_inside; [apply (MT1_other v C); assumption | lia | rewrite Hbl; cbn; lia | rewrite Hbl; cbn; lia]. }
      destruct (needv v s1 r) eqn:EN.
      + (* [comment removed for export] *)
        destruct (QT eq_refl) as (C10 & C11 & C12 & C1 & C18).
        exists R2, (wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs).
        split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HM2|].
        split; [exact Q2'|]. split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact Q3|]. split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q25|].
        split.
        { intros _. split; [exact C10|]. split; [exact C11|]. split; [exact C12|]. split; [exact C1|]. split; [exact C18|].
          split; [rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q8|]. split; [rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q9|].
          split; [rewrite (Hfr2 (21%bv : reg) eq_refl); exact Q20|]. split; [rewrite (Hfr2 (25%bv : reg) eq_refl); exact Q24|].
          rewrite (Hfr2 (20%bv : reg) eq_refl); exact Q19. }
        split; [intros X; discriminate X|].
        split; [intros x Hx; apply wbytes_grows; apply (MT1_grows v); exact Hx|].
        intros x N1 N2 N3. apply FT; assumption.
      + (* [comment removed for export] *)
        destruct (QF eq_refl) as (C11 & C1 & C18).
        destruct (lv_ret v C r R2 (wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs) RI0 Hret Q2' C11
                    ltac:(rewrite (Hfr2 (21%bv : reg) eq_refl); exact Q20) ltac:(rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q9)
                    ltac:(rewrite (Hfr2 (25%bv : reg) eq_refl); exact Q24) C1 ltac:(rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q8))
          as (R3 & Hms3 & A20 & A2 & Hfr3).
        exists R3, (wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs).
        split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
        split; [exact HM2|].
        split; [exact A2|]. split; [rewrite (Hfr3 (3%bv : reg) eq_refl), (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
        split; [rewrite (Hfr3 (4%bv : reg) eq_refl), (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q25|].
        split; [intros X; discriminate X|].
        split; [intros _; exact A20|].
        split; [intros x Hx; apply wbytes_grows; apply (MT1_grows v); exact Hx|].
        intros x N1 N2 N3. apply FT; assumption.
    - (* [comment removed for export] *)
      assert (Eo0 : ir_out r - ir_left r <> 0).
      { unfold noupd in E0. apply Bool.orb_false_iff in E0. destruct E0 as [E0a _]. apply Z.eqb_neq in E0a. exact E0a. }
      (* E12: the check update runs when wrap & 4 (wrap 5 / 6 / 7): adler32 if flags = 0, crc32 if flags <> 0 (gzip) *)
      destruct (Qnz E0) as (Q10 & Q11 & Q12 & Q1 & Q21).
      assert (Esl : sL (sR s r) (cR c r) r = iset_check s1 (ckA (sR s r) (cR c r) r)) by (unfold sL; rewrite Enu, E0; reflexivity).
      assert (Ecl : cL (sR s r) (cR c r) r = icset_data_type (icset_adler c1 (ckA (sR s r) (cR c r) r)) (dtv (sL (sR s r) (cR c r) r)))
        by (unfold cL; rewrite Enu, E0; reflexivity).
      set (n := Z.to_nat (ir_out r - ir_left r)).
      assert (Hn : Z.of_nat n = ir_out r - ir_left r) by (subst n; apply Z2Nat.id; clear - Hout; lia).
      set (d := cbytes (arr_get (ic_outbuf c)) (ir_put r - (ir_out r - ir_left r)) n).
      assert (Hlen : length d = n) by (subst d; apply cbytes_length).
      pose proof HM1 as HM1'. open_lmem HM1'. unfold mapped in *.
      assert (Eob : ic_outbuf c1 = ic_outbuf c) by (subst c1; rewrite K7; exact X6).
      rewrite Eob in Mout.
      pose proof (cells_rdn_bytes DPImg.psegs (MT1 v s c r M) (cv_P0 v) (ir_put r) (arr_get (ic_outbuf c)) (ir_put r - (ir_out r - ir_left r)) n Mout
                    ltac:(clear - Hout; lia) ltac:(rewrite Hn; clear - Hout; lia) ltac:(clear - CP0; lia) ltac:(clear - CP0 Hput; lia)) as Hrdn.
      fold d in Hrdn. rewrite <- Hlen in Hrdn.
      assert (HNO : 0 < NO) by (clear - Eo0 Hout Hput; lia).
      pose proof (ic_d_fP _ C HNO) as CfP.
      assert (CALL : exists R2 M2,
          msteps DPImg.psegs (mkst R1 (Z_to_bv 64 (if is_flags s =? 0 then A6P_ADLER32 else A6P_CRC32)) (MT1 v s c r M) s6p_rom)
                          (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1c00))) M2 s6p_rom)
          /\ getr R2 10 = zw (ckA (sR s r) (cR c r) r) /\ getr R2 2 = zw (cv_sp v - 224)
          /\ (forall rg : reg, reg_in rg c_clob = false -> getr R2 rg = getr R1 rg)
          /\ agree_out [(cv_sp v - 224 - CRC_FR6pJ, CRC_FR6pJ)] (MT1 v s c r M) M2
          /\ (forall x, MT1 v s c r M x <> None -> M2 x <> None)
          /\ 0 <= ckA (sR s r) (cR c r) r < 2 ^ 64).
      { destruct (Z.eq_dec (is_flags s) 0) as [Hf0|Hfn].
        - (* adler32, returning to +0x1c04 *)
          rewrite Hf0 in Q1 |- *.
          assert (EckA : ckA (sR s r) (cR c r) r = iadler32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)))
            by (unfold ckA, UPDATE_CHECK_bytes; rewrite Y7, Y10, X6, Hf0; reflexivity).
          destruct (ADLER (MT1 v s c r M) R1 (is_check s) (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0x1c00))) Hrdn
                      ltac:(clear - Hck; lia) ltac:(clear - CP0 Hout Hput; lia)
                      ltac:(rewrite Hlen, Hn; clear - CP0 Hout Hput; lia) ltac:(rewrite Hlen, Hn; clear - Hout; lia)
                      ltac:(unfold ADLER_FR6p, IMG6P_TOP, INF_FRAME, INF_SCRATCH in *; clear - Csp; lia) ltac:(clear - Csp; lia))
            as (R2 & M2 & Hms2 & B10 & B2 & Hfr2 & AG & Hg2).
          { intros x Hx. apply Mmap_f. unfold ADLER_FR6p in Hx. clear - Hx. lia. }
          { rewrite Hlen, Hn. intros _. unfold sep, ADLER_FR6p, INF_FRAME, INF_SCRATCH in *. clear - CfP Hout Hput Rpl CP0. lia. }
          { apply ROMok. exact Mrod. }
          { apply ret_ok_lit; [lia | reflexivity]. }
          { exact Q1. }
          { exact Q2. }
          { exact Q10. }
          { change (reg_get R1 11) with (getr R1 11). rewrite Q11. reflexivity. }
          { change (reg_get R1 12) with (getr R1 12). rewrite Q12, Hlen, Hn. reflexivity. }
          assert (EA : iadler32_upd (is_check s) (ZChkAdl.bZ d) = ckA (sR s r) (cR c r) r).
          { rewrite EckA. subst d.
            rewrite bZ_cbytes; [rewrite Hn; reflexivity|]. intros i Hi. apply Coutb. rewrite Hn in Hi. clear - Hi Hout Hput. lia. }
          rewrite EA in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
          exists R2, M2. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|]. split; [exact Hfr2|].
          split; [eapply agree_out_weaken; [exact AG|]; intros x Hx; unfold CRC_FR6pJ, ADLER_FR6p in *; cbn in Hx |- *; clear - Hx; lia|].
          split; [exact Hg2|]. rewrite EckA. apply iadler32_upd_range.
        - (* crc32, returning to +0x1bfc, then `j +0x1c04` *)
          rewrite (proj2 (Z.eqb_neq _ _) Hfn) in Q1 |- *.
          assert (EckC : ckA (sR s r) (cR c r) r = icrc32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)))
            by (unfold ckA, UPDATE_CHECK_bytes; rewrite Y7, Y10, X6, (proj2 (Z.eqb_neq _ _) Hfn); reflexivity).
          destruct (CRC (MT1 v s c r M) R1 (is_check s) (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0x1bf8))) Hrdn
                      ltac:(clear - Hck; lia) ltac:(clear - CP0 Hout Hput; lia)
                      ltac:(rewrite Hlen, Hn; clear - CP0 Hout Hput; lia) ltac:(rewrite Hlen, Hn; clear - Hout; lia)
                      ltac:(unfold CRC_FR6pJ, IMG6P_TOP, INF_FRAME, INF_SCRATCH in *; clear - Csp; lia) ltac:(clear - Csp; lia))
            as (R2 & M2 & Hms2 & B10 & B2 & Hfr2 & AG & Hg2).
          { intros x Hx. apply Mmap_f. unfold CRC_FR6pJ in Hx. clear - Hx. lia. }
          { rewrite Hlen, Hn. intros _. unfold sep, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *. clear - CfP Hout Hput Rpl CP0. lia. }
          { apply ROMok. exact Mrod. }
          { apply ret_ok_lit; [lia | reflexivity]. }
          { exact Q1. }
          { exact Q2. }
          { exact Q10. }
          { change (reg_get R1 11) with (getr R1 11). rewrite Q11. reflexivity. }
          { change (reg_get R1 12) with (getr R1 12). rewrite Q12, Hlen, Hn. reflexivity. }
          assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d)).
          { apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
            pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry. exact Ry. }
          assert (EC0 : CkModel.crc32_z_model (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
            by (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
          assert (EC : CkModel.crc32_z_model (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) (is_check s) (map bv_unsigned d) = ckA (sR s r) (cR c r) r).
          { rewrite EC0, EckC. subst d. f_equal.
            pose proof (bZ_cbytes (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) n) as HbZ. rewrite Hn in HbZ. apply HbZ.
            intros i Hi. apply Coutb. clear - Hi Hout Hput. lia. }
          rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
          symex DPImg.psegs ilL 1%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
            (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1bf8))) M2 s6p_rom) R3 HR3 Hfr3 Hms3.
          all: try arm_side.
          all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTCRCJ" G end.
          exists R3, M2. split; [eapply msteps_trans; [exact Hms2 | by_run Hms3]|].
          split; [rewrite (Hfr3 (10%bv : reg) eq_refl); exact B10|]. split; [rewrite (Hfr3 (2%bv : reg) eq_refl); exact B2|].
          split; [intros rg Hrg; rewrite (Hfr3 rg eq_refl); apply Hfr2; exact Hrg|].
          split; [exact AG|].
          split; [exact Hg2|]. rewrite <- EC, EC0. apply icrc32_upd_range. exact Hbm. }
      destruct CALL as (R2 & M2 & Hms2 & B10 & B2 & Hfr2 & AG & Hg2 & HA32).
      set (A := ckA (sR s r) (cR c r) r) in *.
      assert (AG' : agree_out (SCR v) (MT1 v s c r M) M2).
      { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *. cbn in Hx |- *. clear - Hx. lia. }
      clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
      pose proof (LMEM_agree_scratch v C s1 c1 r (MT1 v s c r M) M2 HM1 Hput AG' Hg2) as HM2.
      (* [comment removed for export] *)
      destruct (lv_T2 v C s1 c1 r R2 M2 A HM2 Hput ltac:(clear - HA32; lia) ltac:(subst s1; rewrite T1, Y1; reflexivity) Rbits
                  ltac:(clear - Rlf0 Rpl Rpt0 CP0; lia) B2
                  ltac:(rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q25) B10 ltac:(rewrite (Hfr2 (22%bv : reg) eq_refl); exact Q21))
        as (R3 & Hms3 & HM3 & C10 & C11 & C1 & C23 & Hfr3).
      set (M3 := wbytes (wbytes M2 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 A)) in *.
      set (s2 := iset_check s1 A) in *. set (c2 := icset_adler c1 A) in *.
      pose proof (icset_adler_facts c1 A) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
      (* [comment removed for export] *)
      assert (Fb2 : is_bits s2 = ir_bits r) by (subst s2 s1; transitivity (is_bits (sT (sR s r) r)); [destruct (sT (sR s r) r); reflexivity | rewrite T1; exact Y1]).
      assert (Fl2 : is_last s2 = is_last s) by (subst s2 s1; transitivity (is_last (sT (sR s r) r)); [destruct (sT (sR s r) r); reflexivity | rewrite T4; exact Y4]).
      assert (Fm2 : is_mode s2 = is_mode s) by (subst s2 s1; transitivity (is_mode (sT (sR s r) r)); [destruct (sT (sR s r) r); reflexivity | rewrite T3; exact Y3]).
      assert (Fws2 : is_wsize s2 = is_wsize s) by (subst s2 s1; transitivity (is_wsize (sT (sR s r) r)); [destruct (sT (sR s r) r); reflexivity | rewrite T9; exact Y11]).
      assert (En2 : needv v s2 r = needv v s1 r) by (unfold needv; rewrite Fm2, Fws2; subst s1; rewrite T3, T9, Y3, Y11; reflexivity).
      destruct (lv_T3 v C s2 c2 r R3 M3 HM3 RI0 ltac:(subst c2 c1; rewrite U3, K1; exact X3)
                  ltac:(rewrite Fb2; exact Hbits) ltac:(rewrite Fl2; exact Hlast) ltac:(rewrite Fm2; exact Hmode) ltac:(rewrite Fws2; exact Hws)
                  ltac:(rewrite (Hfr3 (2%bv : reg) eq_refl); exact B2)
                  ltac:(rewrite (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q25) C10 C11 C1
                  ltac:(rewrite Fb2; exact C23)
                  ltac:(rewrite (Hfr3 (19%bv : reg) eq_refl), (Hfr2 (19%bv : reg) eq_refl); exact Q18)
                  ltac:(rewrite (Hfr3 (20%bv : reg) eq_refl), (Hfr2 (20%bv : reg) eq_refl); exact Q19)
                  ltac:(rewrite (Hfr3 (25%bv : reg) eq_refl), (Hfr2 (25%bv : reg) eq_refl); exact Q24))
        as (R4 & bs & Hms4 & Hbl & Ebs & Q2' & Hfr4 & QT & QF).
      rewrite En2 in Hms4, QT, QF.
      pose proof (LMEM_store_dt v C s2 c2 r M3 (dtv s2) bs HM3 Hput Hbl Ebs) as HM4.
      assert (EsL2 : sL (sR s r) (cR c r) r = s2) by (rewrite Esl; reflexivity).
      assert (EcL2 : cL (sR s r) (cR c r) r = icset_data_type c2 (dtv s2)) by (rewrite Ecl, EsL2; reflexivity).
      rewrite EsL2, EcL2, En2.
      assert (FT : forall x : word, ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) ->
                   ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) -> ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) ->
                   wbytes M3 (zw (cv_ZP v + 88)) bs x = M x).
      { intros x N1 N2 N3. pose proof (u64_range x). unfold INF_FRAME, INF_SCRATCH in N1.
        rewrite wbytes_inside; [| lia | rewrite Hbl; cbn; lia | rewrite Hbl; cbn; lia].
        subst M3. rewrite !wbytes_inside; [| lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia].
        rewrite (AG x); [apply (MT1_other v C); assumption|].
        unfold CRC_FR6pJ. intros [Hfr|Hfr]; [cbn in Hfr; lia | exact Hfr]. }
      assert (GR : forall x, M x <> None -> wbytes M3 (zw (cv_ZP v + 88)) bs x <> None).
      { intros x Hx. apply wbytes_grows. subst M3. apply wbytes_grows, wbytes_grows. apply Hg2. apply (MT1_grows v). exact Hx. }
      destruct (needv v s1 r) eqn:EN.
      + destruct (QT eq_refl) as (D10 & D11 & D12 & D1 & D18).
        exists R4, (wbytes M3 (zw (cv_ZP v + 88)) bs).
        split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | subst M3; exact Hms4]|].
        split; [exact HM4|].
        split; [exact Q2'|].
        split; [rewrite (Hfr4 (3%bv : reg) eq_refl), (Hfr3 (3%bv : reg) eq_refl), (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
        split; [rewrite (Hfr4 (4%bv : reg) eq_refl), (Hfr3 (4%bv : reg) eq_refl), (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr4 (8%bv : reg) eq_refl), (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q25|].
        split.
        { intros _. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact D1|]. split; [exact D18|].
          split; [rewrite (Hfr4 (9%bv : reg) eq_refl), (Hfr3 (9%bv : reg) eq_refl), (Hfr2 (9%bv : reg) eq_refl); exact Q8|].
          split; [rewrite (Hfr4 (18%bv : reg) eq_refl), (Hfr3 (18%bv : reg) eq_refl), (Hfr2 (18%bv : reg) eq_refl); exact Q9|].
          split; [rewrite (Hfr4 (21%bv : reg) eq_refl), (Hfr3 (21%bv : reg) eq_refl), (Hfr2 (21%bv : reg) eq_refl); exact Q20|].
          split; [rewrite (Hfr4 (25%bv : reg) eq_refl), (Hfr3 (25%bv : reg) eq_refl), (Hfr2 (25%bv : reg) eq_refl); exact Q24|].
          rewrite (Hfr4 (20%bv : reg) eq_refl), (Hfr3 (20%bv : reg) eq_refl), (Hfr2 (20%bv : reg) eq_refl); exact Q19. }
        split; [intros X; discriminate X|].
        split; [exact GR | exact FT].
      + destruct (QF eq_refl) as (D11 & D1 & D18).
        destruct (lv_ret v C r R4 (wbytes M3 (zw (cv_ZP v + 88)) bs) RI0 Hret Q2' D11
                    ltac:(rewrite (Hfr4 (21%bv : reg) eq_refl), (Hfr3 (21%bv : reg) eq_refl), (Hfr2 (21%bv : reg) eq_refl); exact Q20)
                    ltac:(rewrite (Hfr4 (18%bv : reg) eq_refl), (Hfr3 (18%bv : reg) eq_refl), (Hfr2 (18%bv : reg) eq_refl); exact Q9)
                    ltac:(rewrite (Hfr4 (25%bv : reg) eq_refl), (Hfr3 (25%bv : reg) eq_refl), (Hfr2 (25%bv : reg) eq_refl); exact Q24) D1
                    ltac:(rewrite (Hfr4 (9%bv : reg) eq_refl), (Hfr3 (9%bv : reg) eq_refl), (Hfr2 (9%bv : reg) eq_refl); exact Q8))
          as (R5 & Hms5 & A20 & A2 & Hfr5).
        exists R5, (wbytes M3 (zw (cv_ZP v + 88)) bs).
        split.
        { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
          eapply msteps_trans; [subst M3; exact Hms4 | exact Hms5]. }
        split; [exact HM4|].
        split; [exact A2|].
        split; [rewrite (Hfr5 (3%bv : reg) eq_refl), (Hfr4 (3%bv : reg) eq_refl), (Hfr3 (3%bv : reg) eq_refl), (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
        split; [rewrite (Hfr5 (4%bv : reg) eq_refl), (Hfr4 (4%bv : reg) eq_refl), (Hfr3 (4%bv : reg) eq_refl), (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr5 (8%bv : reg) eq_refl), (Hfr4 (8%bv : reg) eq_refl), (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q25|].
        split; [intros X; discriminate X|].
        split; [intros _; exact A20|].
        split; [exact GR | exact FT].
  Qed.
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma sL_back : forall s c r, is_back (sL s c r) = is_back s.
  Proof. intros s c r. unfold sL, sT. destruct (noupd s r); destruct s; reflexivity. Qed.
  Lemma sR_back : forall s r, is_back (sR s r) = is_back s.
  Proof. intros s r. destruct s; reflexivity. Qed.
  Lemma uwc_back : forall s src e copy, is_back (uwc s src e copy) = is_back s.
  Proof.
    intros s src e copy. unfold uwc. cbv zeta.
    set (wb := arr_blit _ 0 _ _ (uw_ws s)). clearbody wb.
    destruct (uw_ws s <=? copy); [unfold uw_s1; destruct (is_wsize s =? 0); destruct s; reflexivity|].
    destruct (negb _); [| destruct (is_whave (uw_s1 s) <? uw_ws s)]; unfold uw_s1; destruct (is_wsize s =? 0); destruct s; reflexivity.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Theorem inflate_call6p : forall s zc M (ans : option (blk * (Z -> Z))) (pd : list Z),
    NI = zlength (zc_input zc) + IPAD -> NO = zc_avail_out zc -> TOT0 = zs_total_out (zc_strm zc) -> WN = arr_len (is_window s) ->
    UIc s -> InflateInvW.WCL s -> zcall_ok zc -> LXS s -> - 1 <= zs_msg (zc_strm zc) <= 27 -> 0 < cv_fa v -> 0 < cv_ff v ->
    InflatePadOk.pad_bytes pd -> (NO < 258 \/ NI < 10) \/ pd = [0; 0; 0; 0] ->   (*        PAD_OBLIV *)
    CMEM v s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) M ->
    (* P4c: the padded record past the pad, for the loop (nu_entry at the call layer, where pd is the zero pad) *)
    InflateNoUnder.NU (NI - 4) NO WN TOT0 (W1Mp s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc)))) ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    snd (inflate_p ivar_ref ans s zc (cv_flush v)) = None ->
    let sf := fst (fst (inflate_p ivar_ref ans s zc (cv_flush v))) in
    let zf := snd (fst (inflate_p ivar_ref ans s zc (cv_flush v))) in
    exists R' M' (put' : Z),
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R' (zw (Z.land (bv_unsigned (getr (cv_R0 v) 1)) (-2))) M' s6p_rom)
      /\ getr R' 10 = zw (zr_rc zf) /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv -> getr R' rg = getr (cv_R0 v) rg)
      /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
      /\ 0 <= put' <= NO
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + put') ->
            ~ (WN <> 0 /\ cv_WB v <= bv_unsigned x < cv_WB v + WN) ->
            M' x = M x)
      /\ (exists cf, zf = zret_of_icall (cunpad cf) (zr_rc zf) /\ ic_next_out cf = put'
                     /\ CMEM v sf cf M' /\ LXS sf /\ (is_wbits sf = is_wbits s \/ is_wbits s = 0) /\ - 1 <= ic_msg cf <= 27 /\ CCUR cf).
  Proof.
    intros s zc M ans pd ENI ENO ETOT EWN HUI WCLs ZC HXS Hmsg HFA HFF PADB PADR HM HNU G2 G10 G11 Hask. cbv zeta.
    pose proof HUI as (UR0 & SI0 & BS0 & CK0). pose proof UR0 as (SR0 & (Bb & Bh) & WS0).
    pose proof SR0 as SRx. unfold SRNGq in SRx. destruct SRx as (Smode & _).
    destruct HXS as (Lw & Lwb & Llv & Lfl & Lhd & Lbk & Lfg).
    (* E12 (      ): the wrap / flags clauses (7 and 8 cases) hidden from lia, as open_lx hides Xwrap / Xflags *)
    let Tw := type of Lw in change (@id Prop Tw) in Lw. let Tf := type of Lfl in change (@id Prop Tf) in Lfl.
    assert (Hmode : HEAD <= is_mode s <= MEM).
    { unfold live_mode in Llv. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode Llv. lia. }
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    rewrite (inflate_p_W1M ivar_ref ans s zc (cv_flush v) Hchk) in Hask |- *.
    set (c := icall_of_zcall zc) in *.
    assert (Ec : ic_avail_in c = NI - IPAD /\ ic_avail_out c = NO /\ ic_next_in c = 0 /\ ic_next_out c = 0 /\ ic_input c = arr_of_list (zc_input zc)
                 /\ ic_msg c = zs_msg (zc_strm zc)).
    { subst c. unfold icall_of_zcall. cbn. rewrite ENI, ENO. unfold zlength. repeat split; first [reflexivity | lia]. }
    destruct Ec as (Eai & Eao & Eni & Eno & Einp & Emsg).
    (* E9p (      ): the machine runs on the padded call cp (4 zero bytes in front of the input, next_in at 4) *)
    set (cp := InflatePadObliv.cpad pd (cpad c)) in *.
    assert (EaiP : ic_avail_in cp = NI - IPAD) by exact Eai.
    assert (EaoP : ic_avail_out cp = NO) by exact Eao.
    assert (EniP : ic_next_in cp = IPAD) by (change (ic_next_in cp) with (ic_next_in c + IPAD); rewrite Eni; reflexivity).
    assert (EnoP : ic_next_out cp = 0) by exact Eno.
    assert (EmsgP : ic_msg cp = zs_msg (zc_strm zc)) by exact Emsg.
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    (* [comment removed for export] *)
    assert (HX1 : LX v (W1Mp s cp)).
    { unfold LX, W1Mp, W1M. cbn [w_s w_c w_r wset_r irset_in ir_in ir_ret ir_out ir_left].
      assert (Em : is_mode (s_entryM s) = (if is_mode s =? TYPE then TYPEDO else is_mode s)) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      assert (Ef : is_flags (s_entryM s) = is_flags s /\ is_wrap (s_entryM s) = is_wrap s /\ is_havedict (s_entryM s) = is_havedict s)
        by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; repeat split; reflexivity).
      destruct Ef as (Ef & Ewr & Ehd). rewrite Ewr, Ewbits, Em, Ef, Ehd, EmsgP.
      split; [exact Lw|]. split.
      { split; [destruct Lwb as [[E EM]|E];
                [left; split; [exact E| destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|_];
                                        [exfalso; clear - EM ET; unfold HEAD, BAD, TYPE in *; lia| exact EM]]
                | right; exact E]|]. rewrite EWN. revert WS0.
        destruct (is_window_blk s) eqn:EB0; intros (WL0 & _); [right; split; [| exact WL0] | left; exact WL0].
        destruct Lwb as [[E _]|E]; [exfalso | clear - E; lia].
        assert (Lwnz : is_wrap s <> 0) by (destruct Lw as [[Lw15 | (_ & Lwb8)] | Lwg]; [clear - Lw15; lia | clear - Lwb8 E; lia | clear - Lwg; lia]).
        pose proof (InfcWb0.win0 s WCLs Lwnz E) as X0. rewrite EB0 in X0. discriminate X0. }
      split.
      { destruct (Z.eqb_spec (is_mode s) TYPE); [unfold live_mode, TYPEDO, FLAGS, HCRC, SYNC; lia | exact Llv]. }
      split.
      { destruct Lfl as [F0 | [(F1 & FM) | [Fr | Fg]]]; [left; exact F0 | right; left | right; right; left; exact Fr | right; right; right; exact Fg].
        split; [exact F1|]. split; [| reflexivity].
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [exfalso; rewrite ET in FM; unfold TYPE, HEAD, BAD in FM; lia | exact FM]. }
      split; [rewrite EaiP; lia|]. split; [unfold Z_OK; lia|]. split; [exact Hmsg|]. split; [exact Lhd|].
      assert (Ebk : is_back (s_entryM s) = is_back s) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      rewrite Ebk. split.
      { destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [unfold bk_ok, TYPEDO, LENEXT, DIST; split; intros; exfalso; lia | exact Lbk]. }
      (* E12 (      ): the FLAGS clause *)
      destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; intros EF; [exfalso; revert EF; unfold TYPEDO, FLAGS; clear; lia | exact (Lfg EF)]. }
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    assert (Hn4 : zlength (zc_input zc) + IPAD < 2 ^ 32) by (clear - CI0 ENI; lia).
    pose proof (ENTRYC s zc HUI ZC Hn4 WCLs) as PI. rewrite <- ENI, <- ENO, <- ETOT, <- EWN in PI. change (icall_of_zcall zc) with c in PI.
    rewrite <- W1Mp_wpad in PI. pose proof PI as PI0.
    pose proof (InflatePadOk.pinvc_spad NI NO WN TOT0 pd _ PADB PI0) as PIs. clear PI.
    change (InflatePadObliv.spad pd (W1Mp s (cpad c))) with (W1Mp s cp) in PIs. rename PIs into PI.
    pose proof (inf_loop_exitc ivar_ref (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    pose proof (RCC ivar_ref (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) _ PI ltac:(left; reflexivity)) as RC.
    pose proof (fun w' => LVCK _ w' PI) as CKL.
    pose proof (call_loop s cp M HM Hmode Bb ltac:(clear - Bb Bh; pose proof (Z.pow_lt_mono_r 2 (is_bits s) 64); lia) EaiP EaoP EniP EnoP HFA HFF G2 G10 G11 HX1 PI HNU) as L.
    cbv zeta in X, RC.
    (* s1 (p11): the padded loop's last next is past the pad (NU), for the need-dictionary total_in below *)
    pose proof (InflateNoUnder.nu_loop_exit ivar_ref (cv_flush v) (NI - 4) NO WN TOT0
                  ltac:(pose proof (zlength_nonneg (zc_input zc)); lia) ltac:(lia) _ HNU) as NX.
    (* the padded run is the model's run with its final record padded (PADc) *)
    change (W1Mp s cp) with (InflatePadObliv.spad pd (wpad (W1M s c))) in X, RC, CKL, L, NX.
    rewrite (PADOBL ivar_ref (cv_flush v) NI NO WN TOT0 pd (wpad (W1M s c)) ltac:(lia) ltac:(lia) PI0
               ltac:(change (ir_next (w_r (wpad (W1M s c)))) with (ic_next_in c + IPAD); rewrite Eni; lia)
               ltac:(destruct PADR as [PS|PZ]; [left; exact PS | right; rewrite PZ;
                     exact (InflatePadOk.spad_zero_wpad (W1M s c) (zc_input zc) Einp)])) in X, RC, CKL, L, NX.
    rewrite (PADC ivar_ref (cv_flush v) (W1M s c)) in X, RC, CKL, L, NX.
    destruct (inf_loop ivar_ref (cv_flush v) (W1M s c)) as [stop [s' c0' r0']] eqn:EQL.
    cbn [fst snd] in X, RC, CKL, L, NX |- *.
    (* s1 (p11): the plain last record's `in - have` does not wrap *)
    assert (NW : 0 <= ir_in r0' - ir_have r0' /\ ir_in r0' - ir_have r0' + 4 < 2 ^ 32)
      by exact (dict_nowrap_of NI NO WN TOT0 pd stop (mkW s' c0' r0') (proj1 X) ltac:(clear - CI0; lia) (proj1 NX)).
    clear NX.
    (* s1 (1.4, experiment p10): c0q is the record the padded run ends with; it is c0' unless stop = SRet Z_NEED_DICT *)
    assert (EDP : exists c0q, InflatePad.dpad stop (mkW s' c0' r0') = mkW s' c0q r0' /\ (stop <> SRet Z_NEED_DICT -> c0q = c0')
                          /\ (stop = SRet Z_NEED_DICT -> c0q = icset_total_in c0' (wrap64 (ic_total_in c0' + IPAD)))).
    { destruct stop as [|rc0]; [exists c0'; split; [reflexivity | split; [intros _; reflexivity | discriminate]] |].
      cbn [InflatePad.dpad]. unfold InflatePad.dret. destruct (Z.eqb_spec rc0 Z_NEED_DICT) as [E|E].
      - exists (icset_total_in c0' (InflatePad.dict_tin (mkW s' c0' r0'))). split; [reflexivity|].
        split; [intros X0; exfalso; apply X0; rewrite E; reflexivity | intros _].
        rewrite (InflatePad.dict_tin_nowrap (mkW s' c0' r0') (proj1 NW) (proj2 NW)). reflexivity.
      - exists c0'. split; [reflexivity|]. split; [intros _; reflexivity | intros X0; injection X0 as X0; contradiction]. }
    clear NW.
    destruct EDP as (c0q & EDP & EDn & EDd). rewrite EDP in X, RC, CKL, L. clear EDP.
    assert (DEC : stop = SRet Z_NEED_DICT \/ stop <> SRet Z_NEED_DICT).
    { destruct stop as [|rc0]; [right; discriminate|].
      destruct (Z.eq_dec rc0 Z_NEED_DICT) as [E|E]; [left; rewrite E; reflexivity | right; intros X0; injection X0 as X0; contradiction]. }
    destruct DEC as [ESD|NSD].
    2:{
    (* every stop but SRet Z_NEED_DICT: the 1.3.1 text *)
    pose proof (EDn NSD) as E0q. subst c0q. clear EDn EDd.
    rewrite wpad_mkW in X, RC, CKL, L.
    unfold InflatePadObliv.spad in X, RC, CKL, L. cbn [w_s w_c w_r] in X, RC, CKL, L.
    set (c' := InflatePadObliv.cpad pd (cpad c0')) in *. set (r' := rpad r0') in *.
    cbn [fst snd w_s w_c w_r] in X, RC, L.
    destruct L as (R2 & M2 & Hms2 & HLP & Hg2 & HE2).
    destruct X as (LR & SI & BI & CK & EQ).
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & CIv & RIv & WI & CR).
    pose proof RIv as RIx. open_rinv RIx.
    destruct stop as [|rc].
    - (* [comment removed for export] *)
      destruct HLP as (HM2 & HX2 & SB2 & HRL2).
      assert (SBw : is_wbits s' = is_wbits s \/ is_wbits s = 0)
        by (pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M, InflatePadObliv.spad in SBw0; cbn [w_s] in SBw0;
            destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]).
      pose proof HX2 as HX2'. open_lx HX2'.
      pose proof SR as SRy. unfold SRNGq in SRy.
      destruct SRy as (Smode' & Slast' & Swrap' & Shd' & Sflags' & Sdmax' & Scheck' & Stotal' & Swbits' & Swsize' & _).
      assert (Hmode' : HEAD <= is_mode s' <= MEM).
      { unfold live_mode in Xlive. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode' Xlive. lia. }
      unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
      pose proof (ic_WB _ C) as CWB.
      assert (Hws : is_wsize s' = 0 \/ is_wsize s' = WN) by (clear - Wsz CWB; lia).
      assert (Hput : 0 <= ir_put r' <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
      pose proof (cR_fields c' r') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
      pose proof (sR_fields s' r') as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
      assert (Hfl : is_wrap s' = 5 -> is_flags s' = 0 \/ ir_out r' = ir_left r').
      { intros Hw5. destruct Xflags as [F0 | [(F1 & FM & FO) | [(_ & Fr) | (Fg & _)]]];
        [left; exact F0 | right; exact FO | exfalso; rewrite Hw5 in Fr; discriminate Fr | exfalso; clear - Hw5 Fg; lia]. }
      assert (Xw3 : is_wrap s' = 5 \/ is_wrap s' = 1 \/ is_wrap s' = 0 \/ is_wrap s' = 2 \/ is_wrap s' = 3 \/ is_wrap s' = 6 \/ is_wrap s' = 7)
        by (destruct Xwrap as [[[E|E]|[E _]] | [E|[E|[E|E]]]]; [left | right; left | right; right; left | right; right; right; left | right; right; right; right; left
             | right; right; right; right; right; left | right; right; right; right; right; right]; exact E).
      assert (Hflr : - 2 ^ 31 <= is_flags s' < 2 ^ 31)
        by (destruct Xflags as [F0 | [(F1 & _ & _) | [(F1 & _) | (_ & Fg)]]]; [rewrite F0; clear; lia | rewrite F1; clear; lia | rewrite F1; clear; lia | exact Fg]).
      let Tx := type of Xw3 in change (@id Prop Tx) in Xw3.   (* E12 (      ): hidden from lia *)
      assert (Bout : 0 <= ir_out r' - ir_left r' < 2 ^ 32) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
      assert (Hout : 0 <= ir_out r' - ir_left r' <= ir_put r' /\ ir_out r' - ir_left r' < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
      (* the model's leave runs on the unpadded record (its in_ is the real in - avail_in) *)
      assert (Xin0 : ir_in r0' = NI - IPAD) by (unfold r', rpad in Xin; cbn in Xin; clear - Xin; lia).
      pose proof (cR_fields c0' r0') as (Q01 & _ & Q03 & Q04 & _ & Q06 & _).
      (* [comment removed for export] *)
      destruct (lv_tail s' c' r' R2 M2 HM2 HRL2 RIv CIv Xin Xw3 Hfl Hmode' Rbits Slast' Stotal' Scheck' Xret Hflr Hws)
        as (R3 & M3 & Hms3 & HM3 & A2 & A3 & A4 & A25 & QT & QF & Hg3 & HE3).
      unfold inf_leave_p in Hask |- *. rewrite RESTORE_eq in Hask |- *. cbn [w_s w_c w_r] in Hask |- *.
      rewrite (needv_leave_need v (sR s' r0') (cR c0' r0') r0' Q04) in Hask |- *.
      change (sR s' r0') with (sR s' r') in Hask |- *.
      change (needv v (sR s' r') r0') with (needv v (sR s' r') r') in Hask |- *.
      assert (EN0 : needv v (sR s' r') r' = needv v s' r') by (unfold needv; rewrite Y3, Y11; reflexivity).
      rewrite EN0 in Hask |- *.
      pose proof (sL_fields (sR s' r') (cR c' r') r') as (Fb & Fl & Fm & Fw & Fwb & Ff & Fhd & Fwin & Fblk & Fws).
      pose proof (sL_fields2 (sR s' r') (cR c' r') r') as (Fwh & Fwn & Flens & Fwork & Fcodes & Fhold).
      pose proof (cL_fields (sR s' r') (cR c' r') r') as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
      (* the unpadded leave_tail, in the padded names the walk uses *)
      assert (ELT : forall s5,
                    leave_tail (cv_flush v) s5 (cR c0' r0') r0'
                    = (sL s5 (cR c' r') r', zret_of_icall (cunpad (cL s5 (cR c' r') r')) (retv v (cv_flush v) r'))).
      { intros s5. subst c' r'. rewrite cR_padq, sL_padq, cL_padq, zret_cunpadq, retv_rpad.
        exact (leave_tail_eq (cv_flush v) s5 (cR c0' r0') r0' Q01 Q04 Q03 Xin0 Bout). }
      set (sX := sL (sR s' r') (cR c' r') r') in *. set (cX := cL (sR s' r') (cR c' r') r') in *.
      destruct (needv v s' r') eqn:EN.
      + (* [comment removed for export] *)
        rewrite Y15 in Hask |- *.
        destruct (is_window_blk s') as [wb|] eqn:EWB; [| exfalso; discriminate Hask].
        cbn [fst snd].
        assert (HWN : WN <> 0) by (intros E; pose proof (proj1 WNiff E) as X; rewrite ?EWB in X; discriminate X).
        assert (HWNe' : WN = uw_ws (sR s' r')) by (unfold uw_ws; rewrite Y6; destruct WP as [E|E]; [exfalso; exact (HWN E) | exact E]).
        destruct (QT eq_refl) as (T10 & T11 & T12 & T1 & T18 & T8 & T9 & T20 & T24 & T19).
        pose proof (ic_nofast _ C) as Cnofast.
        destruct (uw_enter6p v C sX cX r' R3 M3 (cv_P0 v + ir_put r') (ir_out r' - ir_left r') HM3 Hput HWN
                    T10 T11 T12 T1 ltac:(unfold INF_FRAME; exact A2)
                    ltac:(clear - CP0 Hput; lia) ltac:(clear - Hout; lia))
          as (R4 & M4 & Hms4 & JUW4 & Hfr4 & HM4 & AG4 & Hg4).
        assert (HX3 : LX v (mkW sX cX r')).
        { unfold LX. cbn [w_s w_c w_r]. rewrite Fm, Fw, Fwb, Ff, Fhd, K3, Y3, Y5, Y6, Y7, Y8, Q10. subst sX. rewrite sL_back, sR_back. exact HX2. }
        pose proof (srng_win s' SR) as (Wsz2 & Wwh & Wwn & Wle & Weq).
        pose proof CIv as CIx. unfold CINV in CIx. destruct CIx as (_ & Col' & _ & _ & _ & _ & _ & _ & _ & Coutb & _).
        assert (HWNe : WN = uw_ws sX) by (unfold uw_ws in *; rewrite Fwb; exact HWNe').
        assert (HWK : 1 <= is_wbits sX <= 23)   (* E9z window (      ): a window exists, so LX's WN part gives wbits <> 0 *)
          by (rewrite Fwb, Y6; pose proof HX2 as X; unfold LX in X; cbn [w_s] in X;
              destruct X as (_ & (Wr & [E | (E & _)]) & _); [exfalso; exact (HWN E) | clear - Wr E; lia]).
        destruct (uw_all6p v C MEMCPY sX cX r' R4 M4 (cv_P0 v + ir_put r') (ir_out r' - ir_left r') _ _ _ _ _ HWNe HWK HM4 HX3 Hput
                    ltac:(rewrite Fwin, Y14, WL; reflexivity) ltac:(rewrite Fws, Y11; exact Hws)
                    ltac:(rewrite Fwn, Fws, Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                    ltac:(rewrite Fwh, Fws, Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                    ltac:(rewrite Fws, Fwh, Fwn, Y11, Y12, Y13; exact Weq) ltac:(clear - Hout; lia) ltac:(clear - Hout; lia)
                    ltac:(rewrite K7, Q6; exact Coutb) eq_refl JUW4)
          as (R5 & M5 & Hms5 & HM5 & B10 & B8 & B9 & B18 & B19 & B20 & B2 & Hfr5 & UWFR5).
        rewrite K7, Q6 in HM5.
        set (s5 := uwc sX (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) in *.
        (* s1 (zlib 1.4): updatewindow gives back inflate()'s s0 .. s4 = S, ret, have, left, out - left (x8, x9, x18,
           x19, x20); the input length (x21) and out (x25) were never touched *)
        rewrite T18, zw_u in B19. rewrite T9, zw_u in B18. rewrite T8, zw_u in B9.
        destruct (lv_R0 v C (ir_left r') R5 M5 (lm_fr _ _ _ HM5) ltac:(clear - Rlf0 Rpl Rpt0 CP0; lia) ltac:(unfold INF_FRAME in B2; exact B2) B10 B19)
          as (R6 & Hms6 & C1 & C11 & Hfr6).
        destruct (lv_ret v C r' R6 M5 RIv Xret ltac:(rewrite (Hfr6 (2%bv : reg) eq_refl); unfold INF_FRAME in B2; exact B2) C11
                    ltac:(rewrite (Hfr6 (21%bv : reg) eq_refl), (Hfr5 (21%bv : reg) eq_refl), (Hfr4 (21%bv : reg) eq_refl); exact T20) ltac:(rewrite (Hfr6 (18%bv : reg) eq_refl); exact B18)
                    ltac:(rewrite (Hfr6 (25%bv : reg) eq_refl), (Hfr5 (25%bv : reg) eq_refl), (Hfr4 (25%bv : reg) eq_refl); exact T24) C1
                    ltac:(rewrite (Hfr6 (9%bv : reg) eq_refl), B9; first [reflexivity | symmetry; apply zw_mod | apply zw_mod]))
          as (R7 & Hms7 & D20 & D2 & Hfr7).
        destruct (epi_run v C R7 M5 (retv v (cv_flush v) r') (lm_fr _ _ _ HM5) ltac:(unfold INF_FRAME; exact D2) D20) as (R' & Hms8 & A10 & A2' & Asv & A3' & A4').
        (* [comment removed for export] *)
        rewrite Q06, Q03, Q04 in |- *.
        change (ic_outbuf c0') with (ic_outbuf c') in |- *. change (ir_put r0') with (ir_put r') in |- *.
        change (ir_out r0') with (ir_out r') in |- *. change (ir_left r0') with (ir_left r') in |- *.
        rewrite (wrap32_id (ir_out r' - ir_left r')) by (clear - Bout; lia).
        rewrite (uw_core_eq (sR s' r') (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r') ltac:(rewrite Y6; destruct (proj1 Xwbits); lia) ltac:(rewrite Y11, <- HWNe'; exact Hws)
                   ltac:(rewrite Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                   ltac:(rewrite Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                   ltac:(clear - Hout; lia)).
        pose proof (uwc_fields (sR s' r') (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) as U. cbv zeta in U.
        destruct U as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
        rewrite (ELT _).
        destruct (sL_uwc (sR s' r') (cR c' r') r' (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) as [EsU EcU].
        rewrite EsU, EcU. fold sX cX. fold s5.
        cbn [fst snd zret_of_icall zr_rc].
        exists R', M5, (ir_put r').
        split.
        { eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|].
          eapply msteps_trans; [exact Hms5|]. eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7 | exact Hms8]. }
        split; [exact A10|]. split; [exact A2'|]. split; [exact Asv|].
        split; [rewrite A3', (Hfr7 (3%bv : reg) eq_refl), (Hfr6 (3%bv : reg) eq_refl), (Hfr5 (3%bv : reg) eq_refl), (Hfr4 (3%bv : reg) eq_refl); exact A3|].
        split; [rewrite A4', (Hfr7 (4%bv : reg) eq_refl), (Hfr6 (4%bv : reg) eq_refl), (Hfr5 (4%bv : reg) eq_refl), (Hfr4 (4%bv : reg) eq_refl); exact A4|].
        split; [exact Hput|].
        destruct UWFR5 as [Ug5 UE5].
        split; [intros x Hx; apply Ug5, Hg4, Hg3, Hg2; exact Hx|].
        split.
        { intros x N1 N2 N3 N4 N5.
          pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_sp _ C) as Csp. pose proof (u64_range x).
          unfold INF_FRAME, INF_SCRATCH in *.
          rewrite (UE5 x); [| clear - N1; lia | exact N2 | clear - N5 HWN; intros X; apply N5; split; [exact HWN | exact X]].
          rewrite (AG4 x); [| unfold SCR, INF_FRAME, INF_SCRATCH; intros [Hin|Hin]; [cbn in Hin; clear - N1 Hin; lia | exact Hin]].
          rewrite (HE3 x N1 N2 N3). apply HE2; assumption. }
        exists cX.
        split; [reflexivity|]. split; [subst cX; rewrite K1; exact Q3|].
        split; [apply (CMEM_of_LMEM' _ _ r' _ HM5); subst cX; rewrite K1, Q3; reflexivity|].
        pose proof (uwc_fields sX (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) as W. cbv zeta in W. fold s5 in W.
        destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
        split; [| split; [rewrite W6, Fwb, Y6; exact SBw | split; [subst cX; rewrite K3, Q10; exact Xmsg | subst cX; apply CCUR_cLR; [exact CIv | exact RIv]]]].
        unfold LXS. rewrite W3, W5, W6, W7, W8. subst sX. rewrite Fm, Fw, Fwb, Ff, Fhd, Y3, Y5, Y6, Y7, Y8.
        split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
        split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
        split; [exact Xhd|]. try subst s5. rewrite ?uwc_back, ?sL_back, ?sR_back. split; [exact Xbk | exact Xfg].
      + (* [comment removed for export] *)
        cbn [fst snd].
        destruct (epi_run v C R3 M3 (retv v (cv_flush v) r') (lm_fr _ _ _ HM3) ltac:(unfold INF_FRAME; exact A2) (QF eq_refl)) as (R' & Hms4 & A10 & A2' & Asv & A3' & A4').
        rewrite (ELT _).
        fold sX cX. cbn [fst snd zret_of_icall zr_rc].
        exists R', M3, (ir_put r').
        split; [eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]|].
        split; [exact A10|]. split; [exact A2'|]. split; [exact Asv|].
        split; [rewrite A3'; exact A3|]. split; [rewrite A4'; exact A4|].
        split; [exact Hput|].
        split; [intros x Hx; apply Hg3, Hg2; exact Hx|].
        split.
        { intros x N1 N2 N3 N4 N5. rewrite (HE3 x N1 N2 N3). apply HE2; assumption. }
        exists cX.
        split; [reflexivity|]. split; [subst cX; rewrite K1; exact Q3|].
        split; [apply (CMEM_of_LMEM' _ _ r' _ HM3); subst cX; rewrite K1, Q3; reflexivity|].
        split; [| split; [rewrite Fwb, Y6; exact SBw | split; [subst cX; rewrite K3, Q10; exact Xmsg | subst cX; apply CCUR_cLR; [exact CIv | exact RIv]]]].
        unfold LXS. subst sX. rewrite Fw, Fwb, Fm, Ff, Fhd, Y3, Y5, Y6, Y7, Y8.
        split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
        split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
        split; [exact Xhd|]. try subst s5. rewrite ?uwc_back, ?sL_back, ?sR_back. split; [exact Xbk | exact Xfg].
    - (* [comment removed for export] *)
      destruct HLP as (HM2 & HX2 & SB2 & (HRR & Hrc & Hrcr & Hput2)). destruct HRR as (P2 & P20 & P3 & P4). unfold INF_FRAME in P2.
      (* s1 (1.4, experiment p10): rc is not Z_NEED_DICT here, so loop_post's dict_fix is the identity *)
      assert (NRC : rc <> Z_NEED_DICT) by (intros X0; apply NSD; rewrite X0; reflexivity).
      change (LMEM v (dict_fix rc (mkW s' c' r')) M2) in HM2. unfold dict_fix in HM2.
      rewrite (proj2 (Z.eqb_neq rc Z_NEED_DICT) NRC) in HM2.
      cbn [fst snd].
      destruct (epi_run v C R2 M2 rc (lm_fr _ _ _ HM2) ltac:(unfold INF_FRAME; exact P2) P20) as (R' & Hms3 & A10 & A2 & Asv & A3 & A4).
      exists R', M2, (ir_put r').
      split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      split; [exact A10|]. split; [exact A2|]. split; [exact Asv|]. split; [rewrite A3; exact P3|]. split; [rewrite A4; exact P4|].
      split; [clear - Rpt0 Rpl Rlf0; lia|].
      split; [exact Hg2|].
      split; [intros x N1 N2 N3 N4 N5; apply HE2; assumption|].
      exists c'.
      split; [unfold c'; rewrite zret_cunpadq; reflexivity|].
      split; [exact Hput2|].
      split; [exact (CMEM_of_LMEM' s' c' r' M2 HM2 (eq_sym Hput2))|].
      pose proof HX2 as HX2'. open_lx HX2'.
      split.
      { unfold LXS. split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
        split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
        split; [exact Xhd|]. split; [exact Xbk | exact Xfg]. }
      split.
      { pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M, InflatePadObliv.spad in SBw0; cbn [w_s] in SBw0.
        cbn [w_s]. destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]. }
      split; [exact Xmsg|].
      destruct CIv as (_ & _ & Cni & Cai & Cnia & Cno & Cao & Cnoa & _ & Cob).
      unfold CCUR. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      intros i Hi. apply Cob. lia.
    }
    (* s1 (            ) 2026-11-12, zlib 1.4, experiment p10: stop = SRet Z_NEED_DICT. The padded run's record has the
       plain total_in + IPAD (PADC), the memory has that - IPAD (loop_post's dict_fix): the plain record's bytes. *)
    subst stop. pose proof (EDd eq_refl) as E0q. subst c0q. clear EDn EDd.
    cbn [fst snd] in RC. try rewrite wpad_mkW in RC. rewrite wpad_mkW in X, CKL, L.
    unfold InflatePadObliv.spad in X, RC, CKL, L. cbn [w_s w_c w_r] in X, RC, CKL, L.
    set (c0q := icset_total_in c0' (wrap64 (ic_total_in c0' + IPAD))) in *.
    set (c' := InflatePadObliv.cpad pd (cpad c0q)) in *. set (r' := rpad r0') in *.
    cbn [fst snd w_s w_c w_r] in X, RC, L.
    destruct L as (R2 & M2 & Hms2 & HLP & Hg2 & HE2).
    destruct X as (LR & SI & BI & CK & EQ).
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & CIv & RIv & WI & CR).
    pose proof RIv as RIx. open_rinv RIx.
    destruct HLP as (HM2 & HX2 & SB2 & (HRR & Hrc & Hrcr & Hput2)). destruct HRR as (P2 & P20 & P3 & P4). unfold INF_FRAME in P2.
    change (LMEM v (dict_fix Z_NEED_DICT (mkW s' c' r')) M2) in HM2.
    cbn [fst snd].
    destruct (epi_run v C R2 M2 Z_NEED_DICT (lm_fr _ _ _ HM2) ltac:(unfold INF_FRAME; exact P2) P20) as (R' & Hms3 & A10 & A2 & Asv & A3 & A4).
    exists R', M2, (ir_put r').
    split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact A10|]. split; [exact A2|]. split; [exact Asv|]. split; [rewrite A3; exact P3|]. split; [rewrite A4; exact P4|].
    split; [clear - Rpt0 Rpl Rlf0; lia|].
    split; [exact Hg2|].
    split; [intros x N1 N2 N3 N4 N5; apply HE2; assumption|].
    set (cf := InflatePadObliv.cpad pd (cpad c0')).
    assert (EF : ic_next_in cf = ic_next_in c' /\ ic_avail_in cf = ic_avail_in c' /\ ic_next_out cf = ic_next_out c'
                 /\ ic_avail_out cf = ic_avail_out c' /\ ic_msg cf = ic_msg c' /\ ic_input cf = ic_input c'
                 /\ ic_outbuf cf = ic_outbuf c' /\ ic_total_in cf = ic_total_in c0')
      by (subst cf c' c0q; destruct c0'; repeat split; reflexivity).
    destruct EF as (EF1 & EF2 & EF3 & EF4 & EF5 & EF6 & EF7 & EF8).
    assert (ECF : icset_total_in c' (wrap64 (ic_total_in c' - IPAD)) = icset_total_in cf (wrap64 (wrap64 (ic_total_in c0' + IPAD) - IPAD)))
      by (subst cf c' c0q; destruct c0'; reflexivity).
    assert (HMf : LMEM v (mkW s' cf r') M2).
    { apply (LMEM_total_in_bytes s' cf r' M2 (wrap64 (wrap64 (ic_total_in c0' + IPAD) - IPAD))).
      - rewrite <- ECF. exact HM2.
      - rewrite EF8. apply dict_bytes. }
    exists cf.
    split; [unfold cf; rewrite zret_cunpadq; reflexivity|].
    split; [rewrite EF3; exact Hput2|].
    split; [exact (CMEM_of_LMEM' s' cf r' M2 HMf ltac:(rewrite EF3; exact (eq_sym Hput2)))|].
    pose proof HX2 as HX2'. open_lx HX2'.
    split.
    { unfold LXS. split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
      split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
      split; [exact Xhd|]. split; [exact Xbk | exact Xfg]. }
    split.
    { pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M, InflatePadObliv.spad in SBw0; cbn [w_s] in SBw0.
      cbn [w_s]. destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]. }
    split; [rewrite EF5; exact Xmsg|].
    destruct CIv as (_ & _ & Cni & Cai & Cnia & Cno & Cao & Cnoa & _ & Cob).
    unfold CCUR. rewrite ?EF1, ?EF2, ?EF3, ?EF4, ?EF6, ?EF7. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros i Hi. apply Cob. lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition WST (s' : inflate_state) (c' : icall) (r' : iregs) (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    let spi := cv_sp v - INF_FRAME in
    (* [comment removed for export] *)
    getr R' 13 = zw (cv_fa v) /\ getr R' 10 = zw (cv_opq v) /\ getr R' 11 = zw (uw_ws s') /\ getr R' 12 = zw 1
    (* s1 (zlib 1.4): x8 / x9 / x18 / x19 are updatewindow's own (not rotated); inflate()'s out - left, out and the
       input length sit in s4 (x20), s9 (x25), s5 (x21); updatewindow's frame holds inflate()'s s0 .. s4 at the call =
       S, ret, have, left, out - left (ITok6p.WSTR / UWC are this text's twins) *)
    /\ getr R' 2 = zw (spi - 48) /\ getr R' 8 = zw (cv_P0 v + ir_put r') /\ getr R' 9 = zw (ir_out r' - ir_left r')
    /\ getr R' 18 = zw 1 /\ getr R' 19 = zw (cv_S v) /\ getr R' 20 = zw (ir_out r' - ir_left r') /\ getr R' 25 = zw (ir_out r')
    /\ getr R' 21 = zw (NI - IPAD)
    /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
    (* [comment removed for export] *)
    /\ LMEM v (mkW (sL (sR s' r') (cR c' r') r') (cL (sR s' r') (cR c' r') r') r') M'
    /\ cell DPImg.psegs M' (spi - 8) 8 pc6p_uw_ret
    /\ cell DPImg.psegs M' (spi - 16) 8 (cv_S v)
    /\ cell DPImg.psegs M' (spi - 24) 8 (ir_ret r' mod 2 ^ 64) /\ cell DPImg.psegs M' (spi - 32) 8 (ir_have r')
    /\ cell DPImg.psegs M' (spi - 40) 8 (ir_left r') /\ cell DPImg.psegs M' (spi - 48) 8 (ir_out r' - ir_left r').

  Theorem inflate_callW6p : forall s zc M (ans : option (blk * (Z -> Z))) (pd : list Z),
    NI = zlength (zc_input zc) + IPAD -> NO = zc_avail_out zc -> TOT0 = zs_total_out (zc_strm zc) -> WN = arr_len (is_window s) ->
    UIc s -> InflateInvW.WCL s -> zcall_ok zc -> LXS s -> - 1 <= zs_msg (zc_strm zc) <= 27 -> 0 < cv_fa v -> 0 < cv_ff v ->
    InflatePadOk.pad_bytes pd -> (NO < 258 \/ NI < 10) \/ pd = [0; 0; 0; 0] ->   (*        PAD_OBLIV *)
    CMEM v s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) M ->
    (* P4c: the padded record past the pad, for the loop (nu_entry at the call layer, where pd is the zero pad) *)
    InflateNoUnder.NU (NI - 4) NO WN TOT0 (W1Mp s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc)))) ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    snd (inflate_p ivar_ref ans s zc (cv_flush v)) <> None ->
    exists R' M' s' c' r',
      inf_loop ivar_ref (cv_flush v) (W1M s (icall_of_zcall zc)) = (SLeave, mkW s' c' r')
      /\ leave_need (cv_flush v) (sR s' r') (cR c' r') r' = true /\ is_window_blk s' = None /\ WN = 0
      /\ pinvc NI NO WN TOT0 (W1Mp s (cpad (icall_of_zcall zc))) /\ LX v (mkW s' (InflatePadObliv.cpad pd (cpad c')) (rpad r')) /\ (is_wbits s' = is_wbits s \/ is_wbits s = 0) /\ 8 <= is_wbits s'
      /\ (SRNGq s' /\ RINV NI NO (rpad r') /\ CINV NI NO (InflatePadObliv.cpad pd (cpad c')) /\ is_wsize s' = 0)   (* [comment removed for export] *)
      /\ msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R' (Z_to_bv 64 pc6p_tzw) M' s6p_rom)
      /\ WST s' (InflatePadObliv.cpad pd (cpad c')) (rpad r') R' M'
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + ir_put r') ->
            M' x = M x).
  Proof.
    intros s zc M ans pd ENI ENO ETOT EWN HUI WCLs ZC HXS Hmsg HFA HFF PADB PADR HM HNU G2 G10 G11 Hask.
    pose proof HUI as (UR0 & SI0 & BS0 & CK0). pose proof UR0 as (SR0 & (Bb & Bh) & WS0).
    pose proof SR0 as SRx. unfold SRNGq in SRx. destruct SRx as (Smode & _).
    destruct HXS as (Lw & Lwb & Llv & Lfl & Lhd & Lbk & Lfg).
    (* E12 (      ): the wrap / flags clauses (7 and 8 cases) hidden from lia, as open_lx hides Xwrap / Xflags *)
    let Tw := type of Lw in change (@id Prop Tw) in Lw. let Tf := type of Lfl in change (@id Prop Tf) in Lfl.
    assert (Hmode : HEAD <= is_mode s <= MEM).
    { unfold live_mode in Llv. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode Llv. lia. }
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    rewrite (inflate_p_W1M ivar_ref ans s zc (cv_flush v) Hchk) in Hask.
    set (c := icall_of_zcall zc) in *.
    assert (Ec : ic_avail_in c = NI - IPAD /\ ic_avail_out c = NO /\ ic_next_in c = 0 /\ ic_next_out c = 0 /\ ic_input c = arr_of_list (zc_input zc)
                 /\ ic_msg c = zs_msg (zc_strm zc)).
    { subst c. unfold icall_of_zcall. cbn. rewrite ENI, ENO. unfold zlength. repeat split; first [reflexivity | lia]. }
    destruct Ec as (Eai & Eao & Eni & Eno & Einp & Emsg).
    set (cp := InflatePadObliv.cpad pd (cpad c)) in *.
    assert (EaiP : ic_avail_in cp = NI - IPAD) by exact Eai.
    assert (EaoP : ic_avail_out cp = NO) by exact Eao.
    assert (EniP : ic_next_in cp = IPAD) by (change (ic_next_in cp) with (ic_next_in c + IPAD); rewrite Eni; reflexivity).
    assert (EnoP : ic_next_out cp = 0) by exact Eno.
    assert (EmsgP : ic_msg cp = zs_msg (zc_strm zc)) by exact Emsg.
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    assert (HX1 : LX v (W1Mp s cp)).
    { unfold LX, W1Mp, W1M. cbn [w_s w_c w_r wset_r irset_in ir_in ir_ret ir_out ir_left].
      assert (Em : is_mode (s_entryM s) = (if is_mode s =? TYPE then TYPEDO else is_mode s)) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      assert (Ef : is_flags (s_entryM s) = is_flags s /\ is_wrap (s_entryM s) = is_wrap s /\ is_havedict (s_entryM s) = is_havedict s)
        by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; repeat split; reflexivity).
      destruct Ef as (Ef & Ewr & Ehd). rewrite Ewr, Ewbits, Em, Ef, Ehd, EmsgP.
      split; [exact Lw|]. split.
      { split; [destruct Lwb as [[E EM]|E];
                [left; split; [exact E| destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|_];
                                        [exfalso; clear - EM ET; unfold HEAD, BAD, TYPE in *; lia| exact EM]]
                | right; exact E]|]. rewrite EWN. revert WS0.
        destruct (is_window_blk s) eqn:EB0; intros (WL0 & _); [right; split; [| exact WL0] | left; exact WL0].
        destruct Lwb as [[E _]|E]; [exfalso | clear - E; lia].
        assert (Lwnz : is_wrap s <> 0) by (destruct Lw as [[Lw15 | (_ & Lwb8)] | Lwg]; [clear - Lw15; lia | clear - Lwb8 E; lia | clear - Lwg; lia]).
        pose proof (InfcWb0.win0 s WCLs Lwnz E) as X0. rewrite EB0 in X0. discriminate X0. }
      split.
      { destruct (Z.eqb_spec (is_mode s) TYPE); [unfold live_mode, TYPEDO, FLAGS, HCRC, SYNC; lia | exact Llv]. }
      split.
      { destruct Lfl as [F0 | [(F1 & FM) | [Fr | Fg]]]; [left; exact F0 | right; left | right; right; left; exact Fr | right; right; right; exact Fg].
        split; [exact F1|]. split; [| reflexivity].
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [exfalso; rewrite ET in FM; unfold TYPE, HEAD, BAD in FM; lia | exact FM]. }
      split; [rewrite EaiP; lia|]. split; [unfold Z_OK; lia|]. split; [exact Hmsg|]. split; [exact Lhd|].
      assert (Ebk : is_back (s_entryM s) = is_back s) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      rewrite Ebk. split.
      { destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [unfold bk_ok, TYPEDO, LENEXT, DIST; split; intros; exfalso; lia | exact Lbk]. }
      (* E12 (      ): the FLAGS clause *)
      destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; intros EF; [exfalso; revert EF; unfold TYPEDO, FLAGS; clear; lia | exact (Lfg EF)]. }
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    assert (Hn4 : zlength (zc_input zc) + IPAD < 2 ^ 32) by (clear - CI0 ENI; lia).
    pose proof (ENTRYC s zc HUI ZC Hn4 WCLs) as PI. rewrite <- ENI, <- ENO, <- ETOT, <- EWN in PI. change (icall_of_zcall zc) with c in PI.
    rewrite <- W1Mp_wpad in PI. pose proof PI as PI0.
    pose proof (InflatePadOk.pinvc_spad NI NO WN TOT0 pd _ PADB PI0) as PIs. clear PI.
    change (InflatePadObliv.spad pd (W1Mp s (cpad c))) with (W1Mp s cp) in PIs. rename PIs into PI.
    pose proof (inf_loop_exitc ivar_ref (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    pose proof (RCC ivar_ref (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) _ PI ltac:(left; reflexivity)) as RC0.
    pose proof (fun w' => LVCK _ w' PI) as CKL.
    pose proof (call_loop s cp M HM Hmode Bb ltac:(clear - Bb Bh; pose proof (Z.pow_lt_mono_r 2 (is_bits s) 64); lia) EaiP EaoP EniP EnoP HFA HFF G2 G10 G11 HX1 PI HNU) as L.
    cbv zeta in X, RC0.
    change (W1Mp s cp) with (InflatePadObliv.spad pd (wpad (W1M s c))) in X, RC0, CKL, L.
    rewrite (PADOBL ivar_ref (cv_flush v) NI NO WN TOT0 pd (wpad (W1M s c)) ltac:(lia) ltac:(lia) PI0
               ltac:(change (ir_next (w_r (wpad (W1M s c)))) with (ic_next_in c + IPAD); rewrite Eni; lia)
               ltac:(destruct PADR as [PS|PZ]; [left; exact PS | right; rewrite PZ;
                     exact (InflatePadOk.spad_zero_wpad (W1M s c) (zc_input zc) Einp)])) in X, RC0, CKL, L.
    rewrite (PADC ivar_ref (cv_flush v) (W1M s c)) in X, RC0, CKL, L.
    destruct (inf_loop ivar_ref (cv_flush v) (W1M s c)) as [stop [s' c0' r0']] eqn:EQL.
    (* s1 (1.4, experiment p10): this theorem is the leave's; dpad SLeave is the identity *)
    destruct stop as [|rc]; [| exfalso; cbn [fst snd] in Hask; apply Hask; reflexivity].
    cbn [InflatePad.dpad fst snd] in X, RC0, CKL, L, Hask |- *. rewrite wpad_mkW in X, RC0, CKL, L.
    unfold InflatePadObliv.spad in X, RC0, CKL, L. cbn [w_s w_c w_r] in X, RC0, CKL, L.
    set (c' := InflatePadObliv.cpad pd (cpad c0')) in *. set (r' := rpad r0') in *.
    cbn [fst snd w_s w_c w_r] in X, L, Hask |- *.
    destruct L as (R2 & M2 & Hms2 & HLP & Hg2 & HE2).
    destruct X as (LR & SI & BI & CK & EQ).
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & CIv & RIv & WI & CR).
    pose proof RIv as RIx. open_rinv RIx.
    destruct HLP as (HM2 & HX2 & SB2 & HRL2).
    assert (SBw : is_wbits s' = is_wbits s \/ is_wbits s = 0)
      by (pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M, InflatePadObliv.spad in SBw0; cbn [w_s] in SBw0;
            destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]).
    pose proof HX2 as HX2'. open_lx HX2'.
    pose proof SR as SRy. unfold SRNGq in SRy.
    destruct SRy as (Smode' & Slast' & Swrap' & Shd' & Sflags' & Sdmax' & Scheck' & Stotal' & Swbits' & Swsize' & _).
    assert (Hmode' : HEAD <= is_mode s' <= MEM).
    { unfold live_mode in Xlive. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode' Xlive. lia. }
    unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
    pose proof (ic_WB _ C) as CWB.
    assert (Hws : is_wsize s' = 0 \/ is_wsize s' = WN) by (clear - Wsz CWB; lia).
    assert (Hput : 0 <= ir_put r' <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (cR_fields c' r') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    pose proof (sR_fields s' r') as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    pose proof (cR_fields c0' r0') as (_ & _ & _ & Q04 & _).
    assert (Hfl : is_wrap s' = 5 -> is_flags s' = 0 \/ ir_out r' = ir_left r').
    { intros Hw5. destruct Xflags as [F0 | [(F1 & FM & FO) | [(_ & Fr) | (Fg & _)]]];
      [left; exact F0 | right; exact FO | exfalso; rewrite Hw5 in Fr; discriminate Fr | exfalso; clear - Hw5 Fg; lia]. }
    assert (Xw3 : is_wrap s' = 5 \/ is_wrap s' = 1 \/ is_wrap s' = 0 \/ is_wrap s' = 2 \/ is_wrap s' = 3 \/ is_wrap s' = 6 \/ is_wrap s' = 7)
      by (destruct Xwrap as [[[E|E]|[E _]] | [E|[E|[E|E]]]]; [left | right; left | right; right; left | right; right; right; left | right; right; right; right; left
             | right; right; right; right; right; left | right; right; right; right; right; right]; exact E).
    assert (Hflr : - 2 ^ 31 <= is_flags s' < 2 ^ 31)
      by (destruct Xflags as [F0 | [(F1 & _ & _) | [(F1 & _) | (_ & Fg)]]]; [rewrite F0; clear; lia | rewrite F1; clear; lia | rewrite F1; clear; lia | exact Fg]).
      let Tx := type of Xw3 in change (@id Prop Tx) in Xw3.   (* E12 (      ): hidden from lia *)
    unfold inf_leave_p in Hask. rewrite RESTORE_eq in Hask. cbn [w_s w_c w_r] in Hask.
    rewrite (needv_leave_need v (sR s' r0') (cR c0' r0') r0' Q04) in Hask.
    change (sR s' r0') with (sR s' r') in Hask.
    change (needv v (sR s' r') r0') with (needv v (sR s' r') r') in Hask.
    assert (EN0 : needv v (sR s' r') r' = needv v s' r') by (unfold needv; rewrite Y3, Y11; reflexivity).
    rewrite EN0 in Hask.
    destruct (needv v s' r') eqn:EN; [| exfalso; apply Hask; reflexivity].
    rewrite Y15 in Hask.
    destruct (is_window_blk s') as [wb|] eqn:EWB; [exfalso; apply Hask; reflexivity|].
    assert (HWN : WN = 0) by (apply (proj2 WNiff); reflexivity).
    (* E9z (      ): the window ask comes after output, so a header set wbits (ASKWB) *)
    assert (W8 : 8 <= is_wbits s').
    { (* E10 (      ): raw keeps its wbits (>= 8) *)
      assert (Lw0 : is_wrap s <> 0 \/ 8 <= is_wbits s)
        by (destruct Lw as [[Lw15 | (_ & Lwb8)] | Lwg]; [left; clear - Lw15; lia | right; exact Lwb8 | left; clear - Lwg; lia]).
      destruct Lw0 as [Lw0 | Lwb8]; [| clear - SBw Lwb8; lia].
      assert (Hws0 : is_wsize s' = 0) by (clear - Wsz HWN; lia).
      assert (Ho : ir_out r0' <> ir_left r0').
      { change (ir_out r0') with (ir_out r'). change (ir_left r0') with (ir_left r'). unfold needv in EN.
        rewrite Hws0 in EN. cbn [Z.eqb negb orb] in EN. intros E. rewrite E, Z.sub_diag in EN. cbn in EN. discriminate EN. }
      assert (Hm0 : is_mode s' < BAD).   (* E9z window (      ): the ask happens below BAD (needv) *)
      { unfold needv in EN. rewrite Hws0 in EN. cbn [Z.eqb negb orb] in EN.
        apply andb_prop in EN. destruct EN as (EN & _). apply andb_prop in EN. destruct EN as (_ & EN). apply Z.ltb_lt in EN. exact EN. }
      exact (ASKWB ivar_ref (cv_flush v) s zc s' c0' r0' HUI WCLs ZC Hn4 Lw0 Hm0 EQL Ho). }
    assert (Hout : 0 <= ir_out r' - ir_left r' <= ir_put r' /\ ir_out r' - ir_left r' < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    destruct (lv_tail s' c' r' R2 M2 HM2 HRL2 RIv CIv Xin Xw3 Hfl Hmode' Rbits Slast' Stotal' Scheck' Xret Hflr Hws)
      as (R3 & M3 & Hms3 & HM3 & A2 & A3 & A4 & A25 & QT & QF & Hg3 & HE3).
    rewrite EN in Hms3, QT. destruct (QT eq_refl) as (T10 & T11 & T12 & T1 & T18 & T8 & T9 & T20 & T24 & T19).
    pose proof (sL_fields (sR s' r') (cR c' r') r') as (Fb & Fl & Fm & Fw & Fwb & Ff & Fhd & Fwin & Fblk & Fws).
    pose proof (cL_fields (sR s' r') (cR c' r') r') as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
    set (sX := sL (sR s' r') (cR c' r') r') in *. set (cX := cL (sR s' r') (cR c' r') r') in *.
    assert (HX3 : LX v (mkW sX cX r')).
    { unfold LX. cbn [w_s w_c w_r]. rewrite Fm, Fw, Fwb, Ff, Fhd, K3, Y3, Y5, Y6, Y7, Y8, Q10. subst sX. rewrite sL_back, sR_back. exact HX2. }
    destruct (uw_stop6p v C sX cX r' R3 M3 pc6p_uw_ret (cv_P0 v + ir_put r') (ir_out r' - ir_left r')
                HWN HM3 HX3 Hput T10 T11 T12 T1 ltac:(unfold INF_FRAME; exact A2)
                ltac:(clear - CP0 Hput; lia) ltac:(clear - Hout; lia) ltac:(unfold pc6p_uw_ret; lia))
      as (R4 & M4 & Hms4 & A13 & A10 & A11 & A12 & UR4 & A18u & Hfr4 & UF4 & HM4 & AG4 & Hg4).
    exists R4, M4, s', c0', r0'.
    split; [reflexivity|].
    split; [unfold leave_need; rewrite Q04; change (sR s' r0') with (sR s' r'); change (ir_out r0') with (ir_out r');
            change (ir_left r0') with (ir_left r'); unfold needv in EN; rewrite Y3, Y11;
            replace (ir_out r' =? ir_left r') with (ir_out r' - ir_left r' =? 0) by (destruct (Z.eqb_spec (ir_out r') (ir_left r')); destruct (Z.eqb_spec (ir_out r' - ir_left r') 0); try reflexivity; lia);
            exact EN|].
    split; [exact EWB|]. split; [exact HWN|]. split; [exact PI0|]. split; [exact HX2|]. split; [exact SBw|]. split; [exact W8|].
    split; [split; [exact SR | split; [exact RIv | split; [exact CIv | clear - Wsz HWN; lia]]]|].
    split; [eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]|].
    split.
    { unfold WST. cbv zeta. destruct UR4 as (U8 & U9 & U19 & U2). destruct UF4 as (F8c & F16 & F24 & F32 & F40 & F48). unfold INF_FRAME in *.
      split; [exact A13|]. split; [exact A10|].
      split; [replace (uw_ws s') with (uw_ws sX) by (unfold uw_ws; rewrite Fwb, Y6; reflexivity); exact A11|]. split; [exact A12|].
      split; [exact U2|]. split; [exact U8|]. split; [exact U9|]. split; [exact A18u|]. split; [exact U19|].
      split; [rewrite (Hfr4 (20%bv : reg) eq_refl); exact T19|].
      split; [rewrite (Hfr4 (25%bv : reg) eq_refl); exact T24|].
      split; [rewrite (Hfr4 (21%bv : reg) eq_refl); exact T20|].
      split; [rewrite (Hfr4 (3%bv : reg) eq_refl); exact A3|].
      split; [rewrite (Hfr4 (4%bv : reg) eq_refl); exact A4|].
      split; [exact HM4|]. split; [exact F8c|].
      (* s1 (zlib 1.4): the frame's slots are inflate()'s x8 = S, x9 = ret, x18 = have, x19 = left, x20 = out - left *)
      split; [rewrite A25, u_zw, Z.mod_small in F16 by (pose proof (ic_S _ C) as CSx; clear - CSx; lia); exact F16|].
      split; [rewrite T8, u_zw in F24; exact F24|].
      split; [rewrite T9, u_zw, Z.mod_small in F32 by (clear - Rhv0 Rnh Rnx0 CI0; lia); exact F32|].
      split; [rewrite T18, u_zw, Z.mod_small in F40 by (clear - Rlf0 Rpl Rpt0 CP0; lia); exact F40|].
      rewrite T19, u_zw, Z.mod_small in F48 by (clear - Hout; lia); exact F48. }
    split; [intros x Hx; apply Hg4, Hg3, Hg2; exact Hx|].
    intros x N1 N2 N3 N4.
    pose proof (ic_sp _ C) as Csp. pose proof (u64_range x). unfold INF_FRAME, INF_SCRATCH in *.
    rewrite (AG4 x); [| unfold SCR, INF_FRAME, INF_SCRATCH; intros [Hin|Hin]; [cbn in Hin; clear - N1 Hin; lia | exact Hin]].
    rewrite (HE3 x N1 N2 N3). apply HE2; assumption.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Theorem inflate_resume6p : forall sx cx rx sF R M pend copy,
    cv_WN v = uw_ws sx ->
    (* [comment removed for export] *)
    SRNGq sx -> RINV NI NO rx -> CINV NI NO cx -> LX v (mkW sx cx rx) -> is_wsize sx = 0 ->
    (* [comment removed for export] *)
    (forall f, In f [is_mode; is_last; is_wrap; is_havedict; is_flags; is_total; is_check; is_wbits; is_wsize; is_whave; is_wnext; is_bits; is_hold; is_back] ->
               f sF = f (sL (sR sx rx) (cR cx rx) rx)) ->
    arr_len (is_window sF) = cv_WN v ->
    LMEM v (mkW sF (cL (sR sx rx) (cR cx rx) rx) rx) M ->
    (* [comment removed for export] *)
    pend = cv_P0 v + ir_put rx -> copy = ir_out rx - ir_left rx ->
    (* s1 (zlib 1.4): updatewindow's frame holds inflate()'s s0 .. s4 = S, ret, have, left, out - left; the input
       length stays in s5 (x21) and out in s9 (x25) across the call *)
    JUW v R M pend copy (cv_S v) (ir_ret rx mod 2 ^ 64) (ir_have rx) (ir_left rx) (ir_out rx - ir_left rx) ->
    getr R 21 = zw (NI - IPAD) -> getr R 25 = zw (ir_out rx) ->
    getr R 3 = getr (cv_R0 v) 3 -> getr R 4 = getr (cv_R0 v) 4 ->
    let s5 := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_uwj) M s6p_rom) (mkst R' (zw (Z.land (bv_unsigned (getr (cv_R0 v) 1)) (-2))) M' s6p_rom)
      /\ getr R' 10 = zw (retv v (cv_flush v) rx) /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv -> getr R' rg = getr (cv_R0 v) rg)
      /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_WB v <= bv_unsigned x < cv_WB v + WN) ->
            M' x = M x)
      /\ CMEM v s5 (cL (sR sx rx) (cR cx rx) rx) M' /\ LXS s5
      /\ - 1 <= ic_msg (cL (sR sx rx) (cR cx rx) rx) <= 27 /\ ic_next_out (cL (sR sx rx) (cR cx rx) rx) = ir_put rx
      /\ CCUR (cL (sR sx rx) (cR cx rx) rx).
  Proof.
    intros sx cx rx sF R M pend copy HWN2 SR RIv CIv HX2 Hws0 Ef Hwl HM4 Epend Ecopy JUW4 P25 P24 P3 P4.
    cbv zeta.
    pose proof (Ef is_mode ltac:(cbn; tauto)) as Fm. pose proof (Ef is_last ltac:(cbn; tauto)) as Fl. pose proof (Ef is_wrap ltac:(cbn; tauto)) as Fw.
    pose proof (Ef is_havedict ltac:(cbn; tauto)) as Fhd. pose proof (Ef is_flags ltac:(cbn; tauto)) as Ff. pose proof (Ef is_total ltac:(cbn; tauto)) as Ft.
    pose proof (Ef is_check ltac:(cbn; tauto)) as Fck. pose proof (Ef is_wbits ltac:(cbn; tauto)) as Fwb. pose proof (Ef is_wsize ltac:(cbn; tauto)) as Fws.
    pose proof (Ef is_whave ltac:(cbn; tauto)) as Fwh. pose proof (Ef is_wnext ltac:(cbn; tauto)) as Fwn. pose proof (Ef is_bits ltac:(cbn; tauto)) as Fb.
    pose proof (Ef is_hold ltac:(cbn; tauto)) as Fho. pose proof (Ef is_back ltac:(cbn; tauto)) as Fbk. clear Ef.
    cbn beta in Fm, Fl, Fw, Fhd, Ff, Ft, Fck, Fwb, Fws, Fwh, Fwn, Fb, Fho, Fbk.
    pose proof (sL_fields (sR sx rx) (cR cx rx) rx) as (Gb & Gl & Gm & Gw & Gwb & Gf & Ghd & Gwin & Gblk & Gws).
    pose proof (sL_fields2 (sR sx rx) (cR cx rx) rx) as (Gwh & Gwn & Glens & Gwork & Gcodes & Ghold).
    pose proof (cL_fields (sR sx rx) (cR cx rx) rx) as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
    pose proof HX2 as HX2'. open_lx HX2'.
    pose proof SR as SRy. unfold SRNGq in SRy.
    destruct SRy as (Smode' & Slast' & Swrap' & Shd' & Sflags' & Sdmax' & Scheck' & Stotal' & Swbits' & Swsize' & _).
    assert (Hmode' : HEAD <= is_mode sx <= MEM).
    { unfold live_mode in Xlive. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode' Xlive. lia. }
    pose proof RIv as RIx. open_rinv RIx.
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0. pose proof (ic_nofast _ C) as Cnofast.
    assert (Hput : 0 <= ir_put rx <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (cR_fields cx rx) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    pose proof (sR_fields sx rx) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    assert (Hout : 0 <= ir_out rx - ir_left rx <= ir_put rx /\ ir_out rx - ir_left rx < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    set (cX := cL (sR sx rx) (cR cx rx) rx) in *.
    assert (HX3 : LX v (mkW sF cX rx)).
    { unfold LX. cbn [w_s w_c w_r]. rewrite Fm, Fw, Fwb, Ff, Fhd, Fbk, Gm, Gw, Gwb, Gf, Ghd, Y3, Y5, Y6, Y7, Y8, sL_back, sR_back. subst cX. rewrite K3, Q10. exact HX2. }
    pose proof (srng_win sx SR) as (Wsz2 & Wwh & Wwn & Wle & Weq).
    pose proof CIv as CIx. unfold CINV in CIx. destruct CIx as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Coutb & _).
    subst pend copy.
    destruct (uw_all6p v C MEMCPY sF cX rx R M (cv_P0 v + ir_put rx) (ir_out rx - ir_left rx) _ _ _ _ _
                ltac:(unfold uw_ws; rewrite Fwb, Gwb, Y6; exact HWN2) ltac:(rewrite Fwb, Gwb, Y6; pose proof HX2 as X; unfold LX in X; cbn [w_s] in X;
                       destruct X as (_ & (Wr & [E | (E & _)]) & _);
                       [exfalso; rewrite HWN2 in E; unfold uw_ws in E; pose proof (Z.pow_pos_nonneg 2 (is_wbits sx) ltac:(lia) ltac:(clear - Wr; lia)); lia
                       | clear - Wr E; lia]) HM4 HX3 Hput
                Hwl ltac:(rewrite Fws, Gws, Y11, Hws0; left; reflexivity)
                ltac:(rewrite Fwn, Fws, Gwn, Gws, Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                ltac:(rewrite Fwh, Fws, Gwh, Gws, Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                ltac:(rewrite Fws, Fwh, Fwn, Gws, Gwh, Gwn, Y11, Y12, Y13; exact Weq) ltac:(clear - Hout; lia) ltac:(clear - Hout; lia)
                ltac:(subst cX; rewrite K7, Q6; exact Coutb) eq_refl JUW4)
      as (R5 & M5 & Hms5 & HM5 & B10 & B8 & B9 & B18 & B19 & B20 & B2 & Hfr5 & UWFR5).
    replace (ic_outbuf cX) with (ic_outbuf cx) in HM5 by (subst cX; rewrite K7, Q6; reflexivity).
    set (s5 := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) in *.
    destruct (lv_R0 v C (ir_left rx) R5 M5 (lm_fr _ _ _ HM5) ltac:(clear - Rlf0 Rpl Rpt0 CP0; lia) ltac:(unfold INF_FRAME in B2; exact B2) B10 B19)
      as (R6 & Hms6 & C1 & C11 & Hfr6).
    destruct (lv_ret v C rx R6 M5 RIv Xret ltac:(rewrite (Hfr6 (2%bv : reg) eq_refl); unfold INF_FRAME in B2; exact B2) C11
                ltac:(rewrite (Hfr6 (21%bv : reg) eq_refl), (Hfr5 (21%bv : reg) eq_refl); exact P25) ltac:(rewrite (Hfr6 (18%bv : reg) eq_refl); exact B18)
                ltac:(rewrite (Hfr6 (25%bv : reg) eq_refl), (Hfr5 (25%bv : reg) eq_refl); exact P24) C1
                ltac:(rewrite (Hfr6 (9%bv : reg) eq_refl), B9; first [reflexivity | symmetry; apply zw_mod | apply zw_mod]))
      as (R7 & Hms7 & D20 & D2 & Hfr7).
    destruct (epi_run v C R7 M5 (retv v (cv_flush v) rx) (lm_fr _ _ _ HM5) ltac:(unfold INF_FRAME; exact D2) D20) as (R' & Hms8 & A10 & A2' & Asv & A3' & A4').
    exists R', M5.
    split; [eapply msteps_trans; [exact Hms5 | eapply msteps_trans; [exact Hms6 | eapply msteps_trans; [exact Hms7 | exact Hms8]]]|].
    split; [exact A10|]. split; [exact A2'|]. split; [exact Asv|].
    split; [rewrite A3', (Hfr7 (3%bv : reg) eq_refl), (Hfr6 (3%bv : reg) eq_refl), (Hfr5 (3%bv : reg) eq_refl); exact P3|].
    split; [rewrite A4', (Hfr7 (4%bv : reg) eq_refl), (Hfr6 (4%bv : reg) eq_refl), (Hfr5 (4%bv : reg) eq_refl); exact P4|].
    destruct UWFR5 as [Ug5 UE5].
    split; [exact Ug5|].
    split.
    { intros x N1 N2 N5. pose proof (ic_sp _ C) as Csp. pose proof (u64_range x). unfold INF_FRAME, INF_SCRATCH in *.
      apply (UE5 x); [clear - N1; lia | exact N2 | exact N5]. }
    split; [apply (CMEM_of_LMEM' _ _ rx _ HM5); subst cX; rewrite K1, Q3; reflexivity|].
    pose proof (uwc_fields sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) as W. cbv zeta in W. fold s5 in W.
    destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
    split.
    { unfold LXS. rewrite W3, W5, W6, W7, W8, Fm, Fw, Fwb, Ff, Fhd, Gm, Gw, Gwb, Gf, Ghd, Y3, Y5, Y6, Y7, Y8.
      split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
      split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
      split; [exact Xhd|]. try subst s5. rewrite ?uwc_back, ?Fbk, ?sL_back, ?sR_back. split; [exact Xbk | exact Xfg]. }
    pose proof (CCUR_cLR sx cx rx CIv RIv) as HCC. subst cX. rewrite K3, K1, Q10, Q3. split; [exact Xmsg | split; [reflexivity | exact HCC]].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
(* [comment removed for export] *)
End Call.
End FXG.
