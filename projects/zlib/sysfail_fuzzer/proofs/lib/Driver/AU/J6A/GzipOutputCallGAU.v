(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.WindowUpdate Require Core.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.WindowUpdate Require Call.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInflateSource.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_updwinStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require Import RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6C. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputStateAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputEntryMemoryAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv7a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR3aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR4aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR5aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR6aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR7aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR8aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCallAAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCallBAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCallDAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_CallE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCallFAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputUwFAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTablesAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLoopAU.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.



Lemma irset_next_selfA : forall r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_next r
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next r) = r.
Proof. intros r. destruct r. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section CallG.
  Context {rc : runConstT}.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPTH : GzipOutputTableInputAU.native_loop HPS.    
  Hypothesis HD0 : ca_hd v = 0.    
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.
  Hypothesis MC : CalleeR6a.asan_memcpy_run6aR.
  Hypothesis UWW : A_updwinStmtS.auwA_enterW.
  Hypothesis UWF : A_updwinStmtS.auwA_from_win.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v).
  Local Abbreviation ZF := (ca_ff v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation FA := (fa_ofA (ca_sp v)).

   
  Definition slA (w : iw) : inflate_state :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR (w_s w) (w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR (w_c w) (w_r w)) (w_r w).
  Definition clA (w : iw) : icall := cLA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR (w_s w) (w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR (w_c w) (w_r w)) (w_r w).

   
  

  Definition finA (stop : istop) (w : iw) : iw * Z :=
    match stop with
    | SRet rc => (InflCallC.ndfix rc w, rc)    
    | SLeave =>
        let r := w_r w in
        (mkW (if needvA v (w_s w) r
              then WindowUpdate.Core.uwc (slA w) (ic_outbuf (clA w)) (ir_put r) (ir_out r - ir_left r) else slA w)
             (clA w) r, retvA v r)
    end.

   
  Definition uw_preA (RNG : footprint) (w : iw) : Prop :=
    let s := slA w in let r := w_r w in let copy := ir_out r - ir_left r in
    0 < WN /\ WN = 2 ^ is_wbits s /\ 1 <= is_wbits s <= 15 /\ arr_len (is_window s) = WN
    /\ (is_wsize s = 0 \/ is_wsize s = WN) /\ 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
    /\ 0 <= copy < 2 ^ 31 /\ copy <= ir_put r /\ 0 <= ir_put r <= NO
    /\ CalleeF6a.win_shad_rng RNG WB WN /\ (0 < copy -> CalleeF6a.win_shad_rng RNG (P0 + ir_put r - copy) copy)
    /\ (P0 + NO <= CSP - IA_CSTK \/ CSP <= P0) /\ rng RNG (P0 + ir_put r - copy) copy.

  Lemma call_finA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (R : bvmap 5 word)
                           (M : word -> option byte) (flagp : Z),
    GzipInflateSource.view (W1A s c) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.rfull R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.CMEMA v s c M ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA -> sp < 2 ^ 47 ->
    0 < ZA -> 0 < ZF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_hold s < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_bits s < 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_in c = 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out c = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_in c = NI - 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_out c = NO ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LXA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallBAU.fkpA v RNG flagp ->
     
    (forall (M2 : word -> option byte) (put1 : Z),
       put1 <= NO ->
       (forall x : word, ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallFAU.bodyXA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c))) put1 (bv_unsigned x) -> M2 x = M x) ->
       (forall x, M x <> None -> M2 x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallBAU.fkfA v M2 flagp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 M2) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallFAU.hpkA v HPS RNG M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c))) ->
     
    (let '(stop, w') := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c) in
     stop = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LXA v w' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.same_blocksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w') ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallBAU.lv_bndA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w') /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputLvR3aAU.needvA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w') = true -> uw_preA RNG w')) ->
     
    (let '(stop, w') := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c) in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w') <= NO) ->
    let '(stop, w') := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c) in
    let '(wf, rcf) := finA stop w' in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG
      (fun ms' => exists (R' : bvmap 5 word) (M' : word -> option byte),
         ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 (Z_to_bv 5 1))) (-2))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv7a.lv_memEF M' NF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF) flagp) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom
          
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LXA v w' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.same_blocksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w')
         /\ (forall rc0, stop = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SRet rc0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w'))
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMANS v wf M' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (rcf mod 2 ^ 64)
         /\ (forall q o, In (q, o) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' (Z_to_bv 5 q) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 (Z_to_bv 5 q))
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 4    
         /\ (forall x : word, ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallFAU.bodyXA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) (bv_unsigned x) ->
                              ~ (WB <= bv_unsigned x < WB + WN) -> M' x = M x)
         /\ (forall x, M x <> None -> M' x <> None)
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallBAU.fkfA v M' flagp
          
         /\ (forall x : word, ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallFAU.bodyXA0 v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) (bv_unsigned x) ->
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.scr_keepA v (bv_unsigned x) -> ~ (WB <= bv_unsigned x < WB + WN) -> M' x = M x))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_En1a.en_SMRET) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom).
  Proof.
    intros RNG s c R M flagp input HRF FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC Hsp HZA HZF Hm Hhold
      Hbits Hni Hno Hai Hao HX HP FKP KEEP HPK MODEL PUTB.
    pose proof (call_stopA v C HPS LOOPTH HD0 RNG s c R M input FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC HZA
                  HZF Hm Hhold Hbits Hni Hno Hai Hao HX HP
                  (fun M2 p Hp HK HG => proj2 (KEEP M2 p Hp HK HG)) HPK) as L.    
    destruct (inf_loop ivar_16 flush (W1A s c)) as [stop w'].
    destruct L as (R2 & M2 & MS2 & HLP & BK & GR2 & Hput & BK0).
    pose proof HLP as (_ & HLX & HLS & HLR).
    destruct (KEEP M2 (ir_put (w_r w')) PUTB BK GR2) as (FKF2 & CKT2).
     
    assert (SUBL : forall x, in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x ->
                   bodyXA v (ir_put (w_r (W1A s c))) (ir_put (w_r w')) x).
    { intros x Hx. unfold stk_out in Hx. cbn [app in_franges] in Hx. unfold bodyXA.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[]]]]].
      - do 4 right; left; lia.
      - do 5 right; left; exact Hx.
      - do 7 right; left; lia.
      - do 6 right; left; lia. }
    assert (KEEPL : forall M4 : word -> option byte,
              agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M2 M4 ->
              forall x : word, ~ bodyXA v (ir_put (w_r (W1A s c))) (ir_put (w_r w')) (bv_unsigned x) -> M4 x = M x).
    { intros M4 AG x Hx. rewrite (AG x); [exact (BK x Hx)|]. intros Hin. exact (Hx (SUBL _ Hin)). }
     
    assert (SUBL0 : forall x, in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x ->
                    bodyXA0 v (ir_put (w_r (W1A s c))) (ir_put (w_r w')) x).
    { intros x Hx. unfold stk_out in Hx. cbn [app in_franges] in Hx. unfold bodyXA0.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[]]]]].
      - do 4 right; left; lia.
      - do 5 right; left; exact Hx.
      - do 7 right; left; lia.
      - do 6 right; left; lia. }
    assert (KEEPL0 : forall M4 : word -> option byte,
              agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M2 M4 ->
              forall x : word, ~ bodyXA0 v (ir_put (w_r (W1A s c))) (ir_put (w_r w')) (bv_unsigned x) ->
              scr_keepA v (bv_unsigned x) -> M4 x = M x).
    { intros M4 AG x Hx HK. rewrite (AG x); [exact (BK0 x Hx HK)|]. intros Hin. exact (Hx (SUBL0 _ Hin)). }
    destruct stop as [|rc0]; swap 1 2.
    -  
      cbn [finA].
      destruct (tail_retA v C RNG (W1A s c) rc0 w' R2 M2 flagp FP HLP (eq_sym HKN) Hsp FKF2 FKP)
        as (R' & MS & D2 & D10 & Dsv & D3 & D4).
      exists (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF M2 NF (shadow_of NF) flagp) s6a_rom).
      split; [eapply mstepsF_trans; [exact MS2 | exact MS]|].
      exists R', M2. split; [reflexivity|].
      split; [exact HLX|]. split; [exact HLS|].
      split; [intros rc1 _; destruct HLR as (_ & _ & _ & HNO); exact HNO|].
      split; [exact (proj1 HLP)|]. split; [exact D2|]. split; [rewrite zw_mod; exact D10|]. split; [exact Dsv|].
      split; [exact D3|]. split; [exact D4|].
      split; [intros x Hx _; exact (BK x Hx)|]. split; [exact GR2|]. split; [exact FKF2|].
      intros x Hx HK _. exact (BK0 x Hx HK).
    -  
      destruct w' as [s1 c1 r1].
      destruct (MODEL eq_refl HLX HLS) as (B & UWP).
      cbn [finA w_s w_c w_r slA clA].
      destruct (needvA v s1 r1) eqn:NV.
      +  
        pose proof (UWP NV) as UP. unfold uw_preA, slA, clA in UP. cbn [w_s w_c w_r] in UP.
        destruct UP as (W0 & W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12 & W13).
        

        destruct (tail_uwA v C ADLER CRC RNG (W1A s c) s1 c1 r1 R2 M2 FP HLP CKT2 B NV)
          as (R3 & M4 & rt & MS3 & HM4 & AG4 & GR4 & U1 & U2 & U10 & U11 & U12 & U8 & U9 & U18 & U21 & U24 & U27
              & U19 & U26 & U3 & U4).
        pose proof (msteps_rfull s6a_segs _ _ (mstepsF_msteps s6a_segs RNG _ _ (mstepsF_trans _ _ _ _ _ MS2 MS3)) HRF)
          as HR3. cbn [ms_regs mkst] in HR3.
        destruct HR3 as (y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18
                         & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ER3).
        subst R3.
        destruct (BridgeKit.getr_mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23
                    y24 y25 y26 y27 y28 y29 y30 y31)
          as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19
              & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
        rewrite g1 in U1. rewrite g2 in U2. rewrite g10 in U10. rewrite g11 in U11. rewrite g12 in U12.
        rewrite g8 in U8. rewrite g9 in U9. rewrite g18 in U18. rewrite g19 in U19.
        rewrite g21 in U21. rewrite g24 in U24. rewrite g26 in U26. rewrite g27 in U27.
         
        subst y1 y2 y10 y11 y12 y8 y9 y18 y19 y21 y24 y26 y27.
        set (sl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s1 r1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c1 r1) r1) in *.
        set (cl := cLA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s1 r1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c1 r1) r1) in *.
        destruct B as (Bput & Bnx & Bhv & Blo & Bn & Bout & Bhd & Bbt & Btin & Btout & Btot & Bw & Bfl & Bck & Bla & Bmd
                       & Bob & Bhv4 & Bret & Bws).
         
        pose proof (mstepsF_trans _ _ _ _ _ MS2 MS3) as MS23.
        set (copy := ir_out r1 - ir_left r1) in *.
        pose (Pk := fun ms : machine_state =>
          exists (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
            ms = MS (mkR (zw lv5_RU) (zw CSP) y3 y4 t0 t1 t2 (zw sp) (zw FA) (zw 0) a1 a2 a3 a4 a5 a6 a7
                         (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22 y23 (zw (shadow_of NF)) y25
                         (zw (ir_ret r1)) (zw NF) t3 t4 t5 t6)
                    fp_regs (ret_pc (zw lv5_RU)) fp_csr None m' s6a_rom
            /\ LMEMA v (mkW (WindowUpdate.Core.uwc sl (ic_outbuf cl) (ir_put r1) copy) cl (irset_ret r1 rt)) m'
            /\ agree_out (stk_out CSP IA_CSTK ++ [(S + 68, 28); (WB, WN)]) M4 m'
            /\ (forall x, M4 x <> None -> m' x <> None)).
        assert (E : evtF s6a_segs RNG Pk
                      (mkst (mkR (zw lv5_RU) (zw CSP) y3 y4 y5 y6 y7 (zw sp) (zw FA) (zw ZP) (zw (P0 + ir_put r1))
                                 (zw copy) y13 y14 y15 y16 y17 (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22
                                 y23 (zw (shadow_of NF)) y25 (zw (ir_ret r1)) (zw NF) y28 y29 y30 y31)
                            (zw AddrAUS.f_updatewindow) M4 s6a_rom)).
        { refine (uw_allA v MC UWW UWF RNG sl cl (irset_ret r1 rt) M4 fp_regs fp_csr Pk copy y3 y4 y5 y6 y7
                    (zw sp) (zw FA) y13 y14 y15 y16 y17 (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22 y23
                    (zw (shadow_of NF)) y25 (zw (ir_ret r1)) (zw NF)
                    y28 y29 y30 y31 C FP HM4 W0 W1 W2 W3 W4 W5 W6 W7 W8 W9 W10 W11 W12 W13 _).
          intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Updated.
          destruct (WindowUpdate.Call.read Updated) as (HLM & AGU & GRU).
          exists m', t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6.
          split; [reflexivity|]. split; [exact HLM|]. split; [exact AGU | exact GRU]. }
        eapply evtF_cut.
        { destruct E as (ms'' & HS & HQ). exists ms''. split; [eapply mstepsF_trans; [exact MS23 | exact HS] | exact HQ]. }
        intros ms' (m' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & EMS & HLM & AGU & GRU).
        subst ms'.
        change (ret_pc (zw lv5_RU)) with (ret_pc (Z_to_bv 64 lv5_RU)).
        rewrite (ret_pc_even lv5_RU) by (unfold lv5_RU; first [lia | reflexivity]).
         
        pose proof (KEEPL M4 AG4) as BK4.
        destruct (KEEP M4 (ir_put r1) PUTB BK4 ltac:(intros x Hx; exact (GR4 x (GR2 x Hx)))) as ((WN4 & C564 & WF4) & _).
        pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_am v C) as (Am_C & _ & Am_N & _).
        pose proof (ia_d_NC v C) as DNC. pose proof (ia_d_sS v C) as DSS. pose proof (ia_d_sW v C) as DSW.
        assert (C56' : cell s6a_segs m' (NF + 56) 8 flagp).
        { apply (cell_agree_out _ _ _ _ _ _ _ AGU); [| lia | unfold IA_NFR in CN2; lia | exact C564].
          intros y Hy Hin. unfold stk_out in Hin. cbn [app in_franges] in Hin. cbn in Hy.
          destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
          - unfold IA_NFR in DNC. lia.
          - exact (no_shadow_inS NF IA_NFR (CSP - IA_CSTK) IA_CSTK y Am_N Am_C ltac:(unfold IA_CSTK; lia)
                     ltac:(unfold IA_NFR; lia) Hin).
          - destruct (DSS y ltac:(lia)) as (_ & _ & N). apply N. unfold IA_NFR. lia.
          - destruct (DSW y Hin) as (_ & _ & N). apply N. unfold IA_NFR. lia. }
        assert (FKF' : fkfA v m' flagp).
        { split; [intros x Hx; exact (GRU x (WN4 x Hx))|]. split; [exact C56'|]. intros x Hx. exact (GRU x (WF4 x Hx)). }
         
        destruct (uw_ret_okA v C RNG (WindowUpdate.Core.uwc sl (ic_outbuf cl) (ir_put r1) copy) cl r1 rt
                    (mkR (zw lv5_RU) (zw CSP) y3 y4 t0 t1 t2 (zw sp) (zw FA) (zw 0) a1 a2 a3 a4 a5 a6 a7
                         (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22 y23 (zw (shadow_of NF)) y25
                         (zw (ir_ret r1)) (zw NF) t3 t4 t5 t6)
                    m' flagp FP HLM (eq_sym HKN) Hsp FKF' FKP Blo Bout (conj (proj1 Bhv) Bhv4) Bret
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
          as (R' & MS' & D2 & D10 & Dsv & D3 & D4).
        destruct (BridgeKit.getr_mkR (zw lv5_RU) (zw CSP) y3 y4 t0 t1 t2 (zw sp) (zw FA) (zw 0) a1 a2 a3 a4 a5 a6 a7
                    (zw ZP) (zw flush) y20 (zw (ir_have r1)) y22 y23 (zw (shadow_of NF)) y25
                    (zw (ir_ret r1)) (zw NF) t3 t4 t5 t6)
          as (_ & _ & h3 & h4 & _).
        rewrite g3 in U3. rewrite g4 in U4.
        exists (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF m' NF (shadow_of NF) flagp) s6a_rom).
        split; [exact MS'|].
        exists R', m'. split; [reflexivity|].
        split; [exact HLX|]. split; [exact HLS|]. split; [intros rc1 X; discriminate X|].
         
        split; [exists (ir_next r1), rt; cbn [wset_r w_r]; rewrite irset_next_selfA; exact HLM|].
        split; [exact D2|]. split; [rewrite zw_mod; exact D10|]. split; [exact Dsv|].
        split; [rewrite D3, h3; exact U3|]. split; [rewrite D4, h4; exact U4|].
        split.
        { intros x Hx Hw. rewrite (AGU x); [exact (BK4 x Hx)|].
          intros Hin. unfold stk_out in Hin. cbn [app in_franges] in Hin. apply Hx. unfold bodyXA.
          destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
          - do 4 right; left; lia.
          - do 5 right; left; exact Hin.
          - do 6 right; left; lia.
          - exfalso; exact (Hw Hin). }
        split; [intros x Hx; exact (GRU x (GR4 x (GR2 x Hx)))|]. split; [exact FKF'|].
        intros x Hx HK Hw. rewrite (AGU x); [exact (KEEPL0 M4 AG4 x Hx HK)|].
        intros Hin. unfold stk_out in Hin. cbn [app in_franges] in Hin. apply Hx. unfold bodyXA0.
        destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
        * do 4 right; left; lia.
        * do 5 right; left; exact Hin.
        * do 6 right; left; lia.
        * exfalso; exact (Hw Hin).
      +  
        destruct (tail_skipA v C ADLER CRC RNG (W1A s c) s1 c1 r1 R2 M2 flagp FP HLP (eq_sym HKN) Hsp CKT2 FKF2 FKP B NV)
          as (R' & M4 & rt & MS4 & D2 & D10 & Dsv & D3 & D4 & HM4 & AG4 & GR4).    
        pose proof (KEEPL M4 AG4) as BK4.
        destruct (KEEP M4 (ir_put r1) PUTB BK4 ltac:(intros x Hx; exact (GR4 x (GR2 x Hx)))) as (FKF4 & _).
        exists (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF M4 NF (shadow_of NF) flagp) s6a_rom).
        split; [eapply mstepsF_trans; [exact MS2 | exact MS4]|].
        exists R', M4. split; [reflexivity|].
        split; [exact HLX|]. split; [exact HLS|]. split; [intros rc1 X; discriminate X|].
        split; [exists (ir_next r1), rt; cbn [wset_r w_r]; rewrite irset_next_selfA; exact HM4|].
        split; [exact D2|]. split; [rewrite zw_mod; exact D10|]. split; [exact Dsv|].
        split; [exact D3|]. split; [exact D4|].
        split; [intros x Hx _; exact (BK4 x Hx)|].
        split; [intros x Hx; exact (GR4 x (GR2 x Hx))|]. split; [exact FKF4|].
        intros x Hx HK _. exact (KEEPL0 M4 AG4 x Hx HK).
  Qed.
End CallG.
End FXG.
