(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflA_Pull1Lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputStateA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputArmsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab1a.


 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCursorA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 
Ltac iaA_keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.


Ltac iaA_feed W :=
  repeat match type of W with
  | forall _ : footprint, _ => match goal with R_ : footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [eassumption | lia | (iaA_keepr; eassumption) | (iaA_keepr; lia)];
               specialize (W H); clear H
  end.


Ltac iaA_sa := match goal with X : ?T |- ?G => constr_eq T G; exact X end.
Ltac iaA_arith :=
  lazymatch goal with
  | |- _ <= _ => lia | |- _ < _ => lia | |- _ <= _ < _ => lia | |- _ <= _ <= _ => lia | |- _ < _ <= _ => lia
  | |- _ < _ < _ => lia | |- @eq Z _ _ => lia | |- ~ (@eq Z _ _) => lia | |- _ \/ _ => lia
  end.
Ltac iaA_feedq W :=
  repeat match type of W with
  | forall _ : footprint, _ => match goal with R_ : footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [iaA_sa | (iaA_keepr; iaA_sa) | iaA_arith | (iaA_keepr; iaA_arith)
                                       | eassumption | (iaA_keepr; eassumption)];
               specialize (W H); clear H
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section ClR.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  

  Definition LFIXcp (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF)
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 1 = zw (S + 8) /\ getr R 31 = zw (S + 108)
     
    /\ getr R 10 = zw (ca_FK v).
   
  Definition LFIXc (R : bvmap 5 word) : Prop := LFIXcp R /\ getr R 30 = zw (shadow_of (S + 8)).

  

  Definition RGA (w : iw) : Prop :=
    let r := w_r w in let c := w_c w in
    4 <= ir_next r /\ 0 <= ir_have r /\ ir_next r + ir_have r = NI /\ 0 <= ir_bits r < 64
    /\ 0 <= ir_hold r < 2 ^ ir_bits r /\ 0 <= ir_left r <= NO /\ 0 <= ir_put r <= NO
    /\ (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256).

   
  Definition clkeep (w0 w : iw) : Prop :=
    ir_put (w_r w) = ir_put (w_r w0) /\ ir_out (w_r w) = ir_out (w_r w0) /\ ir_ret (w_r w) = ir_ret (w_r w0)
    /\ ir_in (w_r w) = ir_in (w_r w0) /\ w_c w = w_c w0 /\ same_blocksA (w_s w0) (w_s w).

  

  Lemma NPA_keep : forall w0 w, GzipOutputCursorA.NPA w0 -> clkeep w0 w -> RGA w -> GzipOutputCursorA.NPA w.
  Proof using.
    intros [s0 c0 r0] [s c r] NP (_ & _ & _ & _ & Ec & _) (Rn & _). cbn [w_c] in Ec. subst c.
    exact (GzipOutputCursorA.NPA_c s0 c0 r0 s r NP Rn).
  Qed.

  

  Definition iclr (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s w in let r := w_r w in
    LMEMA v w M /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ MFRAMEA0 v (ir_put r) (ir_put r) M0 M /\ LXA v w /\ RGA w /\ clkeep w0 w /\ LFIXc R
    /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 7 = zw (ir_have r) /\ getr R 27 = zw (ir_have r) /\ getr R 28 = zw (I0 + ir_next r)
    /\ cell s6a_segs M (FA + 112) 8 (ir_left r)
    /\ getr R 15 = zw (is_nlen s + is_ndist s) /\ getr R 17 = zw (is_have s) /\ getr R 16 = zw (S + 1384)
    /\ getr R 5 = zw (2 ^ is_lenbits s - 1) /\ getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw (is_nlen s)
    /\ cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ is_mode s = CODELENS /\ ia_clinv s.

  

  Definition iclc (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
             (here : Z) : Prop :=
    let s := w_s w in let r := w_r w in
    LMEMA v w M /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ MFRAMEA0 v (ir_put r) (ir_put r) M0 M /\ LXA v w /\ RGA w /\ clkeep w0 w /\ LFIXc R
    /\ getr R 20 = zw (ir_hold r) /\ getr R 6 = zw (ir_bits r)
    /\ getr R 27 = zw (ir_have r) /\ cell s6a_segs M (FA + 112) 8 (ir_left r)
    /\ getr R 15 = zw (is_nlen s + is_ndist s) /\ getr R 17 = zw (is_have s) /\ getr R 16 = zw (S + 1384)
    /\ getr R 5 = zw (2 ^ is_lenbits s - 1) /\ getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw (is_nlen s)
    /\ cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ is_mode s = CODELENS /\ ia_clinv s /\ is_have s < is_nlen s + is_ndist s
    /\ (exists ix, getr R 29 = zw ix /\ 0 <= ix < 2 ^ is_lenbits s /\ here = arr_get (is_codes s) ix)
    /\ getr R 13 = zw (code_bits here) /\ 0 <= here < 2 ^ 32 /\ 1 <= code_bits here <= is_lenbits s
    /\ code_bits here <= ir_bits r.

   
  Definition leave_postA (w0 : iw) (M0 : word -> option byte) (w' : iw) (R' : bvmap 5 word)
             (M' : word -> option byte) : Prop :=
    loop_postA v w0 SLeave w' R' M' /\ MFRAMEA0 v (ir_put (w_r w0)) (ir_put (w_r w')) M0 M'.

   
  Lemma RGA_pull1 : forall w, RGA w -> 0 < ir_have (w_r w) -> ir_bits (w_r w) < 56 ->
    RGA (pull1 w)
    /\ ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w)
    /\ ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8 /\ ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1
    /\ ir_next (w_r (pull1 w)) = ir_next (w_r w) + 1 /\ 0 <= arr_get (ic_input (w_c w)) (ir_next (w_r w)) < 256.
  Proof using C.
    intros w (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin) Hh Hb.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    assert (Hby : 0 <= arr_get (ic_input (w_c w)) (ir_next (w_r w)) < 256) by (apply Rin; lia).
    destruct (InflA_Pull1Lib.pull1_vals w ltac:(lia) Rhold Hby ltac:(lia)) as (Ph & Pb & Pv & Ph2).
    split; [| split; [exact Ph | split; [exact Pb | split; [exact Pv | split; [reflexivity | exact Hby]]]]].
    assert (Ex : ir_next (w_r (pull1 w)) = ir_next (w_r w) + 1) by reflexivity.
    assert (El : ir_left (w_r (pull1 w)) = ir_left (w_r w)) by reflexivity.
    assert (Ep : ir_put (w_r (pull1 w)) = ir_put (w_r w)) by reflexivity.
    assert (Ec : w_c (pull1 w) = w_c w) by reflexivity.
    unfold RGA. cbv zeta. rewrite Ex, El, Ep, Ec, Pv.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [rewrite Pb; lia|]. split; [exact Ph2|].
    split; [lia|]. split; [lia | exact Rin].
  Qed.

  Lemma LXA_rset : forall w r', LXA v w -> ir_in r' = ir_in (w_r w) -> ir_ret r' = ir_ret (w_r w) ->
    ir_out r' = ir_out (w_r w) -> ir_left r' = ir_left (w_r w) -> LXA v (wset_r w r').
  Proof using. intros w r' H Ei Er Eo El. unfold LXA in *. cbn [wset_r w_s w_c w_r]. rewrite Ei, Er, Eo, El. exact H. Qed.

  Lemma clkeep_rset : forall w0 w r', clkeep w0 w -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
    ir_ret r' = ir_ret (w_r w) -> ir_in r' = ir_in (w_r w) -> clkeep w0 (wset_r w r').
  Proof using.
    intros w0 w r' (K1 & K2 & K3 & K4 & K5 & K6) Ep Eo Er Ei. unfold clkeep. cbn [wset_r w_s w_c w_r].
    rewrite Ep, Eo, Er, Ei. tauto.
  Qed.

  Lemma dec_pull_leave : forall (k : nat) (p : codeptr) (n : Z) (w : iw),
    ir_bits (w_r w) < code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r w)) n)) -> ir_have (w_r w) <> 0 ->
    ir_bits (w_r (pull1 w)) < code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r (pull1 w))) n)) ->
    ir_have (w_r (pull1 w)) = 0 ->
    DECODE_k (Datatypes.S (Datatypes.S k)) p (fun h => BITSv h n) code_bits w = ALeave (pull1 w).
  Proof using.
    intros k p n w H1 H2 H3 H4. rewrite dec_step. rewrite (proj2 (Z.leb_gt _ _) H1).
    unfold abind at 1. rewrite (pullbyte_pull1 w H2). exact (dec_leave k p n (pull1 w) H3 H4).
  Qed.

  Lemma dec_pull2 : forall (k : nat) (p : codeptr) (n : Z) (w : iw),
    ir_bits (w_r w) < code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r w)) n)) -> ir_have (w_r w) <> 0 ->
    ir_bits (w_r (pull1 w)) < code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r (pull1 w))) n)) ->
    ir_have (w_r (pull1 w)) <> 0 ->
    code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r (pull1 (pull1 w)))) n)) <= ir_bits (w_r (pull1 (pull1 w))) ->
    DECODE_k (Datatypes.S (Datatypes.S (Datatypes.S k))) p (fun h => BITSv h n) code_bits w
    = ARun (code_at (w_s w) p (BITSv (ir_hold (w_r (pull1 (pull1 w)))) n)) (pull1 (pull1 w)).
  Proof using.
    intros k p n w H1 H2 H3 H4 H5. rewrite dec_step. rewrite (proj2 (Z.leb_gt _ _) H1).
    unfold abind at 1. rewrite (pullbyte_pull1 w H2). exact (dec_pull k p n (pull1 w) H3 H4 H5).
  Qed.

End ClR.
End FXG.
