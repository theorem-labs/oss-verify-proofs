(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    IbA_Tab9a's two image-free lemmas are taken from J6A/InflA_Pull1Lib (word for word), so this text needs no J6BA order-loop walk *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, CODELENS over the relation, part 1 (       ,           ): the loop's relation at its head icl_H
   (+0x1658) and the decode over it, on               's walks (the J6BA twin is IbA_Cl9a). In the loop next lives in
   s5 / t3 and frame 496 keeps the arm entry's next (LMEMAn = InflCtx6a's LMEMAN); have is in t2 / s8, hold in s10,
   bits in s3, left in t5; ra = &mode, a5 = nlen + ndist, a7 = state->have, a6 = &codes, t0 = BITS(lenbits)'s mask, a2 =
   have's shadow; frames 8 / 0 / 16 hold nlen's and ndist's shadow addresses and nlen. The decode: here at once (iclc
   at icl_D +0x1734), after one or two bytes (a code-length code of up to 10 bits: ia_clinv), or, with nothing left to
   pull, inf_leave (leave_postA: loop_postA's SLeave over LMEMAN). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_Pull1Lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a.
(*                        the Require of InflA_Cl1a / Cl2a / Cl8a is dropped; this text uses nothing of theirs, so it
   no longer waits for the CODELENS / LENLENS walks *)
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* a kept register through the keep lists *)
Ltac iaA_keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.
(* feed a walk's premises from the context: an assumption, lia, or an assumption up the keep lists; a footprint
   binder takes the context's footprint *)
Ltac iaA_feed W :=
  repeat match type of W with
  | forall _ : footprint, _ => match goal with R_ : footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [eassumption | lia | (iaA_keepr; eassumption) | (iaA_keepr; lia)];
               specialize (W H); clear H
  end.
(*                        iaA_feed, with a hypothesis found by syntactic match first (assumption and eassumption
   check conversion against every hypothesis, which is slow where memories are nested local definitions), lia tried
   only on an arithmetic goal (a failing lia over a large context is slow too), and eassumption last *)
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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

  (** the registers the loop keeps from the arm's entry.            1.4: ra (x1) = S + 8 and t6 (x31) = S + 108 all
      through the loop (t6 reloaded from frame 464 where a walk uses it); t2 (x7) is the loop's have copy, not S + 56 *)
  Definition LFIXcp (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF)
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 1 = zw (S + 8) /\ getr R 31 = zw (S + 108)
    (* InflCtx6a r7: a0 = the fake frame (frame 432), which the leave's return block reads *)
    /\ getr R 10 = zw (ca_FK v).
  (* t5 (x30) = shadow_of (S + 8) at the loop's head and end; the PULLs use t5 as their shift count *)
  Definition LFIXc (R : bvmap 5 word) : Prop := LFIXcp R /\ getr R 30 = zw (shadow_of (S + 8)).

  (** the model's register facts the walks need (LRNGq's); HNE-2 A7: next past the input's pad, 4 <= next
      (InflateNoUnder.nu_next at the arm's entry; next only grows inside an arm) *)
  Definition RGA (w : iw) : Prop :=
    let r := w_r w in let c := w_c w in
    0 <= ir_next r /\ 0 <= ir_have r /\ ir_next r + ir_have r = NI /\ 0 <= ir_bits r < 64
    /\ 0 <= ir_hold r < 2 ^ ir_bits r /\ 0 <= ir_left r <= NO /\ 0 <= ir_put r <= NO
    /\ (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256).

  (** what the loop keeps of the arm's entry w0 *)
  Definition clkeep (w0 w : iw) : Prop :=
    ir_put (w_r w) = ir_put (w_r w0) /\ ir_out (w_r w) = ir_out (w_r w0) /\ ir_ret (w_r w) = ir_ret (w_r w0)
    /\ ir_in (w_r w) = ir_in (w_r w0) /\ w_c w = w_c w0 /\ same_blocksA (w_s w0) (w_s w).

  (** HNE-2 A7 (            ): a record inside an arm that keeps the entry's icall (clkeep) and has RGA is padded with
      next past the pad, as the entry is (InflArmN6a.NPA), for a fall-through into another arm's N-form statement *)
  Lemma NPA_keep : forall w0 w, InflArmN6a.NPA w0 -> clkeep w0 w -> RGA w -> InflArmN6a.NPA w.
  Proof using.
    intros [s0 c0 r0] [s c r] NP (_ & _ & _ & _ & Ec & _) (Rn & _). cbn [w_c] in Ec. subst c.
    exact (InflArmN6a.NPA_c s0 c0 r0 s r NP Rn).
  Qed.

  (** the loop's relation at its head icl_H.            1.4 (InflA_Cl1a..Cl5a): next is in frame 496 (LMEMA's) and
      t3; have in s11 and t2; hold s4, bits s3; left in frame 112; a5 = nlen + ndist, a7 = state->have, a6 = lencode,
      t0 = the mask, a4 = have's shadow address, s10 = ndist's, frame 504 = nlen's, a2 = nlen (the LENS call reads it) *)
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

  (** here known (icl_D): t4 = the entry's index, a3 = here.bits, t1 = bits (s3 and t2 / t3 are stale after a
      PULL; next is frame 496's) *)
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

  (** the leave end (arm_postA's ALeave, past the pc and the frame), over LMEMAN *)
  Definition leave_postA (w0 : iw) (M0 : word -> option byte) (w' : iw) (R' : bvmap 5 word)
             (M' : word -> option byte) : Prop :=
    loop_postA v w0 SLeave w' R' M' /\ MFRAMEA0 v (ir_put (w_r w0)) (ir_put (w_r w')) M0 M'.

  (** ** the model's pieces *)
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
