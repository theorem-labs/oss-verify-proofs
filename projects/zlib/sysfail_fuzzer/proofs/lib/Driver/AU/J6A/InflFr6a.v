(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflCtx6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Fr.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v). Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_S v).
  Local Abbreviation P0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK).

  Lemma MFRAMEA_refl : forall p M, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.MFRAMEA v p p M M.
  Proof. intros p M. split; [lia|]. split; [intros x H; exact H | intros; reflexivity]. Qed.

  Lemma MFRAMEA_trans : forall p0 p1 p2 M1 M2 M3,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.MFRAMEA v p0 p1 M1 M2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.MFRAMEA v p1 p2 M2 M3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.MFRAMEA v p0 p2 M1 M3.
  Proof.
    intros p0 p1 p2 M1 M2 M3 (L1 & G1 & E1) (L2 & G2 & E2). split; [lia|]. split; [intros x H; exact (G2 x (G1 x H))|].
    intros x A B C D E F G H. rewrite (E2 x A B C D E F ltac:(lia) H). exact (E1 x A B C D E F ltac:(lia) H).
  Qed.

   
  Lemma MFRAMEA_w : forall p (M : word -> option byte) (a : Z) (bs : list byte),
    0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (forall x, a <= x < a + Z.of_nat (length bs) ->
       (FA <= x < sp) \/ (NF + 32 <= x < NF + 36) \/ (CS <= x < CSP) \/ (S <= x < S + 7176) \/ (ZP <= x < ZP + 112)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.MFRAMEA v p p M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) bs).
  Proof.
    intros p M a bs H0 H1 Hin. split; [lia|]. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x X1 X2 X3 X4 X5 X6 X7 X8. apply wbytes_inside; [lia | lia |].
    intros Hx. destruct (Hin _ Hx) as [H|[H|[H|[H|H]]]];
      [apply X1 | apply X2 | apply X3 | apply X5 | apply X6]; exact H.
  Qed.

   
  Definition MFRAMEAN (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 36) -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz CS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 112)
          -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1)
          -> M' x = M x).

  Lemma MFRAMEAN_of : forall p0 p1 M M', MFRAMEAN p0 p1 M M' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.MFRAMEA v p0 p1 M M'.
  Proof.
    intros p0 p1 M M' (Hp & HG & HE). split; [exact Hp|]. split; [exact HG|].
    intros x A B C' D E F G _. exact (HE x A B C' D E F G).
  Qed.
  Lemma MFRAMEAN_refl : forall p M, MFRAMEAN p p M M.
  Proof. intros p M. split; [lia|]. split; [intros x H; exact H | intros; reflexivity]. Qed.
  Lemma MFRAMEAN_trans : forall p0 p1 p2 M1 M2 M3,
    MFRAMEAN p0 p1 M1 M2 -> MFRAMEAN p1 p2 M2 M3 -> MFRAMEAN p0 p2 M1 M3.
  Proof.
    intros p0 p1 p2 M1 M2 M3 (L1 & G1 & E1) (L2 & G2 & E2). split; [lia|]. split; [intros x H; exact (G2 x (G1 x H))|].
    intros x A B C' D E F G. rewrite (E2 x A B C' D E F ltac:(lia)). exact (E1 x A B C' D E F ltac:(lia)).
  Qed.
  Lemma MFRAMEAN_w : forall p (M : word -> option byte) (a : Z) (bs : list byte),
    0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (forall x, a <= x < a + Z.of_nat (length bs) ->
       (FA <= x < sp) \/ (NF + 32 <= x < NF + 36) \/ (CS <= x < CSP) \/ (S <= x < S + 7176) \/ (ZP <= x < ZP + 112)) ->
    MFRAMEAN p p M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) bs).
  Proof.
    intros p M a bs H0 H1 Hin. split; [lia|]. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x X1 X2 X3 X4 X5 X6 X7. apply wbytes_inside; [lia | lia |].
    intros Hx. destruct (Hin _ Hx) as [H|[H|[H|[H|H]]]];
      [apply X1 | apply X2 | apply X3 | apply X5 | apply X6]; exact H.
  Qed.
   
  Lemma MFRAMEAN_out : forall p (M : word -> option byte) (bs : list byte),
    0 <= p -> P0 + p + Z.of_nat (length bs) <= 2 ^ 64 -> 0 <= P0 ->
    MFRAMEAN p (p + Z.of_nat (length bs)) M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + p)) bs).
  Proof.
    intros p M bs H0 H1 H2. split; [lia|]. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x _ _ _ _ _ _ X7. apply wbytes_inside; [lia | lia | lia].
  Qed.

  Definition res_frameN {A : Type} (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (M : word -> option byte) (res : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ares A) (M' : word -> option byte) : Prop :=
    match res with
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ARun _ w' | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ALeave w' | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ARet _ w' => MFRAMEAN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) M M'
    end.
  Lemma res_frameN_chain : forall {A : Type} w0 w1 M0 M1 (res : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ares A) M',
    res_frameN w1 M1 res M' -> MFRAMEAN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w1)) M0 M1 -> res_frameN w0 M0 res M'.
  Proof. intros A w0 w1 M0 M1 res M' H F. destruct res; cbn in *; exact (MFRAMEAN_trans _ _ _ _ _ _ F H). Qed.

  Lemma same_blocksA_refl : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.same_blocksA s s.
  Proof. intros s. split; [reflexivity | split; reflexivity]. Qed.
  Lemma same_blocksA_trans : forall s1 s2 s3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.same_blocksA s1 s2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.same_blocksA s2 s3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.same_blocksA s1 s3.
  Proof.
    intros s1 s2 s3 (A1 & B1 & C1) (A2 & B2 & C2). split; [congruence|]. split; [congruence|]. nia.
  Qed.
End Fr.

 
Definition iaU (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflCtx6.icv :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflCtx6.ICV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_sp v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_R0 v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ZP v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_S v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_I0 v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_P0 v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_WB v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_WN v)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_flush v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_TOT0 v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_fa v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_ff v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_opq v) 0.

Lemma LXA_U : forall v w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.LXA v w <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflCtx6.LX (iaU v) w.
Proof. intros v w. split; intros H; exact H. Qed.
End FXG.
