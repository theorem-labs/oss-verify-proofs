(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* inflate() on ASan, G0 (g-residue,           ): MFRAMEA's algebra (the twins of J6BA/IbLib6a's ib_mframe_refl /
   _trans and IbA_Sto6a's ib_mframe_w), and the U projection of the walk context: iaU v is J6U's icv with the same
   numbers, so that J6U's model-only lemmas (LX_step0, len_facts_of_pinv, ...) apply to LXA and the arms' facts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Fr.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v).
  Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Lemma MFRAMEA_refl : forall p M, MFRAMEA v p p M M.
  Proof. intros p M. split; [lia|]. split; [intros x H; exact H | intros; reflexivity]. Qed.

  Lemma MFRAMEA_trans : forall p0 p1 p2 M1 M2 M3,
    MFRAMEA v p0 p1 M1 M2 -> MFRAMEA v p1 p2 M2 M3 -> MFRAMEA v p0 p2 M1 M3.
  Proof.
    intros p0 p1 p2 M1 M2 M3 (L1 & G1 & E1) (L2 & G2 & E2). split; [lia|]. split; [intros x H; exact (G2 x (G1 x H))|].
    intros x A B C D E F G H. rewrite (E2 x A B C D E F ltac:(lia) H). exact (E1 x A B C D E F ltac:(lia) H).
  Qed.

  (** a store inside the ranges MFRAMEA lets change (output excluded) *)
  Lemma MFRAMEA_w : forall p (M : word -> option byte) (a : Z) (bs : list byte),
    0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (forall x, a <= x < a + Z.of_nat (length bs) ->
       (FA <= x < sp) \/ (NF + 32 <= x < NF + 36) \/ (CS <= x < CSP) \/ (S <= x < S + 7176) \/ (ZP <= x < ZP + 112)) ->
    MFRAMEA v p p M (wbytes M (zw a) bs).
  Proof.
    intros p M a bs H0 H1 Hin. split; [lia|]. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x X1 X2 X3 X4 X5 X6 X7 X8. apply wbytes_inside; [lia | lia |].
    intros Hx. destruct (Hin _ Hx) as [H|[H|[H|[H|H]]]];
      [apply X1 | apply X2 | apply X3 | apply X5 | apply X6]; exact H.
  Qed.

  (** MFRAMEA without the runtime's scratch ranges (       's MFRAMEA0, word for word): an arm's own stores *)
  Definition MFRAMEAN (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 36) -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 112)
          -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1)
          -> M' x = M x).

  Lemma MFRAMEAN_of : forall p0 p1 M M', MFRAMEAN p0 p1 M M' -> MFRAMEA v p0 p1 M M'.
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
    MFRAMEAN p p M (wbytes M (zw a) bs).
  Proof.
    intros p M a bs H0 H1 Hin. split; [lia|]. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x X1 X2 X3 X4 X5 X6 X7. apply wbytes_inside; [lia | lia |].
    intros Hx. destruct (Hin _ Hx) as [H|[H|[H|[H|H]]]];
      [apply X1 | apply X2 | apply X3 | apply X5 | apply X6]; exact H.
  Qed.
  (** an output byte at put *)
  Lemma MFRAMEAN_out : forall p (M : word -> option byte) (bs : list byte),
    0 <= p -> P0 + p + Z.of_nat (length bs) <= 2 ^ 64 -> 0 <= P0 ->
    MFRAMEAN p (p + Z.of_nat (length bs)) M (wbytes M (zw (P0 + p)) bs).
  Proof.
    intros p M bs H0 H1 H2. split; [lia|]. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x _ _ _ _ _ _ X7. apply wbytes_inside; [lia | lia | lia].
  Qed.

  Definition res_frameN {A : Type} (w : iw) (M : word -> option byte) (res : ares A) (M' : word -> option byte) : Prop :=
    match res with
    | ARun _ w' | ALeave w' | ARet _ w' => MFRAMEAN (ir_put (w_r w)) (ir_put (w_r w')) M M'
    end.
  Lemma res_frameN_chain : forall {A : Type} w0 w1 M0 M1 (res : ares A) M',
    res_frameN w1 M1 res M' -> MFRAMEAN (ir_put (w_r w0)) (ir_put (w_r w1)) M0 M1 -> res_frameN w0 M0 res M'.
  Proof. intros A w0 w1 M0 M1 res M' H F. destruct res; cbn in *; exact (MFRAMEAN_trans _ _ _ _ _ _ F H). Qed.

  Lemma same_blocksA_refl : forall s, same_blocksA s s.
  Proof. intros s. split; [reflexivity | split; reflexivity]. Qed.
  Lemma same_blocksA_trans : forall s1 s2 s3, same_blocksA s1 s2 -> same_blocksA s2 s3 -> same_blocksA s1 s3.
  Proof.
    intros s1 s2 s3 (A1 & B1 & C1) (A2 & B2 & C2). split; [congruence|]. split; [congruence|]. nia.
  Qed.
End Fr.

(** the U projection *)
Definition iaU (v : icvA) : InflCtx6.icv :=
  InflCtx6.ICV (ca_sp v) (ca_R0 v) (ca_ZP v) (ca_S v) (ca_I0 v) (ca_P0 v) (ca_WB v) (ca_NI v) (ca_NO v) (ca_WN v)
               (ca_flush v) (ca_TOT0 v) (ca_fa v) (ca_ff v) (ca_opq v) 0.

Lemma LXA_U : forall v w, LXA v w <-> InflCtx6.LX (iaU v) w.
Proof. intros v w. split; intros H; exact H. Qed.
End FXG.
