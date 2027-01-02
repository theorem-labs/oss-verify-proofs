(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , edition 3: +           's 1.4 LFIXA7 / ENTRYA_L7 (t2 not reloaded on CODELENS's DISTS-built path), the N-form arm_stmtA_LN, and the L7 form arm_stmtA_L7 with its lift to arm_stmtA_L; nothing existing changed *)
(*                    the      tree's InflA_LenWa.v (md5                                 ) adjusted to the kind-(i) InflCtx6a (1.4 registers in LFIXA, ENTRYA's frame-504 cell) *)
(* ASan inflate() G5 (g-residue,           ;        's        question (a)): the statement LEN_'s arm is proved from.
   CODELENS falls into LEN_'s entry (+0x2ef8) after inflate_table(DISTS) returns, with ra and s11 not at the dispatch's
   values. Both are dead at LEN_ and LEN (                    no path from +0x2ef8 / +0x2f10 reads them before the
   dispatch head re-sets s11 = -3 and ra = t6 >> 3, or a leave path sets s11 from frame 296). t3 / t4 / t6 stay: t3 is
   read at +0x4480 and t4 by the leave block (+0x4d24, on a leave path); CODELENS's built path reloads all three.
   So ENTRYA_L is ENTRYA without ra / s11, and arm_stmtA_L m gives arm_stmtA m by weakening. The post adds the arm's
   frame without the runtime's scratch ranges (InflFr6a.res_frameN, MFRAMEAN =        's MFRAMEA0): the LEN group
   stores only into the frame, the state, the z_stream and the output. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.   (*                    arm_stmtA_LN *)
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section W.
  Variable v : icvA.
  Local Abbreviation S := (ca_S v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** an arm entered by a fall-through that leaves ra / s11 dead: ENTRYA without LREGA_arm's two dispatch values *)
  Definition ENTRYA_L (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMA v w M /\ LXA v w /\ LFIXA v R /\ LVARSA v w R /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).

  Lemma ENTRYA_L_of : forall w R M, ENTRYA v w R M -> ENTRYA_L w R M.
  Proof.
    intros w R M (HM & HX & (HF & HV & _) & C504 & _). split; [exact HM|]. split; [exact HX|].
    split; [exact HF|]. split; [exact HV | exact C504].
  Qed.
  (*                      , zlib 1.4: CODELENS's DISTS-built path (+0x2df4 .. +0x2e38) falls into LEN_'s entry
     (+0x2e3c) with t2 not reloaded (it reloads t5, ra, a0, t4, t3, t6 and s10). LEN_ and LEN read t2 only after
     writing it (the fast path reloads it from frame 480 after inflate_fast, +0x2f38; the slow path sets it to the
     BITS mask, +0x3044). ENTRYA_L7 is ENTRYA_L without t2 (LFIXA7 = LFIXA without its t2 conjunct). *)
  Definition LFIXA7 (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (ca_CSP v) /\ getr R 8 = zw (ca_sp v) /\ getr R 9 = zw FA /\ getr R 18 = zw (ca_ZP v)
    /\ getr R 21 = zw SHB /\ getr R 25 = zw (ca_NF v) /\ getr R 24 = zw (shadow_of (ca_NF v))
    /\ getr R 1 = zw (S + 8) /\ getr R 30 = zw (shadow_of (S + 8))
    /\ getr R 31 = zw (S + 108) /\ getr R 28 = zw (S + 28)
    /\ getr R 3 = getr (ca_R0 v) 3 /\ getr R 4 = getr (ca_R0 v) 4 /\ getr R 10 = zw (ca_FK v).
  Definition ENTRYA_L7 (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMA v w M /\ LXA v w /\ LFIXA7 R /\ LVARSA v w R /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).

  Lemma LFIXA7_of : forall R, LFIXA v R -> LFIXA7 R.
  Proof.
    intros R (A2 & A8 & A9 & A18 & A25 & A23 & A20 & A1 & A30 & A31 & A28 & A7 & A3 & A4 & A10).
    repeat split; assumption.
  Qed.

  Lemma ENTRYA_L7_of : forall w R M, ENTRYA_L w R M -> ENTRYA_L7 w R M.
  Proof.
    intros w R M (HM & HX & HF & HV & C504). split; [exact HM|]. split; [exact HX|].
    split; [exact (LFIXA7_of R HF)|]. split; [exact HV | exact C504].
  Qed.
End W.

Section Stmts.
  Definition arm_stmtA_L (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA_L v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
        /\ res_frameN v w M (dispatch ivar_16 (ca_flush v) w) M'.

  Lemma arm_stmtA_of_L : forall m, arm_stmtA_L m -> arm_stmtA m.
  Proof.
    intros m H v RNG w R M C FP Hm HE Hp.
    destruct (H v RNG w R M C FP Hm (ENTRYA_L_of v w R M HE) Hp) as (R' & M' & pc' & MS & P & _).
    exists R', M', pc'. split; [exact MS | exact P].
  Qed.
  (** HNE-2 A7's N-form (            ), over the driver world's InflArmN6a (NPA = 0 <= next) *)
  Definition arm_stmtA_LN (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      InflArmN6a.NPA w ->
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA_L v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
        /\ res_frameN v w M (dispatch ivar_16 (ca_flush v) w) M'.

  Lemma arm_stmtAN_of_LN : forall m, arm_stmtA_LN m -> InflArmN6a.arm_stmtAN m.
  Proof.
    intros m H v RNG w R M NUw C FP Hm HE Hp.
    destruct (H v RNG w R M NUw C FP Hm (ENTRYA_L_of v w R M HE) Hp) as (R' & M' & pc' & MS & P & _).
    exists R', M', pc'. split; [exact MS | exact P].
  Qed.

  (**                      , zlib 1.4: LEN_'s arm from ENTRYA_L7 (CODELENS's DISTS-built path does not reload t2);
      it gives the L-form (ENTRYA_L gives ENTRYA_L7) *)
  Definition arm_stmtA_L7 (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA_L7 v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
        /\ res_frameN v w M (dispatch ivar_16 (ca_flush v) w) M'.

  Lemma arm_stmtA_L_of_L7 : forall m, arm_stmtA_L7 m -> arm_stmtA_L m.
  Proof.
    intros m H v RNG w R M C FP Hm HE Hp. exact (H v RNG w R M C FP Hm (ENTRYA_L7_of v w R M HE) Hp).
  Qed.
End Stmts.
End FXG.
