(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, mechanical part: ivar_ref -> ivar_16 (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1BdA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): BAD and DONE (              ,                ), on r12's
   loop_postA (LMEMANS: frame 296 keeps the entry's ret while the model's ret is the arm's).
   - ibd_lv: BAD (+0x4bf8): next_out's shadow (frame 368), to inf_leave (+0x4c04); s11 is the dispatch's
     Z_DATA_ERROR;
   - idn_lv: DONE (+0x4ad8): s11 := 1 (Z_STREAM_END), next_out's shadow, to inf_leave;
   - arm_BAD_simA : arm_stmtA BAD, arm_DONE_simA : arm_stmtA DONE, and their T-forms. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1.
(* pc-inflate             InflA_ClR11a dropped from the imports (this text uses none of its names; its CODELENS chain
   is being ported to zlib 1.4 by           ) *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.

Definition ibd_A : Z := (addr! (AddrA.f_inflate + 0x4b50)).
Definition idn_A : Z := (addr! (AddrA.f_inflate + 0x4a1c)).
Definition ibdL_C : cfg := CFG [] [] [] [pca_leave] [].

Section Lv.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24; rewrite shadow_of_div in R24; unfold SHB in R24;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma ibd_lv :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ibd_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof using All.
    pre. unfold ibd_A, pca_leave.
    symexF s6a_segs ibdL_C 11%nat [false] [RVal (EVar 33%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880)] [(32%nat, 2^59); (33%nat, 2^48)]
      NoRegions [FA; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4b50))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BDLV" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BDLV" T end; fail]|].
    fr_done Hfr.
  Qed.

  Lemma idn_lv :
    exists R', mstepsF s6a_segs RNG (mkst R (zw idn_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 23 = zw 1 /\ (forall q, reg_in q [11; 23]%bv = false -> getr R' q = getr R q).
  Proof using All.
    pre. unfold idn_A, pca_leave.
    symexF s6a_segs ibdL_C 12%nat [true] [RVal (EVar 33%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880)] [(32%nat, 2^59); (33%nat, 2^48)]
      NoRegions [FA; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4a1c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DNLV" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DNLV" T end; fail]|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Lv.

Lemma disp_BAD : forall flush w, is_mode (w_s w) = BAD -> dispatch ivar_16 flush w = arm_BAD w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.
Lemma disp_DONE : forall flush w, is_mode (w_s w) = DONE -> dispatch ivar_16 flush w = arm_DONE w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.
Lemma ibd_A_eq : pca_arm BAD = ibd_A. Proof. reflexivity. Qed.
Lemma idn_A_eq : pca_arm DONE = idn_A. Proof. reflexivity. Qed.
Lemma arm_BAD_run : forall s c r, arm_BAD (mkW s c r) = ALeave (mkW s c (irset_ret r Z_DATA_ERROR)).
Proof. intros s c r. reflexivity. Qed.
Lemma arm_DONE_run : forall s c r, arm_DONE (mkW s c r) = ALeave (mkW s c (irset_ret r Z_STREAM_END)).
Proof. intros s c r. reflexivity. Qed.

(** LXA with another return code in range *)
Lemma LXA_ret : forall v s c r rc, LXA v (mkW s c r) -> - 2 ^ 31 <= rc < 2 ^ 31 -> LXA v (mkW s c (irset_ret r rc)).
Proof.
  intros v s c r rc HX Hrc.
  destruct HX as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
  exact (conj X1 (conj X2 (conj X3 (conj X4 (conj X5 (conj Hrc (conj X7 (conj X8 (conj X9 X10))))))))).
Qed.

(** the leave with the model's ret set to rc, s11 = rc, frame 296 the entry's (r12's LMEMANS) *)
Lemma arm_leave_rc : forall (v : icvA) (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs)
                            (R R1 : bvmap 5 word) (M : word -> option byte) (rc : Z),
  ictxA v -> ENTRYA v (mkW s c r) R M -> - 2 ^ 31 <= rc < 2 ^ 31 ->
  getr R1 23 = zw rc -> (forall q, reg_in q [11; 23]%bv = false -> getr R1 q = getr R q) ->
  arm_postA v (mkW s c r) M (ALeave (mkW s c (irset_ret r rc))) R1 M pca_leave.
Proof.
  intros v RNG s c r R R1 M rc C HE Hrc G27 FR1.
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504 & _).
  pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
  pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
  cbn [arm_postA]. split; [reflexivity|].
  split; [| cbn [w_r ir_put irset_ret]; apply mfA_refl].
  unfold loop_postA.
  split; [unfold LMEMANS; exists (ir_next r), (ir_ret r); cbn [wset_r w_r]; destruct r; exact HM|].
  split; [exact (LXA_ret v s c r rc HX Hrc)|].
  split; [apply sbA_refl|].
  unfold LREGA_leave.
  split; [apply LFIXLA_of; unfold LFIXA; iaA_keepr; repeat split; assumption|].
  split; [unfold LVARSA; cbv zeta; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_ret]; iaA_keepr;
          repeat split; assumption|].
  cbn [w_r ir_ret irset_ret]. exact G27.
Qed.

Theorem arm_BAD_simA : arm_stmtA BAD.
Proof.
  unfold arm_stmtA. intros v RNG w R M C FP Hm HE PI.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_BAD (ca_flush v) (mkW s c r) Hm), arm_BAD_run.
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504 & _).
  pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                              & HI0 & I47 & HNI & AmI).
  pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
  pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
  pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
  rewrite ShadowSym.shadow_of_div in C368. unfold SHB in C368.
  pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
  destruct (ibd_lv M R _ _ RNG F9 F25 HFA HZ HZa AmZ Zz C368 FpF FpZs) as (R1 & MS1 & FR1).
  exists R1, M, pca_leave. split; [rewrite ibd_A_eq; exact MS1|].
  apply (arm_leave_rc v RNG s c r R R1 M Z_DATA_ERROR C HE ltac:(unfold Z_DATA_ERROR; lia)
           ltac:(iaA_keepr; exact H27)
           ltac:(intros q Hq; apply FR1; eapply reg_in_sub; [| exact Hq]; reflexivity)).
Qed.

Theorem arm_BAD_simAT : arm_stmtAT BAD.
Proof. exact (arm_stmtAT_of BAD arm_BAD_simA). Qed.

Theorem arm_DONE_simA : arm_stmtA DONE.
Proof.
  unfold arm_stmtA. intros v RNG w R M C FP Hm HE PI.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_DONE (ca_flush v) (mkW s c r) Hm), arm_DONE_run.
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504 & _).
  pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                              & HI0 & I47 & HNI & AmI).
  pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
  pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
  pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
  rewrite ShadowSym.shadow_of_div in C368. unfold SHB in C368.
  pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
  destruct (idn_lv M R _ _ RNG F9 F25 HFA HZ HZa AmZ Zz C368 FpF FpZs) as (R1 & MS1 & G27 & FR1).
  exists R1, M, pca_leave. split; [rewrite idn_A_eq; exact MS1|].
  exact (arm_leave_rc v RNG s c r R R1 M Z_STREAM_END C HE ltac:(unfold Z_STREAM_END; lia) G27 FR1).
Qed.

Theorem arm_DONE_simAT : arm_stmtAT DONE.
Proof. exact (arm_stmtAT_of DONE arm_DONE_simA). Qed.
End FXG.
