(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_glue_defs R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzClose GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB I_alloca GzOpenBW GzOpenB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA GzPotA GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessPreP HarnessLoopP HarnessAfterP HarnessEpiP HarnessKitB HarnessTplP HarnessModeB HarnessWalkW HarnessGoEntry.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The word form's image-free facts about [upto_nul] and the mode cell, restated (this file does not import the word
    form's projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzAH/HarnessGoW.v). *)
Lemma upto_nul_prefixF : forall l, In 0 l -> exists suf, l = upto_nul l ++ 0 :: suf.
Proof.
  induction l as [|b l IH]; intros H; [contradiction|]. cbn [upto_nul].
  destruct (Z.eqb_spec b 0) as [->|Hb].
  - exists l. reflexivity.
  - destruct H as [H|H]; [congruence|]. destruct (IH H) as [suf E]. exists suf. cbn. f_equal. exact E.
Qed.

Lemma upto_nul_rangeF : forall l, Forall (fun c => 0 <= c < 256) l -> Forall (fun c => 0 < c < 256) (upto_nul l).
Proof.
  induction l as [|b l IH]; intros H; cbn [upto_nul]; [constructor|].
  inversion H; subst. destruct (Z.eqb_spec b 0); [constructor|]. constructor; [lia| apply IH; assumption].
Qed.

Lemma mode_cell_factsF : forall d, Forall (fun x => 0 <= x < 256) d ->
  let mc := vla_bytes (fst (dec_mode d)) [] in
  In 0 mc /\ Forall (fun x => 0 <= x < 256) mc /\ zlen mc = msz_of d.
Proof.
  intros d DR mc. subst mc. rewrite mode_cell_of.
  pose proof (msz_range d DR) as MR.
  rewrite (vla_bytes_zero (msz_of d) (rest_of d)) by lia.
  pose proof (Forall_rest _ d DR) as DRr.
  split; [apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
  split.
  - apply Forall_app. split.
    { pose proof (firstn_skipn (Z.to_nat (kcp (zlen (rest_of d)) (msz_of d))) (rest_of d)) as ES.
      rewrite <- ES in DRr. apply Forall_app in DRr. exact (proj1 DRr). }
    apply Forall_app. split; [apply Forall_forall; intros x Hx; apply repeat_spec in Hx; lia | repeat constructor; lia].
  - unfold zlen, kcp. rewrite !length_app, length_firstn, repeat_length. cbn [length].
    destruct (Z.ltb_spec (Z.of_nat (length (rest_of d))) (msz_of d)); lia.
Qed.

Section GoF.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variables (pc_of stack_of : gz_fn -> Z).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** The open handle's potential (HarnessDefsP's [hpot]): none before gzopen, none for its fresh handle. *)
Variable hpot : option G -> Z.
Hypothesis HPOTN : hpot None = 0.
Hypothesis HPOT_FRESH : forall f : option G, pot_fresh f -> hpot f = 0.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis LV_OPEN : (lv_of FGzopen <= 2)%nat.
(** gzopen by its forced statement (GzBS/PGz_openB2's gzopen_okA), at its entry address. *)
Hypothesis GZOPENF : gzopen_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  client cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis PC_OPEN : pc_of FGzopen = HW_GZOPEN.

Local Notation hworldA_j :=
  (hworldA_j addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation hgoA :=
  (hgoA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation goretA :=
  (goretA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).

(** HarnessWalkF's [GO_STEPF]. *)
Lemma go_stepF : forall (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (rsav : list word) (sp1 f Data : Z) (d mc : list Z) (s : St) (cf : config),
  nth 12 rsav (wz 0) = wz harness_ret_A -> fp_stop usp (bv_unsigned (nth 11 rsav (wz 0))) ->
  hgoA c s0st m00 Σ0 lo usp gp tp rsav sp1 f Data d mc s cf ->
  implMA bsegs node nstep obsF (gzopen gops GZIO_NAME (upto_nul mc)) s
    (goretA c s0st m00 Σ0 lo usp gp tp rsav sp1 f Data d) cf.
Proof.
  intros until cf. intros ERA FPS.
  intros (EMC & DR & vsh & m & Σ & j8 & j72 & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s8 & s10 & s11 & t3 & t4 & t5
          & t6 & F & fc & HW & LV0 & MCB & MCA & (gg & SSP) & FRM & HA).
  destruct (go_entryF addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push
              RT AF cr_of hpot c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ j8 j72 Data d ERA FPS HW)
    as (HS0 & CHAIN & SLK).
  pose proof HW as HW'. unfold hworldA_j, hworldA_c in HW'.
  destruct HW' as (E0 & A0w & FRw & EN & GZFw & MOKw & APIw & HC & DATA & DRNG & ACCw & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & Fa & Fb & Fc & Fd & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & VOK & C0 & _).
  destruct HC as ((j0 & j16 & j1 & FRC) & (vb & HV & VB) & (jb & H2) & H3 & H4 & HD & NM & SHC & (jv & H8)
                  & (jw & H9w) & (je & H9) & (ve & ENO)).
  pose proof Hpush as (P1 & P2 & _ & _ & _ & _ & P_own & _).
  pose proof (af_sp0_win RT AF Σ m AR) as SPW.
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (EUS : bv_unsigned (wz (sp1 + -96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EU0 : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  (* the mode: the cell's bytes up to its first NUL *)
  pose proof (mode_cell_factsF d DR) as (IN0 & MR & ML). rewrite <- EMC in IN0, MR, ML.
  destruct (upto_nul_prefixF mc IN0) as (suf & ESUF).
  assert (MODE : cstr bsegs m (sp1 - 64) (upto_nul mc)).
  { split; [| exact (upto_nul_rangeF mc MR)].
    rewrite ESUF in MCB. unfold gz_bytes in MCB |- *. rewrite map_app in MCB |- *. cbn [map] in MCB |- *.
    replace (map (Z_to_bv 8) (upto_nul mc) ++ Z_to_bv 8 0 :: map (Z_to_bv 8) suf)
      with ((map (Z_to_bv 8) (upto_nul mc) ++ [Z_to_bv 8 0]) ++ map (Z_to_bv 8) suf) in MCB
      by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app in MCB. exact (proj1 MCB). }
  assert (ZML : zlen (upto_nul mc) + 1 <= msz_of d).
  { pose proof (f_equal (@length Z) ESUF) as EL. rewrite length_app in EL. cbn [length] in EL.
    rewrite <- ML. unfold zlen. lia. }
  pose proof (msz_range d DR) as MSR.
  pose proof (GZOPENF GZIO_NAME (upto_nul mc) (f + 32) (sp1 - 64) f 2%nat ltac:(reflexivity) ltac:(lia)) as HCO.
  unfold call_contract_Ae in HCO.
  eapply (implMA_mono bsegs node nstep obsF).
  { apply (HCO (wz HW_RA_GO) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) (wz (sp1 + -64))
             a2 a3 a4 a5 a6 a7 (wz (msz_of d - 1)) (wz (f ≫ 3 + 2147450880)) (wz Data) (wz (zlen (rest_of d)))
             (wz (sp1 + -64)) (wz (msz_of d)) s8 (wz (dp_of Data d)) s10 s11 t3 t4 t5 t6 F fc m
             (cl_push c (f, 2%nat)) s lo Σ (fun _ => True) cf).
    - exact EN.
    - split; [reflexivity|]. split; [reflexivity|].
      split.
      { split; [| unfold GZIO_NAME; repeat constructor; lia].
        pose proof (rw_cells_bytes m _ _ NM) as RB. cbn [cells_bytes cbytes] in RB. rewrite app_nil_r in RB.
        exact RB. }
      split.
      { apply (L_csub _ s _ f (fs_size 2 - 8)); [exact (P_own c f 2%nat s _) | lia | lia |].
        change (fs_size 2) with 256. lia. }
      split; [rewrite P2; left; reflexivity|]. split; [lia|]. split; [change (fs_size 2) with 256; lia|].
      split; [Z.div_mod_to_equations; lia|].
      split; [exact SLK|].
      split; [exact MODE|]. split; [rewrite EUS; lia|].
      split; [exists ve; exact ENO | exists gg; exact SSP].
    - rewrite EUS, EU0. exact HS0.
    - rewrite EUS, EU0. exact CHAIN.
    - constructor; [| constructor; [| constructor]].
      + intros _. split.
        * change (zlen GZIO_NAME + 1) with 12. exact (hwp_sh_tpl m f Fb ltac:(lia) SHC).
        * right; left. exists f, 2%nat. split; [rewrite FRS; left; reflexivity|].
          change (zlen GZIO_NAME + 1) with 12. change (fs_size 2) with 256. lia.
      + intros _. split.
        * apply (acc_sub bsegs m (sp1 - 64) (msz_of d)); [exact MCA | lia | lia].
        * right; right; left. rewrite SP0. unfold STACK_WIN, USTACK_TOP in *. lia.
    - rewrite EUS. pose proof (STKB FGzopen). unfold FUZZ_STACK_GZ in *. lia.
    - rewrite EUS. Z.div_mod_to_equations. lia.
    - exact FRM.
    - exact fdfs_only_true.
    - exact mat_stable_true.
    - exact AR.
    - split; [rewrite EUS; replace (sp1 + -96) with (sp1 - 96) in STK by lia; exact STK|].
      split; [rewrite SP0; exact LOW|]. split; [rewrite EUS; unfold RT_STACK; lia|].
      split; [rewrite EUS; unfold USTACK_TOP; lia|]. rewrite EUS. Z.div_mod_to_equations. lia.
    - rewrite EUS, (hw_ceil RT Σ0 Σ sp1 vsh VSH VOK ltac:(lia) ltac:(Z.div_mod_to_equations; lia)). lia.
    - rewrite FRS. cbn [length]. pose proof CRED as (CP & _). destruct (CP FGzopen) as (FK & _).
      unfold FUZZ_FK_GZ in *. lia.
    - pose proof CRED as (CP & CS). pose proof (CS FGzopen FGzopen FGzopen FGzopen) as C4.
      destruct (CP FGzopen) as (_ & CN). cbn [map fold_right] in CR. rewrite HPOTN in CR.
      unfold HARNESS_FRAME_CR, FUZZ_CR_GZ in *. lia.
    - pose proof LV_OPEN. unfold FUZZ_LIVE_GZ in B4. lia.
    - rewrite PC_OPEN. exact HA. }
  intros r s' cf' (Σ' & HA' & FRS' & CR' & SP0' & VS' & LV' & _).
  destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms1 & (POST & RA1) & HA1). clear HA'.
  destruct POST as (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & F1 & fc1
                    & m1 & -> & FRM1 & ENV1 & FR1 & _
                    & ((file & GZF1 & A0) & OPEN1 & MOK1 & API1 & (ve1 & ENO1) & SZ1 & PF1)).
  cbn [ms_mem] in RA1. subst a0a.
  replace (ret_pc (wz HW_RA_GO)) with (wz HW_RA_GO) in HA1 by (symmetry; apply ret_pc_even; unfold HW_RA_GO; lia).
  exists vsh, m1, Σ', j8, j72, file, (wz HW_RA_GO), t0a, t1a, t2a, a1a, a2a, a3a, a4a, a5a, a6a, a7a,
    (wz (msz_of d - 1)), (wz Data), (wz (sp1 + -64)), (wz (msz_of d)), s8, s10, s11, t3a, t4a, t5a, t6a, F1, fc1.
  split; [| split; [exact FRM1 | split; [exact OPEN1 | exact HA1]]].
  apply (go_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
           cr_of hpot HPOTN Hlaws CLAWS Hpush lv_of LV_OPEN c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ j8 j72
           (dp_of Data d) (rest_of d) s' m1 Σ' r file HW LV0 ENV1 FR1 (ex_intro _ ve1 ENO1) RA1 FRS' CR' SP0' VS' LV'
           GZF1 MOK1 API1 (HPOT_FRESH r PF1) SZ1).
Qed.

End GoF.
