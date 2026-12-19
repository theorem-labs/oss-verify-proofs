(** * MgEq.MgSoundGz — S5's gz premises from GzM/MRel at [RH_mg] (       , 2026-11-03; S5 P5)

    MgRelH's premises on the gz calls, from the library's lemmas at MgSoundRH's record [RH_mg]:
    - [H_gzclose_mg]: gzio's [W_gzclose] (GzM/MRelH l.539): the read side's [R_gzclose_r] (MRelRA), the write side's
      [R_gzclose_w] (MRelWA);
    - [H_gzwrite_mg]: MRelWA's [R_gzwrite] (Ro RG, IOK, HF), [RKo] through [HF], and [MBo] from its own premise
      [MB_WRITE] (the message walk, an open obligation:        's                         item 3);
    - [STRERR_LEN_W]: GzStrerrorW's texts are at most 46 bytes.
    [RMiE_and]: two RMiE facts of one pair of actions give their conjunction (the reference is deterministic). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzModelsRS GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelO MRelRA MRelWA.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgRef MgSoundStmt MgSound MgSoundF MgSoundO MgSoundZ MgSoundRH MgRelH MgRelHo MgSoundMB MgSoundMW.
Import ListNotations.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.Exc.
Local Open Scope Z_scope.

Lemma STRERR_LEN_W : forall e, zlength (gm_strerrorW e) < 2 ^ 61.
Proof. intros e. pose proof (gm_strerrorW_len e) as H. unfold zlen, zlength in *. lia. Qed.

Lemma RMiE_and : forall nameok ne {A B} (R1 R2 : A -> B -> Prop) m1 m2,
  RMiE nameok ne R1 m1 m2 -> RMiE nameok ne R2 m1 m2 -> RMiE nameok ne (fun a b => R1 a b /\ R2 a b) m1 m2.
Proof.
  intros nameok ne A B R1 R2 m1 m2 H1 H2 s mo w rs tr a s' mo' w' HS Hp.
  destruct (H1 s mo w rs tr a s' mo' w' HS Hp) as (b & rs' & E & Hr & T & S).
  destruct (H2 s mo w rs tr a s' mo' w' HS Hp) as (b2 & rs2 & E2 & Hr2 & _ & _).
  rewrite E in E2. injection E2 as <- <-. exists b, rs'. auto.
Qed.

(** A fact of the plain run alone at the end of every [Pn ne] path joins an RMiE fact. *)
Lemma RMiE_plain : forall nameok ne {A B} (R : A -> B -> Prop) (P : A -> Prop) m1 m2,
  RMiE nameok ne R m1 m2 ->
  (forall s mo w tr a s' mo' w', wpathP (Pn ne) (m1 s) mo w tr (Ok (a, s')) mo' w' -> P a) ->
  RMiE nameok ne (fun a b => R a b /\ P a) m1 m2.
Proof.
  intros nameok ne A B R P m1 m2 H HP s mo w rs tr a s' mo' w' HS Hp.
  destruct (H s mo w rs tr a s' mo' w' HS Hp) as (b & rs' & E & Hr & T & S).
  exists b, rs'. split; [exact E|]. split; [split; [exact Hr| exact (HP s mo w tr a s' mo' w' Hp)]| split; assumption].
Qed.

Section Gz.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.
Hypothesis NAMEOK_OPEN : forall fs p fl, nameok fs -> nameok (open_fs fs p fl).
Hypothesis NAMEOK_SET : forall fs i d, nameok fs -> nameok (Fs.fs_set_ino_data fs i d).

Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation ops2 := (mrefops vsnprintf).

Variable RI : GISR -> MRIS -> Prop.
Hypothesis HI_init2 : RMiE nameok ne (Rsum RI eq) (gi_init2 ops1) (gi_init2 ops2).
Hypothesis HI_inflate : forall i1 i2 inb ao, RI i1 i2 ->
  RMiE nameok ne
    (fun r1 r2 => RI (iz_st r1) (iz_st r2) /\ iz_used r1 = iz_used r2 /\ iz_out r1 = iz_out r2 /\ iz_rc r1 = iz_rc r2
                  /\ iz_msg r1 = iz_msg r2 /\ 0 <= iz_used r1 <= zlen inb /\ zlen (iz_out r1) <= Z.max 0 ao)
    (gi_inflate ops1 i1 inb ao) (gi_inflate ops2 i2 inb ao).
Hypothesis HI_reset : forall i1 i2, RI i1 i2 -> RI (gi_reset ops1 i1) (gi_reset ops2 i2).
Hypothesis HI_end : forall i1 i2, RI i1 i2 -> RMiE nameok ne eq (gi_end ops1 i1) (gi_end ops2 i2).

Local Notation RH := (RH_mg vsnprintf nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
                        HI_init2 HI_inflate HI_reset HI_end).
Local Notation RGo := (RGo RDz RI).
Local Notation RG := (RG RDz RI).

Lemma H_gzclose_mg : forall f1 f2, RGo f1 f2 -> RKo f1 ->
  RMiE nameok ne (Ro RG) (gzclose ops1 gfuel f1) (gzclose ops2 gfuel f2).
Proof.
  intros f1 f2 H K. unfold gzclose. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K.
  - rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)). destruct (g_mode g1 =? GZ_READ).
    + eapply (RMiE_mono nameok ne); [eapply (R_gzclose_r RH); [exact H | exact K] | intros a b [Ha _]; exact Ha].
    + apply (R_gzclose_w RH); assumption.
  - apply (RMiE_ret nameok ne). split; [exact I | reflexivity].
Qed.

Lemma HF_RKo : forall (f f' : option (gzst gptr GDS GISR)), RKo f ->
  match f, f' with
  | Some g, Some g' => g_mode g' = g_mode g /\ (g_mode g = GZ_READ -> g' = g)
  | None, Some _ => False
  | _, None => True
  end -> RKo f'.
Proof.
  intros [g|] [g'|] K H; cbn in *; try exact I; try contradiction.
  destruct H as [Em Ei]. unfold RKm in *. intros Hm. rewrite Em in Hm. rewrite (Ei Hm). exact (K Hm).
Qed.

(** gzwrite: MRelWA's [R_gzwrite] and MgSoundMW's message fact ([MB_WRITE_U]). *)
Lemma H_gzwrite_mg : forall f1 f2 buf len, RGo f1 f2 -> IOKm f1 -> RKo f1 -> MBo f1 -> 0 <= len <= zlen buf ->
  RMiE nameok ne (fun r1 r2 => Ro RG r1 r2 /\ IOKm (fst r1) /\ RKo (fst r1) /\ MBo (fst r1))
       (gzwrite ops1 gfuel f1 buf len) (gzwrite ops2 gfuel f2 buf len).
Proof.
  intros f1 f2 buf len H HI HK HM Hl.
  eapply (RMiE_mono nameok ne);
    [apply (RMiE_plain nameok ne); [eapply (R_gzwrite RH); [exact H| exact HI| exact Hl]
                                   | intros s mo w tr r s' mo' w' Hp; exact (MB_WRITE_U vsnprintf gfuel ne f1 buf len s mo w tr r s' mo' w' HM Hp)]|].
  intros r1 r2 ((HR & HI' & HF) & HM'). split; [exact HR|]. split; [exact HI'|].
  split; [exact (HF_RKo f1 (fst r1) HK HF)| exact HM'].
Qed.

(** gzopen: MRelH's walk ([W_gzopen_k]) and MgSoundMB's message fact ([MB_OPEN_U]). *)
Lemma H_gzopen_mg : forall mode,
  RMiE nameok ne (fun f1 f2 => RGo f1 f2 /\ IOKm f1 /\ RKo f1 /\ MBo f1) (gzopen ops1 OUT_NAME mode) (gzopen ops2 OUT_NAME mode).
Proof.
  intros mode.
  eapply (RMiE_mono nameok ne);
    [apply (RMiE_plain nameok ne); [eapply (W_gzopen_k RH); vm_compute; reflexivity | apply (MB_OPEN_U vsnprintf ne mode)]|].
  (* zlib 1.4: gzopen's handle meets B0o (MgRelHo), which gives the kit's 1.4 IOK *)
  intros f1 f2 ((HG & HK & HA) & HM). split; [exact HG|]. split; [exact (B0o_IOKo f1 HA)|]. split; assumption.
Qed.

End Gz.
