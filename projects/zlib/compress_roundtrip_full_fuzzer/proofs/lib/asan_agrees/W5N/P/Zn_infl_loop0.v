(* W5N (                  , N4 part 2: the header window 0). NEW. inflate's loop with the invariant LINV (PATG, or
   the header window 0's PATG0): Zg_infl_loop.inf_loop_spec's induction with dispatch_spec0, which takes PATG to the
   arms of arms_okg (Zg_infl_loop.dispatch_spec) and PATG0 to Zn_infl_a_head0's HEAD / BAD arms.
   [N6] (                  ) LINV's third case PATGz (a gzip header) goes to the header arms of harms_ok: FLAGS..HCRC
   and BAD, each from PATGz to LINV. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_loop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_arms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_infl_a_head0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateSafeS1 RefInflateSafeS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** [N6] the header modes' arm entries (rt292's jump table at        ) *)
Definition PC_FLAGS : Z := (symaddr (Symbols.Plain.s_inflate + 0x340)%Z).
Definition PC_TIME : Z := (symaddr (Symbols.Plain.s_inflate + 0x29c)%Z).
Definition PC_OS : Z := (symaddr (Symbols.Plain.s_inflate + 0x3ac)%Z).
Definition PC_EXLEN : Z := (symaddr (Symbols.Plain.s_inflate + 0x3b8)%Z).
Definition PC_EXTRA : Z := (symaddr (Symbols.Plain.s_inflate + 0xf6c)%Z).
Definition PC_NAME : Z := (symaddr (Symbols.Plain.s_inflate + 0x117c)%Z).
Definition PC_COMMENT : Z := (symaddr (Symbols.Plain.s_inflate + 0x1264)%Z).
Definition PC_HCRC : Z := (symaddr (Symbols.Plain.s_inflate + 0x1348)%Z).

Section DispZ.
Variable flush : Z.
Local Ltac disp_at := intros [s c r] H; cbn [w_s] in H; unfold dispatch, abind, gs; cbn [w_s]; rewrite H; reflexivity.
Lemma disp_FLAGS : forall w, is_mode (w_s w) = FLAGS -> dispatch ivar_ref flush w = arm_FLAGS w. Proof. disp_at. Qed.
Lemma disp_TIME : forall w, is_mode (w_s w) = TIME -> dispatch ivar_ref flush w = arm_TIME w. Proof. disp_at. Qed.
Lemma disp_OS : forall w, is_mode (w_s w) = OS -> dispatch ivar_ref flush w = arm_OS w. Proof. disp_at. Qed.
Lemma disp_EXLEN : forall w, is_mode (w_s w) = EXLEN -> dispatch ivar_ref flush w = arm_EXLEN w. Proof. disp_at. Qed.
Lemma disp_EXTRA : forall w, is_mode (w_s w) = EXTRA -> dispatch ivar_ref flush w = arm_EXTRA w. Proof. disp_at. Qed.
Lemma disp_NAME : forall w, is_mode (w_s w) = NAME -> dispatch ivar_ref flush w = arm_NAME w. Proof. disp_at. Qed.
Lemma disp_COMMENT : forall w, is_mode (w_s w) = COMMENT -> dispatch ivar_ref flush w = arm_COMMENT w. Proof. disp_at. Qed.
Lemma disp_HCRC : forall w, is_mode (w_s w) = HCRC -> dispatch ivar_ref flush w = arm_HCRC w. Proof. disp_at. Qed.
End DispZ.

(** [N6] the gzip header's arms, each from PATGz to LINV (BAD at PATGz: a header that failed) *)
Record harms_ok (flush : Z) : Prop := mkHArms {
  h_FLAGS : arm_stmtz flush FLAGS PC_FLAGS arm_FLAGS;
  h_TIME : arm_stmtz flush TIME PC_TIME arm_TIME;
  h_OS : arm_stmtz flush OS PC_OS arm_OS;
  h_EXLEN : arm_stmtz flush EXLEN PC_EXLEN arm_EXLEN;
  h_EXTRA : arm_stmtz flush EXTRA PC_EXTRA arm_EXTRA;
  h_NAME : arm_stmtz flush NAME PC_NAME arm_NAME;
  h_COMMENT : arm_stmtz flush COMMENT PC_COMMENT arm_COMMENT;
  h_HCRC : arm_stmtz flush HCRC PC_HCRC arm_HCRC;
  h_BAD : arm_stmtz flush BAD PC_BAD arm_BAD
}.

Lemma mode_cases_z : forall m, (FLAGS <= m <= HCRC) \/ m = BAD ->
  m = FLAGS \/ m = TIME \/ m = OS \/ m = EXLEN \/ m = EXTRA \/ m = NAME \/ m = COMMENT \/ m = HCRC \/ m = BAD.
Proof. intros m H. unfold FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, BAD in *. lia. Qed.

Local Ltac disp_case0 HARM HDISP EM :=
  rewrite (HDISP _ EM); rewrite EM;
  match goal with |- context [wz ?M] => first [unfold M] end;
  do 2 zs; if_true; do 6 zs;
  eapply HARM; [ eassumption | eapply ILOOP_intro; try reflexivity; eassumption | eassumption | eassumption | eassumption | eassumption | exact EM ].

Lemma dispatch_spec0 : forall flush, arms_okg flush -> harms_ok flush -> forall X w x8 ms,
  ix_flush X = flush -> ILOOP X w PC_DISPATCH x8 (wz (is_mode (w_s w))) ms -> ix_ok X -> WINV w -> ATY (w_s w) -> LINV X w ->
  evt psegs (fun ms' => IPOST X (dispatch ivar_ref flush w) ms' /\ LINV X (wof (dispatch ivar_ref flush w))) ms.
Proof.
  intros flush ARMS HARMS X w x8 ms EF HL XO HW HA [HP|[HP|HP]].
  - destruct ARMS as [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23].
    exact (dispatch_spec flush H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
                         X w x8 ms EF HL XO HW HA HP).
  - assert (EM : is_mode (w_s w) = HEAD \/ is_mode (w_s w) = BAD).
    { destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct P9 as [(M & _)|(M & _)]; [left| right]; exact M. }
    destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM).
    assert (MI : mem_inv psegs m) by (destruct HMEM as (_ & _ & _ & _ & _ & H & _); exact H).
    unfold PC_DISPATCH.
    destruct EM as [E|E].
    + disp_case0 (arm_HEAD0_ok flush) (disp_HEAD flush) E.
    + disp_case0 (arm_BAD0_ok flush) (disp_BAD flush) E.
  - (* [N6] a gzip header *)
    assert (EM : (FLAGS <= is_mode (w_s w) <= HCRC) \/ is_mode (w_s w) = BAD) by (destruct HP as (_ & _ & _ & P4 & _); exact P4).
    destruct HARMS as [G1 G2 G3 G4 G5 G6 G7 G8 G9].
    destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM).
    assert (MI : mem_inv psegs m) by (destruct HMEM as (_ & _ & _ & _ & _ & H & _); exact H).
    unfold PC_DISPATCH.
    destruct (mode_cases_z _ EM) as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]].
    + disp_case0 G1 (disp_FLAGS flush) E.
    + disp_case0 G2 (disp_TIME flush) E.
    + disp_case0 G3 (disp_OS flush) E.
    + disp_case0 G4 (disp_EXLEN flush) E.
    + disp_case0 G5 (disp_EXTRA flush) E.
    + disp_case0 G6 (disp_NAME flush) E.
    + disp_case0 G7 (disp_COMMENT flush) E.
    + disp_case0 G8 (disp_HCRC flush) E.
    + disp_case0 G9 (disp_BAD flush) E.
Qed.

Definition LPOST0 (X : ictx) (res : istop * iw) : machine_state -> Prop :=
  fun ms => (match fst res with SLeave => ILEAVE X (snd res) ms | SRet rc => IRET X rc (snd res) ms end)
            /\ WINV (snd res) /\ ATY (w_s (snd res)) /\ LINV X (snd res).

Lemma inf_loop_n0 : forall flush, arms_okg flush -> harms_ok flush -> forall (k : nat) n X w x8 ms, Z.to_nat n = k ->
  ix_flush X = flush -> ILOOP X w PC_DISPATCH x8 (wz (is_mode (w_s w))) ms -> ix_ok X -> WINV w -> ATY (w_s w) -> LINV X w -> PHI w < n ->
  evt psegs (LPOST0 X (iterZ n (lstep flush) (fun w => (SLeave, w)) w)) ms.
Proof.
  intros flush ARMS HARMS.
  induction k as [|k IH]; intros n X w x8 ms Ek EF HL XO HW HA HP HPHI.
  - exfalso. pose proof (PHI_nonneg w HW). lia.
  - rewrite iterZ_step by lia.
    eapply evt_cut; [exact (dispatch_spec0 flush ARMS HARMS X w x8 ms EF HL XO HW HA HP)|].
    intros ms' (HPOST & HPAT).
    destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW (Z.le_refl _)) as HS.
    pose proof (dispatch_aty ivar_ref flush (mkW s c r) HA) as HA'.
    unfold lstep. destruct (dispatch ivar_ref flush (mkW s c r)) as [[] w' | w' | rc w'] eqn:ED; cbn [POST ATYr wof IPOST] in *.
    + destruct HS as [HW' HLT]. destruct HPOST as (x8' & HL').
      apply (IH (n - 1) X w' x8' ms'); [lia| exact EF| exact HL'| exact XO| exact HW'| exact HA'| exact HPAT| lia].
    + apply evt_done. unfold LPOST0. cbn [fst snd]. repeat (split; [assumption|]). assumption.
    + destruct HS as [HW' _]. apply evt_done. unfold LPOST0. cbn [fst snd]. repeat (split; [assumption|]). assumption.
Qed.

Theorem inf_loop_of_arms0 : forall flush, arms_okg flush -> harms_ok flush -> forall X w x8 ms,
  ix_flush X = flush -> ILOOP X w PC_DISPATCH x8 (wz (is_mode (w_s w))) ms -> ix_ok X -> WINV w -> ATY (w_s w) -> LINV X w ->
  PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
  evt psegs (LPOST0 X (inf_loop ivar_ref flush w)) ms.
Proof.
  intros flush ARMS HARMS X w x8 ms EF HL XO HW HA HP HPHI. unfold inf_loop.
  exact (inf_loop_n0 flush ARMS HARMS _ _ X w x8 ms eq_refl EF HL XO HW HA HP HPHI).
Qed.
