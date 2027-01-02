(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (                  , the UBSan bridge, my gzip-header family). NEW:        's W5N/P/Zn_infl_loop0.v
   (md5                                 ) on the 1.3.1 UBSan round-trip image (ZL2W/RtImageU): inflate's loop with the
   invariant LINV (PATG, the header window 0's PATG0, a gzip header's PATGz). The PATG case is W5W's
   Zg_infl_loop.dispatch_spec (arms_okg), PATG0 goes to Zn_infl_a_head0's HEAD / BAD arms, PATGz to the header arms of
   harms_ok (FLAGS..HCRC and BAD, each from PATGz to LINV). The U dispatch (       : lw mode, ld -16180, add, li 30,
   bgeu; sll, ld table, add, lw, add, li s10 -3, jr) is the dict tree's U walk (do 5 zs; br_true; do 7 zs). The U
   loop entry ILOOP has no mode register (U reloads the mode at the dispatch): ILOOP X w PC_DISPATCH x26 x12. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_head0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateSafeS1 ubsan_halts.Z.RefInflateSafeS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** [N6] the header modes' arm entries (U's jump table at        ,            ) *)
Definition PC_FLAGS : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x3e0)%Z).
Definition PC_TIME : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x354)%Z).
Definition PC_OS : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x448)%Z).
Definition PC_EXLEN : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x454)%Z).
Definition PC_EXTRA : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x14ac)%Z).
Definition PC_NAME : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1798)%Z).
Definition PC_COMMENT : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x18ac)%Z).
Definition PC_HCRC : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x19a0)%Z).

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
Lemma disp_HEAD0 : forall w, is_mode (w_s w) = HEAD -> dispatch ivar_ref flush w = arm_HEAD ivar_ref w. Proof. disp_at. Qed.
Lemma disp_BAD0 : forall w, is_mode (w_s w) = BAD -> dispatch ivar_ref flush w = arm_BAD w. Proof. disp_at. Qed.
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

(* the U dispatch walk (the dict tree's Zg_infl_loop.disp_case): lw mode reads the state's mode cell (GA) *)
Local Ltac disp_case0 HARM HDISP EM M GA HMEM :=
  rewrite (HDISP _ EM); rewrite EM in GA; unfold M in GA;
  do 5 zs; br_true; do 7 zs;
  eapply HARM; [ eassumption | eapply ILOOP_intro; try reflexivity; exact HMEM | eassumption | eassumption | eassumption | eassumption | exact EM ].

Lemma dispatch_spec0 : forall flush, arms_okg flush -> harms_ok flush -> forall X w x26 x12 ms,
  ix_flush X = flush -> ILOOP X w PC_DISPATCH x26 x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> LINV X w ->
  evt usegs (fun ms' => IPOST X (dispatch ivar_ref flush w) ms' /\ LINV X (wof (dispatch ivar_ref flush w))) ms.
Proof.
  intros flush ARMS HARMS X w x26 x12 ms EF HL XO HW HA [HP|[HP|HP]].
  - destruct ARMS as [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23].
    exact (dispatch_spec flush H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
                         X w x26 x12 ms EF HL XO HW HA HP).
  - assert (EM : is_mode (w_s w) = HEAD \/ is_mode (w_s w) = BAD).
    { destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct P9 as [(M & _)|(M & _)]; [left| right]; exact M. }
    destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM).
    pose proof HMEM as ((j0 & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM.
    ix_open XO. open_IST ST. open_isA GA.
    unfold PC_DISPATCH.
    destruct EM as [E|E].
    + disp_case0 (arm_HEAD0_ok flush) (disp_HEAD0 flush) E HEAD GA HMEM.
    + disp_case0 (arm_BAD0_ok flush) (disp_BAD0 flush) E BAD GA HMEM.
  - (* [N6] a gzip header *)
    assert (EM : (FLAGS <= is_mode (w_s w) <= HCRC) \/ is_mode (w_s w) = BAD) by (destruct HP as (_ & _ & _ & P4 & _); exact P4).
    destruct HARMS as [G1 G2 G3 G4 G5 G6 G7 G8 G9].
    destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM).
    pose proof HMEM as ((j0 & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM.
    ix_open XO. open_IST ST. open_isA GA.
    unfold PC_DISPATCH.
    destruct (mode_cases_z _ EM) as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]].
    + disp_case0 G1 (disp_FLAGS flush) E FLAGS GA HMEM.
    + disp_case0 G2 (disp_TIME flush) E TIME GA HMEM.
    + disp_case0 G3 (disp_OS flush) E OS GA HMEM.
    + disp_case0 G4 (disp_EXLEN flush) E EXLEN GA HMEM.
    + disp_case0 G5 (disp_EXTRA flush) E EXTRA GA HMEM.
    + disp_case0 G6 (disp_NAME flush) E NAME GA HMEM.
    + disp_case0 G7 (disp_COMMENT flush) E COMMENT GA HMEM.
    + disp_case0 G8 (disp_HCRC flush) E HCRC GA HMEM.
    + disp_case0 G9 (disp_BAD0 flush) E BAD GA HMEM.
Qed.

Definition LPOST0 (X : ictx) (res : istop * iw) : machine_state -> Prop :=
  fun ms => (match fst res with SLeave => ILEAVE X (snd res) ms | SRet rc => IRET X rc (snd res) ms end)
            /\ WINV (snd res) /\ ATY (w_s (snd res)) /\ LINV X (snd res).

Lemma inf_loop_n0 : forall flush, arms_okg flush -> harms_ok flush -> forall (k : nat) n X w x26 x12 ms, Z.to_nat n = k ->
  ix_flush X = flush -> ILOOP X w PC_DISPATCH x26 x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> LINV X w -> PHI w < n ->
  evt usegs (LPOST0 X (iterZ n (lstep flush) (fun w => (SLeave, w)) w)) ms.
Proof.
  intros flush ARMS HARMS.
  induction k as [|k IH]; intros n X w x26 x12 ms Ek EF HL XO HW HA HP HPHI.
  - exfalso. pose proof (PHI_nonneg w HW). lia.
  - rewrite iterZ_step by lia.
    eapply evt_cut; [exact (dispatch_spec0 flush ARMS HARMS X w x26 x12 ms EF HL XO HW HA HP)|].
    intros ms' (HPOST & HPAT).
    destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW (Z.le_refl _)) as HS.
    pose proof (dispatch_aty ivar_ref flush (mkW s c r) HA) as HA'.
    unfold lstep. destruct (dispatch ivar_ref flush (mkW s c r)) as [[] w' | w' | rc w'] eqn:ED; cbn [POST ATYr wof IPOST] in *.
    + destruct HS as [HW' HLT]. destruct HPOST as (x26' & x12' & HL').
      apply (IH (n - 1) X w' x26' x12' ms'); [lia| exact EF| exact HL'| exact XO| exact HW'| exact HA'| exact HPAT| lia].
    + apply evt_done. unfold LPOST0. cbn [fst snd]. repeat (split; [assumption|]). assumption.
    + destruct HS as [HW' _]. apply evt_done. unfold LPOST0. cbn [fst snd]. repeat (split; [assumption|]). assumption.
Qed.

Theorem inf_loop_of_arms0 : forall flush, arms_okg flush -> harms_ok flush -> forall X w x26 x12 ms,
  ix_flush X = flush -> ILOOP X w PC_DISPATCH x26 x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> LINV X w ->
  PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
  evt usegs (LPOST0 X (inf_loop ivar_ref flush w)) ms.
Proof.
  intros flush ARMS HARMS X w x26 x12 ms EF HL XO HW HA HP HPHI. unfold inf_loop.
  exact (inf_loop_n0 flush ARMS HARMS _ _ X w x26 x12 ms eq_refl EF HL XO HW HA HP HPHI).
Qed.
