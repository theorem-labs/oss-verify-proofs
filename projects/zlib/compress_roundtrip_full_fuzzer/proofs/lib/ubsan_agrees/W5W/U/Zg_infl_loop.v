(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W at 1.4 (pc-inflate           , DEV, route Z): the W layer's change replayed on my route Z W5U text (zl14lu's
   1.4 U kit carried to the round trip). Normalised 3-way merge (mine = route Z W5U, base = the W5U text the W5V copy
   was made from, theirs = the world's W5W text; the three md5s are in                        ), gd/tools/
                      ; conflicts resolved by                                no KReplay (route Z has none), the W
   layer's N4 / N6 edits (window bits, PATGz, LINV, the retired PATG-only loop). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateSafeS1 RefInflateSafeS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma mode_cases : forall m, HEAD <= m <= MEM -> ~ (FLAGS <= m <= HCRC) ->
  m = HEAD \/ m = DICTID \/ m = DICT \/ m = TYPE \/ m = TYPEDO \/ m = STORED \/ m = COPY_ \/ m = COPY \/ m = TABLE \/ m = LENLENS
  \/ m = CODELENS \/ m = LEN_ \/ m = LEN \/ m = LENEXT \/ m = DIST \/ m = DISTEXT \/ m = MATCH \/ m = LIT \/ m = CHECK \/ m = LENGTH
  \/ m = DONE \/ m = BAD \/ m = MEM.
Proof.
  intros m H N. unfold HEAD, MEM, FLAGS, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST,
    DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD in *. lia.
Qed.
Section Loop.
Variable flush : Z.
Ltac disp_at := intros [s c r] H; cbn [w_s] in H; unfold dispatch, abind, gs; cbn [w_s]; rewrite H; reflexivity.
Lemma disp_HEAD : forall w, is_mode (w_s w) = HEAD -> dispatch ivar_ref flush w = arm_HEAD ivar_ref w.
Proof using flush. disp_at. Qed.
Lemma disp_DICTID : forall w, is_mode (w_s w) = DICTID -> dispatch ivar_ref flush w = arm_DICTID ivar_ref flush w.
Proof using flush. disp_at. Qed.
Lemma disp_DICT : forall w, is_mode (w_s w) = DICT -> dispatch ivar_ref flush w = arm_DICT ivar_ref flush w.
Proof using flush. disp_at. Qed.
Lemma disp_TYPE : forall w, is_mode (w_s w) = TYPE -> dispatch ivar_ref flush w = arm_TYPE ivar_ref flush w.
Proof using flush. disp_at. Qed.
Lemma disp_TYPEDO : forall w, is_mode (w_s w) = TYPEDO -> dispatch ivar_ref flush w = arm_TYPEDO ivar_ref flush w.
Proof using flush. disp_at. Qed.
Lemma disp_STORED : forall w, is_mode (w_s w) = STORED -> dispatch ivar_ref flush w = arm_STORED ivar_ref flush w.
Proof using flush. disp_at. Qed.
Lemma disp_COPY_ : forall w, is_mode (w_s w) = COPY_ -> dispatch ivar_ref flush w = arm_COPY_ w.
Proof using flush. disp_at. Qed.
Lemma disp_COPY : forall w, is_mode (w_s w) = COPY -> dispatch ivar_ref flush w = arm_COPY w.
Proof using flush. disp_at. Qed.
Lemma disp_TABLE : forall w, is_mode (w_s w) = TABLE -> dispatch ivar_ref flush w = arm_TABLE ivar_ref flush w.
Proof using flush. disp_at. Qed.
Lemma disp_LENLENS : forall w, is_mode (w_s w) = LENLENS -> dispatch ivar_ref flush w = arm_LENLENS ivar_ref flush w.
Proof using flush. disp_at. Qed.
Lemma disp_CODELENS : forall w, is_mode (w_s w) = CODELENS -> dispatch ivar_ref flush w = arm_CODELENS ivar_ref flush w.
Proof using flush. disp_at. Qed.
Lemma disp_LEN_ : forall w, is_mode (w_s w) = LEN_ -> dispatch ivar_ref flush w = arm_LEN_ ivar_ref w.
Proof using flush. disp_at. Qed.
Lemma disp_LEN : forall w, is_mode (w_s w) = LEN -> dispatch ivar_ref flush w = arm_LEN ivar_ref w.
Proof using flush. disp_at. Qed.
Lemma disp_LENEXT : forall w, is_mode (w_s w) = LENEXT -> dispatch ivar_ref flush w = arm_LENEXT ivar_ref w.
Proof using flush. disp_at. Qed.
Lemma disp_DIST : forall w, is_mode (w_s w) = DIST -> dispatch ivar_ref flush w = arm_DIST ivar_ref w.
Proof using flush. disp_at. Qed.
Lemma disp_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> dispatch ivar_ref flush w = arm_DISTEXT ivar_ref w.
Proof using flush. disp_at. Qed.
Lemma disp_MATCH : forall w, is_mode (w_s w) = MATCH -> dispatch ivar_ref flush w = arm_MATCH ivar_ref w.
Proof using flush. disp_at. Qed.
Lemma disp_LIT : forall w, is_mode (w_s w) = LIT -> dispatch ivar_ref flush w = arm_LIT w.
Proof using flush. disp_at. Qed.
Lemma disp_CHECK : forall w, is_mode (w_s w) = CHECK -> dispatch ivar_ref flush w = arm_CHECK w.
Proof using flush. disp_at. Qed.
Lemma disp_LENGTH : forall w, is_mode (w_s w) = LENGTH -> dispatch ivar_ref flush w = arm_LENGTH w.
Proof using flush. disp_at. Qed.
Lemma disp_DONE : forall w, is_mode (w_s w) = DONE -> dispatch ivar_ref flush w = arm_DONE w.
Proof using flush. disp_at. Qed.
Lemma disp_BAD : forall w, is_mode (w_s w) = BAD -> dispatch ivar_ref flush w = arm_BAD w.
Proof using flush. disp_at. Qed.
Lemma disp_MEM : forall w, is_mode (w_s w) = MEM -> dispatch ivar_ref flush w = arm_MEM w.
Proof using flush. disp_at. Qed.
(* [N4->U] *)
Hypothesis A_HEAD : arm_stmtgL flush HEAD PC_HEAD (arm_HEAD ivar_ref).   (* [N6] post LINV *)
Hypothesis A_DICTID : arm_stmtg flush DICTID PC_DICTID (arm_DICTID ivar_ref flush).
Hypothesis A_DICT : arm_stmtg flush DICT PC_DICT (arm_DICT ivar_ref flush).
Hypothesis A_TYPE : arm_stmtg flush TYPE PC_TYPE (arm_TYPE ivar_ref flush).
Hypothesis A_TYPEDO : arm_stmtg flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush).
Hypothesis A_STORED : arm_stmtg flush STORED PC_STORED (arm_STORED ivar_ref flush).
Hypothesis A_COPY_ : arm_stmtg flush COPY_ PC_COPY_ arm_COPY_.
Hypothesis A_COPY : arm_stmtg flush COPY PC_COPY arm_COPY.
Hypothesis A_TABLE : arm_stmtg flush TABLE PC_TABLE (arm_TABLE ivar_ref flush).
Hypothesis A_LENLENS : arm_stmtg flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush).
Hypothesis A_CODELENS : arm_stmtg flush CODELENS PC_CODELENS (arm_CODELENS ivar_ref flush).
Hypothesis A_LEN_ : arm_stmtg flush LEN_ PC_LEN_ (arm_LEN_ ivar_ref).
Hypothesis A_LEN : arm_stmtg flush LEN PC_LEN (arm_LEN ivar_ref).
Hypothesis A_LENEXT : arm_stmtg flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref).
Hypothesis A_DIST : arm_stmtg flush DIST PC_DIST (arm_DIST ivar_ref).
Hypothesis A_DISTEXT : arm_stmtg flush DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref).
Hypothesis A_MATCH : arm_stmtg flush MATCH PC_MATCH (arm_MATCH ivar_ref).
Hypothesis A_LIT : arm_stmtg flush LIT PC_LIT arm_LIT.
Hypothesis A_CHECK : arm_stmtg flush CHECK PC_CHECK arm_CHECK.
Hypothesis A_LENGTH : arm_stmtg flush LENGTH PC_LENGTH arm_LENGTH.
Hypothesis A_DONE : arm_stmtg flush DONE PC_DONE arm_DONE.
Hypothesis A_BAD : arm_stmtg flush BAD PC_BAD arm_BAD.
(* [N4->U] *)
Hypothesis A_MEM : arm_stmtg flush MEM PC_MEM arm_MEM.
(* [N6] the PATG arms' post weakens to LINV (dispatch_spec's post is LINV, HEAD's post being LINV) *)
(* [N4->U] definition: diff3 conflict, W5V text kept *)
Ltac disp_case HARM HDISP EM M GA HMEM :=
  rewrite (HDISP _ EM); rewrite EM in GA; unfold M in GA;
  do 5 zs; br_true; do 7 zs;
  eapply HARM; [ eassumption | eapply ILOOP_intro; try reflexivity; exact HMEM | eassumption | eassumption | eassumption | eassumption | exact EM ].
(* [N4->U] new in W5N *)
Ltac disp_caseL HARM HDISP EM :=
  rewrite (HDISP _ EM); rewrite EM;
  match goal with |- context [wz ?M] => first [unfold M] end;
  do 2 zs; if_true; do 6 zs;
  eapply HARM; [ eassumption | eapply ILOOP_intro; try reflexivity; eassumption | eassumption | eassumption | eassumption | eassumption | exact EM ].
Ltac disp_caseW HARM HDISP EM M GA HMEM :=
  rewrite (HDISP _ EM); rewrite EM in GA; unfold M in GA;
  do 5 zs; br_true; do 7 zs;
  eapply evt_mono;
  [ eapply HARM; [ eassumption | eapply ILOOP_intro; try reflexivity; exact HMEM | eassumption | eassumption | eassumption | eassumption | exact EM ]
  | let ms' := fresh "ms'" in let H1 := fresh "H" in let H2 := fresh "H" in
    intros ms' (H1 & H2); split; [exact H1| left; exact H2] ].
Lemma dispatch_spec : forall X w x26 x12 ms,
  ix_flush X = flush -> ILOOP X w PC_DISPATCH x26 x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w ->
  evt usegs (fun ms' => IPOST X (dispatch ivar_ref flush w) ms' /\ LINV X (wof (dispatch ivar_ref flush w))) ms.
Proof using flush A_HEAD A_DICTID A_DICT A_TYPE A_TYPEDO A_STORED A_COPY_ A_COPY A_TABLE A_LENLENS A_CODELENS A_LEN_ A_LEN A_LENEXT A_DIST A_DISTEXT A_MATCH A_LIT A_CHECK A_LENGTH A_DONE A_BAD A_MEM.
  intros X w x26 x12 ms EF HL XO HW HA HP.
  assert (RM : HEAD <= is_mode (w_s w) <= MEM).
  { destruct w as [s c r]. destruct HW as (_ & _ & HMF & _). cbn [w_s w_c w_r] in *. exact (MF_mode_range _ _ _ _ HMF). }
  assert (NG : ~ (FLAGS <= is_mode (w_s w) <= HCRC)) by (destruct HP as (_ & _ & _ & _ & H & _); exact H).
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM).
  pose proof HMEM as ((j0 & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM.
  ix_open XO. open_IST ST. open_isA GA.
  unfold PC_DISPATCH.
  destruct (mode_cases _ RM NG) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]].
  - disp_case A_HEAD disp_HEAD E HEAD GA HMEM.
  - disp_caseW A_DICTID disp_DICTID E DICTID GA HMEM.
  - disp_caseW A_DICT disp_DICT E DICT GA HMEM.
  - disp_caseW A_TYPE disp_TYPE E TYPE GA HMEM.
  - disp_caseW A_TYPEDO disp_TYPEDO E TYPEDO GA HMEM.
  - disp_caseW A_STORED disp_STORED E STORED GA HMEM.
  - disp_caseW A_COPY_ disp_COPY_ E COPY_ GA HMEM.
  - disp_caseW A_COPY disp_COPY E COPY GA HMEM.
  - disp_caseW A_TABLE disp_TABLE E TABLE GA HMEM.
  - disp_caseW A_LENLENS disp_LENLENS E LENLENS GA HMEM.
  - disp_caseW A_CODELENS disp_CODELENS E CODELENS GA HMEM.
  - disp_caseW A_LEN_ disp_LEN_ E LEN_ GA HMEM.
  - disp_caseW A_LEN disp_LEN E LEN GA HMEM.
  - disp_caseW A_LENEXT disp_LENEXT E LENEXT GA HMEM.
  - disp_caseW A_DIST disp_DIST E DIST GA HMEM.
  - disp_caseW A_DISTEXT disp_DISTEXT E DISTEXT GA HMEM.
  - disp_caseW A_MATCH disp_MATCH E MATCH GA HMEM.
  - disp_caseW A_LIT disp_LIT E LIT GA HMEM.
  - disp_caseW A_CHECK disp_CHECK E CHECK GA HMEM.
  - disp_caseW A_LENGTH disp_LENGTH E LENGTH GA HMEM.
  - disp_caseW A_DONE disp_DONE E DONE GA HMEM.
  - disp_caseW A_BAD disp_BAD E BAD GA HMEM.
  - disp_caseW A_MEM disp_MEM E MEM GA HMEM.
Qed.
(* [N4->U] definition merged *)
Definition lstep (w : iw) : iw + (istop * iw) :=
  match dispatch ivar_ref flush w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.
(* [N6] the PATG-only LPOST / inf_loop_n / inf_loop_spec are retired: the loop is Zn_infl_loop0's, over LINV *)
End Loop.
