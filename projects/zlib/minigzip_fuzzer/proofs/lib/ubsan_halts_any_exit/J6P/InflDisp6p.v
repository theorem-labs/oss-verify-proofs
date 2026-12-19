(*         P2-B (ZI_INFLATE_P, 2026-10-30): the mode dispatch on P as an arm-level lemma, ahead of the arms, for the
   arms that fall through into it (J6U/InflArmLib6's disp6u / arm_disp, E12). DISP_STMT / disp_case / disp_run are
   J6P/Infl6p's (P's jump table from inflate + 0x174, mode in a2), moved here; disp6p adds P's two instructions from
   pc6p_disp (+0x16c: `lw a2, 8(s9)` reads the mode, `mv s10, s11` moves next). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require SymExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac AllocSim.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvDec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma dzrange : forall (P : Z -> Prop) (lo : Z) (n : nat),
  (forall i : nat, (i < n)%nat -> P (lo + Z.of_nat i)) -> forall m, lo <= m < lo + Z.of_nat n -> P m.
Proof.
  intros P lo n H m Hm. replace m with (lo + Z.of_nat (Z.to_nat (m - lo))) by lia. apply H. lia.
Qed.

Definition DISP_STMT (m : Z) : Prop :=
  forall (R : bvmap 5 word) (M : word -> option byte),
    rod6p_clear M ->
    getr R 12 = zw m -> getr R 31 = zw (-16180) -> getr R 29 = zw 30 -> getr R 25 = zw A6P_JTAB ->
    exists R',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x174))) M s6p_rom) (mkst R' (Z_to_bv 64 (arm6p_pc m)) M s6p_rom)
      /\ getr R' 9 = zw (-3)
      /\ (forall rg : reg, reg_in rg [9; 12]%bv = false -> getr R' rg = getr R rg).

End FXG.
Ltac disp_case i :=
  let mv := eval vm_compute in (HEAD + Z.of_nat i) in
  let off := eval vm_compute in (jt6p_off (Z.of_nat i)) in
  let tgt := eval vm_compute in (arm6p_pc (HEAD + Z.of_nat i)) in
  change (HEAD + Z.of_nat i) with mv; unfold DISP_STMT; change (arm6p_pc mv) with tgt;
  let R := fresh "R" in let M := fresh "M" in let Hrod := fresh "Hrod" in
  let G12 := fresh "G" in let G31 := fresh "G" in let G29 := fresh "G" in let G24 := fresh "G" in
  let R' := fresh "R'" in let HR' := fresh "HR'" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in let G8 := fresh "G8" in
  intros R M Hrod G12 G31 G29 G24; unfold A6P_JTAB in G24;
  symex DPImg.psegs ilS 12%nat [true] [RVal (ELit off)]
    [(12, ELit mv); (31, ELit (-16180)); (29, ELit 30); (25, ELit AddrP.a_inflate_1)] (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
    (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x174))) M s6p_rom) R' HR' Hfr Hms;
  [ .. | exists R'; split; [by_run Hms|]; split; [symex_reg HR' (9%bv : reg) as G8; exact G8 | fr_weak Hfr] ];
  try arm_side.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma disp_run : forall m, HEAD <= m <= MEM -> DISP_STMT m.
Proof.
  intros m Hm. revert m Hm.
  assert (A : forall m, HEAD <= m < HEAD + Z.of_nat 31 -> DISP_STMT m); [| intros m Hm; apply A; unfold HEAD, MEM in *; lia].
  apply (dzrange DISP_STMT HEAD 31). intros i Hi.
  do 31 (destruct i as [|i]; [ lazymatch goal with |- DISP_STMT (HEAD + Z.of_nat ?k) => disp_case k end | apply Nat.succ_lt_mono in Hi ]).
  exfalso; clear - Hi; lia.
Qed.

Definition il_dp : cfg := CFG [] [] [] [(addr! (AddrP.f_inflate + 0x174))] [].

(** from pc6p_disp: the mode read, next moved from s11 to s10, then the jump table *)
Lemma disp6p : forall v s c r (R : bvmap 5 word) M,
  ictx v -> LMEM v (mkW s c r) M ->
  getr R 8 = zw (cv_S v) -> getr R 31 = zw (-16180) -> getr R 29 = zw 30 -> getr R 25 = zw A6P_JTAB ->
  HEAD <= is_mode s <= MEM ->
  exists R2, msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_disp) M s6p_rom) (mkst R2 (Z_to_bv 64 (arm6p_pc (is_mode s))) M s6p_rom)
    /\ getr R2 9 = zw (-3) /\ getr R2 27 = getr R 26
    /\ (forall rg, reg_in rg [9; 12; 27]%bv = false -> getr R2 rg = getr R rg).
Proof.
  intros v s c r R M C HM G25 G31 G29 G24 Hm.
  pose proof (ic_S _ C) as CS. open_lmem HM. unfold mapped in *.
  pose proof (is6p_mode_h _ _ _ _ Msc) as C8. unfold HEAD, MEM in Hm.
  assert (G27 : getr R 26 = zw (bv_unsigned (getr R 26))) by (symmetry; apply zw_u).
  pose proof (bv_unsigned_in_range _ (getr R 26)) as B27. unfold bv_modulus in B27. change (2 ^ Z.of_N 64) with (2 ^ 64) in B27.
  symex DPImg.psegs il_dp 4%nat (@nil bool) [RVal (EVar 33%nat)]
    [(8, EVar 32%nat); (26, EVar 34%nat)] [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 64)] NoRegions
    [cv_S v; is_mode s; bv_unsigned (getr R 26)] NoVals F0 F0'
    (mkst R (Z_to_bv 64 pc6p_disp) M s6p_rom) R1 HR1 Hfr1 Hms1.
  all: try first [assumption | lia | symex_auto; fail].
  symex_reg HR1 (12%bv : reg) as Q12. symex_reg HR1 (27%bv : reg) as Q26.
  assert (Q31 : getr R1 31 = zw (-16180)) by (rewrite (Hfr1 (31%bv : reg) eq_refl); exact G31).
  assert (Q29 : getr R1 29 = zw 30) by (rewrite (Hfr1 (29%bv : reg) eq_refl); exact G29).
  assert (Q24 : getr R1 25 = zw A6P_JTAB) by (rewrite (Hfr1 (25%bv : reg) eq_refl); exact G24).
  destruct (disp_run (is_mode s) ltac:(unfold HEAD, MEM; lia) R1 M Mrod Q12 Q31 Q29 Q24) as (R2 & Hms2 & G8 & Hfr2).
  exists R2. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1|]. split; [exact G8|]. split.
  - rewrite (Hfr2 (27%bv : reg) eq_refl), Q26. first [reflexivity | apply zw_u | apply Z_to_bv_bv_unsigned].
  - intros rg Hrg. rewrite (Hfr2 rg). 2:{ revert Hrg. clear. intros H. apply (reg_in_app rg [9; 12]%bv [27]%bv) in H. destruct H as [H _]. exact H. }
    apply Hfr1. revert Hrg. clear. intros H.
    destruct (reg_in rg [12; 27]%bv) eqn:E; [| reflexivity]. exfalso.
    apply (reg_in_app rg [9; 12]%bv [27]%bv) in H. destruct H as [H1 H2].
    cbn in E, H1, H2. destruct (bv_eqb rg 12%bv); destruct (bv_eqb rg 27%bv); destruct (bv_eqb rg 9%bv); cbn in *; congruence.
Qed.

End FXG.
(* an arm that falls into the dispatch: from its LMEM / LFIX facts to the next mode's arm *)
Ltac arm_disp C HM' Hfr R2 Hms2 G8 Hfr2 :=
  lazymatch type of HM' with LMEM ?v {| w_s := ?s'; w_c := _; w_r := _ |} ?M' =>
  lazymatch type of Hfr with (forall rg, _ -> getr ?R1 rg = getr _ rg) =>
    let G26 := fresh "G26" in
    destruct (disp6p v s' _ _ R1 M' C HM'
                ltac:(rewrite (Hfr (8%bv : reg) eq_refl); assumption)
                ltac:(rewrite (Hfr (31%bv : reg) eq_refl); assumption)
                ltac:(rewrite (Hfr (29%bv : reg) eq_refl); assumption)
                ltac:(rewrite (Hfr (25%bv : reg) eq_refl); assumption)
                ltac:(repeat match goal with |- context [is_mode ?x] => is_var x; let t := eval unfold x in (is_mode x) in progress change (is_mode x) with t end;
                      cbn [is_mode iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk];
                      try match goal with H : is_mode ?s0 = _ |- context [is_mode ?s0] => rewrite H end;
                      cbv [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC]; lia))
      as (R2 & Hms2 & G8 & G26 & Hfr2)
  end end.
Ltac regs_via2 Hfr2 Hfr :=
  repeat match goal with |- _ /\ _ => split end;
  try (rewrite Hfr2 by reflexivity);
  try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
Ltac lfix_close2 Hfr2 Hfr HR :=
  unfold LFIX, INF_FRAME;
  repeat match goal with |- _ /\ _ => split end;
  try (rewrite Hfr2 by reflexivity);
  lazymatch goal with |- getr _ ?n = _ =>
    first [ rewrite (Hfr n eq_refl); assumption
          | let G := fresh "G" in symex_reg HR n as G; rewrite G; first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ]
          | match goal with |- ?G => idtac "LFIX LEFT" G end ]
  end.
