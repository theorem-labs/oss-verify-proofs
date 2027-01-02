(* e2 (           , ADDITIVE over e1         ;           's        word: r2 roles, 11-15 names, the dropped list
   written here): Section TailClose, with A_minvA's Section hypotheses (as 11-15): acct_closeA (the 11-15 statement);
   arm_regs8A (NEW: ArmStmtA.arm_regsA with s8 free: at the r2 tail / clamp s8 holds the rc / the raw value) and
   arm_regs8A_regsA; arm_tail_evtA, arm_tail_closeA, arm_clamp_closeA over the r2 A_tr_tailA.A_tr_tail / A_tr_clamp
   (target_run+0x566c / +0x5660; op in s4, rc in s8; the post is r2 ArmStmtA.arm_postA, which ends in ASpPure.fl_relA);
   arm_endRA and arm_endR_introA (the 11-15 statements); arm_clampQA / arm_tailQA (r2: s4 = the op, s8 = the value,
   parameters gp tp s0, no s10) with their intro and close lemmas.
   DROPPED (r2 has no code for them; tell             if an r2 arm needs one): aframe_rc2_slotsA, V_below_frameA,
   aframe_acctWA, arm_rc2_evtA, arm_rc2_closeA, arm_rc2QA, arm_rc2Q_introA, arm_rc2Q_closeA, cnt_closeA,
   arm_cnt0_evtA, arm_cnt1_evtA, arm_cnt2_evtA, arm_selfQA, arm_selfQ_introA, arm_selfQ8A, arm_selfQ8_introA,
   arm_selfQ8_ofA. set_drcA_wf: in A_tr_tailA (its one home, asked of         ), not here. *)
(* EDITION 3 (         draft for            ,                  ;            's word       ): ADDITIVE over e2 (        ):
   the self-accounting closes (11-15 names), inserted at the end of Section TailClose (see there), over         's
   A_tr_tailA edition 3 (the counter entries). *)
(* EDITION 4 (         draft for            ,                  ;          's ask       ): ADDITIVE over e3 (        ): the
   rc 1 entry predicate with the op index in s3 (arm_selfQ3A + intro), inserted at the end of Section TailClose. *)
(*                        (claim                  ,                 ;           's split): EDITION e1 of the r2
   D17b/DUA/Tr2/Sp/A_tr_closeA.v, from           's relabel/e7 base (        ) of the 11-15 D17b/DUA/Sp/A_tr_closeA.v.
   e1 holds the part the r2 code does not change, with the 11-15 names and statements: Section MKit (implMDA_modify_bindA,
   implMDA_bindDA, implMDA_modifyA), acct_digest_foldA, acct_digestA_range, acct_digest_rc0A / rcA / rc1A,
   account_funA_norm, rw_cells_skipA, rw_cells_takeA.
   ONE STATEMENT RESTATED FOR r2: aframe_tail_slotsA gives the four frame words the r2 tail target_run+0x566c reads
   (        's r2 A_tr_tailA premises): 384 = &V.n_ok, 416 = &V.n_skip, 520 = the fake frame + 160 (the tail reloads s8
   from it), 528 = the FNV prime (r2 ArmStmtA.aflo_cells words 48, 52, 65, 66). The 11-15 text read 384, 408, 504 (the
   FNV basis), 528; on r2 the word at 408 is a constant and the basis is at 536.
   NOT IN e1: set_drcA_wf (its set_drcA was the 11-15 A_tr_tailA's; the r2 A_tr_tailA does not define it),
   aframe_rc2_slotsA (r2 has no rc-2 tail entry; the 11-15 slots 496 / 512 hold other words on r2) and
   Section TailClose (acct_closeA, the tail / clamp closes, arm_endRA and the per-entry post predicates): they follow
   in e2, ADDITIVE over e1, ported to the r2 tail (rc in s8, op in s4, V in s10). The 11-15 headers follow. *)
(* r4 (          , with ArmStmtA r4,             's ruling (A) on my note -2336): THE FRAME's FOOTPRINT IN EVERY
   STATEMENT HERE IS `ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32)` (672 bytes) where r0 .. r3 had `A_TRF_SIZE`: the
   weakened conjunct `ac_sp F - 32 <= al_top` gives no more from fpA's first clause (the frame's last 32 bytes can
   lie above al_top). In [arm_endRA] and its intro, and in the premises of the tail lemmas. An arm top that derives
   the clause from fpA and the conjunct by `lia` builds as it stands. No proof changed; the tail walks ask 672. *)
(* r3 (                 , ADDITIVE over r2         , the     's        of       ): at the END of Section TailClose,
   [arm_selfQ8A] ([arm_selfQA] with s8 free, for an accounting piece entered with s8 = the stream), its intro
   [arm_selfQ8_introA] and [arm_selfQ8_ofA] (arm_selfQA gives it). No r2 statement or proof changed. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): THE CLOSE OF THE ACCOUNTING TAILS: a NEW
   text of the Orig/ world (no patched twin: in the patched image the accounting was the spine's own fragment,
   DUA/Sp/A_fr_FL, after dsl_step returned; in the original the arms are inlined and every arm ends in the tail).
   WHAT AN ARM GETS: it walks its own code to one of the tail's entries with the memory relation at ITS OWN result
   [d4] (MemInvA F RNG d4 s m, target_run's frame, the locals, presFA from its entry memory), and one lemma of this
   text takes it from there to the contract's post (ArmStmtA.arm_postA) at the JOIN, as the action
   [accountD (Z.of_N k) r d4]: the second half of ArmStmtA.arm_actA. So an arm's proof is
   [implMDA_bindDA (its own walk) (arm_tail_closeA / arm_clamp_closeA)].
   - [acct_closeA]: the memory side, for all six entries: after the accounting's stores into V (the window
     [V + 88, V + 120) and [V + 160, V + 168)) MemInvA holds at [account_funA op rc d4]; the frame and the locals
     stand; presFA over the contract's window. By A_minvA.minvc_close_armA (the tail writes no local).
   - [arm_tail_closeA]: the entry + 0x58f4 (s5 = k, s6 = rc in 0 .. 2).
   - [arm_clamp_closeA]: the entry + 0x58e8 (s5 = k, s6 = the raw return value).
   The entries + 0x2fa8 (rc 2, the op index in the frame word 496) and + 0x5920 / + 0x5928 / + 0x593c (the three
   counters) get their closes in this text's next edition; [acct_closeA] is stated so that they use it as it is.
   The Section hypotheses are A_minvA's (the representation's frame laws; stdout among the heap interface's image
   ranges). The two footprint facts (V and target_run's frame in the arm's END footprint) are premises: they follow
   from fpA and fpk by AFpZoneA's V_zapart / stack_zapart, which is not built in my trial tree today.
   The three small monad lemmas and the two digest lemmas are the patched A_fr_FL's, word for word.
   r2 (          , the     's rulings of        /       ): ADDED, nothing else changed: the digest's arithmetic for
   an arm that stores the digest itself ([acct_digest_rc0A], [acct_digest_rcA], [acct_digest_rc1A]) and, at the end
   of Section TailClose, THE WALK's POST PREDICATE PER TAIL ENTRY: [arm_endRA] (the common part) and [arm_clampQA],
   [arm_tailQA], [arm_rc2QA], [arm_selfQA], each with its intro lemma; the closes as functions of the predicate
   ([arm_clampQ_closeA], [arm_tailQ_closeA], [arm_rc2Q_closeA]). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit A_tr_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_tr_closeA () := KReplay.lz_vm "##f;I;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr28ArmStmtA5actxA00!swntrs!swqscrA00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4list00I9!urT3Lib5Cells4cell00!t2<6option00C!w$k7aframeAI4ELinuxProcessSemantics?!s<2<MemImageType7Segment!u$/!wD4Z!uF45Logic3and00C!vMY4Step8rw_cellsC!vN;3appC56Stdlib6ZArith6BinInt1Z3add!sC<6of_natC!x<_:!tk$_size!snV6Common;Startup_kit<!ug'_appC:!xq]5DAImg5psegsC!#3Um_s1!sul:aflo!xN&!tqofrK!}yA2K!}ye!u}phi!u}%!#59=Z!#4lH1C!#6G?7Z_to_bv!u3l3V_A!w4B1!{-V!|%&3Dsl8DslBytes9fnv_primeK!#3t;1C=!uOa2Sp;A_tr_closeA5Slots>!}L+takeA!#4;+5Lists7ListDef6firstn!v,<3nat!x4/!sE71!t';3map!|4nt_j0!suq8!sul6at_j16!svc7ShadowA9s!s-$_of!tpnx_112!svq20!svr8!svq36!svq44!svq5!wVr6!wVr6!wVr7!wVm7A_V_OFF!top24!ugm7at_f256!#Cq<sub!t<l:at_repeat!#@#l;at_step_max!s{l8at_terse!x#nt_cfg!vipcfg_len!trppay!trppay!trp7at_seed!w_q03!}Xp42!#7%c!#<S&3SHB!ubprep!#Dfnbasis!xLpj5!#:_m!sw%52!#D+:5skipn!#F[~ls_skipAI4!#6`%9micromega:ZM!s1';!#6u$!tJ$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Zr<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!#N_72eq01!wO=bool!#`s-!sF81I!t$;0!ttA=!tt0C!zY<4fi!u5/!#T551C!tQ78eq_ind_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.

(** ** The monadic steps (the patched DUA/Sp/A_fr_FL's Section MKit) *)
Section MKit.
  Context {rc : runConstT}.

  Lemma implMDA_modify_bindA : forall {B} RNG (f : DS -> DS) (k : unit -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) s Q ms,
    ImplA.implMDA RNG (k tt (f d)) s Q ms -> ImplA.implMDA RNG (bindD (DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H. unfold bindD, DslPrimD.modify, modifyD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Lemma implMDA_bindDA : forall {A B} RNG (ma : MD PStateA aptrA DslZlib.zt DslZlib.zobj A)
      (f : A -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    ImplA.implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> ImplA.implMDA RNG' (f a d') s' Q ms') ->
    ImplA.implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply ImplAKit.implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.

  Lemma implMDA_modifyA : forall RNG (f : DS -> DS) (d : DS) s Q ms,
    ExecF.evtF psegs RNG (Q (tt, f d) s RNG) ms -> ImplA.implMDA RNG (DslPrimD.modify f d) s Q ms.
  Proof. intros RNG f d s Q ms H. unfold DslPrimD.modify, modifyD. apply ImplAKit.implMDA_ret. exact H. Qed.
End MKit.

(** the accounting's digest is the model's fold (the patched A_fr_FL's two lemmas) *)
Lemma acct_digest_foldA : forall d op rc, fnv_fold d [op; rc] = acct_digestA d op rc.
Proof. intros. unfold fnv_fold, acct_digestA. cbn [fold_left]. rewrite !fnv_step_spec. reflexivity. Qed.
Lemma acct_digestA_range : forall d op rc, 0 <= acct_digestA d op rc < 2^64.
Proof. intros. unfold acct_digestA. change (2^64) with 18446744073709551616. apply Z.mod_pos_bound. lia. Qed.

(** r2 (the     's        of        (2) /       ): THE DIGEST's ARITHMETIC for an arm that stores the digest ITSELF
    before a counter entry. The left sides are the words the stepper leaves at the arm's own multiplication(s)
    (      's A14_accA: `accA_rc0` asks the first equation at dg := acct_digestA (mv_digest v) k 0, `accA_rc1` the
    second at rc 1).
    - rc 0: the compiler folds the two FNV steps into ONE multiplication by the prime squared mod 2^64
      (956575116354345 = 1099511628211^2 mod 2^64; the xor with rc = 0 is gone);
    - rc 1 (and any rc): two multiplications by the prime (from the frame word 528), the model's own shape. *)
Lemma acct_digest_rc0A : forall d op,
  Z_to_bv 64 (Z.lxor d op * 956575116354345) = Z_to_bv 64 (acct_digestA d op 0).
Proof.
  intros d op. unfold acct_digestA, A_FNV_PRIME. rewrite Z.lxor_0_r.
  rewrite <- (Z_to_bv_mod64 (Z.lxor d op * 956575116354345)).
  change (2^64) with 18446744073709551616.
  f_equal.
  rewrite Z.mul_mod_idemp_l by lia.
  change 956575116354345 with ((1099511628211 * 1099511628211) mod 18446744073709551616).
  rewrite Z.mul_mod_idemp_r by lia.
  f_equal. ring.
Qed.
Lemma acct_digest_rcA : forall d op rc,
  Z_to_bv 64 (Z.lxor ((Z.lxor d op * 1099511628211) mod 18446744073709551616) rc * 1099511628211)
  = Z_to_bv 64 (acct_digestA d op rc).
Proof.
  intros d op rc. unfold acct_digestA, A_FNV_PRIME. change 18446744073709551616 with (2^64).
  rewrite Z_to_bv_mod64. reflexivity.
Qed.
Lemma acct_digest_rc1A : forall d op,
  Z_to_bv 64 (Z.lxor ((Z.lxor d op * 1099511628211) mod 18446744073709551616) 1 * 1099511628211)
  = Z_to_bv 64 (acct_digestA d op 1).
Proof. intros d op. apply acct_digest_rcA. Qed.

(** the clamp is the model's norm_rc on an unsigned value *)
Lemma account_funA_norm : forall op r (d : DS), 0 <= r -> account_funA op (norm_rcA r) d = account_funA op r d.
Proof.
  intros op r d H. unfold account_funA.
  replace (norm_rc (norm_rcA r)) with (norm_rc r); [reflexivity|].
  unfold norm_rc, norm_rcA, DSL_OK, DSL_LIBERR, DSL_SKIP.
  destruct (Z.ltb_spec r 2) as [L|G]; [reflexivity|].
  destruct (Z.eqb_spec r 0) as [E0|N0]; [lia|]. destruct (Z.eqb_spec r 1) as [E1|N1]; [lia|]. reflexivity.
Qed.

(** ** Slices of a cell list (the patched A_fr_FL's two) and the four frame words the tail reads *)
Section Slots.
  Context {rc : runConstT}.
  Lemma rw_cells_skipA : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m (A + Z.of_nat (cells_size (firstn k cs))) (skipn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply rw_cells_app in H. exact (proj2 H). Qed.
  Lemma rw_cells_takeA : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m A (firstn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply rw_cells_app in H. exact (proj1 H). Qed.

  (** r2 (           ): 384 = &V.n_ok, 416 = &V.n_skip, 520 = the fake frame + 160, 528 = the FNV prime (r2
      ArmStmtA.aflo_cells, words 48, 52, 65, 66): the premises SL384 / SL416 / SL520 / SL528 of the r2 A_tr_tailA.A_tr_tail *)
  Lemma aframe_tail_slotsA : forall F T X hv sn st h2 fsv m, aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 384) [C8 (Z_to_bv 64 (V_A F + 88))]
    /\ rw_cells psegs m (ac_s1 F + 416) [C8 (Z_to_bv 64 (V_A F + 104))]
    /\ rw_cells psegs m (ac_s1 F + 520) [C8 (Z_to_bv 64 (ac_fr F + 160))]
    /\ rw_cells psegs m (ac_s1 F + 528) [C8 (Z_to_bv 64 fnv_prime)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_tr_closeA ()) [] "#$1Ep%1p%2p'2g0000g001Ag002Rg003cS10g004FS11g004dS12Q!s%1g005IS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%'g005nS1;g006NS1<O1!s;%7RQ10Q11Q15O1O1O1pB1000S1=g0084f8f7f6f5f4f3f2f1f0O9Q!sl$9ES1>O1Q!sO$:DS1?Q1;Q!t#%!s-%g00:bS1@g00;=S1A!sj%g00<BS1BQ1<!su$3O4Q1@Q1A!t3'O4!s3&g00<_S1Cf3g00=<S1Dg00=\S1Ef2!tz$2f1O4O2!u$'F!sn&!ty&!sn%4f3Q1Cf2Q1DQ1Ef1!s_&0O4O2!tC+Q!t]%2f1O3O4S1G!sy%Q1G!sy&!ux&!sy%6f5Q1Cf4!sy&3!sy&2!tZ,g00>d!vQ-5f1n20010!s#$12!s-%0i203cs2pB0120i213cs1!s3$1i221A!s1$2i231m!s1$3i244segs!s4$4!w,$!wH%Q!wC5Q1FpB1120!s+$1!s+$2!s+$3!s+$4f0g00@7S1H!wZ$A?S1If:!w|$BNS1Jg00CbS1Kf:O1f9f8O3S1Lg00E1S1MQ1<g00EQS1Nf7!sZ$FUS1O!vF,O3S1Pf1O6!v_%Q1Hf2Q!t/%Q1L!vf$!s:&C!s=+DQ1EQ1L!vm%Q1P!wi%!se'3Q1If;O1Q1JQ1Kf;O1f:f9O3S1Q!su+3!su&;!su,Q!su'MQ1<Q1Nf8O1Q1O!{<'O4!z?,Q1Hf4!sh&!z}%GiS1RQ!}84!};%HGS1SQ!}>'TO1S1U!s2%VO1S1WO1S1X!s7%Y!tO-g00HlS1ZQ19Q1Cg00IRS1[f!wy$!t:/S!s%$2!t/+\!}U%O1S1]O1S1^O2O2!tt$J_S1_!xc$!uB<Q!u=6SQ1T!sz,`O1S1a!s2%b!t}-Q!tx'Q!ts-!sS$c!tO%Q!tJQSQ17!tD'O1S1d!t:9K!u+;!u}+!se%e!tS7!utDSQ16!sf%f!sq,g!tX4g00K?S1h!t01S1iO4!tE$2f0!t;&5Q1If=!z[+=O1f<f;!t\-6!t\&>!zX,!sP$>O1f=f<O!#3K%!ze,!{%$Of:f9f8f7!ze%g00LPS1j!sz&7!sz&?O1Q!yy0!wz0!sD$^!wr?!sn0b!sn@!xb6S1k!sq:!xI<!sD$eO2S1l!st5m!sq7!wb$iO4S1nO2S1oO2g00LkS1p!sN1DQ1Eg00NOS1q!#4R$NnS1rQ!s%~!s%Tg00OMS1s!{//!s$wS1tg00OlQ1?!wJ$?!wM+f0O2O1S1ui251zpB0125!wp$?g00PH!zc%!s5&QW!s50Rf!s5,!x</!#5|7SQ!#@,$v!t]%w!s,%x!to&2!slA!#5V$UO1S1y!uM-!s\,g00T6!sa&!sc0S!s%'!#68%zO1S1{!s2%|!si/!tD&!s36!uO<!tY9!sT/W!uQB8O1S1}O1S1~!u{E!s%%z!tC-!sY;aO1S20!sC:8!s],g00UH!#4Y$!s5&VX!s50Wh!s50Y8!s50Z!sb1[!sb1\!sb1^!sb1_!sb-!wu7!xi/!s//S!s/-V!v%01S2!s50!s$,!u}-!v$'g00`XO2S22Q!vG<X!v~<7!wsB|!t]%3!sM<x!s@<}!t%?]!s~%4!x--ai!vu0c9!}X0dJS25!}G:!s%~!s%^~O1S26O1S27!x;9S28!s?9!s$eS29!vJ$S!tg7S!s%C!#3[$2:O1S2;O1S2<!t>B!xU-22!tG$6!}Q0dg!#6],25Q!tl6!t`A2Q2;!tRB!tT,!t/T2Q!uXM!#BQ326!sO/!ui+f;!z}0gP!s50hb!s50j2!s50kF!s50lV!s50mj!s50o!t7-!|-:!#4#,!#3_$S2=!uZ5!x2,!#7Y6!vK+5!sg%>!s_,S2?!v>>1~!t3M!t6/vO!tp3!wJ>7!t2MSQ!#=H$!s$%S2@!zf,10K!#7q7!sb/!#7n1f!tt4!tS1!{SW!zP%:!t$;!s$-!v05!#9Q3!xX%S2AO1S2B!sd/!ul+1[!sm7!tT%BO1S2C!s[3!t?3!sH5g012g!zW8!uZ/A!t^/!x#/22Q!#8j+!yD=!zD/!~]8!#6`%!so+l!s/'h!tu+47!s1+5!#DR/16Y!u7/!tO&_Q1?O1O3!s$~!s$U4S2D!#N&&S2Eg017jS2FQ1<Q1tQ2DO3S2GQ1rQ1sO1g018HS2Hf7!#J~&2DQ1tf1O5O5!#Kl'2EQ1q!sg$!s\%Q2G!#Mu$?Q1_g019lS2IO1Q1;Q2I!s{$:XQ1?f!tP$Jg01;6S2K!vK$g01;TS2Lg01<8S2M!s;'<cS2Ng01=BS2OQ2Og01=bS2Pg01>BS2Q!wL%>mS2R!xF$R!s7%?P!tS$3O2S2Sg01@3S2T!yz,2!#GE$2UO2O3S2VQ!sC&^O2O3g01@VS2W!ss%Q2S!sD&2?O2!#QA$1A=S2XO7g01A]Q!t{&Q2PO2S2Yg01B?f0f2g01C1g01CKS2Zg01CkS2[O2g01DKS2\Q!s;$Def0f2O2Q2[O3dg01E!uI&F0!#_x%2]i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#_5$9!u0$\!|0'Cf0Q2UO2S2^!ud$!s8&!uP$pB1129f0Q1Kf!}'$S2_i2:7__arith!t'$:!sr-[f@O1!sl'Q1K!s5$!sq%S2`eQ2`g01FNS2a!}V,A!sI&!s8$!y\$:!s@$IfBO!#Qz$r!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%%t!#=2&S2b!#=~-!s$1S2cO1S2d!sH=!s$~!s$~!s$~!s$~!s$~!s$~!s$cS2eO1S2f!#DX%<Q1u!#j8,2gO4!#b,$f1!#;e%A!#;e%S2hf0O6!#;7%!#g0$I!#;Q$!ss-!#gN&2!#k:1O4f0i2;2H1pB212;i2<2H0!s2$<!s8%Q1jQ1kQ1oQ!#g:6!#C%%2bQ!#D--iQ!#D%$!s=&S2j!}D$sO1Q!#C|12b!#C|2i!#C|2j!#C|+Q!#Cw-Q2JQ!#Cf%Q2L!#A_+NQ2O!s%$PQ2Q!#C='Q!#Bf+cO2O3Q!#Ba5@!#Ba$Q2XO7Q2YQ2]!#AK$!#A?$!#A6$!#A-52^!sz$!#@|%@!#@|+Q2_!#@f:c!#@f0!s[$S2keQ2kQ!#@a3@!#@a~!#@aA2e!zxC!s$ES2lO2Q!{&;cO2S2m!{&;l!{&6m!{&5!zj%!zv4mQ1n!zv@c!zv0n!zv'!s=%S2o!u|$!zv7c!zv3n!zv3o!th/!tS@d!tS0p!tS'!s=%S2q!tS<d!tS3p!tS3q!tS/O4O4O4i2=2_H!wP$=i2>1!s1%>f1f0O2!$&+'1012!$&5%!sc$>!vz'0!s2$!$%l$?3fsv!s3$?i2@2h!$&P$@i2A2st!s2$Ai2B2sn!s2$Bi2C2h!sV%Ci2D1X!s1$Di2E1T!s1$Ei2F1F!s1$Fo").
Qed.
End Slots.

Section TailClose.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** THE MEMORY SIDE, for every tail entry: [m] is the memory at the arm's own result [d4] (V's record [c]); [m']
      is the memory after the accounting's stores, which lie in the window; V's record there is [acct_vmcA c op rc].
      The counters' headroom is the arm statement's three premises (each counter of d below d_budget d), carried
      to d4 by ArmSpecA's af_n_ok, af_n_liberr, af_n_skip and af_budget *)
  Lemma acct_closeA : forall F RNG (d4 : DS) s m m' (c : vmc) LA LBL errv op rcv T X hv sn st h2 fsv,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo librep hp AI glob_shzA F RNG d4 s m c LA LBL errv ->
    aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    0 <= rcv <= 2 ->
    d_n_ok d4 < d_budget d4 -> d_n_liberr d4 < d_budget d4 -> d_n_skip d4 < d_budget d4 ->
    VAT psegs m' (V_A F) (acct_vmcA c op rcv) ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    MemInvA librep hp AI glob_shzA F RNG (account_funA op rcv d4) s m'
    /\ aframeA F T X hv sn st h2 fsv m' /\ afkA F m' /\ presFA AI F (winArmA F) m m'.
  Proof.
    intros F RNG d4 s m m' c LA LBL errv op rcv T X hv sn st h2 fsv AOK ESP MO AF AK RB BOK BLE BSK V' MU WM MI'.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (vw_budget _ WF) as WB.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
    assert (ED : rcv = 0 \/ rcv = 1 \/ rcv = 2) by lia.
    set (W := [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)]) in *.
    assert (WA : warmA F W []).
    { unfold W. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_nil. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : win_amem W).
    { unfold W, win_amem. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
        cbn [fst snd]; unfold amem_rng, A_V_SIZE in *; lia. }
    (* a range apart from V misses the window *)
    assert (DJ : forall A k, (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> disjoint_from W A k).
    { intros A k H. unfold W. cbn [disjoint_from]. unfold A_V_SIZE in H. lia. }
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_munchA; [exact STK| exact MU| exact WM|]. apply DJ. unfold A_V_SIZE. lia. }
    split; [| split; [| split]].
    - exists (acct_vmcA c op rcv).
      eapply (minvc_close_armA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d4 (account_funA op rcv d4) s s m m'
                W [] c (acct_vmcA c op rcv) LA LBL errv MO (actx_okA_site F AOK) MU WM WA SI MI' ST').
      + eapply stdout_file_munchA; [exact SO| exact MU| apply DJ| apply DJ]; left; unfold V_A, A_V_OFF in *; lia.
      + reflexivity.
      + unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia.
      + eapply scratch_okA_munchD; [exact SCR| | exact MU| apply DJ; left; unfold V_A, A_V_OFF in *; lia..|].
        * destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
        * intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          apply DJ. exact (V_apart_blk AI F RNG s LA LBL m HP (actx_okA_site F AOK) b HbL).
      + exact V'.
      + destruct ED as [ -> | [ -> | -> ] ]; unfold account_funA, acct_vmcA, norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP;
          cbn [Z.eqb orb Pos.eqb]; rewrite acct_digest_foldA; vm_rel_fromA REL.
      + destruct ED as [ -> | [ -> | -> ] ]; unfold account_funA, norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP;
          cbn [Z.eqb orb Pos.eqb]; rewrite acct_digest_foldA;
          destruct WF; constructor; dvcbnA; try assumption; try apply acct_digestA_range; lia.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
    - (* target_run's frame lies above V *)
      unfold aframeA in *. eapply rw_cells_munchD; [exact AF| exact MU|]. apply DJ. right.
      unfold A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
    - (* the locals lie below V; their shadow in the shadow band, where the window (ASan memory) has no piece *)
      destruct AK as ((bs & K1) & K2). split.
      + exists bs. eapply rw_cells_munchD; [exact K1| exact MU|].
        change (Z.of_nat (cells_size [CB A_FK_LOCSZ bs])) with 448.
        apply DJ. left. unfold V_A, A_V_OFF, A_FK_LOC. lia.
      + eapply rw_cells_munchD; [exact K2| exact MU|]. rewrite fkloc_shcells_size.
        pose proof (div8_bounds (ac_fr F)).
        apply disjoint_from_band; [exact HA| |]; rewrite shadow_of_div;
          unfold SHB, HIGHMEM_LO, V_A, A_V_OFF, ARM_STACK_A in *; lia.
    - eapply presFA_weaken; [exact (presF_armA AI F RNG s LA LBL m m' _ _ HP (actx_okA_site F AOK) MU WM WA SI)|].
      intros a Ha. unfold winArmA. unfold winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *. lia.
  Qed.
  (* ------------------------------------------------------------------ *)
  (** ** r2 (           ): the tail and the clamp over the r2 A_tr_tailA *)
  (* ------------------------------------------------------------------ *)
  (** THE REGISTER FILE AT AN r2 TAIL ENTRY: ArmStmtA.arm_regsA with s8 free. At the tail (target_run+0x566c) s8 holds
      the rc, at the clamp (+0x5660) the raw value; the tail reloads s8 := FB + 160 from the slot 520 before the join,
      so the exit is arm_regsA again ([arm_regs8A_regsA]) *)
  Definition arm_regs8A (F : actxA) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6 : word)
      : bvmap 5 word :=
    mkR ra (Z_to_bv 64 (ac_s1 F)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
        (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F))
        (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6.

  Lemma arm_regs8A_regsA : forall F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6,
    arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 (ac_fr F + 160)) t3 t4 t5 t6
    = arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6.
  Proof. reflexivity. Qed.

  (** THE TAIL's CLOSE, machine and memory: from the entry target_run+0x566c (s4 = the op index, s8 = the rc) with the
      arm's own state to the contract's post at the join. evtF form over the post applied to the accounted state *)
  Lemma arm_tail_evtA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (rcv : Z) (d d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG d4 s m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N -> 0 <= rcv <= 2 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    ExecF.evtF psegs RNG
      (fun ms' => fpk (ac_L F) RNG0 RNG
                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0
                       (tt, account_funA (Z.of_N k) rcv d4) s RNG ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 rcv)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC.
    destruct MI as (c & MC). apply (MemInvAc_iff librep hp AI glob_shzA) in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RVV & VIM
                       & VAB & _).
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G13 & G14 & G15 & _).
    pose proof (vw_budget _ WF) as WB. pose proof (vw_step_max _ WF) as WSM.
    pose proof (af_n_ok _ _ AFR) as AOKn. pose proof (af_n_liberr _ _ AFR) as ALEn. pose proof (af_n_skip _ _ AFR) as ASKn.
    pose proof (af_budget _ _ AFR) as ABu.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
    destruct (aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AF) as (SL384 & SL416 & SL520 & SL528).
    change (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 rcv)
              t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 rcv) (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply (A_tr_tail RNG _ (ac_s1 F) (V_A F) (Z.of_N k) rcv (ac_fr F + 160) c m FR fc
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5
             (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F + 192))
             t3 t4 t5 t6).
    - exact VIM.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A in *. lia.
    - exact V.
    - exact WFC.
    - exact RV6.
    - exact MEMI.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - exact RS1.
    - exact SL384.
    - exact SL416.
    - exact SL520.
    - exact SL528.
    - lia.
    - exact RB.
    - rewrite G13, AOKn. lia.
    - rewrite G14, ALEn. lia.
    - rewrite G15, ASKn. lia.
    - intros m' y10 y11 y12 V' MU' WM' MI'. apply ExecF.evtF_done.
      assert (B4 : d_n_ok d4 < d_budget d4 /\ d_n_liberr d4 < d_budget d4 /\ d_n_skip d4 < d_budget d4) by lia.
      destruct B4 as (B4a & B4b & B4c).
      destruct (acct_closeA F RNG d4 s m m' c LA LBL errv (Z.of_N k) rcv T X hv sn st h2 fsv AOK ESP MO AF AK RB B4a B4b B4c
                  V' MU' WM' MI') as (MI2 & AF2 & AK2 & PR2).
      split; [exact FPK|].
      unfold arm_postA.
      exists ra, t0, t1, t2, y10, y11, y12, a3, a4, a5, a6, a7, s2, s3, (Z_to_bv 64 (Z.of_N k)), s5, t3, t4, t5, t6, X, hv, h2,
             FR, fc, m'.
      split; [reflexivity|]. split; [exact FC|]. split; [exact MI2|]. split; [exact AF2|]. split; [exact AK2|].
      split; [eapply presFA_trans; [exact PR| exact PR2]|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp.ASpPure.fl_relA.
      exists rcv, d4. split; [exact RB|]. split; [exact DI|]. split; [exact AFR| reflexivity].
  Qed.

  (** THE TAIL, as the action: the second half of ArmStmtA.arm_actA at the arm's own result *)
  Lemma arm_tail_closeA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (rcv : Z) (d d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG d4 s m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N -> 0 <= rcv <= 2 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    ImplA.implMDA RNG (accountD (Z.of_N k) rcv d4) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                            /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r s' RNG' ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 rcv)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC.
    unfold accountD. apply implMDA_modifyA.
    exact (arm_tail_evtA F RNG0 RNG k rcv d d4 s T X hv sn st h2 fsv m0 m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC).
  Qed.

  (** THE CLAMP's CLOSE: the entry target_run+0x5660, s8 = the arm's raw return value (an unsigned 64-bit value) *)
  Lemma arm_clamp_closeA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (r : Z) (d d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG d4 s m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N -> 0 <= r < 2^64 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    ImplA.implMDA RNG (accountD (Z.of_N k) r d4) s
      (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                             /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 r)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_CLAMP) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC.
    unfold accountD. apply implMDA_modifyA. cbv beta.
    change (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 r)
              t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 r) (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply A_tr_clamp; [exact RB|]. intros y10.
    pose proof (norm_rcA_range r ltac:(lia)) as NR.
    pose proof (arm_tail_evtA F RNG0 RNG k (norm_rcA r) d d4 s T X hv sn st h2 fsv m0 m
                  ra gp tp t0 t1 t2 s0 y10 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc
                  AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK NR BOK BLE BSK FC) as E.
    rewrite (account_funA_norm (Z.of_N k) r d4 ltac:(lia)) in E.
    exact E.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** what every entry's predicate holds besides the machine: the footprint with V and target_run's frame in it, the
      memory relation at the walk's result, the frame (the arm's T, sn, st, fsv; any scratch words and out-slot
      values), the locals, the arm-level preservation from the arm's entry memory, the model frame *)
  Definition arm_endRA (F : actxA) (RNG0 : footprint) (d0 : DS) (m0 : mem) (T : atrsA) (X : ascrA) (hv sn st h2 : word)
      (fsv : list cell) (d4 : DS) (s' : PStateA) (RNG' : footprint) (m : mem) (fc : bv 32) : Prop :=
    fpk (ac_L F) RNG0 RNG'
    /\ ExecF.rng RNG' (V_A F) A_V_SIZE /\ ExecF.rng RNG' (ac_s1 F) (A_TRF_SIZE - 32)
    /\ MemInvA librep hp AI glob_shzA F RNG' d4 s' m
    /\ aframeA F T X hv sn st h2 fsv m /\ afkA F m
    /\ presFA AI F (winArmA F) m0 m
    /\ dinv d4 /\ arm_frame d0 d4 /\ frm0 fc.

  Lemma arm_endR_introA : forall F RNG0 d0 m0 T X hv sn st h2 fsv d4 s' RNG' m fc,
    fpk (ac_L F) RNG0 RNG' -> ExecF.rng RNG' (V_A F) A_V_SIZE -> ExecF.rng RNG' (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG' d4 s' m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m -> dinv d4 -> arm_frame d0 d4 -> frm0 fc ->
    arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s' RNG' m fc.
  Proof.
    intros F RNG0 d0 m0 T X hv sn st h2 fsv d4 s' RNG' m fc FPK RV6 RS1 MI AF AK PR DI AFR FC. unfold arm_endRA.
    split; [exact FPK|]. split; [exact RV6|]. split; [exact RS1|]. split; [exact MI|]. split; [exact AF|].
    split; [exact AK|]. split; [exact PR|]. split; [exact DI|]. split; [exact AFR| exact FC].
  Qed.

  (** THE CLAMP ENTRY target_run+0x5660: s4 = the op index, s8 = the arm's raw return value [fst p] (unsigned 64-bit) *)
  Definition arm_clampQA (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                             (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 (fst p)) t3 t4 t5 t6)
                 FR (Z_to_bv 64 A_T_CLAMP) fc None m (seg_rom psegs)
        /\ 0 <= fst p < 2^64
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_clampQ_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (r : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    0 <= r < 2^64 -> arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_clampQA F RNG0 k d0 m0 T sn st fsv gp tp s0 (r, d4) s RNG
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 r)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_CLAMP) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros RB E. unfold arm_clampQA. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [exact RB| exact E].
  Qed.

  Lemma arm_clampQ_closeA : forall (F : actxA) (RNG0 : footprint) (k : N) (d : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    forall (r : Z) (d4 : DS) (s : PStateA) (RNG : footprint) (ms : machine_state),
      arm_clampQA F RNG0 k d m0 T sn st fsv gp tp s0 (r, d4) s RNG ms ->
      ImplA.implMDA RNG (accountD (Z.of_N k) r d4) s
        (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                               /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
        ms.
  Proof.
    intros F RNG0 k d m0 T sn st fsv gp tp s0 AOK ESP HK BOK BLE BSK r d4 s RNG ms HQ.
    unfold arm_clampQA in HQ. cbn [fst snd] in HQ.
    destruct HQ as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5
                    & t3 & t4 & t5 & t6 & FR & fc & EMS & RB & E).
    destruct E as (FPK & RV6 & RS1 & MI & AF & AK & PR & DI & AFR & FC). subst ms.
    exact (arm_clamp_closeA F RNG0 RNG k r d d4 s T X hv sn st h2 fsv m0 m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC).
  Qed.

  (** THE TAIL ENTRY target_run+0x566c: s4 = the op index, s8 = the rc [fst p] in 0 .. 2 (an arm that sets the rc
      itself enters here) *)
  Definition arm_tailQA (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                             (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 (fst p)) t3 t4 t5 t6)
                 FR (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)
        /\ 0 <= fst p <= 2
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_tailQ_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (rcv : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    0 <= rcv <= 2 -> arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_tailQA F RNG0 k d0 m0 T sn st fsv gp tp s0 (rcv, d4) s RNG
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 rcv)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros RB E. unfold arm_tailQA. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [exact RB| exact E].
  Qed.

  Lemma arm_tailQ_closeA : forall (F : actxA) (RNG0 : footprint) (k : N) (d : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    forall (rcv : Z) (d4 : DS) (s : PStateA) (RNG : footprint) (ms : machine_state),
      arm_tailQA F RNG0 k d m0 T sn st fsv gp tp s0 (rcv, d4) s RNG ms ->
      ImplA.implMDA RNG (accountD (Z.of_N k) rcv d4) s
        (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                               /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
        ms.
  Proof.
    intros F RNG0 k d m0 T sn st fsv gp tp s0 AOK ESP HK BOK BLE BSK rcv d4 s RNG ms HQ.
    unfold arm_tailQA in HQ. cbn [fst snd] in HQ.
    destruct HQ as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5
                    & t3 & t4 & t5 & t6 & FR & fc & EMS & RB & E).
    destruct E as (FPK & RV6 & RS1 & MI & AF & AK & PR & DI & AFR & FC). subst ms.
    exact (arm_tail_closeA F RNG0 RNG k rcv d d4 s T X hv sn st h2 fsv m0 m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC).
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** EDITION 3 (         draft for            ,           , ADDITIVE;           's              ; for rows A_A00 /
      A_A14 / A_A25 / A_A26): THE SELF-ACCOUNTING CLOSES for rc 0 and rc 1, 11-15 names (       , relabel e7
      l.442-1031): [cnt_closeA], [arm_cnt0_evtA] / [arm_cnt1_evtA], [arm_selfQA] + [arm_selfQ_introA], [arm_selfQ8A] +
      [arm_selfQ8_introA] + [arm_selfQ8_ofA]; over         's A_tr_tailA edition 3 (A_tr_cnt0 / A_tr_cnt1 at
      target_run+0x5698 / +0x56b4, INSIDE the tail block, and acct_cnt0 / acct_cnt1). An arm that stores last_rc and the
      digest itself (A14_accA's accA_rc0 / accA_rc1) jumps to the counter of its rc; these take it to the contract's post.
      NO arm_cnt2_evtA: rc 2 has one route, Pf/A_A16_walk.sdA_skip + A_tr_skipA. [aframe_vstoresA] is a new small lemma
      (the frame after the arm's own V stores), used by the two evt lemmas.
      r2 roles: a counter's entry register file is [arm_regs8A] (s8 free: arm 14 enters the rc 1 counter with s8 = its
      stream; [arm_regsA] is the instance s8 = FB + 160, [arm_regs8A_regsA]) with s4 free (the counter reads no op). The
      four frame words come from [aframe_tail_slotsA] at the memory after the arm's own V stores (the frame lies above V,
      as in [acct_closeA]; 11-15's aframe_acctWA / V_below_frameA are not needed). [arm_selfQA]: arm_regsA with s4 = the
      op index (11-15: s5), parameters gp tp s0 (r2: no s10, as arm_tailQA); [arm_selfQ8A]: arm_regs8A, s8 free;
      [arm_selfQ8_ofA]: arm_selfQA is its instance s8 = FB + 160. Everything above this comment is e2 unchanged. *)
  (* ------------------------------------------------------------------ *)

  (** [cnt_closeA]: the memory side, the arm's stores and the counter's composed (11-15 word for word) *)
  Lemma cnt_closeA : forall F RNG (d4 : DS) s m1 m m' (c : vmc) LA LBL errv op rcv T X hv sn st h2 fsv,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo librep hp AI glob_shzA F RNG d4 s m1 c LA LBL errv ->
    aframeA F T X hv sn st h2 fsv m1 -> afkA F m1 ->
    0 <= rcv <= 2 ->
    d_n_ok d4 < d_budget d4 -> d_n_liberr d4 < d_budget d4 -> d_n_skip d4 < d_budget d4 ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m1 m -> wmono psegs m1 m ->
    VAT psegs m' (V_A F) (acct_vmcA c op rcv) ->
    munch [(V_A F + 88, V_A F + 120)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    MemInvA librep hp AI glob_shzA F RNG (account_funA op rcv d4) s m'
    /\ aframeA F T X hv sn st h2 fsv m' /\ afkA F m' /\ presFA AI F (winArmA F) m1 m'.
  Proof.
    intros F RNG d4 s m1 m m' c LA LBL errv op rcv T X hv sn st h2 fsv AOK ESP MO AF AK RB B1 B2 B3 MU1 WM1 V' MU2 WM2 MI'.
    eapply (acct_closeA F RNG d4 s m1 m' c LA LBL errv op rcv T X hv sn st h2 fsv AOK ESP MO AF AK RB B1 B2 B3 V').
    - eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2].
      unfold sub_fp; cbn [outside]; intros; lia.
    - eapply wmono_trans; [exact WM1| exact WM2].
    - exact MI'.
  Qed.

  (** the frame after the arm's own stores into V's window (the frame lies above V, as in [acct_closeA]) *)
  Lemma aframe_vstoresA : forall F T X hv sn st h2 fsv m1 m,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    aframeA F T X hv sn st h2 fsv m1 ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m1 m ->
    aframeA F T X hv sn st h2 fsv m.
  Proof.
    intros F T X hv sn st h2 fsv m1 m AOK ESP AF MU.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
    assert (DJ : forall A0 k0, (A0 + k0 <= V_A F \/ V_A F + A_V_SIZE <= A0) ->
                   disjoint_from [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] A0 k0).
    { intros A0 k0 H. cbn [disjoint_from]. unfold A_V_SIZE in H. lia. }
    unfold aframeA in *. eapply rw_cells_munchD; [exact AF| exact MU|]. apply DJ. right.
    unfold A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
  Qed.

  (** + 0x5698: rc = 0 *)
  Lemma arm_cnt0_evtA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (d d4 : DS) (s : PStateA) (c : vmc)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m1 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvAc librep hp AI glob_shzA F RNG d4 s m1 c -> aframeA F T X hv sn st h2 fsv m1 -> afkA F m1 ->
    presFA AI F (winArmA F) m0 m1 ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m1 m -> wmono psegs m1 m -> mem_inv psegs m ->
    VAT psegs m (V_A F) (set_drcA c (acct_digestA (mv_digest c) (Z.of_N k) 0) 0) ->
    ExecF.evtF psegs RNG
      (fun ms' => fpk (ac_L F) RNG0 RNG
                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0
                       (tt, account_funA (Z.of_N k) 0 d4) s RNG ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_CNT0) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MC AF AK PR DI AFR HK BOK BLE BSK FC MU1 WM1 MIm Vm.
    apply (MemInvAc_iff librep hp AI glob_shzA) in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RVV & VIM
                       & VAB & _).
    pose proof MO as (V & REL & WF & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G13 & G14 & G15 & _).
    pose proof (vw_budget _ WF) as WB. pose proof (vw_step_max _ WF) as WSM.
    pose proof (af_n_ok _ _ AFR) as AOKn. pose proof (af_n_liberr _ _ AFR) as ALEn. pose proof (af_n_skip _ _ AFR) as ASKn.
    pose proof (af_budget _ _ AFR) as ABu.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
    pose proof (aframe_vstoresA F T X hv sn st h2 fsv m1 m AOK ESP AF MU1) as AFm.
    destruct (aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AFm) as (SL384 & SL416 & SL520 & SL528).
    pose proof (set_drcA_wf c (acct_digestA (mv_digest c) (Z.of_N k) 0) 0 WFC (acct_digestA_range _ _ _) ltac:(lia)) as WFm.
    change (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply (A_tr_cnt0 RNG _ (ac_s1 F) (V_A F) (ac_fr F + 160) (set_drcA c (acct_digestA (mv_digest c) (Z.of_N k) 0) 0) m FR fc
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F + 192))
             t3 t4 t5 t6).
    - exact VIM.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A in *. lia.
    - exact Vm.
    - exact WFm.
    - exact RV6.
    - exact MIm.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - exact RS1.
    - exact SL384.
    - exact SL520.
    - unfold set_drcA. cbn [mv_n_ok]. rewrite G13, AOKn. lia.
    - intros m' y10 y11 V' MU' WM' MI'. apply ExecF.evtF_done.
      rewrite acct_cnt0 in V'.
      assert (B4 : d_n_ok d4 < d_budget d4 /\ d_n_liberr d4 < d_budget d4 /\ d_n_skip d4 < d_budget d4) by lia.
      destruct B4 as (B4a & B4b & B4c).
      destruct (cnt_closeA F RNG d4 s m1 m m' c LA LBL errv (Z.of_N k) 0 T X hv sn st h2 fsv AOK ESP MO AF AK ltac:(lia)
                  B4a B4b B4c MU1 WM1 V' MU' WM' MI') as (MI2 & AF2 & AK2 & PR2).
      split; [exact FPK|].
      unfold arm_postA.
      exists ra, t0, t1, t2, y10, y11, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, t3, t4, t5, t6, X, hv, h2, FR, fc, m'.
      split; [reflexivity|]. split; [exact FC|]. split; [exact MI2|]. split; [exact AF2|]. split; [exact AK2|].
      split; [eapply presFA_trans; [exact PR| exact PR2]|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp.ASpPure.fl_relA.
      exists 0, d4. split; [lia|]. split; [exact DI|]. split; [exact AFR| reflexivity].
  Qed.

  (** + 0x56b4: rc = 1 *)
  Lemma arm_cnt1_evtA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (d d4 : DS) (s : PStateA) (c : vmc)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m1 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvAc librep hp AI glob_shzA F RNG d4 s m1 c -> aframeA F T X hv sn st h2 fsv m1 -> afkA F m1 ->
    presFA AI F (winArmA F) m0 m1 ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m1 m -> wmono psegs m1 m -> mem_inv psegs m ->
    VAT psegs m (V_A F) (set_drcA c (acct_digestA (mv_digest c) (Z.of_N k) 1) 1) ->
    ExecF.evtF psegs RNG
      (fun ms' => fpk (ac_L F) RNG0 RNG
                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0
                       (tt, account_funA (Z.of_N k) 1 d4) s RNG ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_CNT1) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MC AF AK PR DI AFR HK BOK BLE BSK FC MU1 WM1 MIm Vm.
    apply (MemInvAc_iff librep hp AI glob_shzA) in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RVV & VIM
                       & VAB & _).
    pose proof MO as (V & REL & WF & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G13 & G14 & G15 & _).
    pose proof (vw_budget _ WF) as WB. pose proof (vw_step_max _ WF) as WSM.
    pose proof (af_n_ok _ _ AFR) as AOKn. pose proof (af_n_liberr _ _ AFR) as ALEn. pose proof (af_n_skip _ _ AFR) as ASKn.
    pose proof (af_budget _ _ AFR) as ABu.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
    pose proof (aframe_vstoresA F T X hv sn st h2 fsv m1 m AOK ESP AF MU1) as AFm.
    destruct (aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AFm) as (SL384 & SL416 & SL520 & SL528).
    pose proof (set_drcA_wf c (acct_digestA (mv_digest c) (Z.of_N k) 1) 1 WFC (acct_digestA_range _ _ _) ltac:(lia)) as WFm.
    change (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply (A_tr_cnt1 RNG _ (ac_s1 F) (V_A F) (ac_fr F + 160) (set_drcA c (acct_digestA (mv_digest c) (Z.of_N k) 1) 1) m FR fc
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F + 192))
             t3 t4 t5 t6).
    - exact VIM.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A in *. lia.
    - exact Vm.
    - exact WFm.
    - exact RV6.
    - exact MIm.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - exact RS1.
    - exact SL520.
    - unfold set_drcA. cbn [mv_n_liberr]. rewrite G14, ALEn. lia.
    - intros m' y10 y11 V' MU' WM' MI'. apply ExecF.evtF_done.
      rewrite acct_cnt1 in V'.
      assert (B4 : d_n_ok d4 < d_budget d4 /\ d_n_liberr d4 < d_budget d4 /\ d_n_skip d4 < d_budget d4) by lia.
      destruct B4 as (B4a & B4b & B4c).
      destruct (cnt_closeA F RNG d4 s m1 m m' c LA LBL errv (Z.of_N k) 1 T X hv sn st h2 fsv AOK ESP MO AF AK ltac:(lia)
                  B4a B4b B4c MU1 WM1 V' MU' WM' MI') as (MI2 & AF2 & AK2 & PR2).
      split; [exact FPK|].
      unfold arm_postA.
      exists ra, t0, t1, t2, y10, y11, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, t3, t4, t5, t6, X, hv, h2, FR, fc, m'.
      split; [reflexivity|]. split; [exact FC|]. split; [exact MI2|]. split; [exact AF2|]. split; [exact AK2|].
      split; [eapply presFA_trans; [exact PR| exact PR2]|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp.ASpPure.fl_relA.
      exists 1, d4. split; [lia|]. split; [exact DI|]. split; [exact AFR| reflexivity].
  Qed.

  (** AN ARM THAT DOES THE ACCOUNTING's TWO STORES ITSELF: the walk's post is at the arm's OWN address [PC], where its
      accounting piece starts, with s4 = the op index and the rc [rcv] known; from there the top goes by
      [implMDA_modifyA], the arm's own piece (A14_accA, with the digest lemmas [acct_digest_rc0A] / [acct_digest_rc1A])
      and [arm_cnt0_evtA] / [arm_cnt1_evtA] *)
  Definition arm_selfQA (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) (PC rcv : Z) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 t3 t4 t5 t6)
                 FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)
        /\ fst p = rcv
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_selfQ_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (PC rcv : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_selfQA F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv (rcv, d4) s RNG
      (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 t3 t4 t5 t6)
          FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros E. unfold arm_selfQA. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [reflexivity| exact E].
  Qed.

  (** [arm_selfQA] with s8 FREE (11-15 r3's form, on r2's register file): an accounting piece entered with s8 not the
      fake frame's word (arm 14's rc 1 piece +0x38cc is note_msg's return, s8 = the stream; the counters reload s8) *)
  Definition arm_selfQ8A (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) (PC rcv : Z) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8
                             t3 t4 t5 t6)
                 FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)
        /\ fst p = rcv
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_selfQ8_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (PC rcv : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_selfQ8A F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv (rcv, d4) s RNG
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8 t3 t4 t5 t6)
          FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros E. unfold arm_selfQ8A. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, s8, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [reflexivity| exact E].
  Qed.

  (** the predicate with s8 = the fake frame's word FB + 160 is an instance *)
  Lemma arm_selfQ8_ofA : forall F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv p s' RNG' ms',
    arm_selfQA F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv p s' RNG' ms' ->
    arm_selfQ8A F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv p s' RNG' ms'.
  Proof.
    intros F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv p s' RNG' ms' H. unfold arm_selfQA in H.
    destruct H as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5
                   & t3 & t4 & t5 & t6 & FR & fc & EMS & ER & E).
    unfold arm_selfQ8A.
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, (Z_to_bv 64 (ac_fr F + 160)),
           t3, t4, t5, t6, FR, fc.
    split; [rewrite arm_regs8A_regsA; exact EMS|]. split; [exact ER| exact E].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** EDITION 4 (         draft for            ,           , ADDITIVE;          's ask       ): THE rc 1 ENTRY WITH THE
      OP INDEX IN s3. The shared rc 1 accounting piece target_run+0x38cc (note_msg's return; A14_accA.accA_rc1, also
      Pf/A_A03_rows.a3A_x) xors s3: arms 3 and 14 copy the op there before `jal note_msg` (`mv s3,s5`), and s4 then holds
      the arm's rc, s8 its stream. [arm_selfQ8A] (e3, the 11-15 shape: s4 = the op) does not fit that entry; [arm_selfQ3A]
      is the predicate at it: [arm_regs8A] with s3 = the op index, s4 / s5 / s8 free. From it the top goes by
      [implMDA_modifyA], accA_rc1 (the digest by [acct_digest_rc1A]) and [arm_cnt1_evtA] (whose entry has s3, s4 and s8
      free). Everything above this comment is e3 (2b7bc696) unchanged. *)
  (* ------------------------------------------------------------------ *)
  Definition arm_selfQ3A (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) (PC rcv : Z) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (Z.of_N k)) s4 s5 s8
                             t3 t4 t5 t6)
                 FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)
        /\ fst p = rcv
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_selfQ3_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (PC rcv : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_selfQ3A F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv (rcv, d4) s RNG
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (Z.of_N k)) s4 s5 s8 t3 t4 t5 t6)
          FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros E. unfold arm_selfQ3A. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s4, s5, s8, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [reflexivity| exact E].
  Qed.
End TailClose.
