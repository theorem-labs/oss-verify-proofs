(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                         (               ; DRAFT): D17b/DUAU/Tr2/Sp/A_fr_T.v = the frame proof of the AU (ASan+UBSan)
   prologue fragment ASpFrags.frag_T_stmtA, target_run+0x0 -> the repeat head +0x534, over the walk texts Sp/A_tr_T0 ..
   A_tr_T4 (            ) and the 11-15 route D17b/Both/DUA/Sp/A_fr_T.v. Calls: __asan_stack_malloc_5 (Hypothesis SMALLOC :
   D6A/FrameOccA.stack_malloc_occ6a at class 5, through ASpKitX.smallocA_spec;                   ), __asan_set_shadow_f8 /
   _00 (sites/au/setshA_spec_r2 ed.2), tramp_alloc_extend (                                   /                     ).
   Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtMemsetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_T0 A_tr_T1 A_tr_T2 A_tr_T3 A_tr_T4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA A_hclearA A_ksiteA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require setshA_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_allocinj_extend_null_spec_r2 A_allocinj_extend_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad VmCells VmRepA ArmSpecA DslRunD DriverD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_fr_T () := KReplay.lz_vm "##<JI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z!sD/!sd$5Peano2le00K!s~;3nat02!sEA1C!sE;6length!tF3Logic2eq00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees6Common3Dsl8DslBytes4byte!sxkState9sched_ext!uY,5Lists7ListDef6firstn!sE;5skipnK!w|A1C46Stdlib9micromega;ZifyClasses7rew_iffC5!sM&6ZArith6BinInt1Z2leK!xg?2!sD=8positive!sKI3!t6@!u?C5mkrelI!yc@0!u\<6of_nat!sF34Znat5Nat2Z6inj_!v&/!z,21I!tn5:ZM!ty,!sw$!yK$00K!sR56VarMap1t!sp8!sD,!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!~s=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!z'/!uO81!sF<6option02!uQF3!v|<8B!sJ&C!yM@CZ!sT$Checker_sou!wY?bool!#6n=!sF%1!t@A=!t@0C!zI<4find!#4'A2C!|<78eq_ind_r!||,N!}D+Nat1N6to_nat!~n>N02!#8,o6ltakeNC9!szZ7DslSpec8KitFacts=!sw%_!#7i$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBo c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

(* hide a fact from lia (a `clear - ..; unfold id in *` brings it back where it is needed) *)
Local Ltac hideT H := lazymatch type of H with ?T => change (id T) in H end.

(** a stack fact over a shorter range (11-15 A_fr_T.stk_subT) *)
Lemma stk_subT : forall m lo hi hi', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m lo hi -> lo <= hi' <= hi ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m lo hi'.
Proof. intros m lo hi hi' (S0 & S1 & S2) H. split; [exact S0|]. split; [lia|]. intros a Ha. apply S2. lia. Qed.

(** a stack fact over a higher bottom (11-15 A_fr_T.stk_subloT) *)
Lemma stk_subloT : forall m lo lo' hi, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m lo hi -> lo <= lo' <= hi ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m lo' hi.
Proof. intros m lo lo' hi (S0 & S1 & S2) H. split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia. Qed.

(** the spine's slot record from its four runs' word values (14 | 7 | 15 | 14, ASpFrame.slotsA_run1 .. 4) *)
Definition of_runsT (l1 l2 l3 l4 : list Z) : ASpFrame.trslotsA :=
  ASpFrame.TRSA (nth 0 l1 0) (nth 1 l1 0) (nth 2 l1 0) (nth 3 l1 0) (nth 4 l1 0) (nth 5 l1 0) (nth 6 l1 0)
    (nth 7 l1 0) (nth 8 l1 0) (nth 9 l1 0) (nth 10 l1 0) (nth 11 l1 0) (nth 12 l1 0) (nth 13 l1 0)
    (nth 0 l2 0) (nth 1 l2 0) (nth 2 l2 0) (nth 3 l2 0) (nth 4 l2 0) (nth 5 l2 0) (nth 6 l2 0)
    (nth 0 l3 0) (nth 1 l3 0) (nth 2 l3 0) (nth 3 l3 0) (nth 4 l3 0) (nth 5 l3 0) (nth 6 l3 0) (nth 7 l3 0)
    (nth 8 l3 0) (nth 9 l3 0) (nth 10 l3 0) (nth 11 l3 0) (nth 12 l3 0) (nth 13 l3 0) (nth 14 l3 0)
    (nth 0 l4 0) (nth 1 l4 0) (nth 2 l4 0) (nth 3 l4 0) (nth 4 l4 0) (nth 5 l4 0) (nth 6 l4 0)
    (nth 7 l4 0) (nth 8 l4 0) (nth 9 l4 0) (nth 10 l4 0) (nth 11 l4 0) (nth 12 l4 0) (nth 13 l4 0).

(* the word values of a run of C8 (Z_to_bv 64 _) cells *)
Local Ltac zs_ofT cs :=
  lazymatch cs with
  | nil => constr:(@nil Z)
  | cons (C8 (Z_to_bv 64 ?z)) ?r => let t := zs_ofT r in constr:(cons z t)
  end.

(* a goal's one cells-size term as the literal n *)
Local Ltac szgT n :=
  lazymatch goal with
  | |- context [Z.of_nat (cells_size ?cs)] => replace (Z.of_nat (cells_size cs)) with n by (vm_compute; reflexivity)
  end.

(** the complement slot (`not`, folded by zstep) as slots_ctxA's 2^64 - 1 - x *)
Lemma lxor_onesT : forall x, 0 <= x < 2 ^ 64 -> Z.lxor (Z.land x (2 ^ 64 - 1)) (2 ^ 64 - 1) = 2 ^ 64 - 1 - x.
Proof.
  intros x H.
  assert (O : Z.ones 64 = 2 ^ 64 - 1) by reflexivity.
  rewrite <- O. rewrite Z.land_ones by lia.
  assert (E : Z.lxor (x mod 2 ^ 64) (Z.ones 64) = Z.land (Z.lnot x) (Z.ones 64)).
  { apply Z.bits_inj'; intros n Hn. rewrite Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases n 64) as [L|L].
    - rewrite Z.mod_pow2_bits_low, Z.ones_spec_low by lia. destruct (Z.testbit x n); reflexivity.
    - rewrite Z.mod_pow2_bits_high, Z.ones_spec_high by lia. rewrite andb_false_r. reflexivity. }
  rewrite E, Z.land_ones, Z.lnot_eq_pred_opp, O by lia.
  rewrite <- (Z.mod_add (- x - 1) 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

(** config[0]'s bit fields as target_run computes them (11-15 A_fr_T.c0_fieldsT; here decided over the 256 values) *)
Lemma c0_fieldsT : forall c0, 0 <= c0 < 256 ->
  Z.land c0 3 = c0 mod 4 /\ Z.land (Z.shiftr c0 2) 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.zb (Z.testbit c0 2)
  /\ Z.shiftl 1024 (Z.land (Z.land (Z.shiftr c0 2) 6) 63) = Z.shiftl 1024 (2 * ((c0 / 8) mod 4)).
Proof.
  intros c0 H.
  assert (HB : forallb (fun n : nat => let c := Z.of_nat n in
                 (Z.land c 3 =? c mod 4)
                 && (Z.land (Z.shiftr c 2) 1 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.zb (Z.testbit c 2))
                 && (Z.shiftl 1024 (Z.land (Z.land (Z.shiftr c 2) 6) 63) =? Z.shiftl 1024 (2 * ((c / 8) mod 4))))
                 (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in HB. specialize (HB (Z.to_nat c0) ltac:(apply in_seq; lia)). cbv zeta in HB.
  rewrite Z2Nat.id in HB by lia. rewrite !andb_true_iff, !Z.eqb_eq in HB. tauto.
Qed.

(** a free fake-frame slot of class c stays free with one more frame of another class (11-15 A_fr_T) *)
Lemma sm_free_subT : forall L LB LF c c' F, c <> c' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L (LB ++ LF) c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L (LF ++ [FKBo c' F]) c.
Proof.
  intros L LB LF c c' F NE (pos & Hp & NI). exists pos. split; [exact Hp|]. intros Hin.
  apply in_app_or in Hin as [Hin|[E|[]]]; [apply NI, in_or_app; right; exact Hin|]. injection E; intros; congruence.
Qed.
Lemma sm_free2_subT : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} L LB LF c c' F, c <> c' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.sm_free2A L (LB ++ LF) c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.sm_free2A L (LF ++ [FKBo c' F]) c.
Proof.
  intros rc L LB LF c c' F NE (p1 & p2 & H1 & H2 & H12 & N1 & N2). exists p1, p2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H12|]. split.
  - intros Hin. apply in_app_or in Hin as [Hin|[E|[]]]; [apply N1, in_or_app; right; exact Hin|]. injection E; intros; congruence.
  - intros Hin. apply in_app_or in Hin as [Hin|[E|[]]]; [apply N2, in_or_app; right; exact Hin|]. injection E; intros; congruence.
Qed.

(** byte-list cuts and one-byte facts (11-15 A_fr_T, on the AU image) *)
Lemma bytes_at_skipnT : forall m A bs k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs -> (k <= length bs)%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk. rewrite <- (firstn_skipn k bs) in H.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app psegs m A _ _)) in H. destruct H as [_ H].
  rewrite length_firstn, Nat.min_l in H by exact Hk. exact H.
Qed.
Lemma bytes_at_firstnT : forall m A bs n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app psegs m A _ _)) in H. destruct H as [H _]. exact H.
Qed.
Lemma firstn2_skipn2T : forall {X : Type} (l : list X) d, (4 <= length l)%nat -> firstn 2 (skipn 2 l) = [nth 2 l d; nth 3 l d].
Proof. intros X l d H. do 4 (destruct l as [|? l]; [cbn in H; lia|]). reflexivity. Qed.
Lemma u8ro_oneT : forall m a b, 0 <= a -> a + 1 <= 2^64 -> m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = Some b ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m a [b].
Proof.
  intros m a b H0 H1 E. unfold u8ro, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at. split; [exact H0|]. split; [cbn; lia|].
  intros i Hi. destruct i as [|i]; [| cbn in Hi; lia]. cbn [nth_error]. rewrite Z.add_0_r.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd. rewrite E. reflexivity.
Qed.
Lemma ro1_of_bytesT : forall m a b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m a [b] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells psegs m a [C1 b].
Proof. intros m a b H. split; [cbn; repeat split; exact I| cbn; exact H]. Qed.
Lemma ro2_of_bytesT : forall m a b0 b1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m a [b0; b1] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells psegs m a [C1 b0; C1 b1].
Proof. intros m a b0 b1 H. split; [cbn; repeat split; exact I| cbn; exact H]. Qed.
(** bytes inside live blocks across a call that keeps them (FrameA.fk_keep) *)
Lemma bytes_at_fk_keepT : forall LB m m' A bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m' ->
  (forall i, (i < length bs)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB (A + Z.of_nat i)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' A bs.
Proof.
  intros LB m m' A bs (H0 & H1 & H) FK IN. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd.
  assert (E : m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i))).
  { apply FK; [lia| left; exact (IN i Hi)]. }
  rewrite E. reflexivity.
Qed.

(** the extension schedule of a config (11-15 D17b/DU/Sp/U_fr_T l.67-81, not on r2's path:     local copies) *)
Lemma sched_ext_firstn_skipnT : forall cfg : list Z, (2 <= length cfg)%nat -> sched_ext cfg = firstn 4096 (skipn 2 cfg).
Proof.
  ltac2:(KReplay.run1z (kr_t_A_fr_T ()) [] "#%twp%1p'2g0000S10g000PS11O1g000nS12g001HS13Q13g001gS14O1O1S15g002FS16Q11f0O2O2S17Q10Q11Q17g002fS18Q!sz$3@S19!sz$4RS1:f!t-%5iS1;!sU$3!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%U5O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$:S1<g006HS1=Q11Q15f1O3O3O3i201HpB1120f1Q12Q15Q16Q11g006fS1>Q11O1O2O2g007FS1?!sK'4!s9%mS1@g008IS1Ag008gS1Bg009LS1C!tH%Dg00:1S1EO2S1Fg00:OS1Gg00;4S1H!t]$2g00;SS1IQ!ss$<3S1J!t3$Dg00<US1K!sM$DO2S1LQ14Q1EQ!s:&EO2O<f0O4Q1Fp-0Q1>g00<oS1MO1Q10Q1MO1g00=[S1NQ!%cu%>9S1O!s3+WS1Pg00?;S1Q!s;'?fS1Rg00@ES1SQ1Sg00@eS1Tg00AES1UQ!sQ&Q1RQ!sG$Q!sB%iS1V!v[%BTS1W!u+,Xg00C7S1YQ!s<&EO2O4g00C^S1ZO7g00D>S1[Q1S!tO$D`!t17f2O6S1\O8g00ED!sH,TO2S1]g00Eff0f2Q1Kg00FXS1^g00G8S1_O2Q18Q!s6%Xf0f2O2Q1_O3dg00HD!t`%!y&$4S1`i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__p1pB0124!wK$Ff1pB1000!yq$4f0!tL$0Q19O1Q1:Q!yn'1Q!%g>%<Q!zX'!sB+!z^$f1O2i257__arith!t?$5i262H0!s2$6!tC$!%hY$0!v+&!s4%!{10HcS1aQ11f2f0O3O2!v,&!t_-!sD$3f1O3S1b!tf9b!ta%!|<&0!t1/!sf&1!u3-!t2$!|<+3Q14O1O2Q1@Q1DQ1AQ!|,$2S1cQ1GQ!{n'Q!{i$Q!{d'Q1L!sa'!sY'!{^'!sg'!{c'c!{c%Q!{^/Q!{Y&Q!{T&Q1P!yl7Q!{69Q!{1$Q1XQ!zt,!tD+4Q1ZO7Q!zo&Q1\O8Q1]Q1`!yJ%!y>%!y5%!y,-c!y,C!vd$4!vd,S1d!wR9d!y5,!y&%!x|<!wk45!ws'!xy$3!#52%IC!tW,;Q19g00Iag00JAQ1B!s%FC!#6{>eO1f1O3!t0,!ul+f0!uT7!tn$7!zS+2!uc%!#7V$71l!u\$7!xx$!u%-!sj76!s-&2!#8>$S1f!s,%g!uj$J_Q19Q1ef1O3g00L3!s5,O6!wa3fO1Q1gO3e!w&%i281!s1%8i291b!s1$9!vs$2i2:1zn1011270102012112:127!u0%i2;1a!s1$;!sW%!sR8f0O1!t:'<3cfg!s3$<o").
Qed.
Lemma sched_ext_shortT : forall cfg : list Z, (length cfg <= 2)%nat -> sched_ext cfg = [].
Proof. intros cfg H. destruct cfg as [|a [|b [|c e]]]; cbn in H; try lia; try reflexivity. Qed.
Lemma firstn_min_lenT : forall {X} (n : nat) (l : list X), firstn n l = firstn (Nat.min n (length l)) l.
Proof.
  intros X n l. destruct (Nat.le_gt_cases n (length l)) as [LE|GT].
  - rewrite Nat.min_l by exact LE. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all, firstn_all2 by lia; reflexivity.
Qed.

(** one write phase keeps every address outside its window; phases compose (11-15 A_fr_T.eqon_munchT / eqon_transT) *)
Lemma eqon_munchT : forall W (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) a,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m' ->
  0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W a ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m m' a.
Proof.
  intros W m m' a MU WM Ha O. split; [apply MU; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; exact O| apply WM].
Qed.
Lemma eqon_transT : forall (m1 m2 m3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) a,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m1 m2 a ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m2 m3 a ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m1 m3 a.
Proof. intros m1 m2 m3 a [E1 W1] [E2 W2]. split; [rewrite E2; exact E1| intros Xw; apply W2, W1, Xw]. Qed.

(** a filled zero shadow window as shz0 (11-15 A_fr_T.shz0_of_filledT) *)
Lemma shz0_of_filledT : forall m P len lo n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P = lo ->
  Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) = n -> 0 <= lo -> lo + n <= 2^64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.filled m lo (lo + n) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m P len.
Proof.
  intros m P len lo n E N L0 L1 F. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at. rewrite E. rewrite repeat_length. split; [lia|]. split; [lia|].
  intros i Hi. rewrite nth_error_repeat by exact Hi. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd. rewrite F; [reflexivity|].
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. lia.
Qed.

(** shz across addresses that keep their bytes (11-15 A_fr_T.shz_eqonT) *)
Lemma shz_eqonT : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) P len,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m P len ->
  (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= a <
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m m' a) -> 0 <= P -> 0 < len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m' P len.
Proof.
  intros m m' P len (r & LAST & U) E P0 L0. exists r. split; [exact LAST|]. unfold u8ro in *.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.bytes_at_eqon; [exact U|].
  intros a Ha. apply E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz_bytes in Ha.
  rewrite length_app, repeat_length in Ha. cbn [length] in Ha.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz_pos P len P0 L0). lia.
Qed.

(** a filled window is mapped; a filled window outside a write phase stays filled *)
Lemma filled_mappedT : forall m lo hi bb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.filled m lo hi bb ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m lo (hi - lo).
Proof. intros m lo hi bb F x Hx. rewrite (F x ltac:(lia)). discriminate. Qed.
Lemma filled_munchT : forall W m m' lo hi bb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' ->
  (forall a, lo <= a < hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.filled m lo hi bb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.filled m' lo hi bb.
Proof. intros W m m' lo hi bb MU O F x Hx. rewrite (MU x (O _ Hx)). apply F, Hx. Qed.

(** a zero, writable shadow window (ShadowA.shz0 + ShadowWrA.shw) as one byte block *)
Lemma shz_rwA : forall m P len,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P)
    [CB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len)
        (repeat (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len))].
Proof.
  intros m P len HZ HW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in HZ.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in HW.
  split; [split|].
  - cbn. split; [apply repeat_length| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HZ.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact HW.
Qed.

(* one rw_cells fact carried across a write phase (Lib.Frame.rw_cells_transport), its disjointness by lia *)
Local Ltac transT H MU WM :=
  let H' := fresh H "'" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ H MU WM
                ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      unfold id in *; repeat split; try exact I; lia)) as H';
  clear H; rename H' into H.
(* rw_cells across a write phase without reducing the sizes (big CB cells: the caller rewrites a precomputed size) *)
Local Ltac transTx H MU WM tac :=
  let H' := fresh H "'" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ H MU WM
                ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from]; tac)) as H';
  clear H; rename H' into H.
(* the one `Z.of_nat (cells_size cs)` in H as the literal n (vm_compute: cbn of unary sizes is slow) *)
Local Ltac szfixT H n :=
  lazymatch type of H with
  | context [Z.of_nat (cells_size ?cs)] => replace (Z.of_nat (cells_size cs)) with n in H by (vm_compute; reflexivity)
  end.
(* a bytes_at fact across a write phase (Lib.Frame.bytes_at_transport), the caller's tactic for the disjointness *)
Local Ltac btrTc H MU tac :=
  let H' := fresh H "'" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.bytes_at_transport psegs _ _ _ _ _ H MU
                ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from length Z.of_nat Pos.of_succ_nat Pos.succ]; tac)) as H';
  clear H; rename H' into H.
(* the same with the caller's tactic for the disjointness (a `clear - <facts>; ...; lia`: fast) *)
Local Ltac transTc H MU WM tac :=
  let H' := fresh H "'" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ H MU WM
                ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      tac)) as H';
  clear H; rename H' into H.

Section FrT.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis SMALLOC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 5.
  Hypothesis SETSHF8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.setshA_spec_r2.setshA_f8_r2_stmt.
  Hypothesis SETSH00 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.setshA_spec_r2.setshA_00_r2_stmt.
  Hypothesis TRAMPN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_null_spec_r2.A_aef_extend_null_spec_r2_stmt.
  Hypothesis TRAMPX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_spec_r2.A_aef_extend_spec_r2_stmt.
  (* as 11-15 A_fr_T / AU A_fr_R: glob_shzA kept by a phase that keeps the client ranges' shadow; the dsl.c data hull
     (the     cells and the two flags) is a client range *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None
           -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI <= snd iv.

  Lemma frT_presA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp : word),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (HP : AHEAPa L RNG (psa_m st) LB' m),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (ext : list byte),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 1024 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (TSc : id (S1 = SPE - 640 \/ S1 = SPE - 656)),
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 656 <= S1 <= SPE - 640),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : A mod 16 = 0),
    forall (X : Z),
    forall (XC : X = SPE + -656 /\ S1 = SPE + -640 \/ X = S1 + 536 /\ S1 = SPE + -656),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096))),
    forall (SH8 : id (shadow_of S1 + 80 <= shadow_of SPE)),
    forall (Fr : Z),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)))),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE)),
    forall (SF5 : Fr + 2048 <= S1 - 4096),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m6 : mem),
    forall (BK' : id (AddrAU.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (CP8 : 8 <= cap),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    forall (ABS6 : m6 (wa (AsanEmbed.shad A + 0)) = Some (Z_to_bv 8 0)),
    forall (EQS : shadow_of (A + 2) = AsanEmbed.shad A + 0),
    forall (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)),
    forall (EQS' : shadow_of (A + 2) = shadow_of A),
    forall (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo),
    forall (LY7u : AddrAU.img_hi <= ABase.al_fake L),
    forall (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096),
    forall (D8T : 8 * ((S1 - 4112) / 8) <= S1 - 4112 < 8 * ((S1 - 4112) / 8) + 8),
    forall (SX1 : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)),
    forall (SX4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112))),
    forall (SX5 : id (2147450880 <= shadow_of (S1 - 4112))),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (rest : list byte),
    forall (LR8 : id (length rest = (4096 - length (sched_ext (hdr_config Lc content)))%nat)),
    forall (m9 : mem),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    forall (SXB : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrAU.img_hi /\ ~ AddrAU.d_tramp_ext <= a < AddrAU.d_tramp_ext + 4096 /\ ~ AddrAU.d_tramp_armed + 16 <= a < AddrAU.d_tramp_armed + 24 /\ a <> AddrAU.d_dsl_alloc_armed /\ a <> AddrAU.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrAU.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (OFR : forall lo' hi' : Z, SPE - 656 <= lo' -> hi' <= SPE -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (SXS : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (S1 - 4112))),
    forall (OSH : forall lo' hi' : Z, shadow_of Fr <= lo' -> hi' <= shadow_of Fr + 256 -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (KEEP : forall a : Z, 0 <= a < 2 ^ 64 -> R a -> eqon m m9 a),
    forall (SZJ : Z.of_nat (cells_size [CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]) = 2024),
    forall (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60),
    forall (HP9 : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ LF ++ [FKBo A_TR_FKC Fr]) m9),
    let WA : list (Z * Z) :=  [(S1 - 4112, SPE); (ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (11571200 / 8))); (shadow_of (S1 - 4112), shadow_of S1); (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24); (AddrAU.d_dsl_alloc_armed, AddrAU.d_dsl_alloc_armed + 1); (AddrAU.d_fa_ready, AddrAU.d_fa_ready + 1)] in
    forall (DWA :  forall A' k : Z, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrAU.img_hi / 8 -> A' + k <= AddrAU.img_hi \/ 2147450880 <= A' -> A' + k <= AddrAU.d_tramp_ext \/ AddrAU.d_tramp_ext + 4096 <= A' -> A' + k <= AddrAU.d_tramp_armed + 16 \/ AddrAU.d_tramp_armed + 24 <= A' -> A' + k <= AddrAU.d_dsl_alloc_armed \/ AddrAU.d_dsl_alloc_armed + 1 <= A' -> A' + k <= AddrAU.d_fa_ready \/ AddrAU.d_fa_ready + 1 <= A' -> disjoint_from WA A' k),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of lo)),
    presFA AI {| ac_sp := S1; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} (winFA {| ac_sp := S1; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE) m m9.
  Proof.
    intros L RNG ra sp gp m st LB LF p A cap Lc content AB lo bitmap LB' HP CL CAP L0 L6 CAP8 EBM ext SPE SAB AB47 TL1 LO SP0 RA1 SP16 ESP RSP SPA S1 TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 Fr F0 F64 FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX4 SX5 FAK' rest LR8 m9 FAB2 SXB R OFR SXS OSH KEEP SZJ SVF HP9 WA DWA SX6. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    intros a Ha C. unfold aclientA, winFA in C. cbn [ac_sp ac_lb ac_fk ac_fr] in C.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize ASpFrame.A_TR_FKC) with 2048 in C.
    destruct C as [[C1 NW]|[(b & Hb & C)|[(b & Hb & C & NW)|[(C & NA)|(a' & [C|(b & Hb & C)] & NW & ->)]]]].
    - apply KEEP; [exact Ha|]. right; right; right; left. clear - C1 NW. lia.
    - apply KEEP; [exact Ha|]. right; right; left. exists (to_ablock b).
      split; [subst LB'; apply in_or_app; left; apply in_map; exact Hb| destruct b as [[q A0] k0]; exact C].
    - apply in_app_or in Hb as [Hb|[<-|[]]].
      + apply KEEP; [exact Ha|]. right; right; left. exists b. split; [subst LB'; apply in_or_app; right; exact Hb| exact C].
      + exfalso. apply NW. right. cbn in C. lia.
    - apply KEEP; [exact Ha|]. left. destruct C as (iv & IN & I1 & I2).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as X1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as X0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X1.
      unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA.
      clear - X0 X1 I1 I2 NA. repeat split; lia.
    - apply KEEP; [exact Ha|]. right; right; right; right; left. exists a'. split; [clear - C NW; lia| reflexivity].
    - apply in_app_or in Hb as [Hb|[<-|[]]].
      + destruct b as [[q|cl] A0 k0].
        * cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in C.
          destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A0 k0 a' HP (in_or_app _ _ _ (or_intror Hb)) HP9
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hb)))) C) as [E W].
          split; [exact E| intros _; exact W].
        * apply KEEP; [exact Ha|]. right; right; right; right; right. exists a'.
          split; [exists cl, A0, k0; split; [subst LB'; apply in_or_app; right; exact Hb| exact C]| reflexivity].
      + exfalso. apply NW. right. cbn in C. lia.
  Qed.

  Lemma frT_spctxA :
    forall (L : ABase.alayout),
    forall (ra sp gp : word),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (INB : In (p, A, cap) LB),
    forall (LFB : forall b : ABase.ablock, In b LF -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (FAKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free L LB' 3),
    forall (SMF0 : FrameOccA.sm_free L LB' 0),
    forall (SMF3b : sm_free2A L LB' 3),
    forall (ATR : atraces_okA L),
    forall (FBC : Forall (fun c : Z => 0 <= c < 256) content),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (ext : list byte),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (UM1 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U L)),
    forall (UM2 : In [ABase.AMALLOC_PC] (ABase.al_U L)),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 1024 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (TSc : id (S1 = SPE - 640 \/ S1 = SPE - 656)),
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 656 <= S1 <= SPE - 640),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : A mod 16 = 0),
    forall (X : Z),
    forall (XC : X = SPE + -656 /\ S1 = SPE + -640 \/ X = S1 + 536 /\ S1 = SPE + -656),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096))),
    forall (SH8 : id (shadow_of S1 + 80 <= shadow_of SPE)),
    forall (Fr : Z),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FAB : ABase.ablk Fr (Fr + 2048)),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)))),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE)),
    forall (SF5 : Fr + 2048 <= S1 - 4096),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m6 : mem),
    forall (BK' : id (AddrAU.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (CP8 : 8 <= cap),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    forall (ABS6 : m6 (wa (AsanEmbed.shad A + 0)) = Some (Z_to_bv 8 0)),
    forall (EQS : shadow_of (A + 2) = AsanEmbed.shad A + 0),
    forall (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)),
    forall (EQS' : shadow_of (A + 2) = shadow_of A),
    forall (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo),
    forall (LY7u : AddrAU.img_hi <= ABase.al_fake L),
    forall (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096),
    forall (D8T : 8 * ((S1 - 4112) / 8) <= S1 - 4112 < 8 * ((S1 - 4112) / 8) + 8),
    forall (SX1 : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)),
    forall (SX4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112))),
    forall (SX5 : id (2147450880 <= shadow_of (S1 - 4112))),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (rest : list byte),
    forall (LR8 : id (length rest = (4096 - length (sched_ext (hdr_config Lc content)))%nat)),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    forall (SXB : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrAU.img_hi /\ ~ AddrAU.d_tramp_ext <= a < AddrAU.d_tramp_ext + 4096 /\ ~ AddrAU.d_tramp_armed + 16 <= a < AddrAU.d_tramp_armed + 24 /\ a <> AddrAU.d_dsl_alloc_armed /\ a <> AddrAU.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrAU.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (OFR : forall lo' hi' : Z, SPE - 656 <= lo' -> hi' <= SPE -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (SXS : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (S1 - 4112))),
    forall (OSH : forall lo' hi' : Z, shadow_of Fr <= lo' -> hi' <= shadow_of Fr + 256 -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (SZJ : Z.of_nat (cells_size [CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]) = 2024),
    forall (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60),
    let WA : list (Z * Z) :=  [(S1 - 4112, SPE); (ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (11571200 / 8))); (shadow_of (S1 - 4112), shadow_of S1); (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24); (AddrAU.d_dsl_alloc_armed, AddrAU.d_dsl_alloc_armed + 1); (AddrAU.d_fa_ready, AddrAU.d_fa_ready + 1)] in
    forall (DWA :  forall A' k : Z, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrAU.img_hi / 8 -> A' + k <= AddrAU.img_hi \/ 2147450880 <= A' -> A' + k <= AddrAU.d_tramp_ext \/ AddrAU.d_tramp_ext + 4096 <= A' -> A' + k <= AddrAU.d_tramp_armed + 16 \/ AddrAU.d_tramp_armed + 24 <= A' -> A' + k <= AddrAU.d_dsl_alloc_armed \/ AddrAU.d_dsl_alloc_armed + 1 <= A' -> A' + k <= AddrAU.d_fa_ready \/ AddrAU.d_fa_ready + 1 <= A' -> disjoint_from WA A' k),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of lo)),
    spctx_okA {| ac_sp := S1; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := hdr_payload Lc content; k_cfg := hdr_config Lc content; k_repeats := 1 + nth 0 (hdr_config Lc content) 0 mod 4; k_terse := Z.testbit (nth 0 (hdr_config Lc content) 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 (hdr_config Lc content) 0 / 8) mod 4)) |} SPE.
  Proof.
    intros L ra sp gp LB LF p A cap Lc content AB lo bitmap LB' INB LFB FAKB SMF3 SMF0 SMF3b ATR FBC CL CAP L0 L6 CAP8 EBM ext SPE SAB AB47 TL1 LO SP0 RA1 UM1 UM2 SP16 ESP RSP SPA S1 TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 Fr F0 F64 FAB FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX4 SX5 FAK' rest LR8 FAB2 SXB R OFR SXS OSH SZJ SVF WA DWA SX6. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (AB536 : S1 + 536 <= AB).
    { exact (ASpFrags.spctx_ab_slotsA
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ACTXA S1 S1 Fr (bv_unsigned gp) (p, A, cap) LB LF
                  (A + 6 + Lc) (A + 2) lo AB L)
               SPE eq_refl ltac:(clear - LO TL1 AL; unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia) SP16 SAB). }
    unfold ASpFrags.spctx_okA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_okA, V_A, A_V_OFF, A_V_SIZE.
    cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_cfg
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_repeats OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_terse
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_step_max].
    unfold ab3_addr, ab3_size. cbn [fst snd].
    pose proof FAB as FABu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FABu.
    assert (FBCF : Forall (fun b : Z => 0 <= b < 256) (hdr_config Lc content))
      by (unfold hdr_config; apply Forall_firstn', Forall_skipn'; exact FBC).
    assert (FBP : Forall (fun b : Z => 0 <= b < 256) (hdr_payload Lc content))
      by (unfold hdr_payload; apply Forall_skipn'; exact FBC).
    assert (CLZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (hdr_config Lc content) = Lc)
      by (unfold hdr_config, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; rewrite length_firstn, length_skipn;
          clear - L0 L6; lia).
    assert (PLZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (hdr_payload Lc content) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength content - 6 - Lc)
      by (unfold hdr_payload, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; rewrite length_skipn; clear - L0 L6; lia).
    split.
    { split; [exact S32|]. split; [exact TL1|]. split; [unfold ARM_STACK_A in *; clear - TS LO; lia|].
      split; [exact AB536|]. split; [exact AB47|].
      split; [clear - F64; Z.div_mod_to_equations; lia|]. split; [exact INB|]. split; [clear - TS TOPB; lia|]. split; [exact FAKB|].
      split; [intros b Hb; apply in_app_or in Hb as [Hb|[<-|[]]];
              [exact (LFB b Hb)| cbn; change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize ASpFrame.A_TR_FKC) with 2048; exact FAB]|].
      split; [exists ASpFrame.A_TR_FKC; split; [apply in_or_app; right; left; reflexivity|
              change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize ASpFrame.A_TR_FKC) with 2048; lia]|].
      split; [exact (sm_free_subT L (map to_ablock LB) LF 3 ASpFrame.A_TR_FKC Fr ltac:(unfold ASpFrame.A_TR_FKC; lia) SMF3)|].
      split; [exact UM1|]. split; [exact UM2|].
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, SHB,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; clear - FABu AH; lia|].
      split; [clear - FABu; lia|]. split; [clear - SF5 TS SAB; lia|].
      split; [exact (sm_free_subT L (map to_ablock LB) LF 0 ASpFrame.A_TR_FKC Fr ltac:(unfold ASpFrame.A_TR_FKC; lia) SMF0)|].
      split; [exact (sm_free2_subT L (map to_ablock LB) LF 3 ASpFrame.A_TR_FKC Fr ltac:(unfold ASpFrame.A_TR_FKC; lia) SMF3b)| exact ATR]. }
    split; [apply in_or_app; right; left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact SP16|].
    split; [unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; clear - LO; lia|]. split; [exact SP0|]. split; [exact SAB|].
    split; [lia|].
    split; [rewrite CLZ; lia|]. split; [rewrite PLZ; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia|].
    split; [exact CAP|]. split; [unfold id in CAP8; exact CAP8|]. split; [exact FBP|]. split; [exact FBCF|].
    split; [pose proof (Z.mod_pos_bound (nth 0 (hdr_config Lc content) 0) 4 ltac:(lia)); lia|].
    assert (Q : (nth 0 (hdr_config Lc content) 0 / 8) mod 4 = 0 \/ (nth 0 (hdr_config Lc content) 0 / 8) mod 4 = 1
                \/ (nth 0 (hdr_config Lc content) 0 / 8) mod 4 = 2 \/ (nth 0 (hdr_config Lc content) 0 / 8) mod 4 = 3)
      by (pose proof (Z.mod_pos_bound (nth 0 (hdr_config Lc content) 0 / 8) 4 ltac:(lia)); lia).
    destruct Q as [E|[E|[E|E]]]; rewrite E; [left| right; left| right; right; left| right; right; right]; reflexivity.
  Qed.

  Lemma frT_slotsA :
    forall (L : ABase.alayout),
    forall (ra sp gp : word),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (FBC : Forall (fun c : Z => 0 <= c < 256) content),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (ext : list byte),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 1024 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (TSc : id (S1 = SPE - 640 \/ S1 = SPE - 656)),
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 656 <= S1 <= SPE - 640),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : A mod 16 = 0),
    forall (X : Z),
    forall (XC : X = SPE + -656 /\ S1 = SPE + -640 \/ X = S1 + 536 /\ S1 = SPE + -656),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096))),
    forall (SH8 : id (shadow_of S1 + 80 <= shadow_of SPE)),
    forall (Fr : Z),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FAB : ABase.ablk Fr (Fr + 2048)),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)))),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE)),
    forall (SF5 : Fr + 2048 <= S1 - 4096),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m6 : mem),
    forall (BK' : id (AddrAU.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (CP8 : 8 <= cap),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    let cb0 : byte := Z_to_bv 8 (nth 2 content 0) in
    let cb1 : byte := Z_to_bv 8 (nth 3 content 0) in
    forall (ABS6 : m6 (wa (AsanEmbed.shad A + 0)) = Some (Z_to_bv 8 0)),
    forall (EQS : shadow_of (A + 2) = AsanEmbed.shad A + 0),
    forall (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)),
    forall (EQS' : shadow_of (A + 2) = shadow_of A),
    forall (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo),
    forall (LY7u : AddrAU.img_hi <= ABase.al_fake L),
    forall (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096),
    forall (D8T : 8 * ((S1 - 4112) / 8) <= S1 - 4112 < 8 * ((S1 - 4112) / 8) + 8),
    forall (SX1 : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)),
    forall (SX4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112))),
    forall (SX5 : id (2147450880 <= shadow_of (S1 - 4112))),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (rest : list byte),
    forall (LR8 : id (length rest = (4096 - length (sched_ext (hdr_config Lc content)))%nat)),
    forall (b44' : list byte),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    forall (SXB : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrAU.img_hi /\ ~ AddrAU.d_tramp_ext <= a < AddrAU.d_tramp_ext + 4096 /\ ~ AddrAU.d_tramp_armed + 16 <= a < AddrAU.d_tramp_armed + 24 /\ a <> AddrAU.d_dsl_alloc_armed /\ a <> AddrAU.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrAU.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (OFR : forall lo' hi' : Z, SPE - 656 <= lo' -> hi' <= SPE -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (SXS : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (S1 - 4112))),
    forall (OSH : forall lo' hi' : Z, shadow_of Fr <= lo' -> hi' <= shadow_of Fr + 256 -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (SZJ : Z.of_nat (cells_size [CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]) = 2024),
    forall (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60),
    let WA : list (Z * Z) :=  [(S1 - 4112, SPE); (ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (11571200 / 8))); (shadow_of (S1 - 4112), shadow_of S1); (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24); (AddrAU.d_dsl_alloc_armed, AddrAU.d_dsl_alloc_armed + 1); (AddrAU.d_fa_ready, AddrAU.d_fa_ready + 1)] in
    forall (DWA :  forall A' k : Z, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrAU.img_hi / 8 -> A' + k <= AddrAU.img_hi \/ 2147450880 <= A' -> A' + k <= AddrAU.d_tramp_ext \/ AddrAU.d_tramp_ext + 4096 <= A' -> A' + k <= AddrAU.d_tramp_armed + 16 \/ AddrAU.d_tramp_armed + 24 <= A' -> A' + k <= AddrAU.d_dsl_alloc_armed \/ AddrAU.d_dsl_alloc_armed + 1 <= A' -> A' + k <= AddrAU.d_fa_ready \/ AddrAU.d_fa_ready + 1 <= A' -> disjoint_from WA A' k),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of lo)),
    let zrep : Z := zjunk (firstn 8 b44') in
    slots_invA {| ac_sp := S1; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := hdr_payload Lc content; k_cfg := hdr_config Lc content; k_repeats := 1 + nth 0 (hdr_config Lc content) 0 mod 4; k_terse := Z.testbit (nth 0 (hdr_config Lc content) 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 (hdr_config Lc content) 0 / 8) mod 4)) |} (of_runsT [Fr + 576; Z.lxor (Z.land (Fr + 672) (2 ^ 64 - 1)) (2 ^ 64 - 1); Fr + 408; Fr + 400; Fr; shadow_of Fr + 60; Fr; Fr + 96; A_FAR_BASE; Fr + 256; Fr + 32; A_KFF80; Fr + 224; Fr + 208] [Fr + 64; Fr + 176; Fr + 192; Fr + 144; Fr + 128; Fr + 240; A_KFFFFF] [0; AddrAU.d_dsl____str__4; Fr + 496; 1024 ≪ Z.land (Z.land ((if Lc =? 0 then 0 else bv_unsigned cb0) ≫ 2) 6) 63; Z.land ((if Lc =? 0 then 0 else bv_unsigned cb0) ≫ 2) 1; Z.land (if Lc =? 0 then 0 else bv_unsigned cb0) 3 + 1; A + 2; A + 6 + Lc; zlength content - 6 - Lc; if Lc <? 2 then A_RNG_XOR else Z.lxor (bv_unsigned cb1) A_RNG_XOR; Z.land (if Lc =? 0 then 0 else bv_unsigned cb0) 3; Lc; AddrAU.d_ihdr; Fr + 584; Fr + 568] [Fr + 160; Fr + 1264; AddrAU.d_dsl____str__3; SHB; Fr + 656; A_SCW_BASE; A_SCD_BASE; A_SCO_BASE; zrep; A_SCI_BASE; Fr + 560; Fr + 672; A_FNV_PRIME; A_FNV_BASIS]).
  Proof.
    intros L ra sp gp LB LF p A cap Lc content AB lo bitmap LB' FBC CL CAP L0 L6 CAP8 EBM ext SPE SAB AB47 TL1 LO SP0 RA1 SP16 ESP RSP SPA S1 TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 Fr F0 F64 FAB FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF cb0 cb1 ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX4 SX5 FAK' rest LR8 b44' FAB2 SXB R OFR SXS OSH SZJ SVF WA DWA SX6 zrep. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (B2 : 0 <= nth 2 content 0 < 256)
      by exact (proj1 (Forall_forall _ _) FBC _
                  (@nth_In Z 2%nat content 0 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia))).
    assert (B3 : 0 <= nth 3 content 0 < 256)
      by exact (proj1 (Forall_forall _ _) FBC _
                  (@nth_In Z 3%nat content 0 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia))).
    assert (U0 : bv_unsigned cb0 = nth 2 content 0)
      by (unfold cb0; rewrite Z_to_bv_unsigned; apply bv_wrap_small; unfold bv_modulus; cbn; lia).
    assert (U1 : bv_unsigned cb1 = nth 3 content 0)
      by (unfold cb1; rewrite Z_to_bv_unsigned; apply bv_wrap_small; unfold bv_modulus; cbn; lia).
    assert (C0E : (if Lc =? 0 then 0 else bv_unsigned cb0) = nth 0 (hdr_config Lc content) 0).
    { unfold hdr_config. rewrite nth_firstn, nth_skipn. destruct (Z.eqb_spec Lc 0) as [E|E].
      - rewrite E. reflexivity.
      - replace (0 <? Z.to_nat Lc)%nat with true by (symmetry; apply Nat.ltb_lt; lia). rewrite U0. reflexivity. }
    assert (RNGE : (if Lc <? 2 then ASpFrame.A_RNG_XOR else Z.lxor (bv_unsigned cb1) ASpFrame.A_RNG_XOR)
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslRun.seed_of (nth 1 (hdr_config Lc content) 0)).
    { unfold hdr_config. rewrite nth_firstn, nth_skipn.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslRun.seed_of, ASpFrame.A_RNG_XOR. cbv zeta.
      destruct (Z.ltb_spec Lc 2) as [L2|L2].
      - replace (1 <? Z.to_nat Lc)%nat with false by (symmetry; apply Nat.ltb_ge; lia). reflexivity.
      - replace (1 <? Z.to_nat Lc)%nat with true by (symmetry; apply Nat.ltb_lt; lia). rewrite U1. cbn [Nat.add].
        rewrite Z.lxor_comm.
        destruct (Z.eqb_spec (Z.lxor 11400714819323198485 (nth 3 content 0)) 0) as [E0|NE]; [| reflexivity].
        exfalso. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0. lia. }
    assert (C0R : 0 <= nth 0 (hdr_config Lc content) 0 < 256) by (rewrite <- C0E; destruct (Lc =? 0); clear - U0 B2; lia).
    destruct (c0_fieldsT _ C0R) as (CF1 & CF2 & CF3).
    assert (NVH : Z.lxor (Z.land (Fr + 672) (2 ^ 64 - 1)) (2 ^ 64 - 1) = 2 ^ 64 - 1 - (Fr + 672))
      by (apply lxor_onesT; pose proof FAB as Xf;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Xf;
          clear - Xf AH; lia).
    assert (PLZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (hdr_payload Lc content) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength content - 6 - Lc)
      by (unfold hdr_payload, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; rewrite length_skipn; clear - L0 L6; lia).
    assert (CLZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (hdr_config Lc content) = Lc)
      by (unfold hdr_config, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; rewrite length_firstn, length_skipn;
          clear - L0 L6; lia).
    unfold slots_invA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.slots_ctxA, V_A, A_V_OFF, of_runsT.
    cbn [nth ac_fr ac_cfg ac_pay
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_cfg
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_repeats OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_terse
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_step_max
         ASpFrame.ta_vp96 ASpFrame.ta_nvh ASpFrame.ta_c8 ASpFrame.ta_c ASpFrame.ta_fr ASpFrame.ta_shv ASpFrame.ta_fkr
         ASpFrame.ta_slen38 ASpFrame.ta_far ASpFrame.ta_st ASpFrame.ta_dlen ASpFrame.ta_kff80 ASpFrame.ta_bits496
         ASpFrame.ta_pend495 ASpFrame.ta_dlen37 ASpFrame.ta_pend360 ASpFrame.ta_pbits ASpFrame.ta_bits ASpFrame.ta_pend
         ASpFrame.ta_dlen699 ASpFrame.ta_kfffff ASpFrame.ta_any_failed ASpFrame.ta_fmt4 ASpFrame.ta_vpc
         ASpFrame.ta_step_max ASpFrame.ta_terse ASpFrame.ta_repeats ASpFrame.ta_cfg ASpFrame.ta_pay ASpFrame.ta_pay_len
         ASpFrame.ta_rng ASpFrame.ta_rep_last ASpFrame.ta_cfg_len ASpFrame.ta_ihdr ASpFrame.ta_vp104 ASpFrame.ta_vp88
         ASpFrame.ta_dlen223 ASpFrame.ta_line ASpFrame.ta_fmt3 ASpFrame.ta_shoff ASpFrame.ta_varena ASpFrame.ta_scw
         ASpFrame.ta_scd ASpFrame.ta_sco ASpFrame.ta_rep ASpFrame.ta_sci ASpFrame.ta_vp80 ASpFrame.ta_vh
         ASpFrame.ta_fnvp ASpFrame.ta_fnvb].
    rewrite NVH, SVF, RNGE, PLZ, CLZ, C0E, CF1, CF2, CF3.
    repeat split; try reflexivity; clear; lia.
  Qed.

  Lemma frT_sprivA :
    forall (L : ABase.alayout),
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (m : mem),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (ext : list byte),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 1024 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (TSc : id (S1 = SPE - 640 \/ S1 = SPE - 656)),
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 656 <= S1 <= SPE - 640),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : A mod 16 = 0),
    forall (X : Z),
    forall (XC : X = SPE + -656 /\ S1 = SPE + -640 \/ X = S1 + 536 /\ S1 = SPE + -656),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096))),
    forall (SH8 : id (shadow_of S1 + 80 <= shadow_of SPE)),
    forall (STm : forall m' : mem, wmono psegs m m' -> stk psegs m' lo SPE),
    forall (Fr : Z),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)))),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE)),
    forall (SF5 : Fr + 2048 <= S1 - 4096),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m6 : mem),
    forall (BK' : id (AddrAU.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (CP8 : 8 <= cap),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    let cb0 : byte := Z_to_bv 8 (nth 2 content 0) in
    let cb1 : byte := Z_to_bv 8 (nth 3 content 0) in
    forall (ABS6 : m6 (wa (AsanEmbed.shad A + 0)) = Some (Z_to_bv 8 0)),
    forall (EQS : shadow_of (A + 2) = AsanEmbed.shad A + 0),
    forall (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)),
    forall (EQS' : shadow_of (A + 2) = shadow_of A),
    forall (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo),
    forall (LY7u : AddrAU.img_hi <= ABase.al_fake L),
    forall (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096),
    forall (D8T : 8 * ((S1 - 4112) / 8) <= S1 - 4112 < 8 * ((S1 - 4112) / 8) + 8),
    forall (SX1 : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)),
    forall (SX4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112))),
    forall (SX5 : id (2147450880 <= shadow_of (S1 - 4112))),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (rest : list byte),
    forall (LR8 : id (length rest = (4096 - length (sched_ext (hdr_config Lc content)))%nat)),
    forall (m9 : mem),
    forall (b44' c1' c2' c3' u' c4' : list byte),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    forall (SXB : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrAU.img_hi /\ ~ AddrAU.d_tramp_ext <= a < AddrAU.d_tramp_ext + 4096 /\ ~ AddrAU.d_tramp_armed + 16 <= a < AddrAU.d_tramp_armed + 24 /\ a <> AddrAU.d_dsl_alloc_armed /\ a <> AddrAU.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrAU.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (OFR : forall lo' hi' : Z, SPE - 656 <= lo' -> hi' <= SPE -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (SXS : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (S1 - 4112))),
    forall (OSH : forall lo' hi' : Z, shadow_of Fr <= lo' -> hi' <= shadow_of Fr + 256 -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (SZJ : Z.of_nat (cells_size [CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]) = 2024),
    forall (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60),
    let WA : list (Z * Z) :=  [(S1 - 4112, SPE); (ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (11571200 / 8))); (shadow_of (S1 - 4112), shadow_of S1); (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24); (AddrAU.d_dsl_alloc_armed, AddrAU.d_dsl_alloc_armed + 1); (AddrAU.d_fa_ready, AddrAU.d_fa_ready + 1)] in
    forall (DWA :  forall A' k : Z, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrAU.img_hi / 8 -> A' + k <= AddrAU.img_hi \/ 2147450880 <= A' -> A' + k <= AddrAU.d_tramp_ext \/ AddrAU.d_tramp_ext + 4096 <= A' -> A' + k <= AddrAU.d_tramp_armed + 16 \/ AddrAU.d_tramp_armed + 24 <= A' -> A' + k <= AddrAU.d_dsl_alloc_armed \/ AddrAU.d_dsl_alloc_armed + 1 <= A' -> A' + k <= AddrAU.d_fa_ready \/ AddrAU.d_fa_ready + 1 <= A' -> disjoint_from WA A' k),
    forall (WM09 : wmono psegs m m9),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of lo)),
    forall (RR1 :  rw_cells psegs m9 S1 [C8 (wz (Fr + 576)); C8 (wz (Z.lxor (Z.land (Fr + 672) (2 ^ 64 - 1)) (2 ^ 64 - 1))); C8 (wz (Fr + 408)); C8 (wz (Fr + 400)); C8 (wz Fr); C8 (wz (shadow_of Fr + 60)); C8 (wz Fr); C8 (wz (Fr + 96)); C8 (wz A_FAR_BASE); C8 (wz (Fr + 256)); C8 (wz (Fr + 32)); C8 (wz A_KFF80); C8 (wz (Fr + 224)); C8 (wz (Fr + 208))]),
    forall (RC1 : rw_cells psegs m9 (S1 + 112) [CB 64 c1']),
    forall (RR2 : rw_cells psegs m9 (S1 + 176) [C8 (wz (Fr + 64)); C8 (wz (Fr + 176)); C8 (wz (Fr + 192)); C8 (wz (Fr + 144)); C8 (wz (Fr + 128)); C8 (wz (Fr + 240)); C8 (wz A_KFFFFF)]),
    forall (RC2 : rw_cells psegs m9 (S1 + 232) [CB 8 c2']),
    forall (RR3 :  rw_cells psegs m9 (S1 + 240) [C8 (wz 0); C8 (wz AddrAU.d_dsl____str__4); C8 (wz (Fr + 496)); C8 (wz (1024 ≪ Z.land (Z.land ((if Lc =? 0 then 0 else bv_unsigned cb0) ≫ 2) 6) 63)); C8 (wz (Z.land ((if Lc =? 0 then 0 else bv_unsigned cb0) ≫ 2) 1)); C8 (wz (Z.land (if Lc =? 0 then 0 else bv_unsigned cb0) 3 + 1)); C8 (wz (A + 2)); C8 (wz (A + 6 + Lc)); C8 (wz (zlength content - 6 - Lc)); C8 (wz (if Lc <? 2 then A_RNG_XOR else Z.lxor (bv_unsigned cb1) A_RNG_XOR)); C8 (wz (Z.land (if Lc =? 0 then 0 else bv_unsigned cb0) 3)); C8 (wz Lc); C8 (wz AddrAU.d_ihdr); C8 (wz (Fr + 584)); C8 (wz (Fr + 568))]),
    forall (RC3 : rw_cells psegs m9 (S1 + 360) [CB 8 c3']),
    let zrep : Z := zjunk (firstn 8 b44') in
    forall (RR4 :  rw_cells psegs m9 (S1 + 368) [C8 (wz (Fr + 160)); C8 (wz (Fr + 1264)); C8 (wz AddrAU.d_dsl____str__3); C8 (wz SHB); C8 (wz (Fr + 656)); C8 (wz A_SCW_BASE); C8 (wz A_SCD_BASE); C8 (wz A_SCO_BASE); C8 (wz zrep); C8 (wz A_SCI_BASE); C8 (wz (Fr + 560)); C8 (wz (Fr + 672)); C8 (wz A_FNV_PRIME); C8 (wz A_FNV_BASIS)]),
    forall (RU : rw_cells psegs m9 (S1 + 480) [CB 16 u']),
    forall (RF2 : rw_cells psegs m9 (S1 + 496) [C8 (wz Fr)]),
    forall (RC4 : rw_cells psegs m9 (S1 + 504) [CB 32 c4']),
    forall (SV3 :  rw_cells psegs m9 (SPE + -104) [C8 (sv27 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv26 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv25 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv24 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv23 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv22 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv21 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv20 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv19 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv18 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv9 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv8 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |}); C8 (sv1 {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |})]),
    forall (HDR3 : rw_cells psegs m9 Fr fkhdr_cells),
    forall (SHF1 : rw_cells psegs m9 (shadow_of Fr) (map (fun v : Z => C1 (Z_to_bv 8 v)) (repeat 241 4))),
    forall (SHBAND : rw_cells psegs m9 (shadow_of Fr + 4) fkband_cells),
    forall (SHT2' :  rw_cells psegs m9 (shadow_of Fr + 141) [C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243)]),
    forall (BAND9 : rw_cells psegs m9 (Fr + 32) [CB 448 (firstn 448 (skipn 8 junk))]),
    forall (P136 : rw_cells psegs m9 (Fr + 1128) [CB 136 (firstn 136 (skipn 648 (skipn 448 (skipn 8 junk))))]),
    forall (PLINE : rw_cells psegs m9 (Fr + 1264) [CB 240 (firstn 240 (skipn 136 (skipn 648 (skipn 448 (skipn 8 junk)))))]),
    forall (P536 : rw_cells psegs m9 (Fr + 1504) [CB 536 (firstn 536 (skipn 240 (skipn 136 (skipn 648 (skipn 448 (skipn 8 junk))))))]),
    forall (PFLAG : rw_cells psegs m9 (Fr + 2040) [C8 (wz (AFake_iface.fflag L 5 Fr))]),
    forall (RFZ : shz0 psegs m9 S1 (SPE - S1)),
    forall (RFW : shw psegs m9 S1 (SPE - S1)),
    sprivA {| ac_sp := S1; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE (of_runsT [Fr + 576; Z.lxor (Z.land (Fr + 672) (2 ^ 64 - 1)) (2 ^ 64 - 1); Fr + 408; Fr + 400; Fr; shadow_of Fr + 60; Fr; Fr + 96; A_FAR_BASE; Fr + 256; Fr + 32; A_KFF80; Fr + 224; Fr + 208] [Fr + 64; Fr + 176; Fr + 192; Fr + 144; Fr + 128; Fr + 240; A_KFFFFF] [0; AddrAU.d_dsl____str__4; Fr + 496; 1024 ≪ Z.land (Z.land ((if Lc =? 0 then 0 else bv_unsigned cb0) ≫ 2) 6) 63; Z.land ((if Lc =? 0 then 0 else bv_unsigned cb0) ≫ 2) 1; Z.land (if Lc =? 0 then 0 else bv_unsigned cb0) 3 + 1; A + 2; A + 6 + Lc; zlength content - 6 - Lc; if Lc <? 2 then A_RNG_XOR else Z.lxor (bv_unsigned cb1) A_RNG_XOR; Z.land (if Lc =? 0 then 0 else bv_unsigned cb0) 3; Lc; AddrAU.d_ihdr; Fr + 584; Fr + 568] [Fr + 160; Fr + 1264; AddrAU.d_dsl____str__3; SHB; Fr + 656; A_SCW_BASE; A_SCD_BASE; A_SCO_BASE; zrep; A_SCI_BASE; Fr + 560; Fr + 672; A_FNV_PRIME; A_FNV_BASIS]) {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m9.
  Proof.
    intros L ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m LB LF p A cap Lc content AB lo bitmap LB' CL CAP L0 L6 CAP8 EBM ext SPE SAB AB47 TL1 LO SP0 RA1 SP16 ESP RSP SPA S1 TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr F0 F64 FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF cb0 cb1 ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX4 SX5 FAK' rest LR8 m9 b44' c1' c2' c3' u' c4' FAB2 SXB R OFR SXS OSH SZJ SVF WA DWA WM09 SX6 RR1 RC1 RR2 RC2 RR3 RC3 zrep RR4 RU RF2 RC4 SV3 HDR3 SHF1 SHBAND SHT2' BAND9 P136 PLINE P536 PFLAG RFZ RFW. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold sprivA, fkprivA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.slots_cellsA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pscratchA,
      ASpFrame.A_SLOT_RUN1, ASpFrame.A_SLOT_RUN2, ASpFrame.A_SLOT_RUN3, ASpFrame.A_SLOT_RUN4,
      ASpFrame.A_SCR1, ASpFrame.A_SCR2, ASpFrame.A_SCR3, ASpFrame.A_SCR4, ASpFrame.A_TR_SLOT_FR2,
      ASpFrame.A_TR_SAVES, ASpFrame.A_TR_LOCALS, ASpFrame.A_TR_LINE, ASpFrame.A_TR_FKC.
    cbn [ac_sp ac_s1 ac_fr ac_L].
    rewrite ?Z.add_0_r.
    split; [split; [exact RR1| split; [exact RR2| split; [exact RR3| exact RR4]]]|].
    split; [eexists; exact RU|].
    split; [exact RF2|].
    split.
    { split; [eexists; exact RC1|]. split; [eexists; exact RC2|]. split; [eexists; exact RC3|].
      split; [eexists; exact RC4|]. split; [eexists; exact BAND9|]. split; [exact SHBAND|].
      split; [exact (shz0_sub psegs m9 S1 (SPE - S1) (S1 + 112) 64 ltac:(clear - TS LO TL1 AL; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - TS; lia) ltac:(clear - TS SAB AB47; lia) RFZ)|].
      split; [exact (shw_sub psegs m9 S1 (SPE - S1) (S1 + 112) 64 ltac:(clear - TS LO TL1 AL; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - TS; lia) ltac:(clear - TS SAB AB47; lia) RFW)|].
      split; [exact (shz0_sub psegs m9 S1 (SPE - S1) (S1 + 232) 8 ltac:(clear - TS LO TL1 AL; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - TS; lia) ltac:(clear - TS SAB AB47; lia) RFZ)|].
      split; [exact (shw_sub psegs m9 S1 (SPE - S1) (S1 + 232) 8 ltac:(clear - TS LO TL1 AL; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - TS; lia) ltac:(clear - TS SAB AB47; lia) RFW)|].
      split; [exact (shz0_sub psegs m9 S1 (SPE - S1) (S1 + 360) 8 ltac:(clear - TS LO TL1 AL; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - TS; lia) ltac:(clear - TS SAB AB47; lia) RFZ)|].
      split; [exact (shw_sub psegs m9 S1 (SPE - S1) (S1 + 360) 8 ltac:(clear - TS LO TL1 AL; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - TS; lia) ltac:(clear - TS SAB AB47; lia) RFW)|].
      split; [exact (shz0_sub psegs m9 S1 (SPE - S1) (S1 + 504) 32 ltac:(clear - TS LO TL1 AL; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - TS; lia) ltac:(clear - TS SAB AB47; lia) RFZ)|].
      exact (shw_sub psegs m9 S1 (SPE - S1) (S1 + 504) 32 ltac:(clear - TS LO TL1 AL; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - TS; lia) ltac:(clear - TS SAB AB47; lia) RFW). }
    split; [exact SV3|].
    split.
    { split; [exact HDR3|]. split; [eexists; exact P136|]. split; [eexists; exact PLINE|]. split; [eexists; exact P536|].
      split; [exact PFLAG|]. split; [exact SHF1|]. exact SHT2'. }
    split; [exact RFZ|].
    split; [eapply stk_subloT; [exact (STm _ WM09)| lia]|].
    exact RFW.
  Qed.

  Lemma frT_repheadA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp : word),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (errv : word),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (FAKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (BA : bytes_at psegs m A (map (Z_to_bv 8) content)),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (AEFa : rw_cells psegs m AddrAU.d_tramp_armed [C1 (Z_to_bv 8 1)]),
    forall (AEFb : rw_cells psegs m (AddrAU.d_tramp_armed + 4) [C4 (wz bitmap); C4 (wz 0)]),
    forall (ext : list byte),
    forall (AUX : rauxv_okA m AB),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (UP : astdout_ptr_cells m),
    forall (SO : stdout_file m (psa_so st)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZS : stk_shz0 psegs m SPE TR_STACK_A),
    forall (SWS : stk_shw psegs m SPE TR_STACK_A),
    forall (GLOB : glob_shzA m),
    forall (GLOBS : glob_shzS m),
    forall (SHWD : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)),
    forall (PENV : PenvA.penvA_m m),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 1024 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (TSc : id (S1 = SPE - 640 \/ S1 = SPE - 656)),
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 656 <= S1 <= SPE - 640),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : A mod 16 = 0),
    forall (X : Z),
    forall (XC : X = SPE + -656 /\ S1 = SPE + -640 \/ X = S1 + 536 /\ S1 = SPE + -656),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096))),
    forall (SH8 : id (shadow_of S1 + 80 <= shadow_of SPE)),
    forall (STm : forall m' : mem, wmono psegs m m' -> stk psegs m' lo SPE),
    forall (Fr : Z),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)))),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE)),
    forall (SF5 : Fr + 2048 <= S1 - 4096),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m6 : mem),
    forall (BK' : id (AddrAU.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (CP8 : 8 <= cap),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    forall (ABS6 : m6 (wa (AsanEmbed.shad A + 0)) = Some (Z_to_bv 8 0)),
    forall (EQS : shadow_of (A + 2) = AsanEmbed.shad A + 0),
    forall (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)),
    forall (EQS' : shadow_of (A + 2) = shadow_of A),
    forall (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo),
    forall (LY7u : AddrAU.img_hi <= ABase.al_fake L),
    forall (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096),
    forall (D8T : 8 * ((S1 - 4112) / 8) <= S1 - 4112 < 8 * ((S1 - 4112) / 8) + 8),
    forall (SX1 : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)),
    forall (SX3 : Z.of_nat (nshz (S1 - 4112) 4112) = 514),
    forall (SX4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112))),
    forall (SX5 : id (2147450880 <= shadow_of (S1 - 4112))),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (m8 : mem),
    forall (SZK8 : stk_shz0 psegs m8 S1 4112),
    forall (LC8 : rw_cells psegs m8 (AddrAU.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext (hdr_config Lc content))))]),
    forall (rest : list byte),
    forall (LR8 : id (length rest = (4096 - length (sched_ext (hdr_config Lc content)))%nat)),
    forall (EX8 : rw_cells psegs m8 AddrAU.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (hdr_config Lc content)) ++ rest)]),
    forall (m9 : mem),
    forall (MU9 : munch [(S1, S1 + 536); (AddrAU.d_dsl_alloc_armed, AddrAU.d_dsl_alloc_armed + 1); (AddrAU.d_fa_ready, AddrAU.d_fa_ready + 1)] m8 m9),
    forall (WM9 : wmono psegs m8 m9),
    forall (MI9 : mem_inv psegs m9),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    forall (SXB : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrAU.img_hi /\ ~ AddrAU.d_tramp_ext <= a < AddrAU.d_tramp_ext + 4096 /\ ~ AddrAU.d_tramp_armed + 16 <= a < AddrAU.d_tramp_armed + 24 /\ a <> AddrAU.d_dsl_alloc_armed /\ a <> AddrAU.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrAU.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (OFR : forall lo' hi' : Z, SPE - 656 <= lo' -> hi' <= SPE -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (SXS : id (2147450880 + AddrAU.img_hi / 8 <= shadow_of (S1 - 4112))),
    forall (OSH : forall lo' hi' : Z, shadow_of Fr <= lo' -> hi' <= shadow_of Fr + 256 -> forall a : Z, 0 <= a < 2 ^ 64 -> R a -> outside [(lo', hi')] a),
    forall (KEEP : forall a : Z, 0 <= a < 2 ^ 64 -> R a -> eqon m m9 a),
    forall (SZJ : Z.of_nat (cells_size [CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]) = 2024),
    forall (VJ : rw_cells psegs m9 (Fr + 480) [CB 648 (firstn 648 (skipn 448 (skipn 8 junk)))]),
    forall (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60),
    forall (VSH9 : shz0 psegs m9 (Fr + 480) 648),
    forall (KIM : forall (A0 : Z) (cs : list cell), rw_cells psegs m A0 cs -> (forall a : Z, A0 <= a < A0 + Z.of_nat (cells_size cs) -> R a) -> rw_cells psegs m9 A0 cs),
    forall (ST9 : statics0A m9),
    forall (HP9 : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ LF ++ [FKBo A_TR_FKC Fr]) m9),
    forall (VH9 : vhull_okA RNG m9 (Fr + 480)),
    let WA : list (Z * Z) :=  [(S1 - 4112, SPE); (ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (11571200 / 8))); (shadow_of (S1 - 4112), shadow_of S1); (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24); (AddrAU.d_dsl_alloc_armed, AddrAU.d_dsl_alloc_armed + 1); (AddrAU.d_fa_ready, AddrAU.d_fa_ready + 1)] in
    forall (MUA : munch WA m m9),
    forall (DWA :  forall A' k : Z, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrAU.img_hi / 8 -> A' + k <= AddrAU.img_hi \/ 2147450880 <= A' -> A' + k <= AddrAU.d_tramp_ext \/ AddrAU.d_tramp_ext + 4096 <= A' -> A' + k <= AddrAU.d_tramp_armed + 16 \/ AddrAU.d_tramp_armed + 24 <= A' -> A' + k <= AddrAU.d_dsl_alloc_armed \/ AddrAU.d_dsl_alloc_armed + 1 <= A' -> A' + k <= AddrAU.d_fa_ready \/ AddrAU.d_fa_ready + 1 <= A' -> disjoint_from WA A' k),
    forall (WM09 : wmono psegs m m9),
    forall (KHB : forall a : Z, A <= a < A + cap -> eqon m m9 a),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of lo)),
    RepHeadA AI glob_shzA {| ac_sp := S1; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG (init_dstate (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) bitmap (hdr_config Lc content) (hdr_payload Lc content)) st m9.
  Proof.
    intros L RNG ra sp gp m st LB LF p A cap Lc content AB lo errv bitmap LB' FAKB BA CL CAP L0 L6 CAP8 EBM AEFa AEFb ext AUX SPE SAB AB47 TL1 LO SP0 ERR UP SO RTC SZS SWS GLOB GLOBS SHWD PENV RA1 SP16 ESP RSP SPA S1 TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr F0 F64 FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX3 SX4 SX5 FAK' m8 SZK8 LC8 rest LR8 EX8 m9 MU9 WM9 MI9 FAB2 SXB R OFR SXS OSH KEEP SZJ VJ SVF VSH9 KIM ST9 HP9 VH9 WA MUA DWA WM09 KHB SX6. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold RepHeadA, V_A, A_V_OFF, A_V_SIZE. cbn [ac_fr ac_L ac_lb ac_fk].
    split; [eexists; split; [exact VJ| reflexivity]|].
    split; [exact VSH9|].
    split; [exact ST9|].
    split; [exact HP9|].
    split.
    { (* BaseA *)
      exists errv.
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT.
        cbn [d_sched32 d_alloc_n d_cfg d_prog init_dstate fresh_dstate].
        split; [apply (KIM _ _ AEFa); intros a Ha; left; cbn in Ha; repeat split; lia|].
        split; [apply (KIM _ _ AEFb); intros a Ha; left; cbn in Ha; repeat split; lia|].
        split; [transTc LC8 MU9 WM9 ltac:(clear - TS LO TL1 AL; repeat split; try exact I; lia); exact LC8|].
        exists rest. split; [exact LR8|].
        assert (SZE : forall bs, Z.of_nat (cells_size [CB 4096 bs]) = 4096) by (intros bs; vm_compute; reflexivity).
        transTx EX8 MU9 WM9 ltac:(rewrite SZE; clear - TS LO TL1 AL; repeat split; try exact I; lia). exact EX8. }
      split; [eapply stdout_file_munchA; [exact SO| exact MUA| apply DWA; lia| apply DWA; lia]|].
      cbn [ac_buf ac_cfg ac_pay ac_lo ac_ab ac_sp d_prog d_cfg init_dstate fresh_dstate].
      unfold ab3_addr, ab3_size, to_bytes. cbn [fst snd].
      assert (PAYB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A + 6 + Lc) (map (Z_to_bv 8) (hdr_payload Lc content))).
      { unfold hdr_payload. rewrite <- skipn_map.
        replace (A + 6 + Lc) with (A + Z.of_nat (Z.to_nat (6 + Lc))) by lia.
        apply bytes_at_skipnT; [exact BA| rewrite length_map; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia]. }
      assert (CFGB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A + 2) (map (Z_to_bv 8) (hdr_config Lc content))).
      { unfold hdr_config. rewrite <- firstn_map, <- skipn_map. apply bytes_at_firstnT.
        replace (A + 2) with (A + Z.of_nat 2) by lia.
        apply bytes_at_skipnT; [exact BA| rewrite length_map; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia]. }
      assert (CLEN : length (hdr_config Lc content) = Z.to_nat Lc)
        by (unfold hdr_config; rewrite length_firstn, length_skipn; clear - L0 L6;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia).
      split; [eapply bytes_at_eqon; [exact PAYB| intros a Ha; apply KHB; rewrite length_map in Ha;
                                      unfold hdr_payload in Ha; rewrite length_skipn in Ha; clear - Ha L0 L6 CL;
                                      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia]|].
      split; [eapply bytes_at_eqon; [exact CFGB| intros a Ha; apply KHB; rewrite length_map, CLEN in Ha; clear - Ha L0 LCC; lia]|].
      split; [clear; lia|]. split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; rewrite CLEN; clear - L0; lia|].
      split; [unfold hdr_payload, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; rewrite length_skipn; clear - L0 L6 CL;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia|].
      split; [apply (KIM _ _ ERR); intros a Ha; left; unfold RERRNO_A in Ha; cbn in Ha; clear - Ha; repeat split; lia|].
      split; [destruct UP as [UPa UPb]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *;
              split; [apply (KIM _ _ UPa)| apply (KIM _ _ UPb)]; intros a Ha; left; cbn in Ha; clear - Ha; repeat split; lia|].
      split; [exact MI9|].
      split; [eapply stk_subT; [exact (STm _ WM09)| lia]|].
      split.
      { destruct AUX as (av & auvs & aur & rnd & AX1 & AB1 & AB2 & ATB & BAv & R1 & BR & R2 & XS).
        exists av, auvs, aur, rnd. split; [| split; [| split]].
        - apply (KIM _ _ AX1). intros a Ha. left. try unfold RAUXV_CELL in *. cbn in Ha. repeat split; lia.
        - eapply bytes_at_eqon; [exact AB1|]. intros a Ha.
          assert (LU : Z.of_nat (length (u64s (rauxv_listA auvs aur rnd))) = 8 * Z.of_nat (length (rauxv_listA auvs aur rnd)))
            by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length, Nat2Z.inj_mul; reflexivity).
          rewrite LU in Ha.
          apply KEEP; [clear - Ha BAv R1 ATB AL; lia| right; right; right; left; clear - Ha BAv R1 SAB; lia].
        - eapply bytes_at_eqon; [exact AB2|]. intros a Ha. cbn in Ha.
          apply KEEP; [clear - Ha BR R2 ATB AL; lia| right; right; right; left; clear - Ha BR R2 SAB; lia].
        - repeat (split; [assumption|]). exact XS. }
      split.
      { assert (FKL : AddrAU.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
                      /\ 2147450880 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)).
        { pose proof FAKB as Xk. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Xk.
          rewrite shadow_of_div. unfold SHB. clear - Xk. Z.div_mod_to_equations. lia. }
        eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MUA| exact WM09|]. intros x Hx. subst WA.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside].
        clear - Hx FKL SXS TS LO TL1 AL. unfold id in *. Z.div_mod_to_equations. repeat split; try exact I; lia. }
      split.
      { unfold stk_shz0, ARM_STACK_A in *. unfold TR_STACK_A, A_TR_FRAME in SZS.
        assert (Z1 : shz0 psegs m9 (S1 - 131072) (131072 - 4112)).
        { eapply shz0_munchA; [| exact MUA|].
          - exact (shz0_sub psegs m (SPE - (1024 + 131072)) (1024 + 131072) (S1 - 131072) (131072 - 4112)
                     ltac:(clear - LO TL1 AL; lia) ltac:(clear - TS; lia) ltac:(clear; lia) ltac:(clear - TS; lia)
                     ltac:(clear - SAB AB47; lia) SZS).
          - assert (NZ : shadow_of (S1 - 131072) + Z.of_nat (nshz (S1 - 131072) (131072 - 4112)) = shadow_of (S1 - 4112)
                         /\ shadow_of lo <= shadow_of (S1 - 131072) /\ 2147450880 <= shadow_of lo)
              by (rewrite nshz_val by lia; rewrite !shadow_of_div; unfold SHB;
                  clear - TS S32 LO TL1 AL; unfold id in *; Z.div_mod_to_equations; lia).
            subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from].
            clear - NZ FAK' SX1 SX4 SX6 SXS SPH SH2 SH4 SH8 TS LO TL1 AL LY8. unfold id in *. Z.div_mod_to_equations.
            repeat split; try exact I; lia. }
        assert (Z2 : shz0 psegs m9 (S1 - 131072 + (131072 - 4112)) 4112).
        { replace (S1 - 131072 + (131072 - 4112)) with (S1 - 4112) by lia.
          eapply shz0_munchA; [exact SZK8| exact MU9|]. rewrite SX3. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from].
          clear - SH2 SH4 SH8 SX1 SX4 SX5 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
        pose proof (shz0_app psegs m9 (S1 - 131072) (131072 - 4112) 4112 ltac:(clear - TS LO TL1 AL SAB AB47; lia)
                      ltac:(clear - TS LO TL1 AL SAB AB47; lia) ltac:(clear - TS LO TL1 AL SAB AB47; lia)
                      ltac:(unfold id in S32; clear - S32; Z.div_mod_to_equations; lia)
                      ltac:(unfold id in S32; clear - S32; Z.div_mod_to_equations; lia) ltac:(clear - TS LO TL1 AL SAB AB47; lia) Z1 Z2) as Z3.
        replace (131072 - 4112 + 4112) with 131072 in Z3 by lia. exact Z3. }
      split.
      { unfold stk_shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *.
        unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wr_at_transport psegs); [| exact WM09].
        exact (shw_sub psegs m (SPE - (1024 + 131072)) (1024 + 131072) (S1 - 131072) 131072
                 ltac:(clear - LO TL1 AL; lia) ltac:(clear - TS; lia) ltac:(clear; lia) ltac:(clear - TS; lia)
                 ltac:(clear - SAB AB47; lia) SWS). }
      assert (KIS : forall P len a, 0 <= P -> 0 < len -> P + len <= AddrAU.img_hi ->
                      shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) ->
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m m9 a).
      { intros P len a H0 H1 H2 Ha. rewrite nshz_val in Ha by lia. rewrite shadow_of_div in Ha. unfold SHB in Ha.
        apply KEEP; [| right; left]; clear - Ha H0 H1 H2; Z.div_mod_to_equations; lia. }
      split.
      { apply (GS_FRAME m m9 GLOB). intros a (iv & IN & I1 & I2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as X1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as X0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X1.
        apply (KIS a 1 (shadow_of a)); [clear - X0 X1 I1 I2; lia| clear; lia| clear - X0 X1 I1 I2; lia|].
        rewrite nshz_val by (clear - X0 X1 I1 I2; lia). replace (a + 1 - 1) with a by (clear; lia). clear; lia. }
      split.
      { destruct GLOBS as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12).
        unfold glob_shzS, PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A in *.
        split; [eapply shz_eqonT; [exact G1| intros a Ha; eapply KIS; [| | | exact Ha]; lia| lia| lia]|].
        split; [eapply shz_eqonT; [exact G2| intros a Ha; eapply KIS; [| | | exact Ha]; lia| lia| lia]|].
        repeat (split; [eapply shz0_eqon; [eassumption| intros a Ha; eapply KIS; [| | | exact Ha]; lia]|]).
        eapply shz0_eqon; [eassumption| intros a Ha; eapply KIS; [| | | exact Ha]; lia]. }
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wr_at_transport psegs); [exact SHWD| exact WM09]|].
      { (* penvA_m: its cells (runtime slots, the stack guard, stdout's buffer shadow, the image head and its shadow)
           lie outside every write window *)
        assert (FKL2 : AddrAU.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
                       /\ 2147450880 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)).
        { pose proof FAKB as Xk. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Xk.
          rewrite shadow_of_div. unfold SHB. clear - Xk. Z.div_mod_to_equations. lia. }
        eapply ASpKitB.penvA_m_munchA;
          [exact PENV| exact MUA| exact WM09| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe| | | | |];
          try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard;
          subst WA; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from];
          clear - FKL2 FAK' SXB SXS TS LO TL1 AL; unfold id in *; Z.div_mod_to_equations; repeat split; try exact I; lia. } }
    exact VH9.
  Qed.

  Lemma frT_postA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (errv : word),
    forall (bitmap : Z),
    forall (HP : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ LF) m),
    forall (INB : In (p, A, cap) LB),
    forall (LFB : forall b : ABase.ablock, In b LF -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (FAKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free L (map to_ablock LB ++ LF) 3),
    forall (SMF0 : FrameOccA.sm_free L (map to_ablock LB ++ LF) 0),
    forall (SMF3b : sm_free2A L (map to_ablock LB ++ LF) 3),
    forall (ATR : atraces_okA L),
    forall (BA : bytes_at psegs m A (map (Z_to_bv 8) content)),
    forall (FBC : Forall (fun c : Z => 0 <= c < 256) content),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (AEFa : rw_cells psegs m AddrAU.d_tramp_armed [C1 (Z_to_bv 8 1)]),
    forall (AEFb : rw_cells psegs m (AddrAU.d_tramp_armed + 4) [C4 (wz bitmap); C4 (wz 0)]),
    forall (ext : list byte),
    forall (IH0 : rw_cells psegs m AddrAU.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (SCI0 : rw_cells psegs m AddrAU.d_sc_in [C8 (wz 0)]),
    forall (SCO0 : rw_cells psegs m AddrAU.d_sc_out [C8 (wz 0)]),
    forall (SCD0 : rw_cells psegs m AddrAU.d_sc_dict [C8 (wz 0)]),
    forall (SCW0 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz 0)]),
    forall (AUX : rauxv_okA m AB),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (UP : astdout_ptr_cells m),
    forall (FRM : frm0 fc),
    forall (SO : stdout_file m (psa_so st)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZS : stk_shz0 psegs m SPE TR_STACK_A),
    forall (SWS : stk_shw psegs m SPE TR_STACK_A),
    forall (GLOB : glob_shzA m),
    forall (GLOBS : glob_shzS m),
    forall (SHWD : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)),
    forall (PENV : PenvA.penvA_m m),
    forall (RLO : rng RNG lo (ABase.al_top L - lo)),
    forall (RSH : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo)),
    forall (RFAKE : AFake_iface.afake_rng L RNG),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (RA2 : id (bv_unsigned ra <> ABase.AMALLOC_PC)),
    forall (RA3 : id (bv_unsigned ra <> ABase.AFREE_PC)),
    forall (CST : atr_cstop L sp s0),
    forall (UMAL : forall r : Z, In r A_TR_MALLOC_RAS -> In (ABase.AMALLOC_PC :: r :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UFREE : In (ABase.AFREE_PC :: A_TR_FREE_RA :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UM1 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U L)),
    forall (UM2 : In [ABase.AMALLOC_PC] (ABase.al_U L)),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 1024 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (TSc : id (S1 = SPE - 640 \/ S1 = SPE - 656)),
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 656 <= S1 <= SPE - 640),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (INB' : In {| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := cap |} (map to_ablock LB ++ LF)),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : A mod 16 = 0),
    forall (m1 : mem),
    forall (c1 c2 c3 u c4 : list byte),
    forall (X : Z),
    forall (XC : X = SPE + -656 /\ S1 = SPE + -640 \/ X = S1 + 536 /\ S1 = SPE + -656),
    forall (MU1 : munch [(SPE + -656, SPE)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096))),
    forall (SH8 : id (shadow_of S1 + 80 <= shadow_of SPE)),
    forall (STm : forall m' : mem, wmono psegs m m' -> stk psegs m' lo SPE),
    forall (Fr : Z),
    forall (m2 : mem),
    forall (MU2 : munch [(ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (11571200 / 8))); (S1 - 4096, S1); (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (FKK : FrameA.fk_keep (map to_ablock LB ++ LF) m1 m2),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FAB : ABase.ablk Fr (Fr + 2048)),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (HP2 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m2),
    forall (SWF : shw psegs m2 Fr 2048),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)))),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE)),
    forall (SF5 : Fr + 2048 <= S1 - 4096),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)),
    forall (RWr : rw_cells psegs m2 (Fr + Z.of_nat 24) [CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]),
    forall (RFK1 : rng RNG (ABase.al_fake L) 11571200),
    forall (RFK2 : rng RNG (shadow_of (ABase.al_fake L)) (addr! (11571200 / 8))),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m3 : mem),
    forall (SV3 : rw_cells psegs m3 (SPE + -104) (sv_cells {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |})),
    forall (HDR3 : rw_cells psegs m3 Fr fkhdr_cells),
    forall (SHF1 : rw_cells psegs m3 (shadow_of Fr) (map (fun v : Z => C1 (Z_to_bv 8 v)) (repeat 241 4))),
    forall (SHBAND : rw_cells psegs m3 (shadow_of Fr + 4) fkband_cells),
    forall (MU3 : munch [(SPE + -656, SPE); (Fr, Fr + 24); (shadow_of Fr, shadow_of Fr + 60)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    forall (m4 : mem),
    forall (MU4 : munch [(shadow_of Fr + 60, shadow_of Fr + 60 + 81)] m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (m5 : mem),
    forall (SHT2' :  rw_cells psegs m5 (shadow_of Fr + 141) [C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243)]),
    forall (MU5 : munch [(shadow_of Fr + 141, shadow_of Fr + 196)] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (m6 : mem),
    forall (MU6 : munch [(shadow_of Fr + 60, shadow_of Fr + 60 + 81)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (FIL6 : MemFill.filled m6 (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) (MemFill.ms_bb 0)),
    forall (BK' : id (AddrAU.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (CP8 : 8 <= cap),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    let cb0 : byte := Z_to_bv 8 (nth 2 content 0) in
    let cb1 : byte := Z_to_bv 8 (nth 3 content 0) in
    forall (HP6 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m6),
    forall (ABS6 : m6 (wa (AsanEmbed.shad A + 0)) = Some (Z_to_bv 8 0)),
    forall (EQS : shadow_of (A + 2) = AsanEmbed.shad A + 0),
    forall (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)),
    forall (EQS' : shadow_of (A + 2) = shadow_of A),
    forall (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo),
    forall (m7 : mem),
    forall (MU7 : munch [(S1, S1 + 536)] m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (LY7u : AddrAU.img_hi <= ABase.al_fake L),
    forall (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096),
    forall (WM07 : wmono psegs m m7),
    forall (D8T : 8 * ((S1 - 4112) / 8) <= S1 - 4112 < 8 * ((S1 - 4112) / 8) + 8),
    forall (SX1 : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)),
    forall (SX3 : Z.of_nat (nshz (S1 - 4112) 4112) = 514),
    forall (SX4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112))),
    forall (SX5 : id (2147450880 <= shadow_of (S1 - 4112))),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (x1 x2 x3 x4 x5 x6 : word),
    forall (m8 : mem),
    forall (MU8 : munch [(S1 - 4112, S1); (shadow_of (S1 - 4112), shadow_of S1); (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24)] m7 m8),
    forall (WM8 : wmono psegs m7 m8),
    forall (SZK8 : stk_shz0 psegs m8 S1 4112),
    forall (LC8 : rw_cells psegs m8 (AddrAU.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext (hdr_config Lc content))))]),
    forall (rest : list byte),
    forall (LR8 : id (length rest = (4096 - length (sched_ext (hdr_config Lc content)))%nat)),
    forall (EX8 : rw_cells psegs m8 AddrAU.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (hdr_config Lc content)) ++ rest)]),
    forall (m9 : mem),
    forall (t0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2'' s6'' : word),
    forall (b44' c1' c2' c3' u' c4' : list byte),
    forall (FR9 :  rw_cells psegs m9 S1 (frA (C8 (wz (Fr + 576))) (C8 (wz (Z.lxor (Z.land (Fr + 672) (2 ^ 64 - 1)) (2 ^ 64 - 1)))) (C8 (wz (Fr + 408))) (C8 (wz (Fr + 400))) (C8 (wz Fr)) (C8 (wz (shadow_of Fr + 60))) (C8 (wz Fr)) (C8 (wz (Fr + 96))) (C8 (wz A_FAR_BASE)) (C8 (wz (Fr + 256))) (C8 (wz (Fr + 32))) (C8 (wz A_KFF80)) (C8 (wz (Fr + 224))) (C8 (wz (Fr + 208))) (C8 (wz (Fr + 64))) (C8 (wz (Fr + 176))) (C8 (wz (Fr + 192))) (C8 (wz (Fr + 144))) (C8 (wz (Fr + 128))) (C8 (wz (Fr + 240))) (C8 (wz A_KFFFFF)) (C8 (wz 0)) (C8 (wz AddrAU.d_dsl____str__4)) (C8 (wz (Fr + 496))) (C8 (wz (1024 ≪ Z.land (Z.land ((if Lc =? 0 then 0 else bv_unsigned cb0) ≫ 2) 6) 63))) (C8 (wz (Z.land ((if Lc =? 0 then 0 else bv_unsigned cb0) ≫ 2) 1))) (C8 (wz (Z.land (if Lc =? 0 then 0 else bv_unsigned cb0) 3 + 1))) (C8 (wz (A + 2))) (C8 (wz (A + 6 + Lc))) (C8 (wz (zlength content - 6 - Lc))) (C8 (wz (if Lc <? 2 then A_RNG_XOR else Z.lxor (bv_unsigned cb1) A_RNG_XOR))) (C8 (wz (Z.land (if Lc =? 0 then 0 else bv_unsigned cb0) 3))) (C8 (wz Lc)) (C8 (wz AddrAU.d_ihdr)) (C8 (wz (Fr + 584))) (C8 (wz (Fr + 568))) (C8 (wz (Fr + 160))) (C8 (wz (Fr + 1264))) (C8 (wz AddrAU.d_dsl____str__3)) (C8 (wz SHB)) (C8 (wz (Fr + 656))) (C8 (wz A_SCW_BASE)) (C8 (wz A_SCD_BASE)) (C8 (wz A_SCO_BASE)) (CB 8 b44') (C8 (wz A_SCI_BASE)) (C8 (wz (Fr + 560))) (C8 (wz (Fr + 672))) (C8 (wz A_FNV_PRIME)) (C8 (wz A_FNV_BASIS)) (C8 (wz Fr)) c1' c2' c3' u' c4')),
    forall (AR9 : rw_cells psegs m9 AddrAU.d_dsl_alloc_armed [C1 (if bv_unsigned (Z_to_bv 8 1) =? 0 then Z_to_bv 8 1 else Z_to_bv 8 0)]),
    forall (FA9 : rw_cells psegs m9 AddrAU.d_fa_ready [C1 (if bv_unsigned (Z_to_bv 8 1) =? 0 then Z_to_bv 8 0 else Z_to_bv 8 1)]),
    forall (MU9 : munch [(S1, S1 + 536); (AddrAU.d_dsl_alloc_armed, AddrAU.d_dsl_alloc_armed + 1); (AddrAU.d_fa_ready, AddrAU.d_fa_ready + 1)] m8 m9),
    forall (WM9 : wmono psegs m8 m9),
    forall (MI9 : mem_inv psegs m9),
    exists (Ff : Z) (x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (s : trslotsA), MS (mkR (wz A_TR_TAERA) (wz (tr_s1 SPE)) gp (wz RATP_A) t0'' x1 x2 (wz SPE) (wz S1) (wz 0) a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2'' (wz (-14)) (wz Fr) (wz (Fr + 160)) s6'' (wz (shadow_of Fr)) (wz 1) s9 (wz (Fr + 480)) (wz (Fr + 1056)) x3 x4 x5 x6) FR (wz A_TR_REP4) fc None m9 (seg_rom psegs) = MS (hregsA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE 0 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR' (wz A_TR_REP) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RepHeadA AI glob_shzA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG (init_dstate (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) bitmap (hdr_config Lc content) (hdr_payload Lc content)) st m' /\ sprivA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE s {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m' /\ slots_invA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := hdr_payload Lc content; k_cfg := hdr_config Lc content; k_repeats := 1 + nth 0 (hdr_config Lc content) 0 mod 4; k_terse := Z.testbit (nth 0 (hdr_config Lc content) 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 (hdr_config Lc content) 0 / 8) mod 4)) |} s /\ flags_slotsA s false /\ spctx_okA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := hdr_payload Lc content; k_cfg := hdr_config Lc content; k_repeats := 1 + nth 0 (hdr_config Lc content) 0 mod 4; k_terse := Z.testbit (nth 0 (hdr_config Lc content) 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 (hdr_config Lc content) 0 / 8) mod 4)) |} SPE /\ fpA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG /\ unw_okA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} /\ FrameOccA.sm_free L (map to_ablock LB ++ LF) 3 /\ presFA AI {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} (winFA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE) m m'.
  Proof.
    intros L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo errv bitmap HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb ext IH0 SCI0 SCO0 SCD0 SCW0 AUX SPE SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA S1 TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 c1 c2 c3 u c4 X XC MU1 WM1 D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr m2 MU2 WM2 FKK F0 F64 FAB FLO FHI HP2 SWF junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP RWr RFK1 RFK2 ESH m3 SV3 HDR3 SHF1 SHBAND MU3 WM3 m4 MU4 WM4 m5 SHT2' MU5 WM5 m6 MU6 WM6 FIL6 BK' LCC CP8 SPH DJF cb0 cb1 HP6 ABS6 EQS EQS1 EQS' SCB m7 MU7 WM7 LY7u SZX WM07 D8T SX1 SX3 SX4 SX5 FAK' x1 x2 x3 x4 x5 x6 m8 MU8 WM8 SZK8 LC8 rest LR8 EX8 m9 t0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2'' s6'' b44' c1' c2' c3' u' c4' FR9 AR9 FA9 MU9 WM9 MI9. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    (* ---- what the prologue keeps (11-15 A_fr_T's R / KP route): the image but the     cells and the two flags, the
       image's shadow band, the live blocks, the stack above SPE and its shadow, the shadow of the live fake blocks ---- *)
    set (LB' := map to_ablock LB ++ LF) in *.
    assert (LBK : forall b, In b LB' ->
              AddrAU.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
              /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= ATOP
              /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                  + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= 2147450880
                  \/ 17594333495296 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)).
    { intros b Hb. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb)
        as (BB1 & BB2 & BB3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB1.
      assert (BKb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                       + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)).
      { subst LB'. apply in_app_or in Hb as [Hb|Hb]; [| exact (LFB b Hb)].
        apply in_map_iff in Hb as ([[p' A'] n'] & <- & Hb'). unfold to_ablock. cbn [fst snd].
        assert (IN' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p') A' n') (map to_ablock LB ++ LF))
          by (apply in_or_app; left; apply (in_map to_ablock) in Hb'; exact Hb').
        exact (proj1 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP IN')))). }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKb.
      clear - BB1 BB2 BB3 BKb. lia. }
    assert (NFB : ~ In (FKBo 5 Fr) LB').
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
      apply NoDup_cons_iff in ND. exact (proj1 ND). }
    assert (DJB : forall b, In b LB' ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
              + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= Fr
              \/ Fr + 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b).
    { intros b Hb. assert (NE : FKBo 5 Fr <> b) by (intros E; subst b; contradiction).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                  (or_introl eq_refl) (or_intror Hb) NE) as [D|D];
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D;
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048 in D; lia. }
    assert (FAB2 : Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr).
    { pose proof FAB as Xf. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Xf.
      clear - Xf. lia. }
    hideT FAB2.
    assert (SXB : 2147450880 + AddrAU.img_hi / 8 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)).
    { rewrite shadow_of_div. unfold SHB. clear - LY7u D8K. unfold id in *. Z.div_mod_to_equations. lia. }
    hideT SXB.
    set (R := fun a : Z =>
      (0 <= a < AddrAU.img_hi /\ ~ (AddrAU.d_tramp_ext <= a < AddrAU.d_tramp_ext + 4096)
         /\ ~ (AddrAU.d_tramp_armed + 16 <= a < AddrAU.d_tramp_armed + 24) /\ a <> AddrAU.d_dsl_alloc_armed /\ a <> AddrAU.d_fa_ready)
      \/ (2147450880 <= a < 2147450880 + AddrAU.img_hi / 8)
      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB' a
      \/ (SPE <= a < 2^47)
      \/ (exists a', SPE <= a' < 2^47 /\ a = shadow_of a')
      \/ (exists a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB' a' /\ a = shadow_of a')).
    (* each phase keeps R *)
    assert (KPF : forall (W : list (Z * Z)) mA mB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W mA mB ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs mA mB ->
                    (forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W a) ->
                    forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon mA mB a)
      by (intros W mA mB MUx WMx Ox a Ha HR; exact (eqon_munchT W mA mB a MUx WMx Ha (Ox a Ha HR))).
    (* the frame-only phases (T0 [SPE - 656, SPE), T3 / T4 [S1, S1 + 536)) *)
    assert (OFR : forall lo' hi', SPE - 656 <= lo' -> hi' <= SPE -> forall a, 0 <= a < 2^64 -> R a ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside [(lo', hi')] a).
    { intros lo' hi' L1 L2 a Ha HR. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside]. split; [| exact I].
      destruct HR as [(I1 & _)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - I1 L1 TS LO TL1 AL. lia.
      - clear - I1 L1 TS LO TL1 AL. Z.div_mod_to_equations. lia.
      - pose proof (LBK b Hb) as Xb. clear - Xb Hr L1 TS LO TL1 AL. lia.
      - clear - I1 L2. lia.
      - pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB. clear - Ha' L1 TS LO TL1 AL H. Z.div_mod_to_equations. lia.
      - pose proof (LBK _ Hin) as Xb. cbn in Xb. pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB.
        clear - Xb Hr L1 TS LO TL1 AL AH H. Z.div_mod_to_equations. lia. }
    assert (SXS : 2147450880 + AddrAU.img_hi / 8 <= shadow_of (S1 - 4112)).
    { rewrite shadow_of_div. unfold SHB. clear - D8T TS LO TL1 AL. unfold id in *. Z.div_mod_to_equations. lia. }
    hideT SXS.
    (* windows inside F's shadow (the f8 call, T2, the 00 call) *)
    assert (OSH : forall lo' hi', shadow_of Fr <= lo' -> hi' <= shadow_of Fr + 256 -> forall a, 0 <= a < 2^64 -> R a ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside [(lo', hi')] a).
    { intros lo' hi' L1 L2 a Ha HR. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside]. split; [| exact I].
      destruct HR as [(I1 & _)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - I1 L1 SF1 SF2. unfold id in *. lia.
      - clear - I1 L1 SXB SF2. unfold id in *. Z.div_mod_to_equations. lia.
      - pose proof (LBK b Hb) as Xb. clear - Xb Hr L1 L2 SF1 SF2 SF3 SF4 SPH. unfold id in *. lia.
      - clear - I1 L2 SF3 SF4 SH2 LO TS. unfold id in *. lia.
      - assert (S' : shadow_of SPE <= shadow_of a')
          by (pose proof (div8_bounds a'); rewrite !shadow_of_div; clear - Ha' D8E H; unfold id in *; Z.div_mod_to_equations; lia).
        clear - S' L2 SF3 SF4. unfold id in *. lia.
      - pose proof (LBK _ Hin) as Xb. pose proof (DJB _ Hin) as Yb. cbn in Xb, Yb.
        assert (S' : shadow_of a' + 1 <= shadow_of Fr \/ shadow_of Fr + 256 <= shadow_of a').
        { pose proof (div8_bounds a'). rewrite !shadow_of_div. clear - Xb Yb Hr H D8F F64. unfold id in *. Z.div_mod_to_equations. lia. }
        clear - S' L1 L2. lia. }
    assert (KP1 : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m m1 a)
      by exact (KPF _ _ _ MU1 WM1 (OFR (SPE + -656) SPE ltac:(lia) ltac:(lia))).
    assert (KP2 : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m1 m2 a).
    { intros a Ha HR.
      destruct HR as [(I1 & _)|[I1|[IB|[I1|[(a' & Ha' & ->)|IF]]]]].
      - eapply eqon_munchT; [exact MU2| exact WM2| exact Ha|]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside].
        clear - I1 LY7u SF1 SH1 SH5 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - eapply eqon_munchT; [exact MU2| exact WM2| exact Ha|]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside].
        clear - I1 FAK' SXB SXS SX1 TS LO TL1 AL. unfold id in *. Z.div_mod_to_equations. repeat split; try exact I; lia.
      - split; [apply FKK; [exact Ha| left; exact IB]| apply WM2].
      - eapply eqon_munchT; [exact MU2| exact WM2| exact Ha|]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside].
        clear - I1 LY8 SF4 SH2 SH4 SH8 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - eapply eqon_munchT; [exact MU2| exact WM2| exact Ha|]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside].
        assert (S' : 2147450880 <= shadow_of SPE <= shadow_of a' /\ shadow_of a' < 17594333495296)
          by (pose proof (div8_bounds a'); rewrite !shadow_of_div; unfold SHB; clear - Ha' D8E H RSP; unfold id in *;
              Z.div_mod_to_equations; lia).
        clear - S' FAK' SF4 SH1 SH2 SH4 SH5 SH8 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - split; [apply FKK; [exact Ha| right; exact IF]| apply WM2]. }
    assert (KP3 : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m2 m3 a).
    { intros a Ha HR. eapply eqon_munchT; [exact MU3| exact WM3| exact Ha|].
      assert (O1 := OFR (SPE + -656) SPE ltac:(lia) ltac:(lia) a Ha HR).
      assert (O3 := OSH (shadow_of Fr) (shadow_of Fr + 60) ltac:(lia) ltac:(lia) a Ha HR).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in O1, O3 |- *.
      split; [exact (proj1 O1)|]. split; [| split; [exact (proj1 O3)| exact I]].
      destruct HR as [(I1 & _)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - I1 FLO LY7u. lia.
      - clear - I1 FAB2. unfold id in *. Z.div_mod_to_equations. lia.
      - pose proof (DJB b Hb) as Yb. clear - Yb Hr. lia.
      - clear - I1 FHI LY8 TL1 LO TS. lia.
      - assert (S' : 2147450880 <= shadow_of SPE <= shadow_of a' /\ shadow_of a' < 17594333495296)
          by (pose proof (div8_bounds a'); rewrite !shadow_of_div; unfold SHB; clear - Ha' D8E H RSP; unfold id in *;
              Z.div_mod_to_equations; lia).
        clear - S' FAB2 FHI LY8 TL1 LO TS SH2. unfold id in *. lia.
      - pose proof (LBK _ Hin) as Xb. cbn in Xb.
        assert (S' : 2147450880 <= shadow_of a' /\ shadow_of a' < 17594333495296)
          by (pose proof (div8_bounds a'); rewrite !shadow_of_div; unfold SHB; clear - Xb Hr H AH AL; unfold id in *;
              Z.div_mod_to_equations; lia).
        clear - S' FAB2. unfold id in *. lia. }
    assert (KP4 : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m3 m4 a)
      by exact (KPF _ _ _ MU4 WM4 (OSH (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) ltac:(lia) ltac:(lia))).
    assert (KP5 : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m4 m5 a)
      by exact (KPF _ _ _ MU5 WM5 (OSH (shadow_of Fr + 141) (shadow_of Fr + 196) ltac:(lia) ltac:(lia))).
    assert (KP6 : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m5 m6 a)
      by exact (KPF _ _ _ MU6 WM6 (OSH (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) ltac:(lia) ltac:(lia))).
    assert (KP7 : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m6 m7 a)
      by exact (KPF _ _ _ MU7 WM7 (OFR S1 (S1 + 536) ltac:(lia) ltac:(lia))).
    assert (KP8 : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m7 m8 a).
    { intros a Ha HR. eapply eqon_munchT; [exact MU8| exact WM8| exact Ha|]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside].
      destruct HR as [(I1 & I2 & I3 & _)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - I1 I2 I3 SX5 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - clear - I1 SXS TS LO TL1 AL. unfold id in *. Z.div_mod_to_equations. repeat split; try exact I; lia.
      - pose proof (LBK b Hb) as Xb. clear - Xb Hr SX1 SX5 SH4 SH8 SPH TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - clear - I1 SH8 SH2 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - assert (S' : 2147450880 <= shadow_of SPE <= shadow_of a' /\ shadow_of a' < 17594333495296)
          by (pose proof (div8_bounds a'); rewrite !shadow_of_div; unfold SHB; clear - Ha' D8E H RSP; unfold id in *;
              Z.div_mod_to_equations; lia).
        clear - S' SX1 SH4 SH8 SH2 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - pose proof (LBK _ Hin) as Xb. cbn in Xb.
        assert (S' : 2147450880 <= shadow_of a' /\ shadow_of a' + 1 <= shadow_of (S1 - 4112))
          by (pose proof (div8_bounds a'); pose proof (div8_bounds (S1 - 4112)); rewrite !shadow_of_div; unfold SHB;
              clear - Xb Hr H H0 TS LO TL1 AL; unfold id in *; Z.div_mod_to_equations; lia).
        clear - S' SX1 SH2 SH4 SH8 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
    assert (KP9 : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m8 m9 a).
    { intros a Ha HR. eapply eqon_munchT; [exact MU9| exact WM9| exact Ha|].
      assert (O1 := OFR S1 (S1 + 536) ltac:(lia) ltac:(lia) a Ha HR).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in O1 |- *.
      split; [exact (proj1 O1)|].
      destruct HR as [(I1 & _ & _ & I4 & I5)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - I1 I4 I5. repeat split; try exact I; lia.
      - clear - I1. Z.div_mod_to_equations. repeat split; try exact I; lia.
      - pose proof (LBK b Hb) as Xb. clear - Xb Hr. repeat split; try exact I; lia.
      - clear - I1 TS LO TL1 AL. repeat split; try exact I; lia.
      - pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB. clear - Ha' TS LO TL1 AL H. Z.div_mod_to_equations.
        repeat split; try exact I; lia.
      - pose proof (LBK _ Hin) as Xb. cbn in Xb. pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB.
        clear - Xb Hr TS LO TL1 AL AH H. Z.div_mod_to_equations. repeat split; try exact I; lia. }
    assert (KEEP : forall a, 0 <= a < 2^64 -> R a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m m9 a).
    { intros a Ha HR.
      eapply eqon_transT; [| exact (KP9 a Ha HR)]. eapply eqon_transT; [| exact (KP8 a Ha HR)].
      eapply eqon_transT; [| exact (KP7 a Ha HR)]. eapply eqon_transT; [| exact (KP6 a Ha HR)].
      eapply eqon_transT; [| exact (KP5 a Ha HR)]. eapply eqon_transT; [| exact (KP4 a Ha HR)].
      eapply eqon_transT; [| exact (KP3 a Ha HR)]. eapply eqon_transT; [| exact (KP2 a Ha HR)]. exact (KP1 a Ha HR). }
    (* ---- the fake frame's body [F + 24, F + 2048) at m9, in the post's cuts: 8 | 448 band | 648 V | 136 | 240 line | 536 ---- *)
    assert (SZJ : Z.of_nat (cells_size [CB 2016 junk; C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 5 Fr))])
                  = 2024) by (vm_compute; reflexivity).
    transTx RWr MU3 WM3 ltac:(rewrite SZJ; clear - TS LO TL1 SF5 FSEP; unfold id in *; repeat split; try exact I; lia).
    transTx RWr MU4 WM4 ltac:(rewrite SZJ; clear - FSEP; unfold id in *; repeat split; try exact I; lia).
    transTx RWr MU5 WM5 ltac:(rewrite SZJ; clear - FSEP; unfold id in *; repeat split; try exact I; lia).
    transTx RWr MU6 WM6 ltac:(rewrite SZJ; clear - FSEP; unfold id in *; repeat split; try exact I; lia).
    transTx RWr MU7 WM7 ltac:(rewrite SZJ; clear - SF5; repeat split; try exact I; lia).
    transTx RWr MU8 WM8 ltac:(rewrite SZJ; clear - FHI LY8 TL1 LO TS FAB2 SX5 SX1 SH4 SH8 SPH FLO LY7u; unfold id in *;
                              repeat split; try exact I; lia).
    transTx RWr MU9 WM9 ltac:(rewrite SZJ; clear - SF5 FLO LY7u; repeat split; try exact I; lia).
    apply (rw_cells_split_CB psegs m9 (Fr + 24) [] 2016 junk [C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 5 Fr))]
             [8; 448; 648; 136; 240; 536]%nat) in RWr; [| reflexivity].
    cbn [app mk_CB_cells] in RWr.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 2 RWr)) as VJ.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in VJ.
    replace (Fr + 24 + 456) with (Fr + 480) in VJ by lia.
    (* V's shadow: zero since __asan_set_shadow_00, kept by T3, the tramp and T4 *)
    pose proof (filled_munchT _ _ _ (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) _ MU7
                  ltac:(intros ?a ?Ha; cbn [outside]; clear - Ha SF3 SF4 SH2 LO TS; unfold id in *; split; [lia| exact I]) FIL6) as FIL7.
    pose proof (filled_munchT _ _ _ (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) _ MU8
                  ltac:(intros ?a ?Ha; cbn [outside]; clear - Ha SF1 SF2 SF3 SF4 SH2 LO TS SX4 SX1 SH4; unfold id in *;
                        repeat split; try exact I; lia) FIL7) as FIL8.
    pose proof (filled_munchT _ _ _ (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) _ MU9
                  ltac:(intros ?a ?Ha; cbn [outside]; clear - Ha SF1 SF2 SF3 SF4 SH2 LO TS; unfold id in *;
                        repeat split; try exact I; lia) FIL8) as FIL9.
    clear FIL7 FIL8.
    assert (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60) by (rewrite !shadow_of_div; clear - F64; Z.div_mod_to_equations; lia).
    assert (NVF : Z.of_nat (nshz (Fr + 480) 648) = 81) by (rewrite nshz_val by lia; clear - F64; Z.div_mod_to_equations; lia).
    assert (VSH9 : shz0 psegs m9 (Fr + 480) 648)
      by (eapply (shz0_of_filledT m9 (Fr + 480) 648 (shadow_of Fr + 60) 81); [exact SVF| exact NVF
            | clear - SF1 SF2; unfold id in *; lia| clear - SF3 SF4 SH2 LO TS RSP; unfold id in *; lia| exact FIL9]).
    (* the statics: the two flags from T4, the rest kept (the image but the     cells and the flags) *)
    replace (bv_unsigned (Z_to_bv 8 1) =? 0) with false in AR9, FA9 by reflexivity.
    assert (KIM : forall A0 cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A0 cs ->
                    (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> R a) ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 A0 cs).
    { intros A0 cs H Hr. eapply rw_cells_eqon; [exact H|]. intros a Ha. apply KEEP; [| exact (Hr a Ha)].
      destruct H as [_ (W0 & W1 & _)]. lia. }
    assert (ST9 : statics0A m9).
    { unfold statics0A. split; [exists 0; split; [lia| exact AR9]|]. split; [exact FA9|].
      split; [apply (KIM _ _ IH0); intros a Ha; left; cbn in Ha; repeat split; lia|].
      split; [apply (KIM _ _ SCI0); intros a Ha; left; cbn in Ha; repeat split; lia|].
      split; [apply (KIM _ _ SCO0); intros a Ha; left; cbn in Ha; repeat split; lia|].
      split; [apply (KIM _ _ SCD0); intros a Ha; left; cbn in Ha; repeat split; lia|].
      apply (KIM _ _ SCW0); intros a Ha; left; cbn in Ha; repeat split; lia. }
    (* the heap through T3, the tramp and T4, then the fresh frame last *)
    assert (HP7 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: LB') m7).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP6| exact MU7| exact WM7|].
      constructor; [| constructor]. left; left; cbn [fst snd]; split; clear - LO TL1 TS SAB AB47; lia. }
    assert (HP8 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: LB') m8).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP7| exact MU8| exact WM8|].
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      constructor; [| constructor; [| constructor; [| constructor; [| constructor]]]]; cbn [fst snd];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      - left; left; split; clear - LO TL1 TS SAB AB47; lia.
      - right; right; left. rewrite !shadow_of_div. unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
        clear - S32 TS LO TL1 AL SAB AB47. unfold id in *. Z.div_mod_to_equations. split; lia.
      - left; right; left. exists iv. split; [exact IN| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO,
                                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI in *; lia].
      - left; right; left. exists iv. split; [exact IN| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO,
                                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI in *; lia]. }
    assert (HP9 : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ (LF ++ [FKBo A_TR_FKC Fr])) m9).
    { assert (HP9' : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: LB') m9).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP8| exact MU9| exact WM9|].
        destruct ACI_DSLC as (iv & IN & I1 & I2).
        constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
        - left; left; split; clear - LO TL1 TS SAB AB47; lia.
        - left; right; left. exists iv. split; [exact IN| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO,
                                                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI in *; lia].
        - left; right; left. exists iv. split; [exact IN| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO,
                                                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI in *; lia]. }
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HP9'].
      subst LB'. rewrite app_assoc. apply Permutation_cons_append. }
    (* V's hull: its shadow writable and in the footprint *)
    assert (WM29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m2 m9).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ WM3 WM4) as Wa.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ Wa WM5) as Wb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ Wb WM6) as Wc.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ Wc WM7) as Wd.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ Wd WM8) as We.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ We WM9). }
    assert (VH9 : vhull_okA RNG m9 (Fr + 480)).
    { unfold vhull_okA, vhullA_lo, vhullA_hi.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE.
      assert (HL : 64 * ((Fr + 480) / 64) = Fr + 448 /\ 64 * ((Fr + 480 + 648 + 63) / 64) = Fr + 1152)
        by (clear - F64; Z.div_mod_to_equations; lia).
      destruct HL as [HL1 HL2]. rewrite HL1, HL2. split.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wr_at_transport psegs); [| exact WM29].
        exact (shw_sub psegs m2 Fr 2048 (Fr + 448) (Fr + 1152 - (Fr + 448)) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                 ltac:(clear - FHI LY8 AH; lia) SWF).
      - rewrite !ESH.
        assert (E448 : shadow_of (Fr + 448) = shadow_of Fr + 56 /\ shadow_of (Fr + 1152) = shadow_of Fr + 144)
          by (rewrite !shadow_of_div; clear - F64; Z.div_mod_to_equations; lia).
        destruct E448 as [E1' E2']. rewrite E1', E2'.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
          [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]. }
    (* ---- every write of the prologue in one window WA (11-15's MUA), and what lies apart from it (DWA) ---- *)
    set (WA := [(S1 - 4112, SPE);
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 11571200);
                (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L),
                 shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) + (addr! (11571200 / 8)));
                (shadow_of (S1 - 4112), shadow_of S1); (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096);
                (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24); (AddrAU.d_dsl_alloc_armed, AddrAU.d_dsl_alloc_armed + 1);
                (AddrAU.d_fa_ready, AddrAU.d_fa_ready + 1)]).
    assert (SUBW : forall W, (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside WA x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) ->
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.sub_fp W WA) by (intros W H; exact H).
    assert (MUA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m m9).
    { assert (N1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m m1).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_weaken; [| exact MU1]. apply SUBW.
        intros x Hx. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *. destruct Hx as (O1 & _).
        split; [clear - O1 TS; lia| exact I]. }
      assert (N2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m1 m2).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_weaken; [| exact MU2]. apply SUBW.
        intros x Hx. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *. destruct Hx as (O1 & O2 & O3 & O4 & _).
        clear - O1 O2 O3 O4 TS SX1 SH4. unfold id in *. repeat split; try exact I; lia. }
      assert (N3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m2 m3).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_weaken; [| exact MU3]. apply SUBW.
        intros x Hx. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *. destruct Hx as (O1 & O2 & O3 & _).
        clear - O1 O2 O3 TS FLO FHI SF2 SF3. unfold id in *. repeat split; try exact I; lia. }
      assert (N4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m3 m4).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_weaken; [| exact MU4]. apply SUBW.
        intros x Hx. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *. destruct Hx as (_ & _ & O3 & _).
        clear - O3 SF2 SF3. unfold id in *. repeat split; try exact I; lia. }
      assert (N5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m4 m5).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_weaken; [| exact MU5]. apply SUBW.
        intros x Hx. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *. destruct Hx as (_ & _ & O3 & _).
        clear - O3 SF2 SF3. unfold id in *. repeat split; try exact I; lia. }
      assert (N6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m5 m6).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_weaken; [| exact MU6]. apply SUBW.
        intros x Hx. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *. destruct Hx as (_ & _ & O3 & _).
        clear - O3 SF2 SF3. unfold id in *. repeat split; try exact I; lia. }
      assert (N7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m6 m7).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_weaken; [| exact MU7]. apply SUBW.
        intros x Hx. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *. destruct Hx as (O1 & _).
        split; [clear - O1 TS; lia| exact I]. }
      assert (N8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m7 m8).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_weaken; [| exact MU8]. apply SUBW.
        intros x Hx. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *.
        destruct Hx as (O1 & _ & _ & O4 & O5 & O6 & _). clear - O1 O4 O5 O6 TS. repeat split; try exact I; lia. }
      assert (N9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WA m8 m9).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_weaken; [| exact MU9]. apply SUBW.
        intros x Hx. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *.
        destruct Hx as (O1 & _ & _ & _ & _ & _ & O7 & O8 & _). clear - O1 O7 O8 TS. repeat split; try exact I; lia. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_trans; [| exact N9].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_trans; [| exact N8].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_trans; [| exact N7].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_trans; [| exact N6].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_trans; [| exact N5].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_trans; [| exact N4].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_trans; [| exact N3].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_trans; [| exact N2]. exact N1. }
    assert (DWA : forall A' k, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrAU.img_hi / 8 ->
                  (A' + k <= AddrAU.img_hi \/ 2147450880 <= A') ->
                  (A' + k <= AddrAU.d_tramp_ext \/ AddrAU.d_tramp_ext + 4096 <= A') ->
                  (A' + k <= AddrAU.d_tramp_armed + 16 \/ AddrAU.d_tramp_armed + 24 <= A') ->
                  (A' + k <= AddrAU.d_dsl_alloc_armed \/ AddrAU.d_dsl_alloc_armed + 1 <= A') ->
                  (A' + k <= AddrAU.d_fa_ready \/ AddrAU.d_fa_ready + 1 <= A') ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from WA A' k).
    { intros A' k K0 K1 K2 K3 K4 K5 K6 K7. subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from].
      clear - K0 K1 K2 K3 K4 K5 K6 K7 FAK' LY7u SX1 SXS SXB SX4 TS LO TL1 AL. unfold id in *. Z.div_mod_to_equations.
      repeat split; try exact I; lia. }
    assert (WM09 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m9)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ WM07
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ WM8 WM9)).
    assert (KHB : forall a, A <= a < A + cap -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.eqon m m9 a).
    { intros a Ha. apply KEEP; [unfold id in BK'; clear - Ha BK' B0 BT AH; lia|]. right; right; left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A cap).
      split; [exact INB'| cbn; lia]. }
    assert (SX6 : shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of lo).
    { rewrite !shadow_of_div. clear - D8K D8L LY8 TL1. unfold id in *. Z.div_mod_to_equations. lia. }
    hideT SX6.
    (* ---- the real frame at m9 in sprivA's pieces: run1 | c1 | run2 | c2 | run3 | c3 | run4 | u | F2 | c4 ---- *)
    unfold frA in FR9.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 14 FR9) as RR1. pose proof (ASpKitB.rw_cells_skipB _ _ _ 14 FR9) as Fa. clear FR9.
    cbn [firstn skipn] in RR1, Fa. szfixT Fa 112.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 Fa) as RC1. pose proof (ASpKitB.rw_cells_skipB _ _ _ 1 Fa) as Fb. clear Fa.
    cbn [firstn skipn] in RC1, Fb. szfixT Fb 64. replace (S1 + 112 + 64) with (S1 + 176) in Fb by lia.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 7 Fb) as RR2. pose proof (ASpKitB.rw_cells_skipB _ _ _ 7 Fb) as Fc. clear Fb.
    cbn [firstn skipn] in RR2, Fc. szfixT Fc 56. replace (S1 + 176 + 56) with (S1 + 232) in Fc by lia.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 Fc) as RC2. pose proof (ASpKitB.rw_cells_skipB _ _ _ 1 Fc) as Fd. clear Fc.
    cbn [firstn skipn] in RC2, Fd. szfixT Fd 8. replace (S1 + 232 + 8) with (S1 + 240) in Fd by lia.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 15 Fd) as RR3. pose proof (ASpKitB.rw_cells_skipB _ _ _ 15 Fd) as Fe. clear Fd.
    cbn [firstn skipn] in RR3, Fe. szfixT Fe 120. replace (S1 + 240 + 120) with (S1 + 360) in Fe by lia.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 Fe) as RC3. pose proof (ASpKitB.rw_cells_skipB _ _ _ 1 Fe) as Ff. clear Fe.
    cbn [firstn skipn] in RC3, Ff. szfixT Ff 8. replace (S1 + 360 + 8) with (S1 + 368) in Ff by lia.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 8 Ff) as RR4a. pose proof (ASpKitB.rw_cells_skipB _ _ _ 8 Ff) as Fg. clear Ff.
    cbn [firstn skipn] in RR4a, Fg. szfixT Fg 64. replace (S1 + 368 + 64) with (S1 + 432) in Fg by lia.
    (* the repeat slot s1 + 432: junk, as one word (the repeat head writes it) *)
    pose proof (rw_cells_cb_wordsA _ _ [] 1 b44' _ Fg) as Fg'. clear Fg.
    cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zcells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunks] in Fg'.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 6 Fg') as RR4b. pose proof (ASpKitB.rw_cells_skipB _ _ _ 6 Fg') as Fh. clear Fg'.
    cbn [firstn skipn] in RR4b, Fh. szfixT Fh 48. replace (S1 + 432 + 48) with (S1 + 480) in Fh by lia.
    pose proof (rw_cells_app_join _ _ _ _ _ RR4a RR4b
      ltac:(lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
              replace (Z.of_nat (cells_size cs)) with 64 by (vm_compute; reflexivity) end; lia)) as RR4. clear RR4a RR4b.
    cbn [app] in RR4.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 Fh) as RU. pose proof (ASpKitB.rw_cells_skipB _ _ _ 1 Fh) as Fi. clear Fh.
    cbn [firstn skipn] in RU, Fi. szfixT Fi 16. replace (S1 + 480 + 16) with (S1 + 496) in Fi by lia.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 Fi) as RF2. pose proof (ASpKitB.rw_cells_skipB _ _ _ 1 Fi) as RC4. clear Fi.
    cbn [firstn skipn] in RF2, RC4. szfixT RC4 8. replace (S1 + 496 + 8) with (S1 + 504) in RC4 by lia.
    lazymatch type of RR4 with
    | context [C8 (Z_to_bv 64 ?z) :: C8 (Z_to_bv 64 ASpFrame.A_SCI_BASE) :: _] => set (zrep := z) in RR4
    end.
    (* ---- T1's facts (saves, F's header, F's shadow head and band) and T2's shadow bytes, at m9 ---- *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv_cells, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.saves_cells in SV3.
    transTc SV3 MU4 WM4 ltac:(clear - TS LO SF3 SF4 SH2; unfold id in *; repeat split; try exact I; lia).
    transTc SV3 MU5 WM5 ltac:(clear - TS LO SF3 SF4 SH2; unfold id in *; repeat split; try exact I; lia).
    transTc SV3 MU6 WM6 ltac:(clear - TS LO SF3 SF4 SH2; unfold id in *; repeat split; try exact I; lia).
    transTc SV3 MU7 WM7 ltac:(clear - TS; repeat split; try exact I; lia).
    transTc SV3 MU8 WM8 ltac:(clear - TS LO TL1 AL SX1 SH2 SH4 SH8; unfold id in *; repeat split; try exact I; lia).
    transTc SV3 MU9 WM9 ltac:(clear - TS LO TL1 AL; repeat split; try exact I; lia).
    transTx HDR3 MU4 WM4 ltac:(szgT 24; clear - FSEP; unfold id in *; repeat split; try exact I; lia).
    transTx HDR3 MU5 WM5 ltac:(szgT 24; clear - FSEP; unfold id in *; repeat split; try exact I; lia).
    transTx HDR3 MU6 WM6 ltac:(szgT 24; clear - FSEP; unfold id in *; repeat split; try exact I; lia).
    transTx HDR3 MU7 WM7 ltac:(szgT 24; clear - SF5; repeat split; try exact I; lia).
    transTx HDR3 MU8 WM8 ltac:(szgT 24; clear - FHI LY8 TL1 LO TS FAB2 SX5 SX1 SH4 SH8 SPH FLO LY7u; unfold id in *;
                               repeat split; try exact I; lia).
    transTx HDR3 MU9 WM9 ltac:(szgT 24; clear - SF5 FLO LY7u; repeat split; try exact I; lia).
    transTx SHF1 MU4 WM4 ltac:(szgT 4; clear; repeat split; try exact I; lia).
    transTx SHF1 MU5 WM5 ltac:(szgT 4; clear; repeat split; try exact I; lia).
    transTx SHF1 MU6 WM6 ltac:(szgT 4; clear; repeat split; try exact I; lia).
    transTx SHF1 MU7 WM7 ltac:(szgT 4; clear - SF3 SF4 SH2 LO TS; unfold id in *; repeat split; try exact I; lia).
    transTx SHF1 MU8 WM8 ltac:(szgT 4; clear - SF1 SF2 SF3 SF4 SH2 LO TS SX4 SX1 SH4; unfold id in *;
                               repeat split; try exact I; lia).
    transTx SHF1 MU9 WM9 ltac:(szgT 4; clear - SF1 SF2 SF3 SF4 SH2 LO TS; unfold id in *; repeat split; try exact I; lia).
    transTx SHBAND MU4 WM4 ltac:(szgT 56; clear; repeat split; try exact I; lia).
    transTx SHBAND MU5 WM5 ltac:(szgT 56; clear; repeat split; try exact I; lia).
    transTx SHBAND MU6 WM6 ltac:(szgT 56; clear; repeat split; try exact I; lia).
    transTx SHBAND MU7 WM7 ltac:(szgT 56; clear - SF3 SF4 SH2 LO TS; unfold id in *; repeat split; try exact I; lia).
    transTx SHBAND MU8 WM8 ltac:(szgT 56; clear - SF1 SF2 SF3 SF4 SH2 LO TS SX4 SX1 SH4; unfold id in *;
                                 repeat split; try exact I; lia).
    transTx SHBAND MU9 WM9 ltac:(szgT 56; clear - SF1 SF2 SF3 SF4 SH2 LO TS; unfold id in *; repeat split; try exact I; lia).
    transTx SHT2' MU6 WM6 ltac:(szgT 55; clear; repeat split; try exact I; lia).
    transTx SHT2' MU7 WM7 ltac:(szgT 55; clear - SF3 SF4 SH2 LO TS; unfold id in *; repeat split; try exact I; lia).
    transTx SHT2' MU8 WM8 ltac:(szgT 55; clear - SF1 SF2 SF3 SF4 SH2 LO TS SX4 SX1 SH4; unfold id in *;
                                repeat split; try exact I; lia).
    transTx SHT2' MU9 WM9 ltac:(szgT 55; clear - SF1 SF2 SF3 SF4 SH2 LO TS; unfold id in *; repeat split; try exact I; lia).
    (* the fake frame's other pieces at m9 (from RWr: 8 | 448 band | 648 V | 136 | 240 line | 536 | flag word) *)
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 1 RWr)) as BAND9.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 3 RWr)) as P136.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 4 RWr)) as PLINE.
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 5 RWr)) as P536.
    pose proof (ASpKitB.rw_cells_skipB _ _ _ 6 RWr) as PFLAG.
    cbn [firstn skipn] in BAND9, P136, PLINE, P536, PFLAG.
    szfixT BAND9 8. szfixT P136 1104. szfixT PLINE 1240. szfixT P536 1480. szfixT PFLAG 2016.
    replace (Fr + 24 + 8) with (Fr + 32) in BAND9 by lia. replace (Fr + 24 + 1104) with (Fr + 1128) in P136 by lia.
    replace (Fr + 24 + 1240) with (Fr + 1264) in PLINE by lia. replace (Fr + 24 + 1480) with (Fr + 1504) in P536 by lia.
    replace (Fr + 24 + 2016) with (Fr + 2040) in PFLAG by lia.
    (* the real frame's shadow, zero and writable, at m9 (the AU code never writes it) *)
    assert (RFZ : shz0 psegs m9 S1 (SPE - S1)).
    { unfold stk_shz0, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in SZS. eapply shz0_munchA; [| exact MUA|].
      - exact (shz0_sub psegs m (SPE - (1024 + 131072)) (1024 + 131072) S1 (SPE - S1) ltac:(clear - LO TL1 AL; lia)
                 ltac:(clear - TS; lia) ltac:(clear - TS; lia) ltac:(clear; lia) ltac:(clear - SAB AB47; lia) SZS).
      - assert (NF' : shadow_of S1 + Z.of_nat (nshz S1 (SPE - S1)) = shadow_of SPE)
          by (rewrite nshz_val by lia; rewrite !shadow_of_div; clear - TS SP16 S32; unfold id in *; Z.div_mod_to_equations; lia).
        subst WA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from].
        clear - NF' FAK' SX1 SX4 SX5 SX6 SXS SPH SH2 SH4 SH8 TS LO TL1 AL LY8. unfold id in *. Z.div_mod_to_equations.
        repeat split; try exact I; lia. }
    assert (RFW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m9 S1 (SPE - S1)).
    { unfold stk_shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *. unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in SWS.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wr_at_transport psegs); [| exact WM09].
      exact (shw_sub psegs m (SPE - (1024 + 131072)) (1024 + 131072) S1 (SPE - S1) ltac:(clear - LO TL1 AL; lia)
               ltac:(clear - TS; lia) ltac:(clear - TS; lia) ltac:(clear; lia) ltac:(clear - SAB AB47; lia) SWS). }
    (* ---- the post at the repeat head ---- *)
    exists Fr, (wz A_TR_TAERA), t0'', x1, x2, a1'', a2'', a3'', a4'', a5'', a6'', a7'', s2'', (wz (-14)), (wz Fr), s6'', s9,
      x3, x4, x5, x6, FR, fc, m9.
    lazymatch type of RR1 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?c1 =>
    lazymatch type of RR2 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?c2 =>
    lazymatch type of RR3 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?c3 =>
    lazymatch type of RR4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?c4 =>
      let l1 := zs_ofT c1 in let l2 := zs_ofT c2 in let l3 := zs_ofT c3 in let l4 := zs_ofT c4 in
      exists (of_runsT l1 l2 l3 l4)
    end end end end.
    split.
    { unfold hregsA, lregsA, V_A, A_V_OFF. cbn [ac_sp ac_s1 ac_fr ac_gp ac_cfg].
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.Z_to_bv_bv_unsigned gp).
      replace (Fr + 480 + 576) with (Fr + 1056) by lia. reflexivity. }
    split; [exact FRM|].
    split.
    { (* RepHeadA *)
      exact (frT_repheadA L RNG ra sp gp m st LB LF p A cap Lc content AB lo errv bitmap FAKB BA CL CAP L0 L6 CAP8 EBM AEFa AEFb ext AUX SAB AB47 TL1 LO SP0 ERR UP SO RTC SZS SWS GLOB GLOBS SHWD PENV RA1 SP16 ESP RSP SPA TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr F0 F64 FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX3 SX4 SX5 FAK' m8 SZK8 LC8 rest LR8 EX8 m9 MU9 WM9 MI9 FAB2 SXB OFR SXS OSH KEEP SZJ VJ SVF VSH9 KIM ST9 HP9 VH9 MUA DWA WM09 KHB SX6). }
    split.
    { (* sprivA: the four slot runs, the 16 unused bytes, F's copy, the arms' scratch, the saves, fkprivA, the real frame *)
      exact (frT_sprivA L ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m LB LF p A cap Lc content AB lo bitmap CL CAP L0 L6 CAP8 EBM ext SAB AB47 TL1 LO SP0 RA1 SP16 ESP RSP SPA TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr F0 F64 FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX4 SX5 FAK' rest LR8 m9 b44' c1' c2' c3' u' c4' FAB2 SXB OFR SXS OSH SZJ SVF DWA WM09 SX6 RR1 RC1 RR2 RC2 RR3 RC3 RR4 RU RF2 RC4 SV3 HDR3 SHF1 SHBAND SHT2' BAND9 P136 PLINE P536 PFLAG RFZ RFW). }
    split.
    { (* slots_invA: the slot values against F and against the run constants *)
      exact (frT_slotsA L ra sp gp LB LF p A cap Lc content AB lo bitmap FBC CL CAP L0 L6 CAP8 EBM ext SAB AB47 TL1 LO SP0 RA1 SP16 ESP RSP SPA TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 Fr F0 F64 FAB FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX4 SX5 FAK' rest LR8 b44' FAB2 SXB OFR SXS OSH SZJ SVF DWA SX6). }
    split; [unfold flags_slotsA; reflexivity|].
    split.
    { (* spctx_okA (actx_okA with ArmStmtA r5's ac_sp + 536 <= ac_ab by ASpFrags.spctx_ab_slotsA) *)
      exact (frT_spctxA L ra sp gp LB LF p A cap Lc content AB lo bitmap INB LFB FAKB SMF3 SMF0 SMF3b ATR FBC CL CAP L0 L6 CAP8 EBM ext SAB AB47 TL1 LO SP0 RA1 UM1 UM2 SP16 ESP RSP SPA TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 Fr F0 F64 FAB FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX4 SX5 FAK' rest LR8 FAB2 SXB OFR SXS OSH SZJ SVF DWA SX6). }
    split.
    { (* fpA *)
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA, V_A, A_V_OFF, A_V_SIZE. cbn [ac_lo ac_L ac_fr].
      split; [exact RLO|]. split; [exact RSH|]. split; [exact RIMG|]. split; [exact RIMGS|]. split; [exact RFAKE|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFK1| clear - FLO; lia| clear - FHI; lia]|].
      split; [rewrite NVF, SVF; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
              [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFK1| clear - FLO; lia| clear - FHI; lia]|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]. }
    split.
    { (* unw_okA *)
      unfold unw_okA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv8 ac_L].
      rewrite <- ESP. try unfold id in RA2, RA3.
      split; [exact RA1|]. split; [exact RA2|]. split; [exact RA3|]. split; [exact CST|]. split; [exact UMAL| exact UFREE]. }
    split; [exact SMF3|].
    (* presFA: every client address of the context is in the kept region R, or a heap block's pinned shadow *)
    exact (frT_presA L RNG ra sp gp m st LB LF p A cap Lc content AB lo bitmap HP CL CAP L0 L6 CAP8 EBM ext SAB AB47 TL1 LO SP0 RA1 SP16 ESP RSP SPA TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM X XC D8E D8S D8L SH1 SH2 SH4 SH5 SH8 Fr F0 F64 FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m6 BK' LCC CP8 SPH DJF ABS6 EQS EQS1 EQS' SCB LY7u SZX D8T SX1 SX4 SX5 FAK' rest LR8 m9 FAB2 SXB OFR SXS OSH KEEP SZJ SVF HP9 DWA SX6).
  Qed.

  Lemma frT_t4A :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (errv : word),
    forall (bitmap : Z),
    forall (HP : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ LF) m),
    forall (INB : In (p, A, cap) LB),
    forall (LFB : forall b : ABase.ablock, In b LF -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (FAKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free L (map to_ablock LB ++ LF) 3),
    forall (SMF0 : FrameOccA.sm_free L (map to_ablock LB ++ LF) 0),
    forall (SMF3b : sm_free2A L (map to_ablock LB ++ LF) 3),
    forall (ATR : atraces_okA L),
    forall (BA : bytes_at psegs m A (map (Z_to_bv 8) content)),
    forall (FBC : Forall (fun c : Z => 0 <= c < 256) content),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (AEFa : rw_cells psegs m AddrAU.d_tramp_armed [C1 (Z_to_bv 8 1)]),
    forall (AEFb : rw_cells psegs m (AddrAU.d_tramp_armed + 4) [C4 (wz bitmap); C4 (wz 0)]),
    forall (ext : list byte),
    forall (DSLC : dslc_cells0A m),
    forall (AUX : rauxv_okA m AB),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (UP : astdout_ptr_cells m),
    forall (FRM : frm0 fc),
    forall (SO : stdout_file m (psa_so st)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZS : stk_shz0 psegs m SPE TR_STACK_A),
    forall (SWS : stk_shw psegs m SPE TR_STACK_A),
    forall (GLOB : glob_shzA m),
    forall (GLOBS : glob_shzS m),
    forall (SHWD : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)),
    forall (PENV : PenvA.penvA_m m),
    forall (RLO : rng RNG lo (ABase.al_top L - lo)),
    forall (RSH : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RLOS : rng RNG lo (SPE - lo)),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo)),
    forall (RFAKE : AFake_iface.afake_rng L RNG),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (RA2 : id (bv_unsigned ra <> ABase.AMALLOC_PC)),
    forall (RA3 : id (bv_unsigned ra <> ABase.AFREE_PC)),
    forall (CST : atr_cstop L sp s0),
    forall (UMAL : forall r : Z, In r A_TR_MALLOC_RAS -> In (ABase.AMALLOC_PC :: r :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UFREE : In (ABase.AFREE_PC :: A_TR_FREE_RA :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UM1 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U L)),
    forall (UM2 : In [ABase.AMALLOC_PC] (ABase.al_U L)),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 1024 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (TSc : id (S1 = SPE - 640 \/ S1 = SPE - 656)),
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 656 <= S1 <= SPE - 640),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (INB' : In {| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := cap |} (map to_ablock LB ++ LF)),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : A mod 16 = 0),
    forall (m1 : mem),
    forall (c1 c2 c3 u c4 : list byte),
    forall (X : Z),
    forall (XC : X = SPE + -656 /\ S1 = SPE + -640 \/ X = S1 + 536 /\ S1 = SPE + -656),
    forall (MU1 : munch [(SPE + -656, SPE)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096))),
    forall (SH8 : id (shadow_of S1 + 80 <= shadow_of SPE)),
    forall (STm : forall m' : mem, wmono psegs m m' -> stk psegs m' lo SPE),
    forall (Fr : Z),
    forall (m2 : mem),
    forall (MU2 : munch [(ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (11571200 / 8))); (S1 - 4096, S1); (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (FKK : FrameA.fk_keep (map to_ablock LB ++ LF) m1 m2),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FAB : ABase.ablk Fr (Fr + 2048)),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (HP2 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m2),
    forall (SWF : shw psegs m2 Fr 2048),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)))),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE)),
    forall (SF5 : Fr + 2048 <= S1 - 4096),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)),
    forall (RWr : rw_cells psegs m2 (Fr + Z.of_nat 24) [CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]),
    forall (RFK1 : rng RNG (ABase.al_fake L) 11571200),
    forall (RFK2 : rng RNG (shadow_of (ABase.al_fake L)) (addr! (11571200 / 8))),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m3 : mem),
    forall (SV3 : rw_cells psegs m3 (SPE + -104) (sv_cells {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |})),
    forall (HDR3 : rw_cells psegs m3 Fr fkhdr_cells),
    forall (SHF1 : rw_cells psegs m3 (shadow_of Fr) (map (fun v : Z => C1 (Z_to_bv 8 v)) (repeat 241 4))),
    forall (SHBAND : rw_cells psegs m3 (shadow_of Fr + 4) fkband_cells),
    forall (MU3 : munch [(SPE + -656, SPE); (Fr, Fr + 24); (shadow_of Fr, shadow_of Fr + 60)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    forall (m4 : mem),
    forall (MU4 : munch [(shadow_of Fr + 60, shadow_of Fr + 60 + 81)] m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (m5 : mem),
    forall (SHT2' :  rw_cells psegs m5 (shadow_of Fr + 141) [C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243)]),
    forall (MU5 : munch [(shadow_of Fr + 141, shadow_of Fr + 196)] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (m6 : mem),
    forall (MU6 : munch [(shadow_of Fr + 60, shadow_of Fr + 60 + 81)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (FIL6 : MemFill.filled m6 (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) (MemFill.ms_bb 0)),
    forall (BK' : id (AddrAU.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (CP8 : 8 <= cap),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    let cb0 : byte := Z_to_bv 8 (nth 2 content 0) in
    let cb1 : byte := Z_to_bv 8 (nth 3 content 0) in
    forall (HP6 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m6),
    forall (ABS6 : m6 (wa (AsanEmbed.shad A + 0)) = Some (Z_to_bv 8 0)),
    forall (EQS : shadow_of (A + 2) = AsanEmbed.shad A + 0),
    forall (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)),
    forall (EQS' : shadow_of (A + 2) = shadow_of A),
    forall (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo),
    forall (m7 : mem),
    forall (w0 w1 w2 w3 w4 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w31 w33 w34 w35 w36 w37 w38 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 e1' e2' e3' eu e4' :  list byte),
    forall (FR7 :  rw_cells psegs m7 S1 (frA (CB 8 w0) (CB 8 w1) (CB 8 w2) (CB 8 w3) (CB 8 w4) (C8 (wz (shadow_of Fr + 60))) (C8 (wz Fr)) (CB 8 w7) (CB 8 w8) (CB 8 w9) (CB 8 w10) (CB 8 w11) (CB 8 w12) (CB 8 w13) (CB 8 w14) (CB 8 w15) (CB 8 w16) (CB 8 w17) (CB 8 w18) (CB 8 w19) (CB 8 w20) (CB 8 w21) (CB 8 w22) (CB 8 w23) (CB 8 w24) (CB 8 w25) (CB 8 w26) (CB 8 w27) (C8 (wz (A + 6 + Lc))) (C8 (wz (zlength content - 6 - Lc))) (C8 (wz (if Lc <? 2 then A_RNG_XOR else Z.lxor (bv_unsigned cb1) A_RNG_XOR))) (CB 8 w31) (C8 (wz Lc)) (CB 8 w33) (CB 8 w34) (CB 8 w35) (CB 8 w36) (CB 8 w37) (CB 8 w38) (C8 (wz SHB)) (CB 8 w40) (CB 8 w41) (CB 8 w42) (CB 8 w43) (CB 8 w44) (CB 8 w45) (CB 8 w46) (CB 8 w47) (CB 8 w48) (CB 8 w49) (C8 (wz Fr)) e1' e2' e3' eu e4')),
    forall (MU7 : munch [(S1, S1 + 536)] m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (LY7u : AddrAU.img_hi <= ABase.al_fake L),
    forall (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096),
    forall (WM07 : wmono psegs m m7),
    forall (D8T : 8 * ((S1 - 4112) / 8) <= S1 - 4112 < 8 * ((S1 - 4112) / 8) + 8),
    forall (SX1 : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)),
    forall (SX3 : Z.of_nat (nshz (S1 - 4112) 4112) = 514),
    forall (SX4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112))),
    forall (SX5 : id (2147450880 <= shadow_of (S1 - 4112))),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (x0 x1 x2 y0 y1 y2 y3 y4 y5 y6 y7 x3 x4 x5 x6 : word),
    forall (m8 : mem),
    forall (MU8 : munch [(S1 - 4112, S1); (shadow_of (S1 - 4112), shadow_of S1); (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24)] m7 m8),
    forall (WM8 : wmono psegs m7 m8),
    forall (MI8 : mem_inv psegs m8),
    forall (SZK8 : stk_shz0 psegs m8 S1 4112),
    forall (LC8 : rw_cells psegs m8 (AddrAU.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext (hdr_config Lc content))))]),
    forall (rest : list byte),
    forall (LR8 : id (length rest = (4096 - length (sched_ext (hdr_config Lc content)))%nat)),
    forall (EX8 : rw_cells psegs m8 AddrAU.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (hdr_config Lc content)) ++ rest)]),
    ExecF.evtF psegs RNG (fun ms' : machine_state => exists (Ff : Z) (x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (s : trslotsA), ms' = MS (hregsA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE 0 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR' (wz A_TR_REP) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RepHeadA AI glob_shzA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG (init_dstate (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) bitmap (hdr_config Lc content) (hdr_payload Lc content)) st m' /\ sprivA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE s {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m' /\ slots_invA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := hdr_payload Lc content; k_cfg := hdr_config Lc content; k_repeats := 1 + nth 0 (hdr_config Lc content) 0 mod 4; k_terse := Z.testbit (nth 0 (hdr_config Lc content) 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 (hdr_config Lc content) 0 / 8) mod 4)) |} s /\ flags_slotsA s false /\ spctx_okA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := hdr_payload Lc content; k_cfg := hdr_config Lc content; k_repeats := 1 + nth 0 (hdr_config Lc content) 0 mod 4; k_terse := Z.testbit (nth 0 (hdr_config Lc content) 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 (hdr_config Lc content) 0 / 8) mod 4)) |} SPE /\ fpA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG /\ unw_okA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} /\ FrameOccA.sm_free L (map to_ablock LB ++ LF) 3 /\ presFA AI {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} (winFA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE) m m') (MS (mkR (wz A_TR_TAERA) (wz (tr_s1 SPE)) gp (wz RATP_A) x0 x1 x2 (wz SPE) (wz S1) y0 y1 y2 y3 y4 y5 y6 y7 (wz (if Lc =? 0 then 0 else bv_unsigned cb0)) (wz (-14)) (wz Fr) (wz Fr) (wz (shadow_of Fr + 60)) (wz (shadow_of Fr)) (wz (A + 2)) s9 s10 s11 x3 x4 x5 x6) FR (wz A_TR_TAERA) fc None m8 (seg_rom psegs)).
  Proof.
    intros L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo errv bitmap HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb ext DSLC AUX SPE SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RLOS RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA S1 TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 c1 c2 c3 u c4 X XC MU1 WM1 D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr m2 MU2 WM2 FKK F0 F64 FAB FLO FHI HP2 SWF junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP RWr RFK1 RFK2 ESH m3 SV3 HDR3 SHF1 SHBAND MU3 WM3 m4 MU4 WM4 m5 SHT2' MU5 WM5 m6 MU6 WM6 FIL6 BK' LCC CP8 SPH DJF cb0 cb1 HP6 ABS6 EQS EQS1 EQS' SCB m7 w0 w1 w2 w3 w4 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w31 w33 w34 w35 w36 w37 w38 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 e1' e2' e3' eu e4' FR7 MU7 WM7 LY7u SZX WM07 D8T SX1 SX3 SX4 SX5 FAK' x0 x1 x2 y0 y1 y2 y3 y4 y5 y6 y7 x3 x4 x5 x6 m8 MU8 WM8 MI8 SZK8 LC8 rest LR8 EX8. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    destruct DSLC as (ARM0 & FAR0 & IH0 & SCI0 & SCO0 & SCD0 & SCW0).
    transTc ARM0 MU1 WM1 ltac:(clear - AL TL1 LO TS; repeat split; try exact I; lia).
    transTc FAR0 MU1 WM1 ltac:(clear - AL TL1 LO TS; repeat split; try exact I; lia).
    transTc ARM0 MU2 WM2 ltac:(clear - AL TL1 LO TS LY7u SF1 SH1 SH5; unfold id in *; repeat split; try exact I; lia).
    transTc FAR0 MU2 WM2 ltac:(clear - AL TL1 LO TS LY7u SF1 SH1 SH5; unfold id in *; repeat split; try exact I; lia).
    transTc ARM0 MU3 WM3 ltac:(clear - AL TL1 LO TS LY7u FLO SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc FAR0 MU3 WM3 ltac:(clear - AL TL1 LO TS LY7u FLO SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc ARM0 MU4 WM4 ltac:(clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc FAR0 MU4 WM4 ltac:(clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc ARM0 MU5 WM5 ltac:(clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc FAR0 MU5 WM5 ltac:(clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc ARM0 MU6 WM6 ltac:(clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc FAR0 MU6 WM6 ltac:(clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc ARM0 MU7 WM7 ltac:(clear - AL TL1 LO TS; repeat split; try exact I; lia).
    transTc FAR0 MU7 WM7 ltac:(clear - AL TL1 LO TS; repeat split; try exact I; lia).
    transTc ARM0 MU8 WM8 ltac:(clear - AL TL1 LO TS SX5; unfold id in *; repeat split; try exact I; lia).
    transTc FAR0 MU8 WM8 ltac:(clear - AL TL1 LO TS SX5; unfold id in *; repeat split; try exact I; lia).
    transTc FR7 MU8 WM8 ltac:(clear - AL TL1 LO TS SX1 SH2 SH4 SH8; unfold id in *; repeat split; try exact I; lia).
    eapply (A_tr_T4 RNG _ S1 Fr (if Lc =? 0 then 0 else bv_unsigned cb0) (A + 2) m8 FR fc);
      [destruct (Lc =? 0); [lia| pose proof (bv_unsigned_in_range 8 cb0) as R8; unfold bv_modulus in R8; cbn in R8; lia]
      | clear - TL1 LO TS AL; lia| exact FR7| exact ARM0| exact FAR0| exact MI8
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RLOS| clear - LO TS; lia| clear - LO TS; lia]
      | exact RIMG|].
    intros m9 t0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2'' s6'' b44' c1' c2' c3' u' c4' FR9 AR9 FA9 MU9 WM9 MI9.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    exact (frT_postA L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo errv bitmap HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb ext IH0 SCI0 SCO0 SCD0 SCW0 AUX SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 c1 c2 c3 u c4 X XC MU1 WM1 D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr m2 MU2 WM2 FKK F0 F64 FAB FLO FHI HP2 SWF junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP RWr RFK1 RFK2 ESH m3 SV3 HDR3 SHF1 SHBAND MU3 WM3 m4 MU4 WM4 m5 SHT2' MU5 WM5 m6 MU6 WM6 FIL6 BK' LCC CP8 SPH DJF HP6 ABS6 EQS EQS1 EQS' SCB m7 MU7 WM7 LY7u SZX WM07 D8T SX1 SX3 SX4 SX5 FAK' x1 x2 x3 x4 x5 x6 m8 MU8 WM8 SZK8 LC8 rest LR8 EX8 m9 t0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2'' s6'' b44' c1' c2' c3' u' c4' FR9 AR9 FA9 MU9 WM9 MI9).
  Qed.

  Lemma frT_extA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp s9 s10 s11 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (bitmap : Z),
    forall (FAKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (BA : bytes_at psegs m A (map (Z_to_bv 8) content)),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (el : word),
    forall (ext : list byte),
    forall (LEXT : length ext = 4096%nat),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (GLOBS : glob_shzS m),
    forall (SHWD : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)),
    forall (RLOS : rng RNG lo (SPE - lo)),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo)),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 1024 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (TSc : id (S1 = SPE - 640 \/ S1 = SPE - 656)),
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 656 <= S1 <= SPE - 640),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (INB' : In {| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := cap |} (map to_ablock LB ++ LF)),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : A mod 16 = 0),
    forall (m1 : mem),
    forall (X : Z),
    forall (XC : X = SPE + -656 /\ S1 = SPE + -640 \/ X = S1 + 536 /\ S1 = SPE + -656),
    forall (MU1 : munch [(SPE + -656, SPE)] m m1),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096))),
    forall (SH8 : id (shadow_of S1 + 80 <= shadow_of SPE)),
    forall (Fr : Z),
    forall (m2 : mem),
    forall (MU2 : munch [(ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (11571200 / 8))); (S1 - 4096, S1); (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + 512)] m1 m2),
    forall (FKK : FrameA.fk_keep (map to_ablock LB ++ LF) m1 m2),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FAB : ABase.ablk Fr (Fr + 2048)),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)))),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE)),
    forall (SF5 : Fr + 2048 <= S1 - 4096),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m3 : mem),
    forall (MU3 : munch [(SPE + -656, SPE); (Fr, Fr + 24); (shadow_of Fr, shadow_of Fr + 60)] m2 m3),
    forall (m4 : mem),
    forall (MU4 : munch [(shadow_of Fr + 60, shadow_of Fr + 60 + 81)] m3 m4),
    forall (m5 : mem),
    forall (MU5 : munch [(shadow_of Fr + 141, shadow_of Fr + 196)] m4 m5),
    forall (RTC5 : RtCellsA.rt_cellsA m5),
    forall (r0 r1 r2 r6 r7 r8 r9 r10 r11 r12 r13 : word),
    forall (m6 : mem),
    forall (MU6 : munch [(shadow_of Fr + 60, shadow_of Fr + 60 + 81)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (BK' : id (AddrAU.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (CP8 : 8 <= cap),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    let cb0 : byte := Z_to_bv 8 (nth 2 content 0) in
    forall (HP6 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m6),
    forall (ABS6 : m6 (wa (AsanEmbed.shad A + 0)) = Some (Z_to_bv 8 0)),
    forall (EQS : shadow_of (A + 2) = AsanEmbed.shad A + 0),
    forall (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)),
    forall (EQS' : shadow_of (A + 2) = shadow_of A),
    forall (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo),
    forall (m7 : mem),
    forall (a2' a3' : word),
    forall (MU7 : munch [(S1, S1 + 536)] m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (MI7 : mem_inv psegs m7),
    forall (LY7u : AddrAU.img_hi <= ABase.al_fake L),
    forall (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096),
    forall (AEFc : rw_cells psegs m7 (AddrAU.d_tramp_armed + 16) [C8 el]),
    forall (AEFd : rw_cells psegs m7 AddrAU.d_tramp_ext [CB 4096 ext]),
    forall (WM07 : wmono psegs m m7),
    forall (ST7 : stk psegs m7 lo S1),
    forall (D8T : 8 * ((S1 - 4112) / 8) <= S1 - 4112 < 8 * ((S1 - 4112) / 8) + 8),
    forall (SX1 : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)),
    forall (SX4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112))),
    forall (SX5 : id (2147450880 <= shadow_of (S1 - 4112))),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (SZK7 : stk_shz0 psegs m7 S1 4112),
    forall (GE3 : 3 <= Lc),
    ExecF.evtF psegs RNG (fun ms8 : machine_state => exists (t0' t1' t2' a0' a1' a2'0 a3'0 a4' a5' a6' a7' t3' t4' t5' t6' : word) (m8 : mem), ms8 = MS (mkR (wz A_TR_TAERA) (wz (tr_s1 SPE)) gp (wz RATP_A) t0' t1' t2' (wz SPE) (wz S1) a0' a1' a2'0 a3'0 a4' a5' a6' a7' (wz (if Lc =? 0 then 0 else bv_unsigned cb0)) (wz (-14)) (wz Fr) (wz Fr) (wz (shadow_of Fr + 60)) (wz (shadow_of Fr)) (wz (A + 2)) s9 s10 s11 t3' t4' t5' t6') FR (wz A_TR_TAERA) fc None m8 (seg_rom psegs) /\ munch [(S1 - 4112, S1); (shadow_of (S1 - 4112), shadow_of S1); (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24)] m7 m8 /\ wmono psegs m7 m8 /\ mem_inv psegs m8 /\ stk psegs m8 lo S1 /\ stk_shz0 psegs m8 S1 4112 /\ rw_cells psegs m8 (AddrAU.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext (hdr_config Lc content))))] /\ exists rest : list byte, length rest = (4096 - length (sched_ext (hdr_config Lc content)))%nat /\ rw_cells psegs m8 AddrAU.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (hdr_config Lc content)) ++ rest)]) (MS (mkR (wz A_TR_TAERA) (wz (tr_s1 SPE)) gp (wz RATP_A) r0 r1 r2 (wz SPE) (wz S1) (wz (A + 2 + 2)) (wz (Lc - 2)) a2' a3' r6 r7 r8 r9 (wz (if Lc =? 0 then 0 else bv_unsigned cb0)) (wz (-14)) (wz Fr) (wz Fr) (wz (shadow_of Fr + 60)) (wz (shadow_of Fr)) (wz (A + 2)) s9 s10 s11 r10 r11 r12 r13) FR (wz AddrAU.f_tramp_alloc_extend) fc None m7 (seg_rom psegs)).
  Proof.
    intros L RNG ra sp gp s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo bitmap FAKB BA CL CAP L0 L6 CAP8 EBM el ext LEXT SPE SAB AB47 TL1 LO SP0 GLOBS SHWD RLOS RIMG RIMGS RA1 SP16 ESP RSP SPA S1 TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 X XC MU1 D8E D8S D8L SH1 SH2 SH4 SH5 SH8 Fr m2 MU2 FKK F0 F64 FAB FLO FHI D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m3 MU3 m4 MU4 m5 MU5 RTC5 r0 r1 r2 r6 r7 r8 r9 r10 r11 r12 r13 m6 MU6 WM6 BK' LCC CP8 SPH DJF cb0 HP6 ABS6 EQS EQS1 EQS' SCB m7 a2' a3' MU7 WM7 MI7 LY7u SZX AEFc AEFd WM07 ST7 D8T SX1 SX4 SX5 FAK' SZK7 GE3. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (CLENx : length (hdr_config Lc content) = Z.to_nat Lc)
      by (unfold hdr_config; rewrite length_firstn, length_skipn; clear - L0 L6;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia).
    (* the config bytes at A + 2, across T0 .. T3 *)
    assert (CF0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A + 2) (map (Z_to_bv 8) (hdr_config Lc content))).
    { unfold hdr_config. rewrite <- firstn_map, <- skipn_map. apply bytes_at_firstnT.
      replace (A + 2) with (A + Z.of_nat 2) by lia.
      apply bytes_at_skipnT; [exact BA| rewrite length_map; clear - L6 L0; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia]. }
    btrTc CF0 MU1 ltac:(rewrite length_map, CLENx, Z2Nat.id by lia; clear - L0 BT LCC TL1 LO TS; repeat split; try exact I; lia).
    pose proof (bytes_at_fk_keepT _ _ _ _ _ CF0 FKK
                  ltac:(intros i Hi; rewrite length_map, CLENx in Hi;
                        exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A cap);
                        split; [exact INB'| cbn; lia])) as CF2.
    clear CF0.
    btrTc CF2 MU3 ltac:(rewrite length_map, CLENx, Z2Nat.id by lia;
                        clear - L0 BT LCC TL1 LO TS DJF BK' SF1 SF2 SF3 SF4 SPH; unfold id in *; repeat split; try exact I; lia).
    btrTc CF2 MU4 ltac:(rewrite length_map, CLENx, Z2Nat.id by lia;
                        clear - L0 LCC BK' SF1 SF2 SF3 SF4 SPH; unfold id in *; repeat split; try exact I; lia).
    btrTc CF2 MU5 ltac:(rewrite length_map, CLENx, Z2Nat.id by lia;
                        clear - L0 LCC BK' SF1 SF2 SF3 SF4 SPH; unfold id in *; repeat split; try exact I; lia).
    btrTc CF2 MU6 ltac:(rewrite length_map, CLENx, Z2Nat.id by lia;
                        clear - L0 LCC BK' SF1 SF2 SF3 SF4 SPH; unfold id in *; repeat split; try exact I; lia).
    btrTc CF2 MU7 ltac:(rewrite length_map, CLENx, Z2Nat.id by lia; clear - L0 BT LCC TL1 LO TS; repeat split; try exact I; lia).
    assert (SRC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m7 (A + 2 + 2)
                    (firstn (Z.to_nat (Z.min (Lc - 2) 4096)) (map (Z_to_bv 8) (skipn 2 (hdr_config Lc content))))).
    { apply bytes_at_firstnT. rewrite <- skipn_map. replace (A + 2 + 2) with (A + 2 + Z.of_nat 2) by lia.
      apply bytes_at_skipnT; [exact CF2| rewrite length_map, CLENx; lia]. }
    (* the heap at m7, the source window's facts, the runtime cells *)
    assert (HP7x : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m7).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP6| exact MU7| exact WM7|].
      constructor; [| constructor]. left; left; cbn [fst snd]; split; clear - LO TL1 TS SAB AB47; lia. }
    pose proof (A_ksiteA.blk_factsK AI L RNG (psa_m st) _ m7 p A cap (A + 2 + 2) (Z.min (Lc - 2) 4096) HP7x (or_intror INB')
                  ltac:(clear; lia) ltac:(clear - LCC GE3; lia) ltac:(clear - GE3; lia)) as (SZP & AWP & RP & WSP).
    assert (RTC7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m7).
    { eapply A_hclearA.rt_cellsA_munch; [eapply A_hclearA.rt_cellsA_munch; [exact RTC5| exact MU6| exact WM6|]| exact MU7| exact WM7|];
        intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside];
        clear - Hx SF1 SF2 TS LO TL1 AL; unfold id in *; repeat split; try exact I; lia. }
    assert (RTI7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIF6a.rt_imem_slots m7).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP7x)
        as (_ & _ & X1 & X2 & _ & _ & X3 & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIF6a.rt_imem_slots.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
      split; [exact X1| split; [exact X3| exact X2]]. }
    (* tramp_ext's shadow, zero (glob_shzS) and kept by T0 .. T3; writable (the dsl statics' shw); in the footprint *)
    assert (GX7 : shz0 psegs m7 AddrAU.d_tramp_ext 4096).
    { pose proof GLOBS as (_ & _ & _ & _ & _ & _ & _ & _ & GX & _). unfold PAEF_EXT, PAEF_EXT_MAX in GX.
      assert (NX : 2147450880 <= shadow_of AddrAU.d_tramp_ext
                   /\ shadow_of AddrAU.d_tramp_ext + Z.of_nat (nshz AddrAU.d_tramp_ext 4096) <= 2147450880 + AddrAU.img_hi / 8)
        by (rewrite nshz_val by lia; rewrite shadow_of_div; unfold SHB; clear; Z.div_mod_to_equations; lia).
      assert (SXBl : 2147450880 + AddrAU.img_hi / 8 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
        by (rewrite shadow_of_div; unfold SHB; clear - LY7u D8K; unfold id in *; Z.div_mod_to_equations; lia).
      pose proof FAB as FABx. pose proof FAKB as FAKx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FABx, FAKx.
      eapply shz0_munchA; [eapply shz0_munchA; [eapply shz0_munchA; [eapply shz0_munchA; [eapply shz0_munchA;
        [eapply shz0_munchA; [eapply shz0_munchA; [exact GX| exact MU1|]| exact MU2|]| exact MU3|]| exact MU4|]| exact MU5|]
        | exact MU6|]| exact MU7|];
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from];
        clear - NX SXBl FABx FAKx SF1 SF2 SF3 SF4 SF5 SX1 SX4 SX5 SH1 SH2 SH4 SH5 SH8 TS LO TL1 AL FLO FHI LY7u LY8 FSEP SPH;
        unfold id in *; repeat split; try exact I; lia. }
    assert (SZXe : shz psegs m7 AddrAU.d_tramp_ext (Z.min (Lc - 2) 4096)).
    { exists 0. split; [left; reflexivity|]. rewrite shz_bytes_zero by lia.
      exact (shz0_sub psegs m7 AddrAU.d_tramp_ext 4096 AddrAU.d_tramp_ext (Z.min (Lc - 2) 4096)
               ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - GE3; lia) ltac:(clear; lia) ltac:(clear; lia) GX7). }
    assert (AWX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m7 AddrAU.d_tramp_ext (Z.min (Lc - 2) 4096)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, SHB; lia|]. split; [lia|].
      exists (64 * ((A_DSLC_LO + 63) / 64)), (64 * (A_DSLC_HI / 64)).
      split; [unfold A_DSLC_LO; clear; Z.div_mod_to_equations; lia|].
      split; [unfold A_DSLC_HI; clear; Z.div_mod_to_equations; lia|].
      split; [unfold A_DSLC_LO; clear; Z.div_mod_to_equations; lia|].
      split; [unfold A_DSLC_HI; clear; Z.div_mod_to_equations; lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wr_at_transport psegs); [| exact WM07].
      exact (shw_sub psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO) (64 * ((A_DSLC_LO + 63) / 64))
               (64 * (A_DSLC_HI / 64) - 64 * ((A_DSLC_LO + 63) / 64))
               ltac:(unfold A_DSLC_LO; clear; Z.div_mod_to_equations; lia) ltac:(unfold A_DSLC_LO; clear; Z.div_mod_to_equations; lia)
               ltac:(unfold A_DSLC_LO, A_DSLC_HI; clear; Z.div_mod_to_equations; lia)
               ltac:(unfold A_DSLC_LO, A_DSLC_HI; clear; Z.div_mod_to_equations; lia)
               ltac:(unfold A_DSLC_LO, A_DSLC_HI; clear; Z.div_mod_to_equations; lia) SHWD). }
    assert (WSX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG AddrAU.d_tramp_ext (Z.min (Lc - 2) 4096)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng. rewrite !ESH.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
        [exact RIMGS| rewrite !shadow_of_div; clear; Z.div_mod_to_equations; lia| rewrite !shadow_of_div; clear; Z.div_mod_to_equations; lia]. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    + eapply (TRAMPX RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m7 lo el ext _ (A + 2 + 2) (Lc - 2));
        rewrite ?US1'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_null_spec_r2.AEF_EXT_STK;
        [exact ST7| clear - LO TS; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; clear - TL1 AL; lia
        | clear - TS SAB AB47; lia| clear - S32; unfold id in *; Z.div_mod_to_equations; lia
        | exact AEFc| exact AEFd| exact SRC
        | rewrite length_firstn, length_map, length_skipn, CLENx; clear - GE3 L0; lia
        | clear - BK'; unfold id in *; lia| clear - L0 BT LCC TL1 LO TS GE3; lia
        | replace (S1 - (16 + 4096)) with (S1 - 4112) by lia; clear - BK' SX5 SPH SH8 GE3 L0 LCC; unfold id in *; lia
        | exact MI7| exact RTC7| exact RTI7| exact SZK7| exact SZP| exact AWP| exact SZXe| exact AWX| reflexivity| reflexivity
        | clear - GE3; lia| clear - L0 BT LCC AH; lia| exact RIMG
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RLOS| clear - LO TS; lia| clear - LO TS; lia]
        | exact RP| exact WSP| exact WSX].
    + intros ms8 PO.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_null_spec_r2.A_aef_extend_post,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_null_spec_r2.AEF_EXT_STK in PO.
      rewrite ?US1' in PO.
      destruct PO as (u0' & u1' & u2' & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3' & u4' & u5' & u6' & m8
                      & -> & MU8 & WM8 & MI8 & ST8 & SZ8 & LC8 & EX8).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even A_TR_TAERA); [| unfold A_TR_TAERA; lia| reflexivity].
      exists u0', u1', u2', k0, k1, k2, k3, k4, k5, k6, k7, u3', u4', u5', u6', m8.
      split; [reflexivity|]. split; [replace (S1 - (16 + 4096)) with (S1 - 4112) in MU8 by lia; exact MU8|].
      split; [exact WM8|]. split; [exact MI8|]. split; [exact ST8|].
      split; [replace (16 + 4096) with 4112 in SZ8 by lia; exact SZ8|].
      assert (ES : sched_ext (hdr_config Lc content) = firstn 4096 (skipn 2 (hdr_config Lc content)))
        by (apply sched_ext_firstn_skipnT; rewrite CLENx; clear - GE3 L0; lia).
      assert (EL : zlength (sched_ext (hdr_config Lc content)) = Z.min (Lc - 2) 4096)
        by (rewrite ES; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; rewrite length_firstn, length_skipn, CLENx;
            clear - GE3 L0; lia).
      rewrite EL. split; [exact LC8|].
      exists (skipn (Z.to_nat (Z.min (Lc - 2) 4096)) ext).
      split; [rewrite length_skipn, LEXT; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in EL; clear - EL; lia|].
      rewrite ES.
      replace (map (Z_to_bv 8) (firstn 4096 (skipn 2 (hdr_config Lc content))))
        with (firstn (Z.to_nat (Z.min (Lc - 2) 4096)) (map (Z_to_bv 8) (skipn 2 (hdr_config Lc content)))); [exact EX8|].
      rewrite <- firstn_map. rewrite (firstn_min_lenT 4096%nat).
      f_equal. rewrite length_map, length_skipn, CLENx. clear - GE3 L0. lia.
  Qed.

  Lemma frT_trampA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (errv : word),
    forall (bitmap : Z),
    forall (HP : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ LF) m),
    forall (INB : In (p, A, cap) LB),
    forall (LFB : forall b : ABase.ablock, In b LF -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (FAKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free L (map to_ablock LB ++ LF) 3),
    forall (SMF0 : FrameOccA.sm_free L (map to_ablock LB ++ LF) 0),
    forall (SMF3b : sm_free2A L (map to_ablock LB ++ LF) 3),
    forall (ATR : atraces_okA L),
    forall (BA : bytes_at psegs m A (map (Z_to_bv 8) content)),
    forall (FBC : Forall (fun c : Z => 0 <= c < 256) content),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (AEFa : rw_cells psegs m AddrAU.d_tramp_armed [C1 (Z_to_bv 8 1)]),
    forall (AEFb : rw_cells psegs m (AddrAU.d_tramp_armed + 4) [C4 (wz bitmap); C4 (wz 0)]),
    forall (el : word),
    forall (ext : list byte),
    forall (LEXT : length ext = 4096%nat),
    forall (DSLC : dslc_cells0A m),
    forall (AUX : rauxv_okA m AB),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (UP : astdout_ptr_cells m),
    forall (FRM : frm0 fc),
    forall (SO : stdout_file m (psa_so st)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZS : stk_shz0 psegs m SPE TR_STACK_A),
    forall (SWS : stk_shw psegs m SPE TR_STACK_A),
    forall (GLOB : glob_shzA m),
    forall (GLOBS : glob_shzS m),
    forall (SHWD : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)),
    forall (PENV : PenvA.penvA_m m),
    forall (RLO : rng RNG lo (ABase.al_top L - lo)),
    forall (RSH : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RLOS : rng RNG lo (SPE - lo)),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo)),
    forall (RFAKE : AFake_iface.afake_rng L RNG),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (RA2 : id (bv_unsigned ra <> ABase.AMALLOC_PC)),
    forall (RA3 : id (bv_unsigned ra <> ABase.AFREE_PC)),
    forall (CST : atr_cstop L sp s0),
    forall (UMAL : forall r : Z, In r A_TR_MALLOC_RAS -> In (ABase.AMALLOC_PC :: r :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UFREE : In (ABase.AFREE_PC :: A_TR_FREE_RA :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UM1 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U L)),
    forall (UM2 : In [ABase.AMALLOC_PC] (ABase.al_U L)),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 1024 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (TSc : id (S1 = SPE - 640 \/ S1 = SPE - 656)),
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 656 <= S1 <= SPE - 640),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (INB' : In {| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := cap |} (map to_ablock LB ++ LF)),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : A mod 16 = 0),
    forall (m1 : mem),
    forall (c1 c2 c3 u c4 : list byte),
    forall (X : Z),
    forall (XC : X = SPE + -656 /\ S1 = SPE + -640 \/ X = S1 + 536 /\ S1 = SPE + -656),
    forall (MU1 : munch [(SPE + -656, SPE)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096))),
    forall (SH8 : id (shadow_of S1 + 80 <= shadow_of SPE)),
    forall (STm : forall m' : mem, wmono psegs m m' -> stk psegs m' lo SPE),
    forall (Fr : Z),
    forall (m2 : mem),
    forall (MU2 : munch [(ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (11571200 / 8))); (S1 - 4096, S1); (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (FKK : FrameA.fk_keep (map to_ablock LB ++ LF) m1 m2),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FAB : ABase.ablk Fr (Fr + 2048)),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (HP2 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m2),
    forall (SWF : shw psegs m2 Fr 2048),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)))),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE)),
    forall (SF5 : Fr + 2048 <= S1 - 4096),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)),
    forall (RWr : rw_cells psegs m2 (Fr + Z.of_nat 24) [CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]),
    forall (RFK1 : rng RNG (ABase.al_fake L) 11571200),
    forall (RFK2 : rng RNG (shadow_of (ABase.al_fake L)) (addr! (11571200 / 8))),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m3 : mem),
    forall (SV3 : rw_cells psegs m3 (SPE + -104) (sv_cells {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |})),
    forall (HDR3 : rw_cells psegs m3 Fr fkhdr_cells),
    forall (SHF1 : rw_cells psegs m3 (shadow_of Fr) (map (fun v : Z => C1 (Z_to_bv 8 v)) (repeat 241 4))),
    forall (SHBAND : rw_cells psegs m3 (shadow_of Fr + 4) fkband_cells),
    forall (MU3 : munch [(SPE + -656, SPE); (Fr, Fr + 24); (shadow_of Fr, shadow_of Fr + 60)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    forall (m4 : mem),
    forall (MU4 : munch [(shadow_of Fr + 60, shadow_of Fr + 60 + 81)] m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (m5 : mem),
    forall (SHT2' :  rw_cells psegs m5 (shadow_of Fr + 141) [C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 242); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 248); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243)]),
    forall (MU5 : munch [(shadow_of Fr + 141, shadow_of Fr + 196)] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (RTC5 : RtCellsA.rt_cellsA m5),
    forall (r0 r1 r2 r6 r7 r8 r9 r10 r11 r12 r13 : word),
    forall (m6 : mem),
    forall (MU6 : munch [(shadow_of Fr + 60, shadow_of Fr + 60 + 81)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (FIL6 : MemFill.filled m6 (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) (MemFill.ms_bb 0)),
    forall (BK' : id (AddrAU.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (CP8 : 8 <= cap),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    let cb0 : byte := Z_to_bv 8 (nth 2 content 0) in
    let cb1 : byte := Z_to_bv 8 (nth 3 content 0) in
    forall (HP6 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m6),
    forall (ABS6 : m6 (wa (AsanEmbed.shad A + 0)) = Some (Z_to_bv 8 0)),
    forall (EQS : shadow_of (A + 2) = AsanEmbed.shad A + 0),
    forall (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)),
    forall (EQS' : shadow_of (A + 2) = shadow_of A),
    forall (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo),
    forall (m7 : mem),
    forall (a2' a3' : word),
    forall (w0 w1 w2 w3 w4 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w31 w33 w34 w35 w36 w37 w38 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 e1' e2' e3' eu e4' :  list byte),
    forall (FR7 :  rw_cells psegs m7 S1 (frA (CB 8 w0) (CB 8 w1) (CB 8 w2) (CB 8 w3) (CB 8 w4) (C8 (wz (shadow_of Fr + 60))) (C8 (wz Fr)) (CB 8 w7) (CB 8 w8) (CB 8 w9) (CB 8 w10) (CB 8 w11) (CB 8 w12) (CB 8 w13) (CB 8 w14) (CB 8 w15) (CB 8 w16) (CB 8 w17) (CB 8 w18) (CB 8 w19) (CB 8 w20) (CB 8 w21) (CB 8 w22) (CB 8 w23) (CB 8 w24) (CB 8 w25) (CB 8 w26) (CB 8 w27) (C8 (wz (A + 6 + Lc))) (C8 (wz (zlength content - 6 - Lc))) (C8 (wz (if Lc <? 2 then A_RNG_XOR else Z.lxor (bv_unsigned cb1) A_RNG_XOR))) (CB 8 w31) (C8 (wz Lc)) (CB 8 w33) (CB 8 w34) (CB 8 w35) (CB 8 w36) (CB 8 w37) (CB 8 w38) (C8 (wz SHB)) (CB 8 w40) (CB 8 w41) (CB 8 w42) (CB 8 w43) (CB 8 w44) (CB 8 w45) (CB 8 w46) (CB 8 w47) (CB 8 w48) (CB 8 w49) (C8 (wz Fr)) e1' e2' e3' eu e4')),
    forall (MU7 : munch [(S1, S1 + 536)] m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (MI7 : mem_inv psegs m7),
    forall (LY7u : AddrAU.img_hi <= ABase.al_fake L),
    forall (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096),
    forall (AEFc : rw_cells psegs m7 (AddrAU.d_tramp_armed + 16) [C8 el]),
    forall (AEFd : rw_cells psegs m7 AddrAU.d_tramp_ext [CB 4096 ext]),
    forall (WM07 : wmono psegs m m7),
    forall (ST7 : stk psegs m7 lo S1),
    forall (D8T : 8 * ((S1 - 4112) / 8) <= S1 - 4112 < 8 * ((S1 - 4112) / 8) + 8),
    forall (SX1 : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)),
    forall (SX3 : Z.of_nat (nshz (S1 - 4112) 4112) = 514),
    forall (SX4 : id (shadow_of (ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112))),
    forall (SX5 : id (2147450880 <= shadow_of (S1 - 4112))),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (SZK7 : stk_shz0 psegs m7 S1 4112),
    ExecF.evtF psegs RNG (fun ms' : machine_state => exists (Ff : Z) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (s : trslotsA), ms' = MS (hregsA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE 0 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR' (wz A_TR_REP) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RepHeadA AI glob_shzA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG (init_dstate (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) bitmap (hdr_config Lc content) (hdr_payload Lc content)) st m' /\ sprivA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE s {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m' /\ slots_invA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := hdr_payload Lc content; k_cfg := hdr_config Lc content; k_repeats := 1 + nth 0 (hdr_config Lc content) 0 mod 4; k_terse := Z.testbit (nth 0 (hdr_config Lc content) 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 (hdr_config Lc content) 0 / 8) mod 4)) |} s /\ flags_slotsA s false /\ spctx_okA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := hdr_payload Lc content; k_cfg := hdr_config Lc content; k_repeats := 1 + nth 0 (hdr_config Lc content) 0 mod 4; k_terse := Z.testbit (nth 0 (hdr_config Lc content) 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 (hdr_config Lc content) 0 / 8) mod 4)) |} SPE /\ fpA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG /\ unw_okA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} /\ FrameOccA.sm_free L (map to_ablock LB ++ LF) 3 /\ presFA AI {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} (winFA {| ac_sp := S1; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE) m m') (MS (mkR (wz A_TR_TAERA) (wz (tr_s1 SPE)) gp (wz RATP_A) r0 r1 r2 (wz SPE) (wz S1) (wz (if Lc <? 3 then 0 else A + 2 + 2)) (wz (if Lc <? 3 then 0 else Lc - 2)) a2' a3' r6 r7 r8 r9 (wz (if Lc =? 0 then 0 else bv_unsigned cb0)) (wz (-14)) (wz Fr) (wz Fr) (wz (shadow_of Fr + 60)) (wz (shadow_of Fr)) (wz (A + 2)) s9 s10 s11 r10 r11 r12 r13) FR (wz AddrAU.f_tramp_alloc_extend) fc None m7 (seg_rom psegs)).
  Proof.
    intros L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo errv bitmap HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb el ext LEXT DSLC AUX SPE SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RLOS RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA S1 TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 c1 c2 c3 u c4 X XC MU1 WM1 D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr m2 MU2 WM2 FKK F0 F64 FAB FLO FHI HP2 SWF junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP RWr RFK1 RFK2 ESH m3 SV3 HDR3 SHF1 SHBAND MU3 WM3 m4 MU4 WM4 m5 SHT2' MU5 WM5 RTC5 r0 r1 r2 r6 r7 r8 r9 r10 r11 r12 r13 m6 MU6 WM6 FIL6 BK' LCC CP8 SPH DJF cb0 cb1 HP6 ABS6 EQS EQS1 EQS' SCB m7 a2' a3' w0 w1 w2 w3 w4 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w31 w33 w34 w35 w36 w37 w38 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 e1' e2' e3' eu e4' FR7 MU7 WM7 MI7 LY7u SZX AEFc AEFd WM07 ST7 D8T SX1 SX3 SX4 SX5 FAK' SZK7. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    lazymatch goal with
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ?ra ?sp ?gp ?tp _ _ _ ?s0 ?s1 _ _ _ _ _ _ _ _ ?s2 ?s3 ?s4 ?s5 ?s6 ?s7 ?s8 ?s9 ?s10 ?s11 _ _ _ _)
              ?FRx _ ?fcx None ?mx _) =>
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut psegs _
                (fun ms8 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m8 : word -> option byte),
                   ms8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                           FRx (Z_to_bv 64 A_TR_TAERA) fcx None m8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch
                        [(S1 - 4112, S1); (shadow_of (S1 - 4112), shadow_of S1);
                         (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24)] mx m8
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs mx m8
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m8
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m8 lo S1 /\ stk_shz0 psegs m8 S1 4112
                   /\ rw_cells psegs m8 (AddrAU.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext (hdr_config Lc content))))]
                   /\ (exists rest, length rest = (4096 - length (sched_ext (hdr_config Lc content)))%nat
                        /\ rw_cells psegs m8 AddrAU.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (hdr_config Lc content)) ++ rest)])))
    end.
    { destruct (Z.ltb_spec Lc 3) as [LT3|GE3].
      - (* config_len <= 2: tramp_alloc_extend(NULL, 0) *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
        + eapply (TRAMPN RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m7 lo el ext);
            rewrite ?US1'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_null_spec_r2.AEF_EXT_STK;
            [exact ST7| clear - LO TS; lia| clear - TL1 AL; lia| exact AEFc| exact AEFd| exact MI7| exact SZK7
            | clear - SH2 SH8 TS LO; unfold id in *; lia| reflexivity| reflexivity
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RLOS| clear - LO TS; lia| clear - LO TS; lia]
            | exact RIMG].
        + intros ms8 PO.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_null_spec_r2.A_aef_extend_post,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_null_spec_r2.AEF_EXT_STK in PO.
          rewrite ?US1' in PO.
          destruct PO as (u0' & u1' & u2' & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3' & u4' & u5' & u6' & m8
                          & -> & MU8 & WM8 & MI8 & ST8 & SZ8 & LC8 & EX8).
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even A_TR_TAERA); [| unfold A_TR_TAERA; lia| reflexivity].
          exists u0', u1', u2', k0, k1, k2, k3, k4, k5, k6, k7, u3', u4', u5', u6', m8.
          split; [reflexivity|]. split; [replace (S1 - (16 + 4096)) with (S1 - 4112) in MU8 by lia; exact MU8|].
          split; [exact WM8|]. split; [exact MI8|]. split; [exact ST8|].
          split; [replace (16 + 4096) with 4112 in SZ8 by lia; exact SZ8|].
          assert (CL3 : (length (hdr_config Lc content) <= 2)%nat).
          { unfold hdr_config. rewrite length_firstn. clear - LT3 L0. lia. }
          rewrite (sched_ext_shortT _ CL3). cbn [zlength length map app Z.of_nat]. split; [exact LC8|].
          exists ext. split; [rewrite LEXT; reflexivity| exact EX8].
      - (* config_len >= 3: tramp_alloc_extend(config + 2, Lc - 2) (11-15 A_fr_T l.578-633) *)
        exact (frT_extA L RNG ra sp gp s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo bitmap FAKB BA CL CAP L0 L6 CAP8 EBM el ext LEXT SAB AB47 TL1 LO SP0 GLOBS SHWD RLOS RIMG RIMGS RA1 SP16 ESP RSP SPA TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 X XC MU1 D8E D8S D8L SH1 SH2 SH4 SH5 SH8 Fr m2 MU2 FKK F0 F64 FAB FLO FHI D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP ESH m3 MU3 m4 MU4 m5 MU5 RTC5 r0 r1 r2 r6 r7 r8 r9 r10 r11 r12 r13 m6 MU6 WM6 BK' LCC CP8 SPH DJF HP6 ABS6 EQS EQS1 EQS' SCB m7 a2' a3' MU7 WM7 MI7 LY7u SZX AEFc AEFd WM07 ST7 D8T SX1 SX4 SX5 FAK' SZK7 GE3). }
    intros ms8 (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & m8 & -> & MU8 & WM8 & MI8
                & ST8 & SZK8 & LC8 & (rest & LR8 & EX8)).
    (* unary nat literals (4096%nat) slow every later lia: drop / hide them *)
    clear LEXT. hideT LR8.
    (* ---- T4: the armed flag / fa_ready, the 42 slots and the loop constants, to the repeat head ---- *)
    exact (frT_t4A L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo errv bitmap HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb ext DSLC AUX SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RLOS RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 c1 c2 c3 u c4 X XC MU1 WM1 D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr m2 MU2 WM2 FKK F0 F64 FAB FLO FHI HP2 SWF junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP RWr RFK1 RFK2 ESH m3 SV3 HDR3 SHF1 SHBAND MU3 WM3 m4 MU4 WM4 m5 SHT2' MU5 WM5 m6 MU6 WM6 FIL6 BK' LCC CP8 SPH DJF HP6 ABS6 EQS EQS1 EQS' SCB m7 w0 w1 w2 w3 w4 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w31 w33 w34 w35 w36 w37 w38 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 e1' e2' e3' eu e4' FR7 MU7 WM7 LY7u SZX WM07 D8T SX1 SX3 SX4 SX5 FAK' x0 x1 x2 y0 y1 y2 y3 y4 y5 y6 y7 x3 x4 x5 x6 m8 MU8 WM8 MI8 SZK8 LC8 rest LR8 EX8).
  Qed.

  Lemma frag_T_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_T_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA.
  Proof.
    unfold frag_T_stmtA.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB
      LF p A cap Lc content AB lo errv bitmap.
    intros HP INB LFB FAKB SMF5 SMF3 SMF0 SMF3b ATR ARES BA FBC CL CAP L0 L6 CAP8 EBM AEF0 DSLC AUX SAB AB47 ST TL1 LO SP0 ERR UP
      MI FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RLOS RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 ETP SP16
      EA0 EA1 EA2 EA3.
    cbv zeta.
    (* ---- context facts ---- *)
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (SPE := bv_unsigned sp) in *.
    assert (ESP : sp = wz SPE) by (subst SPE; symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.Z_to_bv_bv_unsigned).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. fold SPE in RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LO.
    assert (SPA : 1024 <= SPE) by lia.
    pose proof (tr_s1_cases SPE SPA SP16) as (TS & S32).
    set (S1 := tr_s1 SPE) in *.
    assert (TSB : SPE - 656 <= S1 <= SPE - 640) by (clear - TS; lia). rename TS into TSc. rename TSB into TS.
    hideT TSc.
    assert (US1' : bv_unsigned (Z_to_bv 64 S1) = S1)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit; clear - TS RSP LO TL1 AL; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (LY1 & LY2 & LY3 & LY4 & _ & _ & LY7 & LY8).
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L).
    { clear - SP0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold page_size. Z.div_mod_to_equations. lia. }
    assert (INB' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A cap)
                      (map to_ablock LB ++ LF))
      by (apply in_or_app; left; change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A cap)
                                   with (to_ablock (p, A, cap)); apply in_map; exact INB).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP INB')
      as (KQ & BKR & BRNG & BSRNG & ABS & BWR & _).
    pose proof RTC as (RT_SB & RT_UO & RT_UG & _).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in RT_SB, RT_UO, RT_UG.
    (* ---- T0: the frame, the saves, to __asan_stack_malloc_5's entry ---- *)
    subst a0 a1 a2 a3 tp. rewrite ESP.
    eapply (A_tr_T0 RNG _ SPE lo (A + 2) Lc (A + 6 + Lc) (zlength content - 6 - Lc) m FR fc);
      [lia| lia| lia| exact SP16| exact ST| exact MI| exact RT_SB| exact RT_UO| exact RT_UG
      | exact RIMG| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RLOS| lia| lia]|].
    intros m1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b30 b31
      b33 b34 b35 b36 b37 b38 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 c1 c2 c3 u c4 jx X FR1 LFT XC SV1 ST1 MU1 WM1 MI1.
    fold S1 in FR1, XC |- *.
    (* the stack's shadow below and inside the frame, by granules *)
    pose proof (div8_bounds SPE) as D8E. pose proof (div8_bounds S1) as D8S. pose proof (div8_bounds lo) as D8L.
    assert (SHST : 2147450880 <= shadow_of (SPE - (addr! (2 ^ 17 + 1024))) /\ shadow_of SPE + 1 <= lo
                   /\ shadow_of (S1 - 4096) + 512 = shadow_of S1
                   /\ shadow_of (SPE - (addr! (2 ^ 17 + 1024))) <= shadow_of (S1 - 4096)
                   /\ Z.of_nat (nshz (S1 - 4096) 4096) = 512
                   /\ shadow_of S1 + 80 <= shadow_of SPE).
    { rewrite !nshz_val by lia. rewrite !shadow_of_div. unfold SHB. clear - D8E D8S D8L TS S32 SP16 LO TL1 AL AH RSP SAB AB47.
      unfold id in *. Z.div_mod_to_equations. lia. }
    destruct SHST as (SH1 & SH2 & SH4 & SH5 & SH6 & SH8).
    hideT SH1. hideT SH2. hideT SH4. hideT SH5. hideT SH8.
    hideT D8E. hideT D8S. hideT D8L. hideT RA2. hideT RA3. hideT LY1. hideT LY2. hideT LY3. hideT LY4. hideT KQ. hideT S32.
    hideT CAP8.
    (* what the entry facts look like at m1 *)
    assert (RTC1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1).
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU1| exact WM1|]. intros x Hx. cbn [outside]. split; [lia| exact I]. }
    assert (HP1 : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ LF) m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU1| exact WM1|].
      constructor; [| constructor]. left; left; cbn [fst snd]; split; lia. }
    assert (STm : forall m', wmono psegs m m' -> stk psegs m' lo SPE)
      by (intros m' WMx; eapply stk_wmono_hi; [exact ST| exact WMx| lia]).
    assert (SZK1 : stk_shz0 psegs m1 S1 4096).
    { unfold stk_shz0 in *. eapply shz0_munchA; [| exact MU1|].
      - eapply (shz0_sub psegs m (SPE - TR_STACK_A) TR_STACK_A); unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *;
          [lia| lia| lia| lia| lia| exact SZS].
      - cbn [disjoint_from]. rewrite SH6. clear - SH2 SH4 SH8 TS LO TL1 AL. unfold id in *. split; [lia| exact I]. }
    (* ---- __asan_stack_malloc_5(1568): the fresh fake frame Fr, at the head of the heap list ---- *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (smallocA_spec AI SMALLOC RNG L (psa_m st) (map to_ablock LB ++ LF) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ FR fc m1 S1 1568 lo);
        [reflexivity| lia| exact HP1| exact (proj1 (proj2 RTC1))| exact (proj1 RTC1)| exact MI1| lia| lia| exact SZK1
        | eapply A_zallocA.stk_mapped; [exact (STm _ WM1)| lia| lia| lia]
        | lia| reflexivity| reflexivity| lia| exact RLO| exact RIMG| exact RFAKE| exact SMF5]. }
    intros ms (Fr & u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & FKK & SZK2
               & F0 & F64 & FAB & FLO & FHI & HP2 & SZF & SWF & (j0 & j1 & j2 & junk & RW)).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even A_TR_SM5RA); [| unfold A_TR_SM5RA; lia| reflexivity].
    (* the fresh frame against the image, its shadow, the stack *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FHI, LY8, MU2.
    change (11571200 / 8) with (addr! (11571200 / 8)) in MU2. rewrite SH6 in MU2.
    pose proof (div8_bounds Fr) as D8F.
    pose proof (div8_bounds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)) as D8K.
    hideT D8F. hideT D8K.
    assert (SHF : 2147450880 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
                  /\ shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) <= shadow_of Fr
                  /\ shadow_of Fr + 256 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) + (addr! (11571200 / 8))
                  /\ shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of SPE
                  /\ Fr + 2048 <= S1 - 4096
                  /\ (Fr + 2048 <= shadow_of Fr \/ shadow_of Fr + 256 <= Fr)).
    { pose proof FAB as FAB'.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FAB', LY7.
      rewrite !shadow_of_div. unfold SHB.
      clear - D8F D8K D8E FLO FHI LY7 LY8 AL AH F0 F64 FAB' TS RSP SAB AB47 LO TL1. unfold id in *.
      Z.div_mod_to_equations. lia. }
    destruct SHF as (SF1 & SF2 & SF3 & SF4 & SF5 & FSEP). hideT SF1. hideT SF2. hideT SF3. hideT SF4. hideT FSEP.
    (* the entry facts at m2 *)
    assert (RTC2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m2).
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC1| exact MU2| exact WM2|]. intros x Hx. cbn [outside].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in LY7.
      clear - Hx LY7 SF1 SH1 SH5 SF5 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
    (* the frame, the saves and the leftover word across the call *)
    unfold frA in FR1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv_cells, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.saves_cells in SV1.
    transTc FR1 MU2 WM2 ltac:(clear - TS LO TL1 LY8 SF4 SH2 SH4 SH8; unfold id in *; repeat split; try exact I; lia).
    transTc SV1 MU2 WM2 ltac:(clear - TS LO TL1 LY8 SF4 SH2 SH4 SH8; unfold id in *; repeat split; try exact I; lia).
    assert (LFT2 : exists jx', rw_cells psegs m2 X [CB 16 jx']).
    { unfold id in TSc, XC. destruct XC as [[EX ES]|[EX ES]].
      - (* s1 = SPE - 640: the 16 bytes below s1 were the callee's stack: carve them again from the stack fact *)
        pose proof (STm _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ WM1 WM2)) as STx.
        assert (STy : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m2 lo S1) by (eapply stk_subT; [exact STx| lia]).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk_carve psegs m2 lo S1 16 STy ltac:(cbn; lia)) as [_ (jx'' & CJ)].
        exists jx''. replace X with (S1 - Z.of_nat 16) by (cbn; lia). exact CJ.
      - (* s1 = SPE - 656: the leftover is at s1 + 536, above the call's windows *)
        exists jx.
        transTc LFT MU2 WM2 ltac:(clear - TS LO TL1 LY8 SF4 SH2 SH4 SH8 EX ES; unfold id in *; repeat split; try exact I; lia).
        exact LFT. }
    destruct LFT2 as (jx' & LFT2). clear LFT.
    (* F's header (the three words the walk stores) and F's shadow (256 zero bytes: 60 | 81 (V) | 55 | 60) *)
    destruct (rw_cells_app_inv _ Fr [C8 j0; C8 j1; C8 j2] _ RW) as [HD0 RWr]. clear RW.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in RWr.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_merge psegs m2 Fr [] [C8 j0; C8 j1; C8 j2] []
                  ltac:(rewrite app_nil_r; exact HD0)) as HD. clear HD0.
    cbn [app cells_size csize Nat.add] in HD.
    pose proof (shz_rwA _ _ _ SZF SWF) as SH.
    assert (NF : nshz Fr 2048 = 256%nat).
    { apply Nat2Z.inj. rewrite nshz_val by lia. clear - F64 F0. Z.div_mod_to_equations. lia. }
    rewrite NF in SH.
    apply (rw_cells_split_CB psegs m2 (shadow_of Fr) [] 256 _ [] [60; 81; 55; 60]%nat) in SH; [| reflexivity].
    cbn [app mk_CB_cells] in SH.
    (* F's shadow pieces: [0, 60) for T1, [60, 141) V's (the two set_shadow calls), [141, 196) for T2, [196, 256) the tail *)
    destruct (rw_cells_app_inv _ (shadow_of Fr) [CB 60 _] _ SH) as [SHa SHr]. clear SH.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SHr.
    pose proof RFAKE as (RFK1 & RFK2 & _).
    assert (ESH : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = shadow_of x)
      by (intros x; unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
    rewrite ESH in RFK2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in RFK1, RFK2.
    change (Z.shiftr 11571200 3) with (addr! (11571200 / 8)) in RFK2.
    (* ---- T1: F into slot 496, F's header and its shadow bytes 0 .. 59, to __asan_set_shadow_f8's entry ---- *)
    eapply (A_tr_T1 RNG _ SPE lo (A + 2) Lc (A + 6 + Lc) (zlength content - 6 - Lc) Fr m2 FR fc
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.SVR s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra));
      [clear - TL1 AL; lia| clear - LO; lia| clear - SAB AB47; lia| exact SP16| exact F0| exact F64
      | clear - FHI LY8 AH; lia
      | left; clear - FHI LY8 TL1 LO; lia
      | left; clear - SF3 SF4 SH2 LO; unfold id in *; lia
      | clear - FSEP; unfold id in FSEP; destruct FSEP; [right| left]; lia
      | exact FR1| exact LFT2| exact XC| exact SV1| exact HD| exact SHa| exact MI2
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RLOS| clear - LO; lia| clear - LO; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFK1| clear - FLO; lia| clear - FHI; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
          [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]|].
    intros m3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v30 v31
      v33 v34 v35 v36 v37 v38 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 d1 d2 d3 du d4 FR3 LFT3 SV3 HDR3 SHF1 SHBAND MU3 WM3 MI3.
    (* F's other shadow pieces across T1, cut as V's 81 | T2's 55 | the tail's 60 *)
    transTc SHr MU3 WM3 ltac:(clear - SF3 SF4 SH2 LO FSEP; unfold id in *; repeat split; try exact I; lia).
    destruct (rw_cells_app_inv _ (shadow_of Fr + 60) [CB 81 _] _ SHr) as [SHV SHr2]. clear SHr.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SHr2.
    replace (shadow_of Fr + 60 + 81) with (shadow_of Fr + 141) in SHr2 by lia.
    destruct (rw_cells_app_inv _ (shadow_of Fr + 141) [CB 55 _] _ SHr2) as [SHT2 SHTL]. clear SHr2.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SHTL.
    replace (shadow_of Fr + 141 + 55) with (shadow_of Fr + 196) in SHTL by lia.
    (* the heap, the runtime cells and the memset premise at m3 *)
    assert (HP3 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m3).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP2| exact MU3| exact WM3|].
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      - left; left; split; clear - LO TL1 SAB AB47; lia.
      - right; left. exists (FKBo 5 Fr). split; [left; reflexivity|]. cbn.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048. lia.
      - right; right; right; right. exists 5, Fr, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5).
        split; [left; reflexivity|]. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048.
        rewrite shadow_of_div. unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. clear - F64. Z.div_mod_to_equations. lia. }
    assert (RTC3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m3).
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC2| exact MU3| exact WM3|]. intros x Hx. cbn [outside].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in LY7.
      clear - Hx LY7 FLO SF1 SF2 TL1 LO AL. unfold id in *. repeat split; try exact I; lia. }
    assert (RTM3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset m3)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtMemsetA.rt_real_memsetA m3
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP3) RTC3).
    assert (MPV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m3 (shadow_of Fr + 60) 81).
    { pose proof (A_zallocA.cells_mapped _ _ _ SHV ltac:(clear - SF1 SF2; unfold id in *; lia)) as MP. exact MP. }
    (* ---- __asan_set_shadow_f8(shadow_of F + 60, 81): V's shadow poisoned ---- *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (SETSHF8 RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m3 (shadow_of Fr + 60) 81);
        [clear - SF1 SF2; unfold id in *; lia| lia| clear - SF3 SF4 SH2 LO RSP; unfold id in *; lia| exact MPV| exact RTM3| exact MI3
        | reflexivity| reflexivity| exact RIMG
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
            [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]]. }
    intros ms (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & m4 & -> & MU4 & WM4 & MI4 & FIL4).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even A_TR_SHF8RA); [| unfold A_TR_SHF8RA; lia| reflexivity].
    transTc SHT2 MU4 WM4 ltac:(clear; repeat split; try exact I; lia).
    transTc SHTL MU4 WM4 ltac:(clear; repeat split; try exact I; lia).
    (* ---- T2: F's shadow bytes 141 .. 195, to __asan_set_shadow_00's entry ---- *)
    eapply (A_tr_T2 RNG _ (shadow_of Fr) m4 FR fc);
      [clear - SF1 SF2; unfold id in *; lia| clear - SF3 SF4 SH2 LO RSP; unfold id in *; lia| exact SHT2| exact MI4
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]
      |].
    intros m5 SHT2' MU5 WM5 MI5.
    (* V's shadow (0xf8 since the call) across T2; the heap and the runtime cells across the call and T2 *)
    pose proof (filled_munchT _ _ _ (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) _ MU5
                  ltac:(intros ?a ?Ha; cbn [outside]; split; [lia| exact I]) FIL4) as FIL5.
    assert (HP4 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m4).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP3| exact MU4| exact WM4|].
      constructor; [| constructor]. cbn [fst snd].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      right; right; right; right. exists 5, Fr, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5).
      split; [left; reflexivity|]. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048.
      rewrite shadow_of_div. unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. clear - F64. Z.div_mod_to_equations. lia. }
    assert (HP5 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m5).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP4| exact MU5| exact WM5|].
      constructor; [| constructor]. cbn [fst snd].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      right; right; right; right. exists 5, Fr, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5).
      split; [left; reflexivity|]. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048.
      rewrite shadow_of_div. unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. clear - F64. Z.div_mod_to_equations. lia. }
    assert (RTC5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m5).
    { eapply A_hclearA.rt_cellsA_munch; [eapply A_hclearA.rt_cellsA_munch; [exact RTC3| exact MU4| exact WM4|]| exact MU5| exact WM5|];
        intros x Hx; cbn [outside]; clear - Hx SF1 SF2; unfold id in *; repeat split; try exact I; lia. }
    assert (RTM5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset m5)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtMemsetA.rt_real_memsetA m5
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP5) RTC5).
    pose proof (filled_mappedT _ _ _ _ FIL5) as MPV5.
    replace (shadow_of Fr + 60 + 81 - (shadow_of Fr + 60)) with 81 in MPV5 by lia.
    (* ---- __asan_set_shadow_00(shadow_of F + 60, 81): V's shadow unpoisoned ---- *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (SETSH00 RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m5 (shadow_of Fr + 60) 81);
        [clear - SF1 SF2; unfold id in *; lia| lia| clear - SF3 SF4 SH2 LO RSP; unfold id in *; lia| exact MPV5| exact RTM5| exact MI5
        | reflexivity| reflexivity| exact RIMG
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
            [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]]. }
    intros ms (r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & m6 & -> & MU6 & WM6 & MI6 & FIL6).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even A_TR_SH00RA); [| unfold A_TR_SH00RA; lia| reflexivity].
    (* ---- the input block: its bounds, config[0 .. 1] at A + 2 (content has >= 6 bytes) and their shadow byte ---- *)
    destruct BKR as (BK & B0 & BT & BM).
    pose proof BK as BK'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK'.
    hideT BK'.
    assert (LCC : 6 + Lc <= cap) by (clear - L6 CL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia).
    assert (CP8 : 8 <= cap) by (clear - LCC CAP8 L0; unfold id in *; Z.div_mod_to_equations; lia).
    assert (SPH : shadow_of SPE <= 17594333495296)
      by (rewrite shadow_of_div; unfold SHB; clear - SAB AB47 RSP; Z.div_mod_to_equations; lia).
    hideT SPH.
    assert (DJF : A + cap <= Fr \/ Fr + 2048 <= A).
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                  (or_intror INB') (or_introl eq_refl) ltac:(discriminate)) as [D|D];
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D;
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048 in D; lia. }
    hideT DJF.
    set (cb0 := Z_to_bv 8 (nth 2 content 0)). set (cb1 := Z_to_bv 8 (nth 3 content 0)).
    assert (CB0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A + 2) [cb0; cb1]).
    { replace [cb0; cb1] with (firstn 2 (skipn 2 (map (Z_to_bv 8) content))).
      - apply bytes_at_firstnT. replace (A + 2) with (A + Z.of_nat 2) by lia.
        apply bytes_at_skipnT; [exact BA| rewrite length_map; clear - L6 L0; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia].
      - rewrite (firstn2_skipn2T _ (Z_to_bv 8 0))
          by (rewrite length_map; clear - L6 L0; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia).
        rewrite !(map_nth (Z_to_bv 8)). reflexivity. }
    (* config[0 .. 1] across the six phases *)
    btrTc CB0 MU1 ltac:(clear - L0 BT LCC TL1 LO TS; repeat split; try exact I; lia).
    pose proof (bytes_at_fk_keepT _ _ _ _ _ CB0 FKK
                  ltac:(intros i Hi; exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A cap);
                        split; [exact INB'| cbn in Hi |- *; lia])) as CB2.
    clear CB0.
    btrTc CB2 MU3 ltac:(clear - L0 BT LCC TL1 LO TS DJF BK' SF1 SF2 SF3 SF4 SPH; unfold id in *; repeat split; try exact I; lia).
    btrTc CB2 MU4 ltac:(clear - L0 LCC BK' SF1 SF2 SF3 SF4 SPH; unfold id in *; repeat split; try exact I; lia).
    btrTc CB2 MU5 ltac:(clear - L0 LCC BK' SF1 SF2 SF3 SF4 SPH; unfold id in *; repeat split; try exact I; lia).
    btrTc CB2 MU6 ltac:(clear - L0 LCC BK' SF1 SF2 SF3 SF4 SPH; unfold id in *; repeat split; try exact I; lia).
    pose proof (ro2_of_bytesT _ _ _ _ CB2) as CBR. clear CB2.
    (* their shadow byte: the block's first granule, 0 (cap >= 8), at m6 *)
    assert (HP6 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m6).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP5| exact MU6| exact WM6|].
      constructor; [| constructor]. cbn [fst snd].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      right; right; right; right. exists 5, Fr, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5).
      split; [left; reflexivity|]. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048.
      rewrite shadow_of_div. unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. clear - F64. Z.div_mod_to_equations. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP6 (or_intror INB'))
      as (_ & _ & _ & _ & ABS6 & _).
    specialize (ABS6 0 ltac:(lia) ltac:(lia)).
    replace (8 * 0 + 8 <=? cap) with true in ABS6 by (symmetry; apply Z.leb_le; lia).
    assert (EQS : shadow_of (A + 2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + 0)
      by (rewrite ESH, !shadow_of_div; clear - BM; Z.div_mod_to_equations; lia).
    assert (EQS1 : shadow_of (A + 2 + 1) = shadow_of (A + 2)) by (rewrite !shadow_of_div; clear - BM; Z.div_mod_to_equations; lia).
    assert (EQS' : shadow_of (A + 2) = shadow_of A) by (rewrite !shadow_of_div; clear - BM; Z.div_mod_to_equations; lia).
    assert (SCB : 0 <= shadow_of (A + 2) /\ shadow_of (A + 2) + 1 <= lo).
    { rewrite shadow_of_div. unfold SHB. clear - BK' B0 BT AH TL1 AL. unfold id in *. Z.div_mod_to_equations. lia. }
    assert (SC6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells psegs m6 (shadow_of (A + 2)) [C1 (Z_to_bv 8 0)]).
    { apply ro1_of_bytesT. apply u8ro_oneT; [lia| lia|]. rewrite EQS. exact ABS6. }
    assert (SC6' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells psegs m6 (shadow_of (A + 2 + 1)) [C1 (Z_to_bv 8 0)])
      by (rewrite EQS1; exact SC6).
    rewrite ESH in BSRNG. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen in BSRNG.
    rewrite Z.shiftr_div_pow2 in BSRNG by lia. change (2 ^ 3) with 8 in BSRNG.
    (* the frame across the three shadow phases *)
    unfold frA in FR3.
    transTc FR3 MU4 WM4 ltac:(clear - TS LO SF3 SF4 SH2; unfold id in *; repeat split; try exact I; lia).
    transTc FR3 MU5 WM5 ltac:(clear - TS LO SF3 SF4 SH2; unfold id in *; repeat split; try exact I; lia).
    transTc FR3 MU6 WM6 ltac:(clear - TS LO SF3 SF4 SH2; unfold id in *; repeat split; try exact I; lia).
    (* ---- T3: the seed, the config decode, slots 40 / 48, to tramp_alloc_extend's entry ---- *)
    eapply (A_tr_T3 RNG _ S1 (A + 2) Lc (A + 6 + Lc) (zlength content - 6 - Lc) Fr m6 FR fc);
      [clear - BK'; unfold id in *; lia| clear - L0 BT LCC AH; lia| clear - L0 LCC CAP; lia
      | left; clear - L0 BT LCC TL1 LO TS; lia
      | left; clear - SCB LO TS; lia
      | left; rewrite EQS1; clear - SCB LO TS; lia
      | exact FR3| exact CBR| exact SC6| exact SC6'| exact MI6
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RLOS| clear - LO TS; lia| clear - LO TS; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact BRNG| lia| clear - L0 LCC; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
          [exact BSRNG| rewrite EQS'; lia| rewrite EQS'; clear - CP8; Z.div_mod_to_equations; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
          [exact BSRNG| rewrite EQS1, EQS'; lia| rewrite EQS1, EQS'; clear - CP8; Z.div_mod_to_equations; lia]
      | exact RIMG|].
    intros m7 a2' a3' w0 w1 w2 w3 w4 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w31 w33
      w34 w35 w36 w37 w38 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 e1' e2' e3' eu e4' FR7 MU7 WM7 MI7.
    (* ---- before tramp_alloc_extend: the     cells at m7, the stack and its shadow below S1 ---- *)
    pose proof LY7 as LY7u. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in LY7u.
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)).
    unfold PAEF_BLOCK, PAEF_EXT in AEFa, AEFb, AEFc, AEFd.
    assert (SZX : Z.of_nat (cells_size [CB 4096 ext]) = 4096) by (vm_compute; reflexivity).
    transTc AEFc MU1 WM1 ltac:(clear - AL TL1 LO TS; repeat split; try exact I; lia).
    transTx AEFd MU1 WM1 ltac:(rewrite SZX; clear - AL TL1 LO TS; repeat split; try exact I; lia).
    transTc AEFc MU2 WM2 ltac:(clear - AL TL1 LO TS LY7u SF1 SH1 SH5; unfold id in *; repeat split; try exact I; lia).
    transTx AEFd MU2 WM2 ltac:(rewrite SZX; clear - AL TL1 LO TS LY7u SF1 SH1 SH5; unfold id in *; repeat split; try exact I; lia).
    transTc AEFc MU3 WM3 ltac:(clear - AL TL1 LO TS LY7u FLO SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTx AEFd MU3 WM3 ltac:(rewrite SZX; clear - AL TL1 LO TS LY7u FLO SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc AEFc MU4 WM4 ltac:(clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTx AEFd MU4 WM4 ltac:(rewrite SZX; clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc AEFc MU5 WM5 ltac:(clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTx AEFd MU5 WM5 ltac:(rewrite SZX; clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc AEFc MU6 WM6 ltac:(clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTx AEFd MU6 WM6 ltac:(rewrite SZX; clear - SF1 SF2; unfold id in *; repeat split; try exact I; lia).
    transTc AEFc MU7 WM7 ltac:(clear - AL TL1 LO TS; repeat split; try exact I; lia).
    transTx AEFd MU7 WM7 ltac:(rewrite SZX; clear - AL TL1 LO TS; repeat split; try exact I; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_trans psegs _ _ _ WM1 WM2) WM3) WM4) WM5) WM6) WM7) as WM07.
    assert (ST7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m7 lo S1) by (eapply stk_subT; [exact (STm _ WM07)| lia]).
    (* the stack's shadow over [S1 - 4112, S1): 16 bytes from the entry's, 4096 from __asan_stack_malloc_5's post *)
    pose proof (div8_bounds (S1 - 4112)) as D8T.
    assert (SX : shadow_of (S1 - 4112) + 2 = shadow_of (S1 - 4096)
                 /\ Z.of_nat (nshz (S1 - 4112) 16) = 2 /\ Z.of_nat (nshz (S1 - 4112) 4112) = 514
                 /\ shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) + (addr! (11571200 / 8)) <= shadow_of (S1 - 4112)
                 /\ 2147450880 <= shadow_of (S1 - 4112)).
    { rewrite !nshz_val by lia. rewrite !shadow_of_div. unfold SHB.
      clear - D8T D8S D8K D8E TS S32 LY8 TL1 LO AL. unfold id in *. Z.div_mod_to_equations. lia. }
    destruct SX as (SX1 & SX2 & SX3 & SX4 & SX5). hideT SX4. hideT SX5.
    assert (FAK' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 11571200 <= 2147450880
                   \/ 17594333495296 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L).
    { pose proof FAKB as Xk. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in Xk. clear - Xk. lia. }
    hideT FAK'.
    assert (Z16 : shz0 psegs m2 (S1 - 4112) 16).
    { eapply shz0_munchA; [eapply shz0_munchA; [| exact MU1|]| exact MU2|].
      - unfold stk_shz0 in SZS. eapply (shz0_sub psegs m (SPE - TR_STACK_A) TR_STACK_A);
          unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; [lia| lia| lia| lia| lia| exact SZS].
      - rewrite SX2. cbn [disjoint_from]. clear - SX1 SX5 SH2 SH4 SH8 TS LO. unfold id in *. split; [lia| exact I].
      - rewrite SX2. cbn [disjoint_from].
        clear - SX1 SX4 SX5 SF1 SF4 SH2 SH4 SH8 TS LO TL1 AL LY7u FAK' SPH. unfold id in *. repeat split; try exact I; lia. }
    assert (SZK7 : stk_shz0 psegs m7 S1 4112).
    { unfold stk_shz0 in *.
      assert (Z4112 : shz0 psegs m2 (S1 - 4112) (16 + 4096)).
      { apply shz0_app; [lia| lia| lia| unfold id in S32; clear - S32; Z.div_mod_to_equations; lia
                        | unfold id in S32; clear - S32; Z.div_mod_to_equations; lia| lia| exact Z16|].
        replace (S1 - 4112 + 16) with (S1 - 4096) by lia. exact SZK2. }
      replace (16 + 4096) with 4112 in Z4112 by lia.
      eapply shz0_munchA; [eapply shz0_munchA; [eapply shz0_munchA; [eapply shz0_munchA; [eapply shz0_munchA; [exact Z4112| exact MU3|]
                                                                    | exact MU4|]| exact MU5|]| exact MU6|]| exact MU7|];
        rewrite SX3; cbn [disjoint_from];
        clear - SX1 SX4 SX5 SF2 SF3 SH2 SH4 SH8 TS LO TL1 AL FLO FHI LY7u LY8 FSEP FAK' SPH; unfold id in *;
        repeat split; try exact I; lia. }
    (* ---- tramp_alloc_extend(NULL, 0) when Lc < 3, else (config + 2, Lc - 2): one post ---- *)
    exact (frT_trampA L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo errv bitmap HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb el ext LEXT DSLC AUX SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RLOS RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA TSc S32 TS US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 c1 c2 c3 u c4 X XC MU1 WM1 D8E D8S D8L SH1 SH2 SH4 SH5 SH8 STm Fr m2 MU2 WM2 FKK F0 F64 FAB FLO FHI HP2 SWF junk D8F D8K SF1 SF2 SF3 SF4 SF5 FSEP RWr RFK1 RFK2 ESH m3 SV3 HDR3 SHF1 SHBAND MU3 WM3 m4 MU4 WM4 m5 SHT2' MU5 WM5 RTC5 r0 r1 r2 r6 r7 r8 r9 r10 r11 r12 r13 m6 MU6 WM6 FIL6 BK' LCC CP8 SPH DJF HP6 ABS6 EQS EQS1 EQS' SCB m7 a2' a3' w0 w1 w2 w3 w4 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w31 w33 w34 w35 w36 w37 w38 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 e1' e2' e3' eu e4' FR7 MU7 WM7 MI7 LY7u SZX AEFc AEFd WM07 ST7 D8T SX1 SX3 SX4 SX5 FAK' SZK7).
  Qed.
End FrT.
