(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzWrite_m GzPut_m GzPutRunPf GzErrorS GzErrorRun GzCompRunNoWf GzRunS GzRunNoWf GzWriteRun GzWriteRunNoWf ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPutDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.
Import ListNotations.
Open Scope Z_scope.

Local Lemma puts_run47 g a str :
  (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) -> GzWrite_m.byte_list str ->
  GzRunNoWf.gz_runL_nowf 8 8 G0 (fun hk => GzPut_m.gzputs_m hk g a str)
    (GzStateS.gz_blks g) (fun _ _ => True).
Proof.
  intros HW BS. unfold GzPut_m.gzputs_m. destruct (GzPut_m.gz_guard_w g) eqn:WG; cbn [negb].
  2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I]. }
  unfold GzPut_m.gz_guard_w in WG. apply andb_true_iff in WG as [M _]. apply Z.eqb_eq in M.
  specialize (HW M).
  eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 8 8); [lia|lia|lia| |].
  - apply GzWriteRunNoWf.gz_error_none_runL_nowf; [exact (proj1 (proj2 HW))|apply Permutation_refl].
  - intros g1 kept [PK ->]. cbv beta zeta.
    pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None HW) as W1.
    destruct (2147483648 <=? GzWrite_m.zlen str) eqn:LB.
    + eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0); [lia|lia|lia| |].
      * apply GzCompRunNoWf.gz_error_runL_nowf; [exact (proj1 (proj2 W1))|exact PK|].
        intros s E b. injection E as <-. apply GzPutRunPf.msg_req_ok; [exact (proj2 (proj2 (proj2 W1)))|reflexivity || (cbn; lia)].
      * intros. apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I].
    + apply Z.leb_gt in LB. eapply (GzRunNoWf.gz_runL_bindN_nowf 8 8 0 0) with (R1 := fun _ _ => True); [lia|lia|lia| |].
      * destruct (Z.eq_dec (GzWrite_m.zlen str) 0) as [L0|LN].
        -- rewrite L0. unfold GzWrite_m.gz_write_m. cbn [Z.eqb]. apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I].
        -- eapply GzRunNoWf.gz_runL_perm_nowf; [exact PK|intros; exact I|].
           eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl|apply Z.le_refl|intros; exact I|].
           apply GzWriteRunNoWf.gz_write_runL_nowf; [exact W1|unfold GzWrite_m.zlen in *; lia|lia|exact BS].
      * intros [r gr] kept' _. apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I].
Qed.

Local Lemma puts_log47 g a str : OIdef.OI_D (ZO_gz g) -> GzWrite_m.byte_list str ->
  ZArmsFactsR.log_reqsNS 8 G0 (fun hk => GzPut_m.gzputs_m hk g a str).
Proof.
  intros O BS. apply OIdef.OI_D_gz in O. destruct O as (_ & MODE & _).
  assert (HW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
  { intros M. destruct MODE as [[R _]|[_ [W _]]]; [rewrite M in R; discriminate R|exact W]. }
  pose proof (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ (puts_run47 g a str HW BS)) as RUN.
  intros t sc cf sy er x gh' EX. destruct (RUN (ZHooksS.mkGS t sc cf sy er []) eq_refl)
    as (y & h & EY & _ & _ & _ & _ & HT & HQ & _).
  rewrite EX in EY. injection EY as _ <-. split; [exact HQ|].
  assert (K : forall l, (ZLiftFacts.nZA l <= GzRunS.gz_ntick l)%nat).
  { induction l as [|e l IH]; [reflexivity|destruct e; cbn; lia]. }
  specialize (K (ZHooksS.gs_log gh')). lia.
Qed.

Local Lemma puts_bytes47 p : GzWrite_m.byte_list (map byte_of p ++ repeatN 1 0).
Proof.
  apply Forall_app. split.
  - apply Forall_forall. intros x H. apply in_map_iff in H as (b & <- & _). unfold byte_of.
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound b (2^8) ltac:(lia)). lia.
  - change (Forall (fun b => 0 <= b < 256) [0]). constructor; [lia|constructor].
Qed.

Section RWrite.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

Local Ltac frame47 k := pose proof (CL_r CL k ltac:(unfold ARM_ROOM in *; lia)) as CLr.
Local Ltac plain47 := idtac; lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (GzPutArmsS.gz_hstore _ _ _ _) _ _ => unfold GzPutArmsS.gz_hstore; gropen
  | |- _ => gratom_prim end.

Local Lemma cstr47 k E (w : dstate (P1 * P2) zt zobj) cap :
  0 <= k -> LROOM (length (d_blocks w)) k ->
  RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w
    (dsl_cstr malloc1 Lz cap) (dsl_cstr malloc2 Lz cap)
    (fun w' a b => a = b /\ LROOM (length (d_blocks w')) k /\
      match a with Some s => GzWrite_m.byte_list s | None => True end).
Proof.
  intros Hk HR. pose proof Lz_req as HL. unfold dsl_cstr, dsl_dup.
  gpchainR gpnoR ltac:(first [exact I | match goal with x : bool |- _ => destruct x; [apply puts_bytes47|exact I] end])
    gpnoR frame47 plain47.
Qed.

Theorem gz_puts_R : forall E w, LROOM (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
  RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w
    (@GzPutArmsS.op_gz_puts S1 P1 malloc1 free1 get1 set1)
    (@GzPutArmsS.op_gz_puts S2 P2 malloc2 free2 get2 set2) eqA.
Proof.
  intros E w HR HO. unfold ARM_ROOM in HR. pose proof Lz_req as HL.
  unfold GzPutArmsS.op_gz_puts. eapply RSDat_bind_roomR.
  - eapply (dsl_hget_Rk _ _ _ _ _ _ _ 10 _ _ (fun e => match h_p e with Some o => OIdef.OI_D o | None => True end)); [exact HO|exact I|exact HR].
  - intros w1 h R1 Hh. eapply RSDat_bind_roomR.
    + apply cstr47 with (k:=10); [lia|exact R1].
    + intros w2 s R2 Bs. unfold GzPutArmsS.gz_of.
      destruct h as [[slot e]|]; [|apply RSDat_retg; reflexivity].
      destruct (h_p e) as [o|] eqn:HE; [|apply RSDat_retg; reflexivity].
      destruct o; try (apply RSDat_retg; reflexivity).
      destruct s as [cs|]; [|apply RSDat_retg; reflexivity].
      cbv beta iota in Hh.
      eapply RSDat_bind_eq.
      * eapply RSDat_post.
        -- eapply (ZArmsFactsR.zliftS_Rb step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF 8 _ _
                   (puts_log47 _ _ _ Hh (GzPutDinvS.cstr_bytes cs Bs)) _ _ 0); [lia|].
           eapply (cl_LROOM_mono CL); [|exact R2]. lia.
        -- intros ? ? ? [EQ _]. exact EQ.
      * intros ? [r g']. cbv beta iota. grchain_with plain47.
Qed.
End RWrite.

Theorem armP_47 :
  RSDPo (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps)
        (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w HO. eapply gz_puts_R;
    first [exact sub1|exact same1|exact io1|exact RXP_get|exact RXP_set|exact RXP_perm|
           exact malloc_pairC|exact CL_P|exact free_pair|exact I|exact HO].
Qed.
