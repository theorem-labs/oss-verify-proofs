(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS ZHooksS GzOIPre GzWriteRun GzWrite_m GzPrintf_m GzPrintfRun10NoWf.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS GzPutArmsS GzPutDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillGzFactsQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.
Import ListNotations ITree.Exc.
Open Scope Z_scope.
Unset Lia Cache.

Local Lemma printf_reqs g fmt a str wc :
  (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) -> GzWrite_m.byte_list str ->
  ZArmsFactsR.log_reqsNS 10 ZHooksD.G0
    (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt a str wc)).
Proof.
  intros HW HB t sc cf sy er v gh' E.
  pose proof (GzPrintfRun10NoWf.gzprintf_run10_nowf g fmt a str wc HW HB) as H.
  destruct (H (ZHooksS.mkGS t sc cf sy er []) eq_refl) as (v0 & gh0 & E0 & _ & _ & _ & _ & Hn & HQ & _).
  cbv beta in E, E0. rewrite E in E0. injection E0 as Hv Hg. subst v0 gh0. split; [exact HQ|].
  pose proof (ZKillGzFactsQ.nZA_le_ntick (ZHooksS.gs_log gh')) as HG.
  exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) HG) Hn).
Qed.

Section Pair.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop) (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1) (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2))
          (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}
        {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}
        {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p,q,n)::X)) (free1 p) (free2 q) (fun _ _ => RX X).
#[local] Abbreviation RS := (RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Local Ltac frame48 k := pose proof (CL_r CL k ltac:(lia)) as CLr.
Local Ltac atom48 := idtac; lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (GzPrintfArmS.gz_hstore _ _ _ _) _ _ => unfold GzPrintfArmS.gz_hstore; gropen
  | _ => gratom_prim end.



Local Lemma cstr48 E (w : dstate (P1 * P2) zt zobj) k : 0 <= k -> LROOM (length (d_blocks w)) k ->
  RS E w (DslPrimD.dsl_cstr malloc1 Lz 255) (DslPrimD.dsl_cstr malloc2 Lz 255)
    (fun w' x y => x = y /\ LROOM (length (d_blocks w')) k /\
      (forall cs, x = Some cs -> GzWrite_m.byte_list (GzPutArmsS.cstr_before_nul cs))).
Proof.
  intros HK HR. pose proof RSimD.Lz_req as HLz. unfold DslPrimD.dsl_cstr.
  eapply RSDat_bind_room with (k:=k); [gpframe frame48 atom48|].
  intros w1 p H1. cbv beta. unfold DslPrimD.dsl_dup. cbv zeta. apply RSDat_if; intros _.
  - apply RSDat_retg. split; [reflexivity|]. split; [exact H1|discriminate].
  - eapply RSDat_bind_room with (k:=k); [gpframe frame48 atom48|].
    intros w2 ok H2. apply RSDat_retg. split; [reflexivity|]. split; [exact H2|].
    intros cs Hcs. destruct ok; [injection Hcs as <-|discriminate]. apply GzPutDinvS.cstr_bytes.
    apply Forall_app. split; [apply DslPrimD.map_byte_of_bytes|].
    change (Forall (fun b : Z => 0 <= b < 256) [0]). constructor; [lia|constructor].
Qed.

Local Ltac cstr_value := idtac; lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (DslPrimD.dsl_cstr _ _ _) _ _ =>
      let k := gproom_k in eapply (cstr48 _ _ k); [lia|eassumption]
  end.
Local Ltac printf_call := idtac; lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzPrintf_m.gzprintf_x hk ?g
       (GzPrintfArmS.pf_fmt ?fmt) (GzPrintfArmS.pf_args _ ?a (GzPutArmsS.cstr_before_nul ?cs) ?wc))) _ _ =>
      let k := gproom_k in
      eapply (ZArmsFactsR.zliftS_Rb step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF
        10 _ _ (printf_reqs g fmt a _ wc ltac:(assumption) ltac:(match goal with H : _ |- _ => exact (H cs eq_refl) end)) _ _ (k - 10));
      [lia|eapply (cl_LROOM_mono CL); [|eassumption]; lia]
  end.

Theorem arm48_RkO E (w : dstate (P1 * P2) zt zobj) k : 10 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RS E w (@GzPrintfArmS.op_gz_printf S1 P1 malloc1 free1 get1 set1) (@GzPrintfArmS.op_gz_printf S2 P2 malloc2 free2 get2 set2)
    (fun w' a b => a = b /\ LROOM (length (d_blocks w')) (k - 10)).
Proof.
  intros HK HR HO. pose proof RSimD.Lz_req as HLz. unfold GzPrintfArmS.op_gz_printf, GzPrintfArmS.gz_of.
  eapply RSDat_bind_roomR; [exact (dsl_hget_Rk _ _ _ _ _ _ _ k E w GzOIPre.oiE (GzOIPre.oiE_OKH _ HO) GzOIPre.oiE_empty HR)|].
  intros w1 v HR1 Hv. destruct v as [[slot e]|]; [|cbv beta iota zeta; gpchain gpnoR frame48 atom48].
  destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|g|fd]|];
    try solve [cbv beta iota zeta; gpchain gpnoR frame48 atom48].
  pose proof (GzOIPre.gz_wokw_of_OI_D g (GzOIPre.OI_D_of_oiE e g Hp Hv)) as HW.
  cbv beta iota zeta. gpchainR cstr_value gpnoR printf_call frame48 atom48.
Qed.
End Pair.
