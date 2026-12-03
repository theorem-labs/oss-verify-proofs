(*                      (MokTopA deflate arms, DEV): MokLogicA r6's TICK_T for the deflate arms 9 / 10 / 11 / 13 of the
   instance's z_stepD_all, through        's TK combinators (MokTickKitA):
   - TK_init2: deflateInit2 through zliftD moves the tick counter by at most 5 from ANY state (ZLogDefInit's
     deflateInit2_run: a refused grant ends the log, a success is exactly 5 grants);
   - TK_want_def: so want_def is at most 5;
   - prime / push / query / reset call the library purely (no hooks), and their stores, notes and keepD are tick 0.
   No Section hypotheses beyond RESV. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokTickKitA MokDefLogA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZHooksD ZArmsD ZArmsGen DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZLiftFacts.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section DefTick.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Notation TK := MokTickKitA.TK.
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation ZSTEP := (z_stepD_all DMAL afreeD psa_so set_so_psa).

  Lemma TK_init2 : forall lvl wb ml st,
    TK (ZHooksD.zliftD (T:=zt) (H:=zobj) DMAL afreeD req_fa G0
          (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st)) 5.
  Proof.
    intros lvl wb ml st. apply (MokTickKitA.TK_zlift RESV); [lia|]. intros t sc cf a g E. cbv beta in E.
    destruct (ZLogDefInit.deflateInit2_run req_fa t sc cf (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st ZLogDefInit.req_fa_ok)
      as (r & g2 & E2 & _ & _ & CASES).
    pose proof (eq_trans (eq_sym E) E2) as Eq. injection Eq as Ea Eg. subst r g2.
    destruct CASES as [[_ LT]|(_ & _ & _ & _ & _ & _ & _ & _ & ->)].
    - destruct (ZLiftFacts.lt_tick _ _ _ LT) as (k & Hk & Hk5). exists k. split; [exact Hk| exact Hk5].
    - exists 5%nat. split; [reflexivity| lia].
  Qed.

  (** one step by the head symbol, at tick 0 *)
  Ltac tk0 :=
    lazymatch goal with
    | |- TK (bindD _ _) 0 => apply MokTickKitA.TK_bind0; [| intros ?]
    | |- TK (DslPrimD.ret _) _ => apply (MokTickKitA.TK_mono _ 0); [apply MokTickKitA.TK_ret'| lia]
    | |- TK (if ?b then _ else _) _ => destruct b
    | |- TK (DslPrimD.dsl_choice _) 0 => apply MokTickKitA.TK_choice
    | |- TK DslPrimD.dsl_u16 0 => apply MokTickKitA.TK_u16
    | |- TK DslPrimD.dsl_u32 0 => apply MokTickKitA.TK_u32
    | |- TK DslPrimD.dsl_flag 0 => apply MokTickKitA.TK_flag
    | |- TK DslPrimD.tget 0 => apply MokTickKitA.TK_tget
    | |- TK (DslPrimD.dsl_note _ _ _ _) 0 => apply MokTickKitA.TK_note
    | |- TK (DslPrimD.dsl_report _ _ _ _ _ _) 0 => apply MokTickKitA.TK_report
    | |- TK (DslPrimD.dsl_bounded _ _) 0 => apply MokTickKitA.TK_bounded
    | |- TK (stageD _ _) 0 => apply MokTickKitA.TK_stage
    | |- TK (hstore _ _ _ _) 0 => apply MokTickKitA.TK_hstore
    | |- TK (keepD _ _ _ _) 0 => apply (MokTickKitA.TK_keep RESV)
    | |- TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) 0 => apply (MokTickKitA.TK_hput RESV)
    | |- TK (hd_get _) 0 => unfold hd_get
    | |- TK (znote _ _ _) 0 => unfold znote
    | |- TK (zreport _ _ _ _ _) 0 => unfold zreport
    | |- TK (note_counters _ _ _) 0 => unfold note_counters
    | |- TK (note_msg _ _ _) 0 => unfold note_msg
    | |- TK (refuseD _ _) 0 => unfold refuseD; apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_liftP| intros []]
    end.

  Lemma TK_want_def : TK (want_def DMAL afreeD psa_so set_so_psa) 5.
  Proof.
    unfold want_def. apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_hget| |lia]. intros g.
    destruct g as [[slot e]|].
    { destruct (h_p e) as [[| | z ds| ]|]; cbv beta iota; (apply (MokTickKitA.TK_mono _ 0 5); [apply MokTickKitA.TK_ret'| lia]). }
    apply MokTickKitA.TK_bind_l; [apply (MokTickKitA.TK_zalloc RESV)| |lia]. intros ok.
    destruct (negb ok); [apply (MokTickKitA.TK_mono _ 0); [apply MokTickKitA.TK_ret'| lia]|].
    do 3 (apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_choice| |lia]; intros ?).
    cbv zeta.
    do 2 (apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_choice| |lia]; intros ?).
    apply MokTickKitA.TK_bind_r; [apply TK_init2|]. intros [os zr]. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note| intros u].
    destruct os as [ds|]; [| apply MokTickKitA.TK_ret'].
    destruct (zr_rc zr =? Z_OK); [| apply MokTickKitA.TK_ret'].
    apply MokTickKitA.TK_bind0; [apply (MokTickKitA.TK_hput RESV)| intros slot; apply MokTickKitA.TK_ret'].
  Qed.

  (** an arm: want_def (5), then tick-0 steps *)
  Ltac arm_tk := cbn [z_stepD_all];
    first [unfold op_def_prime | unfold op_def_push | unfold op_def_query | unfold op_def_reset];
    apply MokTickKitA.TK_bind_r; [apply TK_want_def| intros w];
    repeat first [ progress cbv zeta
                 | tk0
                 | lazymatch goal with |- context [match ?e with pair _ _ => _ end] => destruct e end
                 | lazymatch goal with |- TK (match ?w with Some _ => _ | None => _ end) _ => destruct w end ].

  Lemma TK_arm9 : TK (ZSTEP 9%N) 5.
  Proof. arm_tk. Qed.
  Lemma TK_arm10 : TK (ZSTEP 10%N) 5.
  Proof. arm_tk. Qed.
  Lemma TK_arm11 : TK (ZSTEP 11%N) 5.
  Proof. arm_tk. Qed.
  Lemma TK_arm13 : TK (ZSTEP 13%N) 5.
  Proof. arm_tk. Qed.

  Theorem TICK_T_9 : MokLogicA.TICK_T ZSTEP 9%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 9%N 5); [exact TK_arm9| lia]. Qed.
  Theorem TICK_T_10 : MokLogicA.TICK_T ZSTEP 10%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 10%N 5); [exact TK_arm10| lia]. Qed.
  Theorem TICK_T_11 : MokLogicA.TICK_T ZSTEP 11%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 11%N 5); [exact TK_arm11| lia]. Qed.
  Theorem TICK_T_13 : MokLogicA.TICK_T ZSTEP 13%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 13%N 5); [exact TK_arm13| lia]. Qed.

  (** arm 12: want_def 5, new_stream 0, deflateCopy at most 5 from any stream (MokDefLogA.deflateCopy_tick), the put 0 *)
  Lemma TK_copy : forall ds, TK (ZHooksD.zliftD (T:=zt) (H:=zobj) DMAL afreeD req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds)) 5.
  Proof.
    intros ds. apply (MokTickKitA.TK_zlift RESV); [lia|]. intros t sc cf a g E. cbv beta in E.
    destruct (MokDefLogA.deflateCopy_tick ds t sc cf a g E) as (k & Hk & H5). exists k. split; [exact Hk| lia].
  Qed.
  Lemma TK_arm12 : TK (ZSTEP 12%N) 10.
  Proof.
    cbn [z_stepD_all]. unfold op_def_copy.
    apply (MokTickKitA.TK_bind _ _ 5 5 10); [apply TK_want_def| intros w| lia| lia].
    destruct w as [[[[slot hn] z] ds]|]; [| apply (MokTickKitA.TK_mono _ 0); [apply MokTickKitA.TK_ret'| lia]].
    apply MokTickKitA.TK_bind_l; [apply (MokTickKitA.TK_zalloc RESV)| intros ok| lia].
    destruct (negb ok); [apply (MokTickKitA.TK_mono _ 0); [apply MokTickKitA.TK_ret'| lia]|].
    apply MokTickKitA.TK_bind_r; [apply TK_copy| intros [od rc0]]. cbv beta iota.
    repeat first [ progress cbv zeta
                 | tk0
                 | lazymatch goal with |- TK (match ?w with Some _ => _ | None => _ end) _ => destruct w end ].
  Qed.
  Theorem TICK_T_12 : MokLogicA.TICK_T ZSTEP 12%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 12%N 10); [exact TK_arm12| lia]. Qed.
End DefTick.
