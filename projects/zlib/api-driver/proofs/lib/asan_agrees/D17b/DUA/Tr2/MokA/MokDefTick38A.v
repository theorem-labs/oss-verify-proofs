(*                      (MokTopA deflate arms, DEV): MokLogicA r6's TICK_T for the deflate arms 3-8 of the instance's
   z_stepD_all, through        's TK combinators (MokTickKitA) and MokDefTickA's TK_init2 / TK_want_def:
   - arm 3 (def_new): new_stream (tick 0), deflateInit2 through zliftD (at most 5: TK_init2), then the put;
   - arms 4-8 (params / tune / setdict / getdict / header): want_def (at most 5), then tick-0 steps: the library's pure
     calls, stores, notes, refusals, keepD, and arm 8's arena grants (zalloc / take / dup / cstr) and hd_new.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokTickKitA MokDefTickA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZHooksD ZArmsD ZArmsGen DslZlibD.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section DefTick38.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Notation TK := MokTickKitA.TK.
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation ZSTEP := (z_stepD_all DMAL afreeD psa_so set_so_psa).

  (** one step by the head symbol, at tick 0 (MokDefTickA's tk0, plus the arena grants and the header table) *)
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
    | |- TK (DslPrimD.tput _) 0 => apply MokTickKitA.TK_tput
    | |- TK (DslPrimD.dsl_note _ _ _ _) 0 => apply MokTickKitA.TK_note
    | |- TK (DslPrimD.dsl_report _ _ _ _ _ _) 0 => apply MokTickKitA.TK_report
    | |- TK (DslPrimD.dsl_bounded _ _) 0 => apply MokTickKitA.TK_bounded
    | |- TK (DslPrimD.dsl_take _ _) 0 => apply MokTickKitA.TK_take
    | |- TK (DslPrimD.dsl_zalloc _ _ _) 0 => apply (MokTickKitA.TK_zalloc RESV)
    | |- TK (DslPrimD.dsl_dup _ _ _ _) 0 => apply (MokTickKitA.TK_dup RESV)
    | |- TK (DslPrimD.dsl_cstr _ _ _) 0 => unfold DslPrimD.dsl_cstr
    | |- TK (stageD _ _) 0 => apply MokTickKitA.TK_stage
    | |- TK (hstore _ _ _ _) 0 => apply MokTickKitA.TK_hstore
    | |- TK (keepD _ _ _ _) 0 => apply (MokTickKitA.TK_keep RESV)
    | |- TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) 0 => apply (MokTickKitA.TK_hput RESV)
    | |- TK (hd_get _) 0 => unfold hd_get
    | |- TK (hd_new _) 0 => unfold hd_new
    | |- TK (znote _ _ _) 0 => unfold znote
    | |- TK (zreport _ _ _ _ _) 0 => unfold zreport
    | |- TK (note_counters _ _ _) 0 => unfold note_counters
    | |- TK (note_msg _ _ _) 0 => unfold note_msg
    | |- TK (refuseD _ _) 0 => unfold refuseD; apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_liftP| intros []]
    end.

  Ltac tk_rest :=
    repeat first [ progress cbv zeta
                 | tk0
                 | lazymatch goal with |- context [match ?e with pair _ _ => _ end] => destruct e end
                 | lazymatch goal with |- TK (match ?w with Some _ => _ | None => _ end) _ => destruct w end
                 | lazymatch goal with |- TK (match ?l with nil => _ | cons _ _ => _ end) _ => destruct l end ].

  (** arm 3: five choices and a flag (0), new_stream (0), deflateInit2 (5), then tick-0 steps *)
  Lemma TK_arm3 : TK (ZSTEP 3%N) 5.
  Proof.
    cbn [z_stepD_all]. unfold op_def_new.
    do 5 (apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_choice| intros ?| lia]).
    cbv zeta.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_flag| intros plain| lia].
    apply MokTickKitA.TK_bind_l; [apply (MokTickKitA.TK_zalloc RESV)| intros ok| lia].
    destruct (negb ok); [apply (MokTickKitA.TK_mono _ 0); [apply MokTickKitA.TK_ret'| lia]|].
    cbv zeta. destruct plain; cbv beta iota;
      (apply MokTickKitA.TK_bind_r; [apply (MokDefTickA.TK_init2 RESV)| intros [os zr]]); cbv beta iota; tk_rest.
  Qed.

  (** arms 4-8: want_def (5), then tick-0 steps *)
  Ltac arm_tk := cbn [z_stepD_all];
    first [unfold op_def_params | unfold op_def_tune | unfold op_def_setdict | unfold op_def_getdict | unfold op_def_header];
    apply MokTickKitA.TK_bind_r; [apply (MokDefTickA.TK_want_def RESV)| intros w]; tk_rest.

  Lemma TK_arm4 : TK (ZSTEP 4%N) 5.
  Proof. arm_tk. Qed.
  Lemma TK_arm5 : TK (ZSTEP 5%N) 5.
  Proof. arm_tk. Qed.
  Lemma TK_arm6 : TK (ZSTEP 6%N) 5.
  Proof. arm_tk. Qed.
  Lemma TK_arm7 : TK (ZSTEP 7%N) 5.
  Proof. arm_tk. Qed.
  Lemma TK_arm8 : TK (ZSTEP 8%N) 5.
  Proof. arm_tk. Qed.

  Theorem TICK_T_3 : MokLogicA.TICK_T ZSTEP 3%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 3%N 5); [exact TK_arm3| lia]. Qed.
  Theorem TICK_T_4 : MokLogicA.TICK_T ZSTEP 4%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 4%N 5); [exact TK_arm4| lia]. Qed.
  Theorem TICK_T_5 : MokLogicA.TICK_T ZSTEP 5%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 5%N 5); [exact TK_arm5| lia]. Qed.
  Theorem TICK_T_6 : MokLogicA.TICK_T ZSTEP 6%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 6%N 5); [exact TK_arm6| lia]. Qed.
  Theorem TICK_T_7 : MokLogicA.TICK_T ZSTEP 7%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 7%N 5); [exact TK_arm7| lia]. Qed.
  Theorem TICK_T_8 : MokLogicA.TICK_T ZSTEP 8%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK RESV 8%N 5); [exact TK_arm8| lia]. Qed.
End DefTick38.
