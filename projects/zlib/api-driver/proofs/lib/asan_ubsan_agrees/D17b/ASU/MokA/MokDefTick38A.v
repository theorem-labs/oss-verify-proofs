                                                                                                                     
                                                                                                        
                                                                                                           
                                                                                                                       
                                                                                                             
                                             
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokTickKitA MokDefTickA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZHooksD ZArmsD ZArmsGen DslZlibD.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section DefTick38.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Notation TK := D17b.ASU.MokA.MokTickKitA.TK.
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation ZSTEP := (z_stepD_all DMAL afreeD psa_so set_so_psa).

                                                                                                               
  Ltac tk0 :=
    lazymatch goal with
    | |- TK (bindD _ _) 0 => apply D17b.ASU.MokA.MokTickKitA.TK_bind0; [| intros ?]
    | |- TK (DslPrimD.ret _) _ => apply (D17b.ASU.MokA.MokTickKitA.TK_mono _ 0); [apply D17b.ASU.MokA.MokTickKitA.TK_ret'| lia]
    | |- TK (if ?b then _ else _) _ => destruct b
    | |- TK (DslPrimD.dsl_choice _) 0 => apply D17b.ASU.MokA.MokTickKitA.TK_choice
    | |- TK DslPrimD.dsl_u16 0 => apply D17b.ASU.MokA.MokTickKitA.TK_u16
    | |- TK DslPrimD.dsl_u32 0 => apply D17b.ASU.MokA.MokTickKitA.TK_u32
    | |- TK DslPrimD.dsl_flag 0 => apply D17b.ASU.MokA.MokTickKitA.TK_flag
    | |- TK DslPrimD.tget 0 => apply D17b.ASU.MokA.MokTickKitA.TK_tget
    | |- TK (DslPrimD.tput _) 0 => apply D17b.ASU.MokA.MokTickKitA.TK_tput
    | |- TK (DslPrimD.dsl_note _ _ _ _) 0 => apply D17b.ASU.MokA.MokTickKitA.TK_note
    | |- TK (DslPrimD.dsl_report _ _ _ _ _ _) 0 => apply D17b.ASU.MokA.MokTickKitA.TK_report
    | |- TK (DslPrimD.dsl_bounded _ _) 0 => apply D17b.ASU.MokA.MokTickKitA.TK_bounded
    | |- TK (DslPrimD.dsl_take _ _) 0 => apply D17b.ASU.MokA.MokTickKitA.TK_take
    | |- TK (DslPrimD.dsl_zalloc _ _ _) 0 => apply (D17b.ASU.MokA.MokTickKitA.TK_zalloc RESV)
    | |- TK (DslPrimD.dsl_dup _ _ _ _) 0 => apply (D17b.ASU.MokA.MokTickKitA.TK_dup RESV)
    | |- TK (DslPrimD.dsl_cstr _ _ _) 0 => unfold DslPrimD.dsl_cstr
    | |- TK (stageD _ _) 0 => apply D17b.ASU.MokA.MokTickKitA.TK_stage
    | |- TK (hstore _ _ _ _) 0 => apply D17b.ASU.MokA.MokTickKitA.TK_hstore
    | |- TK (keepD _ _ _ _) 0 => apply (D17b.ASU.MokA.MokTickKitA.TK_keep RESV)
    | |- TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) 0 => apply (D17b.ASU.MokA.MokTickKitA.TK_hput RESV)
    | |- TK (hd_get _) 0 => unfold hd_get
    | |- TK (hd_new _) 0 => unfold hd_new
    | |- TK (znote _ _ _) 0 => unfold znote
    | |- TK (zreport _ _ _ _ _) 0 => unfold zreport
    | |- TK (note_counters _ _ _) 0 => unfold note_counters
    | |- TK (note_msg _ _ _) 0 => unfold note_msg
    | |- TK (refuseD _ _) 0 => unfold refuseD; apply D17b.ASU.MokA.MokTickKitA.TK_bind0; [apply D17b.ASU.MokA.MokTickKitA.TK_liftP| intros []]
    end.

  Ltac tk_rest :=
    repeat first [ progress cbv zeta
                 | tk0
                 | lazymatch goal with |- context [match ?e with pair _ _ => _ end] => destruct e end
                 | lazymatch goal with |- TK (match ?w with Some _ => _ | None => _ end) _ => destruct w end
                 | lazymatch goal with |- TK (match ?l with nil => _ | cons _ _ => _ end) _ => destruct l end ].

                                                                                                
  Lemma TK_arm3 : TK (ZSTEP 3%N) 5.
  Proof.
    cbn [z_stepD_all]. unfold op_def_new.
    do 5 (apply D17b.ASU.MokA.MokTickKitA.TK_bind_l; [apply D17b.ASU.MokA.MokTickKitA.TK_choice| intros ?| lia]).
    cbv zeta.
    apply D17b.ASU.MokA.MokTickKitA.TK_bind_l; [apply D17b.ASU.MokA.MokTickKitA.TK_flag| intros plain| lia].
    apply D17b.ASU.MokA.MokTickKitA.TK_bind_l; [apply (D17b.ASU.MokA.MokTickKitA.TK_zalloc RESV)| intros ok| lia].
    destruct (negb ok); [apply (D17b.ASU.MokA.MokTickKitA.TK_mono _ 0); [apply D17b.ASU.MokA.MokTickKitA.TK_ret'| lia]|].
    cbv zeta. destruct plain; cbv beta iota;
      (apply D17b.ASU.MokA.MokTickKitA.TK_bind_r; [apply (D17b.ASU.MokA.MokDefTickA.TK_init2 RESV)| intros [os zr]]); cbv beta iota; tk_rest.
  Qed.

                                                  
  Ltac arm_tk := cbn [z_stepD_all];
    first [unfold op_def_params | unfold op_def_tune | unfold op_def_setdict | unfold op_def_getdict | unfold op_def_header];
    apply D17b.ASU.MokA.MokTickKitA.TK_bind_r; [apply (D17b.ASU.MokA.MokDefTickA.TK_want_def RESV)| intros w]; tk_rest.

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

  Theorem TICK_T_3 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 3%N.
  Proof. apply (D17b.ASU.MokA.MokTickKitA.TICK_T_of_TK RESV 3%N 5); [exact TK_arm3| lia]. Qed.
  Theorem TICK_T_4 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 4%N.
  Proof. apply (D17b.ASU.MokA.MokTickKitA.TICK_T_of_TK RESV 4%N 5); [exact TK_arm4| lia]. Qed.
  Theorem TICK_T_5 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 5%N.
  Proof. apply (D17b.ASU.MokA.MokTickKitA.TICK_T_of_TK RESV 5%N 5); [exact TK_arm5| lia]. Qed.
  Theorem TICK_T_6 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 6%N.
  Proof. apply (D17b.ASU.MokA.MokTickKitA.TICK_T_of_TK RESV 6%N 5); [exact TK_arm6| lia]. Qed.
  Theorem TICK_T_7 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 7%N.
  Proof. apply (D17b.ASU.MokA.MokTickKitA.TICK_T_of_TK RESV 7%N 5); [exact TK_arm7| lia]. Qed.
  Theorem TICK_T_8 : D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP 8%N.
  Proof. apply (D17b.ASU.MokA.MokTickKitA.TICK_T_of_TK RESV 8%N 5); [exact TK_arm8| lia]. Qed.
End DefTick38.
