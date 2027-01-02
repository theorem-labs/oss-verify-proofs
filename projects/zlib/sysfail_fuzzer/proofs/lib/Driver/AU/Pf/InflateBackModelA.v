(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD ZHooksD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS DslZlibDSA DslZlibS ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InfBack ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamChoiceBindA A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackFormatsA InflateBackCallbackCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
Import -(notations) DslRun.
Import ListNotations.
Local Open Scope Z_scope.
Module Gen := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
Module Lines := InflateBackFormatsA.Lines.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallbackCellsA.
Local Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Abbreviation MDZ := (DS -> M PStateA (Z*DS)).
Local Abbreviation note := (DslZlibDS.znote psa_so set_so_psa).
Definition decoded (pre:bool) bytes ist (t:DslZlibS.zt) :=
 InfBack.inflateBack_m Gen.ib_in Gen.ib_out ist (DslZlibS.zt_win t) (negb pre) (if pre then bytes else []) (pre,bytes) C.out0
   (zlength bytes).
Definition notes wb n pre (res:@InfBack.ib_result Gen.ib_inst Gen.ib_outst) (end_result:zstrm*Z) : MDZ :=
 let '(_,endrc):=end_result in let out:=InfBack.ibr_outs res in
 bindD (note (Lines.ib_wb_line wb n (Z.b2z pre) (InfBack.ibr_rc res) endrc))
    (fun _=>bindD (note (Lines.ib_outn_line (Gen.ibo_total out) (Gen.ibo_calls out) (Gen.ibo_stopped out) (Gen.ibo_h out)))
      (fun _=>retD (if InfBack.ibr_rc res=?1 then 0 else 1))).
Section Arm.
Context {rc:RunConst.runConstT} (resv:list (Z*Z)).
Local Abbreviation lift := (ZHooksD.zliftD (T:=DslZlibS.zt) (H:=DslZlibS.zobj) (amallocD resv) afreeD req_fa G0).
Definition after wb pre bytes (r:option inflate_state*zstrm*Z) : MDZ :=
 let '(os,z1,rc0):=r in let failure:=bindD (note (Lines.ib_init_line wb rc0)) (fun _=>retD 1) in
 match os with
 | None=>failure
 | Some ist=>if negb (rc0=?Z_OK) then failure else
   bindD tget (fun t=>let res:=decoded pre bytes ist t in
   bindD (tput (DslZlibS.zt_set_win t (InfBack.ibr_win res))) (fun _=>
   bindD (lift (fun hk=>InfBack.inflateBackEnd_m hk (InfBack.ibr_s res) z1)) (notes wb (zlength bytes) pre res)))
 end.
Definition initialize wb pre bytes : MDZ := bindD (lift (fun hk=>InfBack.inflateBackInit_m hk zstrm0 wb false)) (after wb pre bytes).
Definition stage wb pre : MDZ := bindD (ZArmsD.stageD DslZlib.SC_IN DslZlib.K_ZBUF) (initialize wb pre).
Definition guarded wb pre (d:DS) := if negb (DslZlibS.zt_in_ok (d_t d) && DslZlibS.zt_win_ok (d_t d)) then retD 2 d else stage wb pre d.
Lemma reads sc (d:DS) (s:PStateA) :
 let first:=A_hsiteSA.choiceDA 8 d in let flags:=FlagModel.flagD (snd first) in
 dtD_step (DslZlibDSA.zlib_targetSA resv (ZArmsModelSA.ZSTEPSA resv sc) (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv)
   (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS) 24%N d s =
 guarded (8+Z.of_N (fst first)) (fst flags) (snd flags) s.
Proof.
 cbv zeta;match goal with |- _ = ?rhs => change (Gen.op_inf_back (amallocD resv) afreeD psa_so set_so_psa d s=rhs) end.
 unfold Gen.op_inf_back;unfold bindD,mbind at 1;rewrite StreamChoiceBindA.choice_run.
 destruct (A_hsiteSA.choiceDA 8 d) as [w d1] eqn:first.
 cbn [mret ITree.ebind ITree.bind fst snd]. unfold bindD,mbind at 1;rewrite FlagModel.dsl_flag_run.
 destruct (FlagModel.flagD d1) as [pre d2] eqn:flags. cbn [mret ITree.ebind ITree.bind fst snd].
 cbn [tget pureD mbind mret ITree.ebind ITree.bind fst snd]. unfold guarded. destruct (negb (DslZlibS.zt_in_ok (d_t d2) && DslZlibS.zt_win_ok (d_t d2)));[reflexivity|].
 unfold stage,initialize,after,decoded,notes.
 destruct pre;reflexivity.
Qed.
End Arm.
