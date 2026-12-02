(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFacts12R ZArmsRS ZLiftSRT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzOIPre GzReadLogRQ StrError GzErrorS GzReadM GzReadFuel
     GzRdOpsM GzGetsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdArmsS GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen ZArmsGenS.
Open Scope Z_scope.

 
Lemma gz_of_OI : forall (a : option (N * handle DslZlibS.zobj)) slot n g,
  GzRdArmsS.gz_of a = Some (slot, n, g) -> match a with Some (_, e) => GzOIPre.oiE e | None => True end ->
  OIdef.OI_D (DslZlibS.ZO_gz g).
Proof.
  intros [[s e]|] slot n g Hg Hoi; [| discriminate Hg].
  unfold GzRdArmsS.gz_of in Hg. destruct (h_p e) as [o|] eqn:He; [| discriminate Hg].
  destruct o; try discriminate Hg. injection Hg as _ _ Hgg. rewrite <- Hgg. exact (GzOIPre.OI_D_of_oiE e _ He Hoi).
Qed.

 
Ltac rd_oi :=
  idtac;
  lazymatch goal with
  | He : h_p ?e = Some (DslZlibS.ZO_gz ?g) |- OIdef.OI_D (DslZlibS.ZO_gz ?g) => apply (GzOIPre.OI_D_of_oiE e g He); assumption
  | Hg : GzRdArmsS.gz_of ?a = Some (_, _, ?g) |- OIdef.OI_D (DslZlibS.ZO_gz ?g) => eapply gz_of_OI; [exact Hg| assumption]
  end.
Ltac rd_reqs :=
  idtac;
  lazymatch goal with
  | |- context [GzReadM.gzread_m] => refine (GzReadLogRQ.gzread_reqs _ _ _ _ _ _ _); rd_oi
  | |- context [GzRdOpsM.gzfread_m] => refine (GzReadLogRQ.gzfread_reqs _ _ _ _ _ _ _ _); rd_oi
  | |- context [GzRdOpsM.gzgetc_macro_m] => refine (GzReadLogRQ.gzgetc_macro_reqs _ _ _ _ _ _); rd_oi
  | |- context [GzRdOpsM.gzgetc_m] => refine (GzReadLogRQ.gzgetc_reqs _ _ _ _ _ _); rd_oi
  | |- context [GzRdOpsM.gzungetc_m] => refine (GzReadLogRQ.gzungetc_reqs _ _ _ _ _ _); rd_oi
  | |- context [GzGetsM.gzgets_m] => refine (GzReadLogRQ.gzgets_reqs _ _ _ _ _ _); rd_oi
  end.

Section ArmGzRdRS.
   
  Variable op_gz_printf : DslMonad.MD PState bptr zt zobj Z.
  Variable sc_io_addr : Z.
   
  Hypothesis HKgzP : forall g, RSDP (zkillD_gzP g) (zkillD_gzP g).

   
  Lemma keepD_RP kind p : RSDP (ZArmsD.keepD raw_malloc raw_free kind p) (ZArmsD.keepD raw_malloc raw_free kind p).
  Proof using HKgzP.
    unfold RSDP. eapply ZArmsFacts12R.keepD_R;
      first [exact sub1| exact same1| exact io1| exact RXP_get| exact RXP_set| exact RXP_perm| exact CL_P
            | exact malloc_pairC| exact free_pair| exact HKgzP].
  Qed.

   
  Local Ltac rd_atom :=
    idtac;
    lazymatch goal with
    | |- RSimD.RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) (ZArmsGen.hstore _ _ _ _) _ => unfold ZArmsGen.hstore; gropen
    | |- RSimD.RSDat _ _ _ _ _ ?E ?w (ZArmsD.keepD _ _ _ _) (ZArmsD.keepD _ _ _ _) _ => exact (keepD_RP _ _ E w)
    | |- RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; rd_atom
    | |- RSimD.RSDat _ _ _ _ _ ?E ?w (ZHooksS.zliftS _ _ _ _) (ZHooksS.zliftS _ _ _ _) _ =>
        refine (ZLiftSRT.zliftS_RPT _ _ _ E w); rd_reqs
    | |- _ => gratom_prim
    end.
  Local Ltac rd_chain :=
    cbv beta iota zeta;
    lazymatch goal with
    | |- RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ => eapply RSimD.RSDat_bind_eq; [rd_chain| intros ? ?; rd_chain]
    | |- RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ => eapply RSimD.RSDat_bind_eq; [rd_chain| intros ? ?; rd_chain]
    | |- RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; rd_chain
    | |- RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; rd_chain
    | |- _ => rd_atom
    end.
   
  Local Ltac rd_ctx :=
    pose proof RSimD.Lz_req as HLz; pose proof sub1 as Hsub1; pose proof same1 as Hsame1; pose proof io1 as Hio1;
    pose proof RXP_get as HXget; pose proof RXP_set as HXset; pose proof RXP_perm as HXperm; pose proof CL_P as CLP;
    pose proof malloc_pairC as HMc; pose proof free_pair as HFp.
   
  Local Ltac rd_scan HO :=
    cbv beta; rd_ctx;
    eapply RSimD.RSDat_bind;
    [ eapply RSimD.dsl_hget_Rk with (P := GzOIPre.oiE) (k := 0) (LROOM := LROOMP);
        [exact (GzOIPre.oiE_OKH _ HO)| exact GzOIPre.oiE_empty| exact I]
    | intros ?w ?a ?a' (<- & _ & ?Hoi); rd_chain ].

  Theorem armRS_39 : ZArmsRS.armRS op_gz_printf sc_io_addr 39.
  Proof using HKgzP.
    unfold ZArmsRS.armRS, RSDPo. intros E w HO.
    change (ZArmsGenS.z_stepS_allP op_gz_printf sc_io_addr 39%N)
      with (@GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps).
    unfold GzReadArmS.op_gz_read. rd_scan HO.
  Qed.

  Theorem armRS_40 : ZArmsRS.armRS op_gz_printf sc_io_addr 40.
  Proof using.
    unfold ZArmsRS.armRS, RSDPo. intros E w HO.
    change (ZArmsGenS.z_stepS_allP op_gz_printf sc_io_addr 40%N)
      with (@GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
              (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
              (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
    unfold GzRdArmsS.op_gz_fread. rd_scan HO.
  Qed.

  Theorem armRS_41 : ZArmsRS.armRS op_gz_printf sc_io_addr 41.
  Proof using.
    unfold ZArmsRS.armRS, RSDPo. intros E w HO.
    change (ZArmsGenS.z_stepS_allP op_gz_printf sc_io_addr 41%N)
      with (@GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
              (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
              (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
    unfold GzRdArmsS.op_gz_getc. rd_scan HO.
  Qed.

  Theorem armRS_42 : ZArmsRS.armRS op_gz_printf sc_io_addr 42.
  Proof using.
    unfold ZArmsRS.armRS, RSDPo. intros E w HO.
    change (ZArmsGenS.z_stepS_allP op_gz_printf sc_io_addr 42%N)
      with (@GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
              (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
              (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
    unfold GzRdArmsS.op_gz_ungetc. rd_scan HO.
  Qed.

  Theorem armRS_43 : ZArmsRS.armRS op_gz_printf sc_io_addr 43.
  Proof using.
    unfold ZArmsRS.armRS, RSDPo. intros E w HO.
    change (ZArmsGenS.z_stepS_allP op_gz_printf sc_io_addr 43%N)
      with (@GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps).
    unfold GzGetsArmS.op_gz_gets. rd_scan HO.
  Qed.
End ArmGzRdRS.
