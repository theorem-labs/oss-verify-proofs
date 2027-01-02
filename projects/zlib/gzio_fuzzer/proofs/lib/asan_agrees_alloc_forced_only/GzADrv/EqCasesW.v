(* SPDX-License-Identifier: MIT *)
(** * GzADrv.EqCasesW — the harness's case statements and gzclose at lps's may-fail relation from the forced ones


    Every case of the harness's switch runs [run_op_p] on its decoded operation, and gzclose runs [gzclose]; neither
    issues an open or an unlinkat node (GzM/MPres' [P_run_op_p] / [P_gzclose] at GzADrv/NoOUG's [noOUM], with the
    zlib models' init / end from GzADrv/NoOUD).  So HarnessCloseAW's [implMA_agree] moves each from GzObsA's
    [gnstepA] to GzObsAW's [gnstepAW]:
    - [case_stmtA_W]: HarnessDefsP's [case_stmtA] at E0's instance, from gnstepA to gnstepAW (GzAT/GzCasesInstAL gives the gnstepA side);
    - [gzclose_stmtAr_W]: GzCloseContractsA's [gzclose_stmtAr] likewise. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface RT_rep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzClose Gz.GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarnessP GzM.MPres.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzA.ImplMA GzA.GzContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInst.GzObsA GzAInst.GzObsAW GzAInst.GzEnvA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require GzStackA GzZrdA GzZriA GzFkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAS.GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAH.HarnessA GzAH.HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInstP.HarnessCloseAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzADrv.NoOUG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzADrv.NoOUI GzADrv.NoOUD GzADrv.NoOUR.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzEq Require GzEqStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require GzModels GzHaltsRows.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzLB Require LBStub.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzD Require DrvGzDefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree.Exc.
Open Scope Z_scope.

Module EqCasesW.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst.GzModels.
Module LBStub := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzLB.LBStub.
Module GzVsOf := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzVsOf.
Module F_fpglue := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P.F_fpglue.
Module GzHaltsRows := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst.GzHaltsRows.
Module DrvGzDefs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzD.DrvGzDefs.

Section W.
Context {CE__ : Ceiling}.
Local Notation ISof := LBStub.ISs.
Local Notation i_init2_of := LBStub.i_init2_s.
Local Notation i_inflate_of := LBStub.i_inflate_s.
Local Notation i_reset_of := LBStub.i_reset_s.
Local Notation i_end_of := LBStub.i_end_s.
Local Notation vsnprintf := (GzVsOf.gvs_of F_fpglue.FPP_gz).
Local Notation gfuel := GzHaltsRows.gz_fuel.
Local Notation out := DrvGzDefs.emit_out.
Local Notation popsE := (@GzEqStmt.pops CE__ ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hops := (hzops out).

(** The case statements' operation and gzclose issue no open / unlinkat node at E0's instance. *)
Local Ltac dis_hd t := lazymatch t with ?f _ => dis_hd f | _ => t end.
Local Ltac dis_all := first [ apply noOUM_bind; assumption | apply noOUM_ret | apply noOUM_unr
                        | apply GzADrv.NoOUI.noOUM_g_malloc | apply GzADrv.NoOUI.noOUM_g_free | apply GzADrv.NoOUI.noOUM_g_fresh
                        | apply GzADrv.NoOUI.noOUM_g_sys_write | apply GzADrv.NoOUI.noOUM_g_sys_read | apply GzADrv.NoOUI.noOUM_g_sys_lseek
                        | apply GzADrv.NoOUI.noOUM_g_sys_close | apply GzADrv.NoOUI.noOUM_g_vla_open | apply GzADrv.NoOUI.noOUM_g_vla_close
                        | apply NoOUD.noOUM_gm_d_init2 | apply NoOUD.noOUM_gm_d_end | exact NoOUD.noOUM_gm_i_init2
                        | apply NoOUD.noOUM_gm_i_end
                        ].
(** each head goes
    straight to its noOUM lemma; [dis_all] is the fallback (`apply ...noOUM_gm_d_end` failing on [i_end_of]
    cost about 50 s a goal). *)
Local Ltac dis := intros; cbn [gret gbind gunr gmalloc gfree gfresh gsys_write gsys_read gsys_lseek gsys_close
                               gsys_fcntl gd_init2 gd_end gi_init2 gi_end h_stdout h_vla_open h_vla_close gzops hzops];
  lazymatch goal with
  | |- @noOUM _ _ ?m =>
    let h := dis_hd m in
    lazymatch h with
    | @g_malloc => first [ apply GzADrv.NoOUI.noOUM_g_malloc | dis_all ]
    | @g_free => first [ apply GzADrv.NoOUI.noOUM_g_free | dis_all ]
    | @g_fresh => first [ apply GzADrv.NoOUI.noOUM_g_fresh | dis_all ]
    | @g_sys_write => first [ apply GzADrv.NoOUI.noOUM_g_sys_write | dis_all ]
    | @g_sys_read => first [ apply GzADrv.NoOUI.noOUM_g_sys_read | dis_all ]
    | @g_sys_lseek => first [ apply GzADrv.NoOUI.noOUM_g_sys_lseek | dis_all ]
    | @g_sys_close => first [ apply GzADrv.NoOUI.noOUM_g_sys_close | dis_all ]
    | @g_vla_open => first [ apply GzADrv.NoOUI.noOUM_g_vla_open | dis_all ]
    | @g_vla_close => first [ apply GzADrv.NoOUI.noOUM_g_vla_close | dis_all ]
    | @gm_d_init2 => first [ apply NoOUD.noOUM_gm_d_init2 | dis_all ]
    | @gm_d_end => first [ apply NoOUD.noOUM_gm_d_end | dis_all ]
    | @LBStub.i_init2_s => first [ exact NoOUD.noOUM_gm_i_init2 | dis_all ]
    | @LBStub.i_end_s => first [ apply NoOUD.noOUM_gm_i_end | dis_all ]
    | _ => dis_all
    end
  | _ => dis_all
  end.

Lemma noOU_run_op_W : forall f o, noOUM (run_op_p popsE hops gfuel f o).
Proof.
  intros f o. unfold GzEqStmt.pops.
  match goal with |- @noOUM _ ?A ?m => change ((fun B (x : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M GSt B) =>
                                                  @noOUM GSt B x) A m) end.
  eapply (@P_run_op_p (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M GSt) gptr GDS (ISof gptr)); cbv beta.
  all: dis.
Qed.

(** The instance's stream relations, footprints, credit table and handle potential stay as the caller's. *)
Variables (zrd : bool -> (word -> option byte) -> Z -> GDS -> Prop) (zri : (word -> option byte) -> Z -> ISof gptr -> Prop).
Variables (d_tin d_tout : GDS -> Z) (i_tin i_tout : ISof gptr -> Z).
Variables (dblocks : GDS -> list (gptr * Z)) (iblocks : ISof gptr -> list (gptr * Z)).
Variable cr_of : gz_fn -> Z.
Variable hpot : option (gzst gptr GDS (ISof gptr)) -> Z.

(** A case statement at E0's instance moves from gnstepA to gnstepAW. *)
Lemma case_stmtA_W : forall cs,
  case_stmtA popsE hops gfuel gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA gframeA gclientA clA_live
    clA_frames cl_pushA RTA gnstepA cr_of hpot cs ->
  case_stmtA popsE hops gfuel gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA gframeA gclientA clA_live
    clA_frames cl_pushA RTA gnstepAW cr_of hpot cs.
Proof.
  intros cs H. unfold case_stmtA in *.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf Hk Hb HW Hfc Hcr Hfdo Hms HA.
  exact (GzAInstP.HarnessCloseAW.implMA_agree _ gnstepA gnstepAW _ GzADrv.NoOUR.gnstepA_AW_agree _ s _ _ (noOU_run_op_W r _ s)
           (H k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
              s9v t3 t4 t5 t6 F fc PMc cf Hk Hb HW Hfc Hcr Hfdo Hms HA)).
Qed.

(** CASES at gnstepAW from CASES at gnstepA (GzAT/GzCasesInstAL gives the latter). *)
Lemma cases_W :
  (forall cs, 0 <= cs < 26 ->
     case_stmtA popsE hops gfuel gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA gframeA gclientA
       clA_live clA_frames cl_pushA RTA gnstepA cr_of hpot cs) ->
  forall cs, 0 <= cs < 26 ->
    case_stmtA popsE hops gfuel gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA gframeA gclientA
      clA_live clA_frames cl_pushA RTA gnstepAW cr_of hpot cs.
Proof. intros H cs Hcs. exact (case_stmtA_W cs (H cs Hcs)). Qed.

(** gzclose issues no open / unlinkat node at E0's instance. *)
Lemma noOU_gzclose_W : forall f, noOUM (gzclose popsE gfuel f).
Proof.
  intros f. unfold GzEqStmt.pops.
  match goal with |- @noOUM _ ?A ?m => change ((fun B (x : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M GSt B) =>
                                                  @noOUM GSt B x) A m) end.
  eapply (@P_gzclose (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M GSt) gptr GDS (ISof gptr)); cbv beta.
  all: dis.
Qed.

(** gzclose's statement at E0's instance moves from gnstepA to gnstepAW. *)
Lemma gzclose_stmtAr_W : forall (pc_of stack_of : gz_fn -> Z) (rd_eof wr_ok : GSt -> Z -> Prop)
    (fk_of : gz_fn -> nat) (lv_of : gz_fn -> nat) (crC crK : Z) (crphi : GDS -> Z) (crPHI0 : Z),
  gzclose_stmtAr popsE gfuel pc_of stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA gframeA
    clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_of cr_of lv_of crC crK crphi crPHI0 ->
  gzclose_stmtAr popsE gfuel pc_of stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA gframeA
    clA_live clA_frames rd_eof wr_ok RTA gnstepAW fk_of cr_of lv_of crC crK crphi crPHI0.
Proof.
  intros pc_of stack_of rd_eof wr_ok fk_of lv_of crC crK crphi crPHI0 H.
  unfold gzclose_stmtAr, GzA.GzContractsA.call_contract_Ar in H |- *.
  intros f file H1 H2 H3. specialize (H f file H1 H2 H3).
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Σ PMc cf.
  specialize (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c
                s lo Σ PMc cf).
  repeat match goal with
         | |- ImplMA.implMA _ _ gnstepAW _ _ _ _ _ => fail 1
         | |- _ -> _ => let Y := fresh "Y" in intro Y; specialize (H Y)
         end.
  exact (GzAInstP.HarnessCloseAW.implMA_agree _ gnstepA gnstepAW _ GzADrv.NoOUR.gnstepA_AW_agree _ s _ _ (noOU_gzclose_W f s) H).
Qed.

End W.
End EqCasesW.
