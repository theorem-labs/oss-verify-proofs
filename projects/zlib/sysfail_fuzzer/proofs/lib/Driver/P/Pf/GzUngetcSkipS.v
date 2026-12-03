(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst
  InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzReadRunL GzBoundS GzReadSkipNx GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP AddrPS GzLoopAccP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).



Definition skip_after (f n' : nat) (hk : ZHooksS.gzhooks ZHooksS.zgS) (r : Z * gzst)
    : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(rc, g1) := r in
  if (rc =? -1) && (gz_have g1 =? 0) then ZIface.sret (-1, g1)
  else if gz_skip g1 =? 0 then ZIface.sret (0, g1)
  else GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
         (@GzReadFuel.rd_decomp StrError.strerror_m f) hk n' f g1.

Section UngetcSkipS.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_S GZERROR_STACK_S : Z.

  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                   prelro0S).

   
  Definition skip_hinv (g : gzst) (d : DS) : Prop :=
    GzUngetcInvP.INV g /\ GzBoundS.gz_bndU g /\ GzReadPW2.rd_f2s g d.

   
  Definition skip_post (q : Z) (tp : word) (LB LBL : list block) (lo B p : Z) (ra0 sv0 sv1 sv2 : word) (m0 : mem)
      (d0 : DS) (g0 : gzst) (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (g' : gzst) : Prop :=
    GzLoopAccP.acc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
      (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m0 d0 g0 st' d' m' LBL' fc' g'
    /\ GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m' (Lof d' LBL') p g'
    /\ GzStateP.gz_in_heap (Lof d' LBL') g' (LB ++ LBL')
    /\ GzUngetcInvP.INV g' /\ GzBoundS.gz_lowU g' /\ gz_pos g' + gz_skip g' = gz_pos g0 + gz_skip g0
    /\ GzReadPW2.rd_f2s g' d'
    /\ rw_cells DPSImg.psegsS m' (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0]
    /\ DState.d_alloc_n d' <= DState.d_alloc_n d0 + 6.

   
  Definition skip_core (q : Z) (tp : word) (LB LBL : list block) (lo B p : Z) (ra0 sv0 sv1 sv2 : word) (m0 : mem)
      (d0 : DS) (g0 : gzst) (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32) (g : gzst) : Prop :=
    GzLoopAccP.acc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
      (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m0 d0 g0 st d m LBL1 fc g
    /\ GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m (Lof d LBL1) p g
    /\ GzStateP.gz_in_heap (Lof d LBL1) g (LB ++ LBL1)
    /\ GzUngetcInvP.INV g /\ GzBoundS.gz_lowU g /\ gz_pos g + gz_skip g = gz_pos g0 + gz_skip g0
    /\ gz_pos g + gz_skip g <= GzBoundS.GZ_BND
    /\ GzReadPW2.rd_f2s g d
    /\ rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0]
    /\ mem_inv DPSImg.psegsS m.

   
  Definition cur (q : Z) (tp : word) (LB LBL : list block) (lo B p : Z) (ra0 sv0 sv1 sv2 : word) (m0 : mem)
      (d0 : DS) (g0 : gzst) (f n : nat) (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32) (g : gzst)
      : Prop :=
    skip_core q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 st d m LBL1 fc g
    /\ DState.d_alloc_n d + GzReadRunL.gz_psiL g <= DState.d_alloc_n d0 + 6
    /\ 0 < gz_skip g
    /\ (exists L, GzReadSkipNx.skip_nx f n g (GzRunFacts.gs_app (ZHooksS.gs0 d) L)).

   
  Definition fetch_post (q : Z) (tp : word) (LB LBL : list block) (lo B p : Z) (ra0 sv0 sv1 sv2 : word) (m0 : mem)
      (d0 : DS) (g0 : gzst) (f n' : nat) (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32)
      (rc : Z) (g1 : gzst) : Prop :=
    skip_core q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 st2 d2 m2 LBL2 fc2 g1
    /\ (rc = 0 \/ rc = -1)
    /\ DState.d_alloc_n d2 <= DState.d_alloc_n d0 + 6
    /\ (~ (rc = -1 /\ gz_have g1 = 0) ->
          DState.d_alloc_n d2 + GzReadRunL.gz_psiL g1 <= DState.d_alloc_n d0 + 6
          /\ (gz_skip g1 <> 0 -> exists L, GzReadSkipNx.skip_nx f n' g1 (GzRunFacts.gs_app (ZHooksS.gs0 d2) L))).

  

  Definition skip_fetch_turn_stmt : Prop :=
    forall (f n' : nat) (q lo B p : Z) (tp : word) (LB LBL : list block) (ra0 sv0 sv1 sv2 : word) (m0 : mem) (d0 : DS)
      (g0 : gzst) (st0 : PState) (ra : word) (fc0 : bv 32)
      (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32) (g : gzst)
      (gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
      (K : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    (GzReadM.GZ_RD_FUEL <= f)%nat ->
     
    cpre (Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) (6 + GzReadPW2.GZFETCH_TICKS_W) m0 st0 d0 LB LBL ra
      (Z_to_bv 64 (q - 32)) tp fc0 lo B ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m0 (Lof d0 LBL) p g0 ->
    GzStateP.gz_in_heap (Lof d0 LBL) g0 (LB ++ LBL) ->
    0 <= q < 2 ^ 64 -> p + 248 <= lo -> bv_unsigned s1 = p ->
     
    cur q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 f (S n') st d m LBL1 fc g ->
    gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
     
    (forall (rc : Z) (g1 : gzst) (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32)
            (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
       fetch_post q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 f n' st2 d2 m2 LBL2 fc2 rc g1 ->
       implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => skip_after f n' hk (rc, g1)) d2)
         st2 K
         (MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 244)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rc)
                  a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrPS.f_gzungetc + 244)) fc2 None m2 (seg_rom DPSImg.psegsS))) ->
    implM DPSImg.psegsS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind
                      (GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h)
                         (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f g)
                      (fun r => skip_after f n' hk r)) d) st K
      (MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 244)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 s1 a1 a2 a3 a4 a5 a6
               a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gz_fetch) fc None m (seg_rom DPSImg.psegsS)).
End UngetcSkipS.

 
Lemma skip_loop_fetch_form : forall (f n' : nat) (g : gzst) (d : DS) (st : PState)
    (K : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
  implM DPSImg.psegsS
    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
       (fun hk => ZIface.sbind
                    (GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h)
                       (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f g)
                    (fun r => skip_after f n' hk r)) d) st K ms ->
  implM DPSImg.psegsS
    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
       (fun hk => GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h)
                    (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk
                    (S n') f g) d) st K ms.
Proof.
  intros f n' g d st K ms HV NE H.
  assert (E1 : negb (gz_have g =? 0) = false) by (rewrite HV; reflexivity).
  assert (E2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = false).
  { destruct (gz_eof g =? 0) eqn:X; [reflexivity|]. destruct (gz_avail_in g =? 0) eqn:Y; [|reflexivity].
    exfalso. apply NE. split; [apply Z.eqb_neq; exact X | apply Z.eqb_eq; exact Y]. }
  cbn [GzReadM.gz_skip_loop]. rewrite E1, E2. exact H.
Qed.
