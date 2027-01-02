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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP AddrPS GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcSkipS.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition eof_after (g1 : gzst) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  ZIface.sret (0, gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1) 0 g1)).

Section UngetcSkipS2.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_S GZERROR_STACK_S : Z.

  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                   prelro0S).

   
  Definition eof_msg_pre (LB LBL : list block) (sp tp : word) (m : mem) (d : DS) (p : Z) (g : gzst) : Prop :=
    GzOpenS.cstr DPSImg.psegsS str_out m AddrPS.a_gzungetc_2 GzReadM.msg_unexpected_eof
    /\ 0 < AddrPS.a_gzungetc_2 /\ Z.of_nat (length GzReadM.msg_unexpected_eof) <= 40
    /\ exists slack : list byte,
         GzOpenS.msg_slack DPSImg.psegsS m AddrPS.a_gzungetc_2 GzReadM.msg_unexpected_eof slack
         /\ GzOpenS.kept_ro DPSImg.psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp AddrPS.a_gzungetc_2
              (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x (Lof d LBL) p g AddrPS.a_gzungetc_2
              (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1 + Z.of_nat (length slack))
         /\ AddrPS.a_gzungetc_2 + Z.of_nat (length GzReadM.msg_unexpected_eof) + 1 + Z.of_nat (length slack)
            <= 2 ^ 47.

  

  Definition skip_eofmsg_turn_stmt : Prop :=
    forall (f n' : nat) (q lo B p : Z) (tp : word) (LB LBL : list block) (ra0 sv0 sv1 sv2 : word) (m0 : mem) (d0 : DS)
      (g0 : gzst) (st0 : PState) (ra : word) (fc0 : bv 32)
      (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32) (g : gzst)
      (gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
      (K : (Z * gzst) * DS -> PState -> machine_state -> Prop),
     
    cpre (Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) (6 + GzReadPW2.GZFETCH_TICKS_W) m0 st0 d0 LB LBL ra
      (Z_to_bv 64 (q - 32)) tp fc0 lo B ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m0 (Lof d0 LBL) p g0 ->
    GzStateP.gz_in_heap (Lof d0 LBL) g0 (LB ++ LBL) ->
    0 <= q < 2 ^ 64 -> p + 248 <= lo -> bv_unsigned s1 = p ->
     
    GzUngetcSkipS.cur SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
      q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 f (S n') st d m LBL1 fc g ->
    gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 -> gz_how g = GZIP -> gz_err g = ZIface.Z_OK ->
    eof_msg_pre LB LBL1 (Z_to_bv 64 (q - 32)) tp m d p g ->
     
    (forall (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (g'' : gzst)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
       GzUngetcSkipS.skip_core SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 st' d' m' LBL' fc' g'' ->
       DState.d_alloc_n d' <= DState.d_alloc_n d0 + 6 ->
       gz_have g'' = 0 -> gz_eof g'' <> 0 -> gz_avail_in g'' = 0 ->
       evt DPSImg.psegsS
         (K ((0, gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g'') (gz_next g'') (gz_pos g'') 0 g'')), d') st')
         (MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3'
                  a4' a5' a6' a7' (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) fc' None m' (seg_rom DPSImg.psegsS))) ->
    implM DPSImg.psegsS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                      (fun g1 => eof_after g1)) d) st K
      (MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 s1 (Z_to_bv 64 (-5))
               (Z_to_bv 64 AddrPS.a_gzungetc_2) a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom DPSImg.psegsS)).
End UngetcSkipS2.



Lemma skip_loop_eofmsg_form : forall (f n' : nat) (g : gzst) (d : DS) (st : PState)
    (K : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 -> gz_how g = GZIP -> gz_err g = ZIface.Z_OK ->
  implM DPSImg.psegsS
    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
       (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                    (fun g1 => eof_after g1)) d) st K ms ->
  implM DPSImg.psegsS
    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
       (fun hk => GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h)
                    (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk
                    (S n') f g) d) st K ms.
Proof.
  intros f n' g d st K ms HV HE HA HW HR H.
  assert (E1 : negb (gz_have g =? 0) = false) by (rewrite HV; reflexivity).
  assert (E2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
  { rewrite HA. destruct (gz_eof g =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction | reflexivity]. }
  assert (E3 : (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK) = true) by (rewrite HW, HR, !Z.eqb_refl; reflexivity).
  cbn [GzReadM.gz_skip_loop]. rewrite E1, E2, E3. exact H.
Qed.
