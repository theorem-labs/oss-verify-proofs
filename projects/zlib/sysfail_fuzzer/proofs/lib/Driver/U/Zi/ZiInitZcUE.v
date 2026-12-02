(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_iface.                                                                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SymUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.                                                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiInitCellU H_reset2U H_ir2RunU H_uwrunU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiResetU ZiUpdU ZiInitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U2Kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_zmisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHkStmtIU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookUE ZcHkStmtIUE.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.                                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeqApi.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.                     
                                                                                                            
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

                                                                                                               
Lemma zc_bytes_eq_unsigned : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in E; try discriminate E; [reflexivity|].
  injection E as E1 E2. f_equal; [apply bv_eq; exact E1| exact (IH _ E2)].
Qed.

Lemma zc_ro_C8 : forall (m : mem) a v, ArmStmtSU.prelro_cells0 m ->
  option_map (map bv_unsigned) (image_bytes psegsUS a 8) = Some (map bv_unsigned (le8 v)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO <= a -> a + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI -> ro_cells psegsUS m a [C8 v].
Proof.
  intros m a v U I L H. destruct (image_bytes psegsUS a 8) as [bs|] eqn:E; cbn in I; [|discriminate I].
  injection I as I. assert (E' : image_bytes psegsUS a 8 = Some (le8 v)) by (rewrite E; f_equal; apply zc_bytes_eq_unsigned; exact I).
  pose proof (U_zmisc.ro_CB_pristine m a 8 (le8 v) U E' L H) as (_ & B).
  split; [cbn; tauto|]. cbn [cells_bytes cbytes] in B |- *. exact B.
Qed.

                                                               
Lemma zc_C4_eqm : forall (m : mem) A (w w' : word), bv_unsigned w mod 2^32 = bv_unsigned w' mod 2^32 ->
  rw_cells psegsUS m A [C4 w] -> rw_cells psegsUS m A [C4 w'].
Proof.
  intros m A w w' E H. eapply rw_cells_recast; [exact H| cbn; tauto| |reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le4.
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned w) 32) by (cbn; lia).
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned w') 32) by (cbn; lia). rewrite E. reflexivity.
Qed.

                                                                                                          
Lemma zc_split : forall (m : mem) pv nin (j1 j2 : list byte),
  rw_cells psegsUS m pv [C8 nin; C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j2] ->
  rw_cells psegsUS m pv [C8 nin] /\ rw_cells psegsUS m (pv + 8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl j1 0 4)] /\ (exists v, rw_cells psegsUS m (pv + 16) [C8 v])
  /\ (exists v, rw_cells psegsUS m (pv + 24) [C8 v]) /\ (exists v, rw_cells psegsUS m (pv + 32) [C4 v])
  /\ rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl j1 24 4)] /\ (exists v, rw_cells psegsUS m (pv + 40) [C8 v])
  /\ (exists v, rw_cells psegsUS m (pv + 48) [C8 v]) /\ (exists v, rw_cells psegsUS m (pv + 56) [C8 v])
  /\ rw_cells psegsUS m (pv + 64) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (pv + 72) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (pv + 80) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl j2 0 4)]
  /\ rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl j2 4 4)] /\ (exists v, rw_cells psegsUS m (pv + 96) [C8 v])
  /\ (exists v, rw_cells psegsUS m (pv + 104) [C8 v]).
Proof.
  intros m pv nin j1 j2 H.
  rewrite !rw_cells_cons2 in H. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  destruct H as (H0 & H8 & HJ1 & HZA & HZF & HOP & HJ2).
  repeat match goal with
  | H : context [Z.of_nat ?n] |- _ => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in H
  end.
  repeat match goal with
  | H : rw_cells _ _ (?a + ?x + ?y) _ |- _ =>
      is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y) in replace (a + x + y) with (a + v) in H by lia
  end.
  assert (L1 : length j1 = 52%nat) by (destruct HJ1 as [[[W _] _] _]; exact W).
  assert (L2 : length j2 = 24%nat) by (destruct HJ2 as [[[W _] _] _]; exact W).
  rewrite <- L1 in HJ1. rewrite <- L2 in HJ2.
  Local Ltac pc H L b o n NM :=
    let P := fresh "P" in
    pose proof (ZiInitU.piece_cb _ _ b o n H ltac:(rewrite L; apply Nat.leb_le; vm_compute; reflexivity)) as P;
    let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P;
    rewrite <- Z.add_assoc in P; let s := eval vm_compute in (12 + z) in try change (12 + z) with s in P;
    let s2 := eval vm_compute in (88 + z) in try change (88 + z) with s2 in P; rename P into NM.
  pc HJ1 L1 j1 0%nat 4%nat C12. pc HJ1 L1 j1 4%nat 8%nat C16. pc HJ1 L1 j1 12%nat 8%nat C24.
  pc HJ1 L1 j1 20%nat 4%nat C32. pc HJ1 L1 j1 24%nat 4%nat C36. pc HJ1 L1 j1 28%nat 8%nat C40.
  pc HJ1 L1 j1 36%nat 8%nat C48. pc HJ1 L1 j1 44%nat 8%nat C56.
  pc HJ2 L2 j2 0%nat 4%nat C88. pc HJ2 L2 j2 4%nat 4%nat C92. pc HJ2 L2 j2 8%nat 8%nat C96. pc HJ2 L2 j2 16%nat 8%nat C104.
  split; [exact H0|]. split; [exact H8|]. split; [exact C12|].
  split; [exact (ZiInitU.cells8_c8 _ _ _ C16 eq_refl)|]. split; [exact (ZiInitU.cells8_c8 _ _ _ C24 eq_refl)|].
  split; [exact (ZiInitU.cells4_c4 _ _ _ C32 eq_refl)|]. split; [exact C36|].
  split; [exact (ZiInitU.cells8_c8 _ _ _ C40 eq_refl)|]. split; [exact (ZiInitU.cells8_c8 _ _ _ C48 eq_refl)|].
  split; [exact (ZiInitU.cells8_c8 _ _ _ C56 eq_refl)|].
  split; [exact HZA|]. split; [exact HZF|]. split; [exact HOP|].
  split; [exact C88|]. split; [exact C92|].
  split; [exact (ZiInitU.cells8_c8 _ _ _ C96 eq_refl)| exact (ZiInitU.cells8_c8 _ _ _ C104 eq_refl)].
Qed.

                                                                  
Lemma dt_cell : forall (m : mem) A (j2 : list byte),
  rw_cells psegsUS m A [CB 4 (ZiInitCellU.sl j2 0 4)] -> rw_cells psegsUS m A [C4 (Z_to_bv 64 (ZcU2DtU.dt_of j2))].
Proof.
  intros m A j2 H. pose proof (ZiInitU.cells4_val _ _ _ H eq_refl) as C.
  eapply zc_C4_eqm; [| exact C].
  cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold ZcU2DtU.dt_of, ZiInitCellU.sl. rewrite skipn_O.
  generalize (bytes_le_to_Z (firstn 4 j2)). intros x.
  rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

                                                                
Ltac blit := lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv_concl_iota
  end.

                                                                                                                       
                                                                                                     
Lemma zlogD_ii : forall (d : DS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0
    (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d)
  = aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d).
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. cbv beta. unfold Inflate.inflateInit2_m.
  unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
  destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
  - cbn [Prog.mbind fst snd]. reflexivity.
  - cbn [Prog.mbind fst snd].
    rewrite ZiInitU.ir2_init_m by reflexivity.
    cbn [Prog.mbind fst snd].
    match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
      change (Inflate.inflateReset ivar_16 s0 z0)
        with (Inflate.inflateReset ivar_16 (ZiInitU.init_pre (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) (zs_set_msg MSG_NULL zstrm0))
    end.
    rewrite ZiInitU.reset_init.
    cbn [negb Z.eqb Z_OK ZIface.sret]. reflexivity.
Qed.

Section InitZc.
  Context {rc : runConstT}.

                                                                                                                          
  Ltac zplc PLC := let pb := fresh "pb" in let PBin := fresh "PBin" in let PB0 := fresh "PB0" in
    let PB1 := fresh "PB1" in let F0 := fresh "F0" in let F1 := fresh "F1" in
    destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)];
    [ right; right; exists pb; cbn [fst snd]; simpl_sizes; split; [first [exact PBin| right; exact PBin]| lia]
    | left; cbn [fst snd]; simpl_sizes; lia ].
  Ltac zs_over_zc C RP PLC := eapply rpres_rw_cells; [exact RP| exact C| zplc PLC
                                                    | simpl_sizes; intros a Ha HX; unfold ZcHookU.zc_X, PAEF_BLOCK in HX; lia].
  Local Ltac zm2 K MU WM RP PLC :=
    match type of K with rw_cells _ _ ?A ?cs =>
      let C := fresh "C" in assert (C : rw_cells psegsUS _ A cs) by (eapply rw_cells_transport; [exact K| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]);
      eapply rpres_rw_cells; [exact RP| exact C| zplc PLC| simpl_sizes; intros a Ha HX; unfold ZcHookU.zc_X, PAEF_BLOCK in HX; lia]
    end.
  Local Ltac zto1 C MU WM := eapply rw_cells_transport; [exact C| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia].
  Local Ltac tr5z C MU5 WM5 ARB := eapply rw_cells_transport; [exact C| exact MU5| exact WM5|
                    cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
  Local Ltac tr7z C MU7 WM7 ARB := eapply rw_cells_transport; [exact C| exact MU7| exact WM7|
                    unfold H_reset2U.ir_body_W; cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
  Local Ltac zc8z ZBl LZ S o NM :=
    let P := fresh "P" in
    pose proof (ZiInitU.cells8_val _ _ _ (ZiInitU.piece_cb _ S (ZiInitU.zb 7176) o 8 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
    change (bytes_le_to_Z (cells_bytes [CB 8 (ZiInitCellU.sl (ZiInitU.zb 7176) o 8)])) with 0 in P;
    let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P; rename P into NM.
  Local Ltac zc4z ZBl LZ S o NM :=
    let P := fresh "P" in
    pose proof (ZiInitU.cells4_val _ _ _ (ZiInitU.piece_cb _ S (ZiInitU.zb 7176) o 4 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
    change (bytes_le_to_Z (cells_bytes [CB 4 (ZiInitCellU.sl (ZiInitU.zb 7176) o 4)])) with 0 in P;
    let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P; rename P into NM.
  Local Ltac hd6z H := let T := type of H in change (hide T) in H.
  Local Ltac tr6z H MU WM ARB :=
    unfold hide in H;
    lazymatch type of H with rw_cells ?sg _ ?A ?cs =>
      lazymatch type of MU with munch _ _ ?mq =>
        let H' := fresh "TR" in
        assert (H' : rw_cells sg mq A cs) by (eapply rw_cells_transport; [exact H| exact MU| exact WM|
          cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia]);
        clear H; rename H' into H
      end
    end.
  Local Ltac zs_m7z K m1 m3 MU WM RP3 PLC MU37 WM37 ARB :=
    match type of K with rw_cells _ _ ?A ?cs =>
      let C := fresh "C" in let C' := fresh "C" in
      assert (C : rw_cells psegsUS m1 A cs) by zto1 K MU WM;
      assert (C' : rw_cells psegsUS m3 A cs) by zs_over_zc C RP3 PLC;
      tr5z C' MU37 WM37 ARB
    end.
  Hypothesis ZAD : ZcHookUE.zc_zalloc_denied_e.
  Hypothesis ZAG : ZcHookUE.zc_zalloc_granted_e.

  Lemma init_zc_e_gr3 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (errv : word)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_armed) [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_ext) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (BRK0 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsUS m1)
      (URO : ArmStmtSU.prelro_cells0 m)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= (addr! AddrUS.img_lo) \/ (addr! AddrUS.img_hi) <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ (addr! AddrUS.img_hi) <= pv /\ ATOP <= pv)
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v48 : word)
      (v56 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : length junk2 = 24%nat)
      (K0 : rw_cells psegsUS m pv [C8 nin])
      (K8 : rw_cells psegsUS m (pv + 8) [C4 z64])
      (K12 : rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)])
      (K16 : rw_cells psegsUS m (pv + 16) [C8 v16])
      (K24 : rw_cells psegsUS m (pv + 24) [C8 v24])
      (K32 : rw_cells psegsUS m (pv + 32) [C4 v32])
      (K36 : rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)])
      (K40 : rw_cells psegsUS m (pv + 40) [C8 v40])
      (K56 : rw_cells psegsUS m (pv + 56) [C8 v56])
      (K88 : rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)])
      (K92 : rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)])
      (K96 : rw_cells psegsUS m (pv + 96) [C8 v96])
      (K104 : rw_cells psegsUS m (pv + 104) [C8 v104])
      (ERRh : rw_cells psegsUS m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegsUS m m1)
      (ST : stk psegsUS m1 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (Z48 : rw_cells psegsUS m1 (pv + 48) [C8 z64])
      (ZZA : rw_cells psegsUS m1 (pv + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcalloc))])
      (ZOP : rw_cells psegsUS m1 (pv + 80) [C8 z64])
      (ZZF : rw_cells psegsUS m1 (pv + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcfree))])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegsUS m1 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)])
      (HP0 : RHEAP st (LB ++ LBL) m1)
      (AUX0 : rauxv_ok m1 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (ist1 : inflate_state := ZiInitU.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d)))
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegsUS (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 7176) (Z_to_bv 64 A) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c)))) fc' None m' (seg_rom psegsUS) /\ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_zc 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ (exists body : list byte, rw_cells psegsUS m' A [CB (Z.to_nat (1 * 7176)) body]) /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) ZcHookU.zc_X m1 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (S : Z)
      (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, S, req_zc 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (body1 : list byte)
      (BODY1 : rw_cells psegsUS m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegsUS m3)
      (ST3 : stk psegsUS m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegsUS m3 RERRNO [C4 errv])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) ZcHookU.zc_X m1 m3)
      (EQ : req_zc 1 7176 = 7176)
      (RA1 : 0 < S)
      (RA2 : S mod 16 = 0)
      (RA3 : 0 <= 7176)
      (RA4 : S + 7176 <= ATOP)
      (RA5 : S + 7176 <= (addr! AddrUS.img_lo) \/ (addr! AddrUS.img_hi) <= S)
      (ERR3h : hide (rw_cells psegsUS m3 RERRNO [C4 errv]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (ZZA3 : rw_cells psegsUS m3 (pv + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcalloc))])
      (ZZF3 : rw_cells psegsUS m3 (pv + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcfree))])
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a1m : word)
      (a2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (m6 : mem)
      (MI5 : mem_inv psegsUS m6)
      (ST5 : stk psegsUS m6 lo (bv_unsigned sp - 32))
      (ZZA5 : rw_cells psegsUS m6 (pv + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcalloc))])
      (ZZF5 : rw_cells psegsUS m6 (pv + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcfree))])
      (MU5h : hide (munch [(S, S + 7176)] m3 m5))
      (WM5h : hide (wmono psegsUS m3 m5))
      (LZ : length (ZiInitU.zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))) = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (ZBh : hide (rw_cells psegsUS m5 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) (ZiInitU.zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))))]))
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5 m6)
      (WM6 : wmono psegsUS m5 m6)
      (Z56m : rw_cells psegsUS m6 (pv + 56) [C8 (Z_to_bv 64 S)])
      (C0 : rw_cells psegsUS m6 S [C8 (Z_to_bv 64 pv)])
      (CM : rw_cells psegsUS m6 (S + 8) [C4 (Z_to_bv 64 16180)])
      (C16 : rw_cells psegsUS m6 (S + 16) [C8 (Z_to_bv 64 21474836485)])
      (C64 : rw_cells psegsUS m6 (S + 64) [C8 (Z_to_bv 64 64424509455)])
      (FR5 : rw_cells psegsUS m6 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (Z16m : rw_cells psegsUS m6 (pv + 16) [C8 v16])
      (Z40m : rw_cells psegsUS m6 (pv + 40) [C8 v40])
      (Z48m : rw_cells psegsUS m6 (pv + 48) [C8 z64])
      (Z88m : rw_cells psegsUS m6 (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)])
      (Z96m : rw_cells psegsUS m6 (pv + 96) [C8 v96])
      (Q12 : rw_cells psegsUS m6 (S + 12) [C4 z64])
      (Q24 : rw_cells psegsUS m6 (S + 24) [C8 z64])
      (Q32 : rw_cells psegsUS m6 (S + 32) [C4 z64])
      (Q48 : rw_cells psegsUS m6 (S + 48) [C8 z64])
      (Q56 : rw_cells psegsUS m6 (S + 56) [C8 z64])
      (Q72 : rw_cells psegsUS m6 (S + 72) [C8 z64])
      (Q80 : rw_cells psegsUS m6 (S + 80) [C4 z64])
      (C88 : rw_cells psegsUS m6 (S + 88) [C8 z64])
      (Q96 : rw_cells psegsUS m6 (S + 96) [C8 z64])
      (Q104 : rw_cells psegsUS m6 (S + 104) [C4 z64])
      (Q120 : rw_cells psegsUS m6 (S + 120) [C8 z64])
      (Q128 : rw_cells psegsUS m6 (S + 128) [C8 z64])
      (Q160 : rw_cells psegsUS m6 (S + 160) [C8 z64])
      (Q7160 : rw_cells psegsUS m6 (S + 7160) [C8 z64])
      (C16a : rw_cells psegsUS m6 (S + 16) [C4 (Z_to_bv 64 5)])
      (C16b : rw_cells psegsUS m6 (S + 20) [C4 (Z_to_bv 64 5)])
      (C64a : rw_cells psegsUS m6 (S + 64) [C4 (Z_to_bv 64 15)])
      (C64b : rw_cells psegsUS m6 (S + 68) [C4 (Z_to_bv 64 15)])
      (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32),
    evt psegsUS (fun ms' : machine_state => implM psegsUS (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_zc 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegsUS ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_zc 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIU.ziicX pv) m m' /\ wr_at psegsUS m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepU.srep_inf_h ZRepU.HK_ZC m' (LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some a5m) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0xd0)))) (TNode (TNode (TNode TEmpty (Some a7m) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some s9) TEmpty)) (Some t0m) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3m) (TNode TEmpty (Some t4m) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6m) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 64424509455)) (TNode TEmpty (Some t3m) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1m) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4m) (TNode TEmpty (Some t5m) TEmpty))))) FR' (Z_to_bv 64 (addr! AddrUS.f_inflateReset)) fc' None m6 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 v56 v96 v104 LJ2 K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 ZZA ZOP ZZF USP ERR0 WOKS HP0 AUX0 HPR1 GB1 ist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 S BRK3 FRM3 HP3 SO3 body1 BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 ST5 ZZA5 ZZF5 MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM C16 C64 FR5 Z16m Z40m Z48m Z88m Z96m Q12 Q24 Q32 Q48 Q56 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 C16a C16b C64a C64b SPZ.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    pose proof (conj PVS (conj PVB (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0)))))))) as ARB0. match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      eapply (H_ir2RunU.ir_run_keep FR' fc' (bv_unsigned sp + -32) lo pv S
                ltac:(clear - LOSP; lia) ltac:(clear - SPAB AB; lia) ltac:(clear - PV0 PV8 PVB AH; lia)
                ltac:(clear - RA1 RA2 RA4 AH; lia) ltac:(clear - PVB ATL; lia) ltac:(clear - RA4 ATL; lia)
                ltac:(clear - AL ATL; lia) ltac:(clear - RA5; lia) ltac:(clear - PVB; lia) PVS)
        with (W := 0) (rb := 15) (wbits := 15) (rqw := 5) (za := (symaddr ((SymUS.s_zcalloc + 0x0)%Z))) (zf := (symaddr ((SymUS.s_zcfree + 0x0)%Z))) (mode := 16180) (p96 := v96).
      + unfold H_reset2U.ir2_pre. rewrite SPZ.
        split; [exact ST5|]. split; [exact MI5|]. split; [exact Z56m|]. split; [exact ZZA5|]. split; [exact ZZF5|].
        split; [apply (proj2 (rw_cells_cons2 _ _ _ _ _)); split; [exact C0| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; exact CM]|].
        lia.
      + exact C16b.
      + exact C64a.
      + exact C64b.
      + exact C88.
      + lia.
      + lia.
      + lia.
      + lia.
      + intros (NE & _). apply NE. reflexivity.
      + exists (Z_to_bv 64 5). exact C16a.
      + unfold H_ir2RunU.ir_old.
        split.
        { apply (ZiInitU.cells8_c8 _ _ [C4 (Z_to_bv 64 16180); C4 (Z_to_bv 64 0)]); [| reflexivity].
          apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact CM|].
          cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (S + 8 + 4) with (S + 12) by lia. exact Q12. }
        split; [eexists; exact Q24|]. split; [eexists; exact Q32|]. split; [eexists; exact Q48|].
        split; [eexists; exact Q56|]. split; [eexists; exact Q72|]. split; [eexists; exact Q80|].
        split; [eexists; exact Q96|]. split; [eexists; exact Q104|]. split; [eexists; exact Q120|].
        split; [eexists; exact Q128|]. split; [eexists; exact Q160|]. split; [eexists; exact Q7160|].
        split; [eexists; exact Z16m|]. split; [eexists; exact Z40m|]. split; [eexists; exact Z48m|].
        split; [exact (ZiInitU.cells4_c4 _ _ _ Z88m eq_refl)| exact Z96m].
      + intros m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        match type of FR5 with rw_cells _ _ ?A ?cs => assert (FR7 : rw_cells psegsUS m7 A cs) by tr7z FR5 MU7 WM7 ARB end.
        apply implM_prefix'.
        replace (ret_pc (Z_to_bv 64 (symaddr ((SymUS.s_inflateInit_ + 0xd0)%Z)))) with (Z_to_bv 64 (symaddr ((SymUS.s_inflateInit_ + 0xd0)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
                                                                                         
        zstep. bt B9. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR7 ST7 (bv_unsigned sp). zstep. zstep.
        apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done.
                                
        unfold hide in ZBh, ERR3h, MU5h, WM5h. unfold RERRNO in ERR3h.
        assert (EI : ist1 = ZiInitU.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) by reflexivity.
        set (L1 := (q1, S, req_zc 1 7176) : block).
        destruct NEW7 as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                          & P16 & P40 & P48 & P88 & P96).
                                                                                                         
        assert (MU37 : munch [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                              (pv + 96, pv + 104); (S, S + 7176)] m3 m7).
        { eapply munch_trans; [eapply H_ir2RunU.munch_sub; [| exact MU5h]; intros x H; cbn [outside] in H |- *; lia|].
          eapply munch_trans; [eapply H_ir2RunU.munch_sub; [| exact MU6]; intros x H; cbn [outside] in H |- *; lia|].
          eapply H_ir2RunU.munch_sub; [| exact MU7]. intros x H. unfold H_reset2U.ir_body_W. cbn [outside] in H |- *. lia. }
        assert (WM37 : wmono psegsUS m3 m7) by (eapply wmono_trans; [exact WM5h| eapply wmono_trans; [exact WM6| exact WM7]]).
                                                                                          
        assert (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL))
                         [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                          (pv + 96, pv + 104); (S, S + 7176)]).
        { constructor; [left; cbn [fst]; clear - ATL LOSP; lia|].
          do 4 (constructor; [zplc PLC|]).
          constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1; rewrite EQ; cbn [blk_addr blk_size fst snd]; lia]|].
          constructor. }
        assert (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU37| exact WM37| exact WK37]).
        assert (AUX7 : rauxv_ok m7 ab).
        { eapply rauxv_ok_frame; [exact AUX3| exact MU37| exact WM37|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        assert (ERR7 : rw_cells psegsUS m7 RERRNO [C4 errv]) by (unfold RERRNO; tr5z ERR3h MU37 WM37 ARB).
        assert (AEF7 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m7 (dd_tick d)).
        { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E5)). unfold PAEF_BLOCK, PAEF_EXT in *.
          split; [tr5z E1 MU37 WM37 ARB|]. split; [tr5z E2 MU37 WM37 ARB|]. split; [tr5z E3 MU37 WM37 ARB|].
          exists rst. split; [exact RL3|].
                                                                                                               
                                                                            
          eapply rw_cells_transport; [exact E5| exact MU37| exact WM37|].
          cbn [disjoint_from].
          match goal with |- context [Z.of_nat (cells_size ?cs)] =>
            let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.
          clear - ARB. unfold hide in ARB. repeat split; lia. }
                                                                                                  
        assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ZcHkStmtIU.ziicX pv a ->
                        ~ (pv + 12 <= a < pv + 112) /\ ~ (S <= a < S + 7176) /\ ~ (bv_unsigned sp - 80 <= a < bv_unsigned sp)).
        { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
          - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 S (req_zc 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
            rewrite EQ in NF. clear - NF. lia.
          - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
            clear - Hr R4 ATL LOSP. lia. }
        assert (RP7 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIU.ziicX pv) m3 m7).
        { eapply rpres_of_munch'; [exact MU37| exact WM37|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
          cbn [outside]. clear - NA1 NA2 NA3. repeat split; try exact I; lia. }
                                        
        assert (OPQ7 : rw_cells psegsUS m7 (pv + 80) [C8 (Z_to_bv 64 0)]).
        { assert (C : rw_cells psegsUS m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_zc ZOP RP3 PLC. tr5z C MU37 WM37 ARB. }
        assert (Y0 : rw_cells psegsUS m7 pv [C8 nin]) by zs_m7z K0 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y8 : rw_cells psegsUS m7 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_m7z K8 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y24 : rw_cells psegsUS m7 (pv + 24) [C8 v24]) by zs_m7z K24 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y32 : rw_cells psegsUS m7 (pv + 32) [C4 v32]) by zs_m7z K32 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y104 : rw_cells psegsUS m7 (pv + 104) [C8 v104]) by zs_m7z K104 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y56 : rw_cells psegsUS m7 (pv + 56) [C8 (Z_to_bv 64 S)]) by tr7z Z56m MU7 WM7 ARB.
        assert (Y64 : rw_cells psegsUS m7 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymUS.s_zcalloc + 0x0)%Z)))]) by tr5z ZZA3 MU37 WM37 ARB.
        assert (Y72 : rw_cells psegsUS m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymUS.s_zcfree + 0x0)%Z)))]) by tr5z ZZF3 MU37 WM37 ARB.
                                                                         
        assert (WZ7 : wr_at psegsUS m7 pv 112).
        { assert (Y12 : rw_cells psegsUS m7 (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)]) by zs_m7z K12 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y36 : rw_cells psegsUS m7 (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)]) by zs_m7z K36 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y92 : rw_cells psegsUS m7 (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)]) by zs_m7z K92 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
          apply ZiRepU.wr_at_strm_parts;
            [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 P16)| exact (proj2 Y24)| exact (proj2 Y32)
            | exact (proj2 Y36)| exact (proj2 P40)| exact (proj2 P48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
            | exact (proj2 OPQ7)| exact (proj2 P88)| exact (proj2 Y92)| exact (proj2 P96)| exact (proj2 Y104)]. }
                                                                                                              
        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m7 (wa x) = m5 (wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by (clear - Hx RA1 RA4 AH; lia).
          transitivity (m6 (wa x)).
          - apply MU7. rewrite wa_unsigned by (clear - X0; lia). unfold H_reset2U.ir_body_W. cbn [outside].
            clear - Hx PVS RA4 ATL LOSP. repeat split; try exact I; lia.
          - apply MU6. rewrite wa_unsigned by (clear - X0; lia). cbn [outside].
            clear - Hx PVS. repeat split; try exact I; lia. }
        assert (C0' : rw_cells psegsUS m7 S [C8 (Z_to_bv 64 pv)]) by tr7z C0 MU7 WM7 ARB.
        assert (N20 : rw_cells psegsUS m7 (S + 20) [C4 (Z_to_bv 64 5)]) by tr7z C16b MU7 WM7 ARB.
        assert (N64 : rw_cells psegsUS m7 (S + 64) [C4 (Z_to_bv 64 15)]) by tr7z C64a MU7 WM7 ARB.
        destruct (ZiInitU.init_rep m5 m7 S pv (Z.to_N (d_alloc_n d)) ZBh AG
                    ltac:(clear - RA1; lia) ltac:(clear - RA4 AH; lia) ltac:(clear - PV0 PVB AH; lia)
                    C0' N8 N16 N20 N24 N32 N48 N56 N64 N68 N72 N80 N96 N104 N120 N128 N160 N7160) as (IS1 & IS2 & IS3).
        assert (WA5 : wr_at psegsUS m5 S 7176).
        { eapply rw_cells_wr_at; [exact ZBh|]. change (Z.of_nat (cells_size [CB 7176 (ZiInitU.zb 7176)])) with 7176. lia. }
                                            
        do 16 eexists. exists m7, [(Z.to_N (d_alloc_n d), (q1, req_zc 1 SIZEOF_inflate_state))], [L1].
        split; [reflexivity|]. split; [exact BRK3|]. split; [exact FRM3|].
        split; [rewrite d_alloc_n_sd; reflexivity|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by (clear - AN0 AN1; lia); unfold ZiStmtDU.ZI_TICKS; clear - AN0 AN1; lia|].
        split.
        { intros b0 Hb. cbn [map fst In] in Hb. destruct Hb as [<-|[]]. rewrite d_alloc_n_sd. cbn [zg_tick].
          rewrite m32_small by (clear - AN0 AN1; lia). rewrite Z2N.id by (clear - AN0; lia). clear - AN0 AN1. lia. }
        split; [cbn [map fst]; constructor; [intros []| constructor]|].
        split; [unfold L1; cbn; repeat split|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP_perm; [exact HP7| cbn [app]; apply Permutation.Permutation_middle]|].
        split; [exact SO3|].
        split; [unfold dd_tick in AEF7; exact AEF7|].
        split; [exact MI7|]. split; [exact ST7|]. split; [rewrite ?GB1; exact ERR7|]. split; [exact AUX7|].
        split.
        { eapply rpres_trans; [eapply rpres_trans|].
          - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| clear - AL ATL; lia].
            constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|].
            constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE'; left; clear - Ha; lia|].
            constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE'; left; clear - Ha; lia|].
            constructor.
          - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
          - exact RP7. }
        split; [exact WZ7|].
        cbn [zr_rc zr_strm zret0].
        split; [unfold Z_OK; clear - AN0; lia|]. split; [reflexivity|].
        rewrite EI.
        split; [unfold inf_blks; rewrite ZiInitU.init_st_self, ZiInitU.init_st_wblk; cbn [map fst oblk]; apply Permutation.Permutation_refl|].
        split; [| apply ZiInitU.init_st_head].
        unfold ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz.
        cbn [ZRepU.hk_za ZRepU.hk_zf ZRepU.hk_hdr ZRepU.HK_ZC].
                                                                                                      
        exists (ZiInitU.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))). split; [split; [apply ZiInitU.seq_init| reflexivity]|].
        exists S, 0, 0. unfold ZiRepU.srep_inf_at_hz.
        split.
        { unfold ZRepU.zsrep_hz. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          split; [exact Y56|]. split; [exact Y64|]. split; [exact Y72|]. split; [exact OPQ7|].
                                                                                                               
          split; [exact P16|]. split; [exact P40|]. split; [exact P88|]. split; [exact P96|].
          split; [exists 0; split; [reflexivity| exact P48]|].
          split; [exists nin, (Z_to_bv 64 0), v24, v32, v104;
                  split; [rewrite Z.add_0_r; exact Y0| split; [exact Y8| split; [exact Y24| split; [exact Y32| exact Y104]]]]|].
          clear - PV0 PV8 PVB AH. repeat match goal with |- _ /\ _ => split end; lia. }
        split; [rewrite ZiInitU.init_st_head; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [exact IS3|].
        split.
        { unfold ZiRepU.isk_blocks_hz. rewrite ZiInitU.init_st_self, ZiInitU.init_st_wblk. split; [| exact eq_refl].
          unfold ZRepU.grant_at_hz. exists L1. split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|].
          unfold L1, ZiRepU.IS_SIZE, ISLayout.isl_SIZE. rewrite EQ. cbn [blk_addr blk_size fst snd]. clear - RA1. lia. }
        split.
        { unfold ZiRepU.isk_wr. split; [| split; [intros H; exfalso; apply H; reflexivity| exact WZ7]].
          unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE.
          eapply wr_at_transport; [eapply wr_at_transport; [exact WA5| exact WM6]| exact WM7]. }
        split; [unfold ZiRepU.isk_apart, ZiRepU.IS_SIZE, ISLayout.isl_SIZE; split; [exact PVS| intros H; exfalso; apply H; reflexivity]|].
        unfold ZiRepU.isk_inv, ZiRepU.IS_SIZE, ISLayout.isl_SIZE. rewrite ZiInitU.init_st_wblk, ZiInitU.init_st_wsize.
        split; [clear - RA2; lia|].
        split; [clear - RA1 RA5; lia|].
        split; [clear - RA4 AH; lia|].
        split; [split; intros _; reflexivity|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [left; reflexivity|].
        split; intros H; exfalso; apply H; reflexivity.
  Qed.

  Lemma init_zc_e_gr2 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (errv : word)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_armed) [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_ext) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (BRK0 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsUS m1)
      (URO : ArmStmtSU.prelro_cells0 m)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= (addr! AddrUS.img_lo) \/ (addr! AddrUS.img_hi) <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ (addr! AddrUS.img_hi) <= pv /\ ATOP <= pv)
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v48 : word)
      (v56 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : length junk2 = 24%nat)
      (K0 : rw_cells psegsUS m pv [C8 nin])
      (K8 : rw_cells psegsUS m (pv + 8) [C4 z64])
      (K12 : rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)])
      (K16 : rw_cells psegsUS m (pv + 16) [C8 v16])
      (K24 : rw_cells psegsUS m (pv + 24) [C8 v24])
      (K32 : rw_cells psegsUS m (pv + 32) [C4 v32])
      (K36 : rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)])
      (K40 : rw_cells psegsUS m (pv + 40) [C8 v40])
      (K56 : rw_cells psegsUS m (pv + 56) [C8 v56])
      (K88 : rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)])
      (K92 : rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)])
      (K96 : rw_cells psegsUS m (pv + 96) [C8 v96])
      (K104 : rw_cells psegsUS m (pv + 104) [C8 v104])
      (ERRh : rw_cells psegsUS m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegsUS m m1)
      (ST : stk psegsUS m1 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (Z48 : rw_cells psegsUS m1 (pv + 48) [C8 z64])
      (ZZA : rw_cells psegsUS m1 (pv + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcalloc))])
      (ZOP : rw_cells psegsUS m1 (pv + 80) [C8 z64])
      (ZZF : rw_cells psegsUS m1 (pv + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcfree))])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegsUS m1 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)])
      (HP0 : RHEAP st (LB ++ LBL) m1)
      (AUX0 : rauxv_ok m1 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (ist1 : inflate_state := ZiInitU.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d)))
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegsUS (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 7176) (Z_to_bv 64 A) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c)))) fc' None m' (seg_rom psegsUS) /\ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_zc 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ (exists body : list byte, rw_cells psegsUS m' A [CB (Z.to_nat (1 * 7176)) body]) /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) ZcHookU.zc_X m1 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (S : Z)
      (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, S, req_zc 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (body1 : list byte)
      (BODY1 : rw_cells psegsUS m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegsUS m3)
      (ST3 : stk psegsUS m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegsUS m3 RERRNO [C4 errv])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) ZcHookU.zc_X m1 m3)
      (EQ : req_zc 1 7176 = 7176)
      (RA1 : 0 < S)
      (RA2 : S mod 16 = 0)
      (RA3 : 0 <= 7176)
      (RA4 : S + 7176 <= ATOP)
      (RA5 : S + 7176 <= (addr! AddrUS.img_lo) \/ (addr! AddrUS.img_hi) <= S)
      (ERR3h : hide (rw_cells psegsUS m3 RERRNO [C4 errv]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (Z56 : rw_cells psegsUS m3 (pv + 56) [C8 v56])
      (ZZA3 : rw_cells psegsUS m3 (pv + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcalloc))])
      (ZZF3 : rw_cells psegsUS m3 (pv + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcfree))])
      (Z16 : rw_cells psegsUS m3 (pv + 16) [C8 v16])
      (Z40 : rw_cells psegsUS m3 (pv + 40) [C8 v40])
      (Z48' : rw_cells psegsUS m3 (pv + 48) [C8 z64])
      (Z88 : rw_cells psegsUS m3 (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)])
      (Z96 : rw_cells psegsUS m3 (pv + 96) [C8 v96])
      (FR1 : rw_cells psegsUS m3 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    evt psegsUS (fun ms' : machine_state => implM psegsUS (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_zc 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegsUS ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_zc 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIU.ziicX pv) m m' /\ wr_at psegsUS m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepU.srep_inf_h ZRepU.HK_ZC m' (LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some z64) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x80)))) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3') TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (Z_to_bv 64 (addr! AddrUS.f_memset)) fc' None m3 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 v56 v96 v104 LJ2 K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 ZZA ZOP ZZF USP ERR0 WOKS HP0 AUX0 HPR1 GB1 ist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 S BRK3 FRM3 HP3 SO3 body1 BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS Z56 ZZA3 ZZF3 Z16 Z40 Z48' Z88 Z96 FR1.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    pose proof (conj PVS (conj PVB (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0)))))))) as ARB0. match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      eapply ZiInitU.memset_Z0 with (D := S) (n := 7176) (junk := body1);
        [clear - RA1; lia| clear - RA4 AH; lia| lia| exact BODY1| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymUS.s_inflateInit_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymUS.s_inflateInit_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
                                                                                             
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegsUS m5 A cs) by tr5z FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegsUS m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegsUS m5 (pv + 56) [C8 v56]) by tr5z Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegsUS m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymUS.s_zcalloc + 0x0)%Z)))]) by tr5z ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegsUS m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymUS.s_zcfree + 0x0)%Z)))]) by tr5z ZZF3 MU5 WM5 ARB.
      assert (Z16m : rw_cells psegsUS m5 (pv + 16) [C8 v16]) by tr5z Z16 MU5 WM5 ARB.
      assert (Z40m : rw_cells psegsUS m5 (pv + 40) [C8 v40]) by tr5z Z40 MU5 WM5 ARB.
      assert (Z48m : rw_cells psegsUS m5 (pv + 48) [C8 (Z_to_bv 64 0)]) by tr5z Z48' MU5 WM5 ARB.
      assert (Z88m : rw_cells psegsUS m5 (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]) by tr5z Z88 MU5 WM5 ARB.
      assert (Z96m : rw_cells psegsUS m5 (pv + 96) [C8 v96]) by tr5z Z96 MU5 WM5 ARB.
      clear FR1 Z56 Z16 Z40 Z48' Z88 Z96.
                                                                                                         
      assert (MU5h : hide (munch [(S, S + 7176)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegsUS m3 m5)) by exact WM5. clear MU5 WM5.
                                                                                               
      change (Z.to_nat 7176) with 7176%nat in ZB. change (repeat (Z_to_bv 8 0) 7176) with (ZiInitU.zb 7176) in ZB.
      assert (LZ : length (ZiInitU.zb 7176) = 7176%nat) by (unfold ZiInitU.zb; apply repeat_length).
      assert (ZBl : rw_cells psegsUS m5 S [CB (length (ZiInitU.zb 7176)) (ZiInitU.zb 7176)]) by (rewrite LZ; exact ZB).
      assert (ZBh : hide (rw_cells psegsUS m5 S [CB 7176 (ZiInitU.zb 7176)])) by exact ZB. clear ZB.
      zc8z ZBl LZ S 0%nat C0. rewrite Z.add_0_r in C0.
      zc4z ZBl LZ S 8%nat CM. zc4z ZBl LZ S 12%nat Q12. zc8z ZBl LZ S 16%nat C16.
      zc8z ZBl LZ S 24%nat Q24. zc4z ZBl LZ S 32%nat Q32. zc8z ZBl LZ S 48%nat Q48. zc8z ZBl LZ S 56%nat Q56.
      zc8z ZBl LZ S 64%nat C64. zc8z ZBl LZ S 72%nat Q72. zc4z ZBl LZ S 80%nat Q80. zc8z ZBl LZ S 88%nat C88.
      zc8z ZBl LZ S 96%nat Q96. zc4z ZBl LZ S 104%nat Q104. zc8z ZBl LZ S 120%nat Q120. zc8z ZBl LZ S 128%nat Q128.
      zc8z ZBl LZ S 160%nat Q160. zc8z ZBl LZ S 7160%nat Q7160.
      clear ZBl.
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5) as MU6.
      pose proof (wmono_refl psegsUS m5) as WM6.
                                                                                
      hd6z FR5. hd6z Z16m. hd6z Z40m. hd6z Z48m. hd6z Z88m. hd6z Z96m. hd6z Q12. hd6z Q24.
      hd6z Q32. hd6z Q48. hd6z Q56. hd6z Q72. hd6z Q80. hd6z C88. hd6z Q96. hd6z Q104.
      hd6z Q120. hd6z Q128. hd6z Q160. hd6z Q7160.
      zstep. zstep. zstep.
      first [br_f_by BA2 ltac:(apply BA2; apply land7_mod8; clear - RA1 RA2 RA3 RA4 RA5; lia); try clear BA2 | idtac].
                                                                                                              
                                     
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
                                                                                                                
                                                      
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      match type of MU6 with munch _ _ ?mm => rename mm into m6 end.
      tr6z FR5 MU6 WM6 ARB. tr6z Z16m MU6 WM6 ARB. tr6z Z40m MU6 WM6 ARB. tr6z Z48m MU6 WM6 ARB. tr6z Z88m MU6 WM6 ARB. tr6z Z96m MU6 WM6 ARB.
      tr6z Q12 MU6 WM6 ARB. tr6z Q24 MU6 WM6 ARB. tr6z Q32 MU6 WM6 ARB. tr6z Q48 MU6 WM6 ARB. tr6z Q56 MU6 WM6 ARB. tr6z Q72 MU6 WM6 ARB.
      tr6z Q80 MU6 WM6 ARB. tr6z C88 MU6 WM6 ARB. tr6z Q96 MU6 WM6 ARB. tr6z Q104 MU6 WM6 ARB. tr6z Q120 MU6 WM6 ARB. tr6z Q128 MU6 WM6 ARB.
      tr6z Q160 MU6 WM6 ARB. tr6z Q7160 MU6 WM6 ARB.
                                                     
      first [ match type of C16 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiResetU.rw_cells_split8 _ _ v C16) as H16 end
            | match type of C16 with ?T => idtac "INITZC-C16" T end; fail ].
      apply rw_cells_cons2 in H16. destruct H16 as (C16a & C16b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C16b. replace (S + 16 + 4) with (S + 20) in C16b by lia.
      apply (ZiInitU.c4_low _ _ _ 5) in C16a; [| reflexivity]. apply (ZiInitU.c4_low _ _ _ 5) in C16b; [| reflexivity].
      first [ match type of C64 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiResetU.rw_cells_split8 _ _ v C64) as H64 end
            | match type of C64 with ?T => idtac "INITZC-C64" T end; fail ].
      apply rw_cells_cons2 in H64. destruct H64 as (C64a & C64b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C64b. replace (S + 64 + 4) with (S + 68) in C64b by lia.
      apply (ZiInitU.c4_low _ _ _ 15) in C64a; [| reflexivity]. apply (ZiInitU.c4_low _ _ _ 15) in C64b; [| reflexivity].
                                                                                                                      
      assert (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
      exact (init_zc_e_gr3 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 v56 v96 v104 LJ2 K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 ZZA ZOP ZZF USP ERR0 WOKS HP0 AUX0 HPR1 GB1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 S BRK3 FRM3 HP3 SO3 body1 BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 ST5 ZZA5 ZZF5 MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM C16 C64 FR5 Z16m Z40m Z48m Z88m Z96m Q12 Q24 Q32 Q48 Q56 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 C16a C16b C64a C64b SPZ).
  Qed.

  Lemma init_zc_e_gr1 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (errv : word)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_armed) [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_ext) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (BRK0 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsUS m1)
      (URO : ArmStmtSU.prelro_cells0 m)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= (addr! AddrUS.img_lo) \/ (addr! AddrUS.img_hi) <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ (addr! AddrUS.img_hi) <= pv /\ ATOP <= pv)
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v48 : word)
      (v56 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : length junk2 = 24%nat)
      (ZKh : hide (rw_cells psegsUS m pv [C8 nin] /\ rw_cells psegsUS m (pv + 8) [C4 z64] /\ rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)] /\ rw_cells psegsUS m (pv + 16) [C8 v16] /\ rw_cells psegsUS m (pv + 24) [C8 v24] /\ rw_cells psegsUS m (pv + 32) [C4 v32] /\ rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)] /\ rw_cells psegsUS m (pv + 40) [C8 v40] /\ rw_cells psegsUS m (pv + 56) [C8 v56] /\ rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)] /\ rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)] /\ rw_cells psegsUS m (pv + 96) [C8 v96] /\ rw_cells psegsUS m (pv + 104) [C8 v104]))
      (ERRh : rw_cells psegsUS m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegsUS m m1)
      (ST : stk psegsUS m1 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegsUS m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (Z48 : rw_cells psegsUS m1 (pv + 48) [C8 z64])
      (ZZA : rw_cells psegsUS m1 (pv + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcalloc))])
      (ZOP : rw_cells psegsUS m1 (pv + 80) [C8 z64])
      (ZZF : rw_cells psegsUS m1 (pv + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcfree))])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegsUS m1 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)])
      (HP0 : RHEAP st (LB ++ LBL) m1)
      (AUX0 : rauxv_ok m1 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    evt psegsUS (fun ms' : machine_state => implM psegsUS (match Prog.mbind (Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_zc 1 SIZEOF_inflate_state)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (b, _) => fun s : zghost => Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_zc G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS s) (fun p1 : inflate_state * zstrm * Z * zghost => (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then fun s13 : zghost => Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (fun p3 : () * zghost => ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIU.ziicX pv) m m' /\ wr_at psegsUS m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepU.srep_inf_h ZRepU.HK_ZC m' (LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (addr! AddrUS.f_zcalloc))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (addr! AddrUS.f_zcalloc)) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 v56 v96 v104 LJ2 ZKh ERRh MU WM ST junk FR0 Z48 ZZA ZOP ZZF USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
    pose proof (@ATOP_lo rc) as AL.
      cbn [Prog.mbind fst snd].
      rewrite ZiInitU.ir2_init_m by reflexivity.
      cbn [Prog.mbind fst snd].
                                                                                                   
      match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
        change (Inflate.inflateReset ivar_16 s0 z0)
          with (Inflate.inflateReset ivar_16 (ZiInitU.init_pre (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) (zs_set_msg MSG_NULL zstrm0))
      end.
      rewrite ZiInitU.reset_init.
      set (ist1 := ZiInitU.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))).
      cbn [negb Z.eqb Z_OK ZIface.sret].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| exact BRK0| lia| lia| lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & S
                  & E4 & BRK3 & FRM3 & HP3 & SO3 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymUS.s_inflateInit_ + 0x6c)%Z)))) with (Z_to_bv 64 (symaddr ((SymUS.s_inflateInit_ + 0x6c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
                                                                                         
      assert (EQ : req_zc 1 7176 = 7176) by reflexivity.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, S, req_zc 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range in RG1. rewrite EQ in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegsUS m3 RERRNO [C4 errv])) by exact ERR3.
                                                                                               
      assert (PVS : pv + 112 <= S \/ S + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 S _ (bv_unsigned sp) a HP3); [| lia| rewrite EQ; lia].
        zplc PLC. }
      pose proof (@ATOP_hi rc) as AH.
                                                                                                      
      pose proof (conj PVS (conj PVB (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0)))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
                                                                                  
      assert (K56' : rw_cells psegsUS m1 (pv + 56) [C8 v56]) by zto1 K56 MU WM.
      assert (Z56 : rw_cells psegsUS m3 (pv + 56) [C8 v56]) by zs_over_zc K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegsUS m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymUS.s_zcalloc + 0x0)%Z)))]) by zs_over_zc ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegsUS m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymUS.s_zcfree + 0x0)%Z)))]) by zs_over_zc ZZF RP3 PLC.
      assert (K16' : rw_cells psegsUS m1 (pv + 16) [C8 v16]) by zto1 K16 MU WM.
      assert (Z16 : rw_cells psegsUS m3 (pv + 16) [C8 v16]) by zs_over_zc K16' RP3 PLC. clear K16'.
      assert (K40' : rw_cells psegsUS m1 (pv + 40) [C8 v40]) by zto1 K40 MU WM.
      assert (Z40 : rw_cells psegsUS m3 (pv + 40) [C8 v40]) by zs_over_zc K40' RP3 PLC. clear K40'.
      assert (Z48' : rw_cells psegsUS m3 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_zc Z48 RP3 PLC.
      assert (K88' : rw_cells psegsUS m1 (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]) by zto1 K88 MU WM.
      assert (Z88 : rw_cells psegsUS m3 (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]) by zs_over_zc K88' RP3 PLC. clear K88'.
      assert (K96' : rw_cells psegsUS m1 (pv + 96) [C8 v96]) by zto1 K96 MU WM.
      assert (Z96 : rw_cells psegsUS m3 (pv + 96) [C8 v96]) by zs_over_zc K96' RP3 PLC. clear K96'.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegsUS m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold ZcHookU.zc_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
                                                                                                         
      zstep. bf B7. zstep. zstep. zstep. zstep.
      exact (init_zc_e_gr2 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 v56 v96 v104 LJ2 K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 ZZA ZOP ZZF USP ERR0 WOKS HP0 AUX0 HPR1 GB1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 S BRK3 FRM3 HP3 SO3 body1 BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS Z56 ZZA3 ZZF3 Z16 Z40 Z48' Z88 Z96 FR1).
  Qed.

  Lemma init_zc_e_den :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (errv : word)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_armed) [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_ext) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (BRK0 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsUS m1)
      (URO : ArmStmtSU.prelro_cells0 m)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= (addr! AddrUS.img_lo) \/ (addr! AddrUS.img_hi) <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ (addr! AddrUS.img_hi) <= pv /\ ATOP <= pv)
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v48 : word)
      (v56 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : length junk2 = 24%nat)
      (ZKh : hide (rw_cells psegsUS m pv [C8 nin] /\ rw_cells psegsUS m (pv + 8) [C4 z64] /\ rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)] /\ rw_cells psegsUS m (pv + 16) [C8 v16] /\ rw_cells psegsUS m (pv + 24) [C8 v24] /\ rw_cells psegsUS m (pv + 32) [C4 v32] /\ rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)] /\ rw_cells psegsUS m (pv + 40) [C8 v40] /\ rw_cells psegsUS m (pv + 56) [C8 v56] /\ rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)] /\ rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)] /\ rw_cells psegsUS m (pv + 96) [C8 v96] /\ rw_cells psegsUS m (pv + 104) [C8 v104]))
      (ERRh : rw_cells psegsUS m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegsUS m m1)
      (ST : stk psegsUS m1 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegsUS m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (Z48 : rw_cells psegsUS m1 (pv + 48) [C8 z64])
      (ZZA : rw_cells psegsUS m1 (pv + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcalloc))])
      (ZOP : rw_cells psegsUS m1 (pv + 80) [C8 z64])
      (ZZF : rw_cells psegsUS m1 (pv + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_zcfree))])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegsUS m1 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)])
      (HP0 : RHEAP st (LB ++ LBL) m1)
      (AUX0 : rauxv_ok m1 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    evt psegsUS (fun ms' : machine_state => implM psegsUS (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (d_alloc_n d)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (b, _) => fun s : zghost => Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_zc G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS s) (fun p1 : inflate_state * zstrm * Z * zghost => (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then fun s13 : zghost => Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (fun p3 : () * zghost => ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 12)] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIU.ziicX pv) m m' /\ wr_at psegsUS m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepU.srep_inf_h ZRepU.HK_ZC m' (LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x6c)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (addr! AddrUS.f_zcalloc))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (addr! AddrUS.f_zcalloc)) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 v56 v96 v104 LJ2 ZKh ERRh MU WM ST junk FR0 Z48 ZZA ZOP ZZF USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
    pose proof (@ATOP_lo rc) as AL.
      cbn [Prog.mbind fst snd].
      eapply evt_cut.
      { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| lia| exact GB1]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                            & E1 & FRM' & HP' & AEF' & MI' & ST' & ERR' & AUX' & RP').
      subst ms1. rewrite USP in RP', ST'.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymUS.s_inflateInit_ + 0x6c)%Z)))) with (Z_to_bv 64 (symaddr ((SymUS.s_inflateInit_ + 0x6c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegsUS m2 A cs)
          by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold ZcHookU.zc_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
                                                                                            
      zstep. bt B6. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST' (bv_unsigned sp). zstep. zstep.
      apply evt_done.
      cbn [rev app zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
                                                          
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      assert (WZ2 : wr_at psegsUS m2 pv 112).
      { assert (Y0 : rw_cells psegsUS m2 pv [C8 nin]) by zm2 K0 MU WM RP' PLC.
        assert (Y8 : rw_cells psegsUS m2 (pv + 8) [C4 (Z_to_bv 64 0)]) by zm2 K8 MU WM RP' PLC.
        assert (Y12 : rw_cells psegsUS m2 (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)]) by zm2 K12 MU WM RP' PLC.
        assert (Y16 : rw_cells psegsUS m2 (pv + 16) [C8 v16]) by zm2 K16 MU WM RP' PLC.
        assert (Y24 : rw_cells psegsUS m2 (pv + 24) [C8 v24]) by zm2 K24 MU WM RP' PLC.
        assert (Y32 : rw_cells psegsUS m2 (pv + 32) [C4 v32]) by zm2 K32 MU WM RP' PLC.
        assert (Y36 : rw_cells psegsUS m2 (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)]) by zm2 K36 MU WM RP' PLC.
        assert (Y40 : rw_cells psegsUS m2 (pv + 40) [C8 v40]) by zm2 K40 MU WM RP' PLC.
        assert (Y48 : rw_cells psegsUS m2 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_zc Z48 RP' PLC.
        assert (Y56 : rw_cells psegsUS m2 (pv + 56) [C8 v56]) by zm2 K56 MU WM RP' PLC.
        assert (Y64 : rw_cells psegsUS m2 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymUS.s_zcalloc + 0x0)%Z)))]) by zs_over_zc ZZA RP' PLC.
        assert (Y72 : rw_cells psegsUS m2 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymUS.s_zcfree + 0x0)%Z)))]) by zs_over_zc ZZF RP' PLC.
        assert (Y80 : rw_cells psegsUS m2 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_zc ZOP RP' PLC.
        assert (Y88 : rw_cells psegsUS m2 (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]) by zm2 K88 MU WM RP' PLC.
        assert (Y92 : rw_cells psegsUS m2 (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)]) by zm2 K92 MU WM RP' PLC.
        assert (Y96 : rw_cells psegsUS m2 (pv + 96) [C8 v96]) by zm2 K96 MU WM RP' PLC.
        assert (Y104 : rw_cells psegsUS m2 (pv + 104) [C8 v104]) by zm2 K104 MU WM RP' PLC.
        apply ZiRepU.wr_at_strm_parts;
          [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 Y16)| exact (proj2 Y24)| exact (proj2 Y32)
          | exact (proj2 Y36)| exact (proj2 Y40)| exact (proj2 Y48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
          | exact (proj2 Y80)| exact (proj2 Y88)| exact (proj2 Y92)| exact (proj2 Y96)| exact (proj2 Y104)]. }
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact BRK0|]. split; [exact FRM'|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZiStmtDU.ZI_TICKS; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP'|].
      split; [reflexivity|].
      split; [unfold dd_tick in AEF'; exact AEF'|].
      split; [exact MI'|]. split; [exact ST'|]. split; [rewrite ?GB1; exact ERR'|]. split; [exact AUX'|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
          constructor; [right; cbn [fst snd]; split; lia|].
          constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE'; left; lia|].
          constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE'; left; lia|].
          constructor.
        - eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha]. }
      split; [exact WZ2|].
      cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm]. split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; reflexivity.
  Qed.

  Lemma init_zc_e_head :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (errv : word)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m1 : mem)
      (AR : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_armed) [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsUS m1 ((addr! AddrUS.d_tramp_armed) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsUS m1 (addr! AddrUS.d_tramp_ext) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (BRK0 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsUS m1)
      (URO : ArmStmtSU.prelro_cells0 m)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= (addr! AddrUS.img_lo) \/ (addr! AddrUS.img_hi) <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ (addr! AddrUS.img_hi) <= pv /\ ATOP <= pv)
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v48 : word)
      (Z48 : rw_cells psegsUS m1 (pv + 48) [C8 v48])
      (v56 : word)
      (ZZA : rw_cells psegsUS m1 (pv + 64) [C8 z64])
      (ZZF : rw_cells psegsUS m1 (pv + 72) [C8 z64])
      (ZOP : rw_cells psegsUS m1 (pv + 80) [C8 z64])
      (v96 : word)
      (v104 : word)
      (LJ2 : length junk2 = 24%nat)
      (ZKh : hide (rw_cells psegsUS m pv [C8 nin] /\ rw_cells psegsUS m (pv + 8) [C4 z64] /\ rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)] /\ rw_cells psegsUS m (pv + 16) [C8 v16] /\ rw_cells psegsUS m (pv + 24) [C8 v24] /\ rw_cells psegsUS m (pv + 32) [C4 v32] /\ rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)] /\ rw_cells psegsUS m (pv + 40) [C8 v40] /\ rw_cells psegsUS m (pv + 56) [C8 v56] /\ rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)] /\ rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)] /\ rw_cells psegsUS m (pv + 96) [C8 v96] /\ rw_cells psegsUS m (pv + 104) [C8 v104]))
      (ERRh : hide (rw_cells psegsUS m RERRNO [C4 errv]))
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegsUS m m1)
      (ST : stk psegsUS m1 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegsUS m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    evt psegsUS (fun ms' : machine_state => implM psegsUS (match sbind (zalloc (hooksD req_zc G0) 1 SIZEOF_inflate_state) (fun r : option (Prog.blk * (Z -> Z)) => match r with | Some (b, _) => sbind (Inflate.inflateReset2 ivar_16 (hooksD req_zc G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS) (fun '(s, z, ret) => if negb (ret =? Z_OK) then sbind (zfree (hooksD req_zc G0) b) (fun _ : () => ZIface.sret (None, zret0 z ret)) else ZIface.sret (Some s, zret0 z ret)) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then Z_to_bv 64 12 else errv)] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIU.ziicX pv) m m' /\ wr_at psegsUS m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepU.srep_inf_h ZRepU.HK_ZC m' (LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (Z.land pv 7))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (-6))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 49)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (addr! (AddrUS.f_inflateInit_ + 0x3c))) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 Z48 v56 ZZA ZZF ZOP v96 v104 LJ2 ZKh ERRh MU WM ST junk FR0.
    pose proof (@ATOP_lo rc) as AL.
    zstep. zstep. zstep. first [blit | idtac]. zstep. zstep. zstep. zstep. zstep. zstep. first [blit | idtac].
    zstep. zstep. zstep. zstep.
                                                                                                             
                                
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
                                                                           
    match type of MU with munch _ _ ?mm => first [constr_eq mm m1 | rename mm into m1] end.
                             
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; lia).
    unfold hide in ERRh.
    assert (ERR0 : rw_cells psegsUS m1 RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; unfold RERRNO; simpl_sizes; lia]. }
    assert (WOKS : Forall (rclient_write_ok (LB ++ LBL))
                     [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)]).
    { constructor; [left; cbn [fst]; lia| constructor; [| constructor; [| constructor]]]; zplc PLC. }
    assert (HP0 : RHEAP st (LB ++ LBL) m1) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WOKS]).
    assert (AUX0 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]. }
    assert (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (symaddr ((SymUS.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab).
    { unfold hook_preR. rewrite USP.
      split; [exact HP0|].
      split; [unfold aef_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]|].
      split; [exact ERR0|]. split; [exact AUX0|]. split; [exact MI|].
      split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 32) with h by lia; exact ST end|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
      split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
    -                                                 
      exact (init_zc_e_den d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 v56 v96 v104 LJ2 ZKh ERRh MU WM ST junk FR0 Z48 ZZA ZOP ZZF USP ERR0 WOKS HP0 AUX0 HPR1 GB1).
    -                                    
      exact (init_zc_e_gr1 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 v56 v96 v104 LJ2 ZKh ERRh MU WM ST junk FR0 Z48 ZZA ZOP ZZF USP ERR0 WOKS HP0 AUX0 HPR1 GB1).
  Qed.

  Theorem init__zc_e : ZcHkStmtIUE.inflateInit__zcU_e.
  Proof.
    unfold ZcHkStmtIUE.inflateInit__zcU_e. intros until junk2.
    intros HP LBL0 AEF ERR BRK0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    unfold ZiStmtDU.ZI_STACK_U in LOSP. unfold ZiStmtDU.ZI_TICKS in AN1.
    unfold ZiStmtDU.ZSTRM_SIZE', ZiStmtDU.U_ZLIB_VERSION_STR', ZiStmt2DU.U_INFLATEINIT_ in *.
    rename PVBLK into PLC.
    assert (PVB : (pv + 112 <= ATOP /\ (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv))
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrUS.img_hi <= pv /\ ATOP <= pv)).
    { destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)]; [left| right; lia].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP PBin) as (QB0 & QB1 & QB2 & QB3 & QB4). lia. }
                                                                                                                 
                                                                
    destruct (zc_split m pv nin junk1 junk2 ZSF)
      as (Z0 & Z8 & Z12 & (v16 & Z16) & (v24 & Z24) & (v32 & Z32) & Z36 & (v40 & Z40) & (v48 & Z48) & (v56 & Z56)
          & ZZA & ZZF & ZOP & Z88 & Z92 & (v96 & Z96) & (v104 & Z104)).
    assert (LJ2 : length junk2 = 24%nat) by (destruct ZSF as [[W _] _]; cbn in W; lia).
    clear ZSF.
                                                                    
    assert (ZKh : hide (rw_cells psegsUS m pv [C8 nin] /\ rw_cells psegsUS m (pv + 8) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegsUS m (pv + 12) [CB 4 (ZiInitCellU.sl junk1 0 4)] /\ rw_cells psegsUS m (pv + 16) [C8 v16]
               /\ rw_cells psegsUS m (pv + 24) [C8 v24] /\ rw_cells psegsUS m (pv + 32) [C4 v32]
               /\ rw_cells psegsUS m (pv + 36) [CB 4 (ZiInitCellU.sl junk1 24 4)] /\ rw_cells psegsUS m (pv + 40) [C8 v40]
               /\ rw_cells psegsUS m (pv + 56) [C8 v56] /\ rw_cells psegsUS m (pv + 88) [CB 4 (ZiInitCellU.sl junk2 0 4)]
               /\ rw_cells psegsUS m (pv + 92) [CB 4 (ZiInitCellU.sl junk2 4 4)] /\ rw_cells psegsUS m (pv + 96) [C8 v96]
               /\ rw_cells psegsUS m (pv + 104) [C8 v104])) by (unfold hide; tauto).
    clear Z0 Z8 Z12 Z16 Z24 Z32 Z36 Z40 Z56 Z88 Z92 Z96 Z104.
    assert (ERRh : hide (rw_cells psegsUS m RERRNO [C4 errv])) by exact ERR. clear ERR.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    rewrite (zlogD_ii d).                                                           
    unfold zliftD. apply implM_getD'. unfold Inflate.inflateInit2_m.
    apply implM_prefix'.
                                               
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
                                                                                                                  
                                            
    zstep. zstep. bf B0. zstep. zstep. bf B1. zstep. zstep. zstep. bf B2. zstep. bf B3.
    zstep. zstep. first [br_f_by BA ltac:(apply BA; apply land7_mod8; lia); try clear BA | idtac].
                                                                                                              
                                                                                                                         
    exact (init_zc_e_head d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP LBL0 m1 AR NC EL rest RL EXT BRK0 AUX MI URO ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB v16 v24 v32 v40 v48 Z48 v56 ZZA ZZF ZOP v96 v104 LJ2 ZKh ERRh MU WM ST junk FR0).
  Qed.
End InitZc.
