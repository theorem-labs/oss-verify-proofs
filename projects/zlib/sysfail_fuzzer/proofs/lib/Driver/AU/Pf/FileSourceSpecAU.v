(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_fill PA_stageSU H_stageSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileWalkAU FileJoinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Local Notation wz z := (Z_to_bv 64 z).

 
Definition SC_SH29 : Z := Z.shiftr AddrAUS.d_sc_file 3 + SHB.
Lemma sc_file_facts29 :
  0 < AddrAUS.d_sc_file /\ AddrAUS.d_sc_file + 65536 <= SHB /\ AddrAUS.d_sc_file mod 8 = 0
  /\ SHB <= SC_SH29 /\ SC_SH29 + 8192 <= HIGHMEM_LO
  /\ AddrAUS.img_lo <= AddrAUS.d_sc_file /\ AddrAUS.d_sc_file + 65536 <= AddrAUS.img_hi
  /\ shadow_of AddrAUS.img_lo <= SC_SH29 /\ SC_SH29 + 8192 <= shadow_of AddrAUS.img_hi
  /\ AddrAUS.d_sc_file + 65536 <= 2^47.
Proof.
  repeat split; first [ (apply Z.ltb_lt; vm_compute; reflexivity) | (apply Z.leb_le; vm_compute; reflexivity)
                      | (apply Z.eqb_eq; vm_compute; reflexivity) ].
Qed.
 
Lemma mf_rng29 : forall k (d0 d : DS) x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d0 (sd_rng d x).
Proof. intros k d0 d x M. destruct M. destruct d. constructor; cbn in *; assumption. Qed.

Section Arm29Fill.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Definition bd_post29 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (n : N) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret29 F FB rcw SA29_RET_BND (wz (Z.of_N n)) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st29c librep hp AI F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room29 d0 0 d' /\ Z.of_N n < 65536 /\ mv_rng c' = d_rng d'.

   
  Definition BND29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (rcw : word)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d s m c sv -> room29 d0 0 d -> frm0 fc ->
    implMDA RNG (dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz SC_FILE d) s
      (fun r s' RNG' ms' => bd_post29 F FB RNG d0 m sv rcw s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB rcw (wz SA29_RET_BND) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 65536) a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)).

   
  Definition SCFILE29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (n : Z),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d s m c sv -> 0 <= n <= 65536 ->
    u8ro psegsAUS m SC_SH29 (repeat (Z_to_bv 8 0) 8192) /\ src_win29 F RNG m AddrAUS.d_sc_file n.

  

  Definition FILLMINV29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem)
      (c : vmc) (n x : Z) (bs : list byte),
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> 0 < n < 65536 -> 0 <= x < 2^64 ->
    munch [(V_A F + 168, V_A F + 176); (AddrAUS.d_sc_file, AddrAUS.d_sc_file + n);(ac_s1 F-16,ac_s1 F)] m m' -> wmono psegsAUS m m' ->
    mem_inv psegsAUS m' -> VAT psegsAUS m' (V_A F) (set_rng c x) ->
    rw_cells psegsAUS m' AddrAUS.d_sc_file [CB (Z.to_nat n) bs] ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_rng d x) s m' (set_rng c x)
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.

   
End Arm29Fill.
