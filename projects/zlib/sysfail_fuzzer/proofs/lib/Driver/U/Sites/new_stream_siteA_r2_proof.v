(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require zalloc_siteA_r2_proof zinl_close2O_r2 zinl_close2O_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zinl_grantO_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import new_stream_siteA_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Definition NS_ENTRY : Z := AddrUS.f_new_stream.
Definition NS_RET_Z : Z := (addr! (AddrUS.f_new_stream + 0x10)).    

 
Lemma ns_w_entry : forall (Q : machine_state -> Prop) (SP : Z) (w0 w1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP + -16 -> SP <= 2^64 -> rw_cells psegsUS m (SP + -16) [C8 w0; C8 w1] -> mem_inv psegsUS m ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + -16) [C8 w0; C8 x1] -> munch [(SP + -16, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 NS_RET_Z) (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_zalloc) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 NS_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB FR MI K. unfold NS_ENTRY, NS_RET_Z in *.
  pose proof (munch_refl [(SP + -16, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; [exact FR| exact MU| exact WM| assumption].
Qed.

 
Lemma ns_w_null : forall (Q : machine_state -> Prop) (SP : Z) (w0 x1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP + -16 -> SP <= 2^64 -> rw_cells psegsUS m (SP + -16) [C8 w0; C8 x1] ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc x1) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 NS_RET_Z) (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 NS_RET_Z) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB FR K. unfold NS_RET_Z in *.
  zstep. try (let B := fresh "B" in br_t B; try clear B).
  zstep. zstep.
  try (replace (SP + -16 + 16) with SP by lia).
  zstep. exact K.
Qed.

 
Lemma ns_w_fill : forall (Q : machine_state -> Prop) (SP s : Z) (w0 x1 z0 z1 z2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP + -16 -> SP <= 2^64 -> 0 < s -> s + 112 <= SP + -16 -> s mod 8 = 0 ->
  rw_cells psegsUS m (SP + -16) [C8 w0; C8 x1] -> rw_cells psegsUS m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->
  rw_cells psegsUS m (s + 64) [C8 z0; C8 z1; C8 z2] -> mem_inv psegsUS m ->
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     rw_cells psegsUS m' (s + 64) [C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0)] ->
     munch [(s + 64, s + 88)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) z11 z12 z13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 NS_RET_Z) (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 NS_RET_Z) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB S0 SB S8 FR FA ZS MI K. unfold NS_RET_Z, PDSL_STATICS in *.
  lazymatch type of FA with rw_cells _ _ ?a _ => let v := eval vm_compute in a in change a with v in FA end.
  pose proof (munch_refl [(s + 64, s + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. let B := fresh "B" in br_f B; try clear B.
  zstep. zstep. rewrite (land7_mod8 s) by lia. let B := fresh "B" in br_f B; try clear B.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep.
   
  zstep. zstep.
  try (replace (SP + -16 + 16) with SP by lia).
  zstep.
  eapply K; [exact ZS| exact MU| exact WM| assumption].
Qed.

 
 
 
 
Lemma zero112_split : forall m A,
  rw_cells psegsUS m (A + 16) [CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))] ->
  rw_cells psegsUS m (A + 16) [CB 64 (repeat (Z_to_bv 8 0) 64)]
  /\ (exists z0 z1 z2 : word, rw_cells psegsUS m (A + 16 + 64) [C8 z0; C8 z1; C8 z2])
  /\ rw_cells psegsUS m (A + 16 + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)].
Proof.
  intros m A H.
  pose proof (rw_cells_split_CB psegsUS m (A + 16) [] 112 (repeat (Z_to_bv 8 0) 112) [] [64; 24; 24]%nat H eq_refl) as S.
  cbn [mk_CB_cells app] in S.
  pose proof (proj1 (rw_cells_app psegsUS m (A + 16) [_] _) S) as [S1 S23].
  pose proof (proj1 (rw_cells_app psegsUS m _ [_] _) S23) as [S2 S3].
  cbn [cells_size csize Nat.add] in S2, S3. change (Z.of_nat 64) with 64 in S2, S3. change (Z.of_nat 24) with 24 in S3.
  split; [exact S1|]. split.
  - pose proof (rw_cells_cb_wordsSU m (A + 16 + 64) [] 3 _ [] S2) as W. cbn [zcells zjunks app] in W.
    eexists _, _, _. exact W.
  - replace (A + 16 + 64 + 24) with (A + 16 + 88) in S3 by lia. exact S3.
Qed.

 
Lemma zfresh_join : forall m A,
  rw_cells psegsUS m (A + 16) [CB 64 (repeat (Z_to_bv 8 0) 64)] ->
  rw_cells psegsUS m (A + 16 + 64) [C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0)] ->
  rw_cells psegsUS m (A + 16 + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
  rw_cells psegsUS m (A + 16) ZiStmtDU.fresh_zstream_cells'.
Proof.
  intros m A R1 R2 R3.
  replace ZiStmtDU.fresh_zstream_cells' with
    ([CB 64 (repeat (Z_to_bv 8 0) 64)] ++ ([C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0)]
     ++ [CB 24 (repeat (Z_to_bv 8 0) 24)])) by reflexivity.
  apply (proj2 (rw_cells_app psegsUS m _ _ _)). split; [exact R1|].
  cbn [cells_size csize Nat.add]. change (Z.of_nat 64) with 64.
  apply (proj2 (rw_cells_app psegsUS m _ _ _)). split; [exact R2|].
  cbn [cells_size csize Nat.add]. change (Z.of_nat 24) with 24.
  replace (A + 16 + 64 + 24) with (A + 16 + 88) by lia. exact R3.
Qed.

 
 
 
 
Lemma presSU_headV {rc : runConstT} : forall F st L m m' W,
  RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> munch W m m' -> wmono psegsUS m m' ->
  Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F - SU_DS_FRAME)
                            \/ (ac_sp F + SU_V_OFF <= fst iv /\ snd iv <= ac_sp F + SU_V_OFF + 648)) W ->
  presSU F (winVSU F) m m'.
Proof.
  intros F st L m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F - SU_DS_FRAME <= x /\ ~ winVSU F x)) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. unfold winVSU, SU_V_OFF, SU_DS_FRAME in *. lia. }
  unfold pclientSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. split; assumption.
  - destruct HC as (b & Hb & Hr).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. left. lia.
  - unfold ralloc_static in NU. apply OUT. left. lia.
Qed.

 
Lemma fresh_apartW {rc : runConstT} : forall st (LB LA LBL : list block) (b b' : block) m,
  RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof.
  intros st LB LA LBL b b' m HP Hb'.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
  { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
  cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
  assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP);
    [apply in_or_app; right; left; reflexivity| | exact NE].
  apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
Qed.

 
Lemma presSU_fresh14 {rc : runConstT} : forall F st LA LBL (p : bptr) (A : Z) m m' W,
  RHEAP st (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL) m -> suactx_ok F -> rblock_range A (16 + 112) ->
  munch W m m' -> wmono psegsUS m m' ->
  Forall (fun iv : Z * Z => A <= fst iv /\ snd iv <= A + 128) W -> presSU F (winVSU F) m m'.
Proof.
  intros F st LA LBL p A m m' W HP AOK BR MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
  unfold SU_TR_FRAME, ARM_STACK_SU in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < A \/ A + 128 <= x) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. lia. }
  unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, SU_V_OFF, SU_DS_FRAME, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. lia.
  - destruct HC as (b & Hb & Hr).
    pose proof (fresh_apartW st (ac_lb F) LA LBL (p, A, 16 + 112) b m HP ltac:(apply in_or_app; left; exact Hb)) as D.
    cbn [blk_addr blk_size fst snd] in D. apply OUT. lia.
  - apply OUT. lia.
Qed.

Lemma mod16_down16 : forall sp, sp mod 16 = 0 -> (sp + -16) mod 16 = 0.
Proof. intros sp H. replace (sp + -16) with (sp + -1 * 16) by lia. rewrite Z_mod_plus_full. exact H. Qed.

 
 
 
Theorem new_stream_siteA_r2_proof {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlibS.zobj -> Z -> Prop) : new_stream_siteA_r2_stmt librep hp.
Proof.
  intros LR_FRAME LR_VM LR_ARENA MALLOC TW. unfold new_stream_siteA_r2_body.
  intros F d st m c sp FR fc x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
         AOK MI DI FAR SPLO SPHI SP16 RA FRM.
  pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                    & SYS & SB & MEMI & ST & AUX & GZ).
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold SU_TR_FRAME, ARM_STACK_SU, ZALLOC_STACK, RMALLOC_STACK in *.
  assert (DSF : 0 <= SU_DS_FRAME) by (unfold SU_DS_FRAME; lia).
  assert (VOF : 0 <= SU_V_OFF) by (unfold SU_V_OFF; lia).
   
  destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL STH].
  destruct (stk_carve psegsUS m (ac_lo F) sp 16 STL ltac:(lia)) as [STL2 [junk JK]].
  replace (sp - Z.of_nat 16) with (sp + -16) in STL2, JK by lia.
  pose proof (rw_cells_cb_wordsSU m (sp + -16) [] 2 junk [] JK) as JW. cbn [zcells zjunks app] in JW.
  set (w0 := zjunk (firstn 8 junk)) in JW. set (w1 := zjunk (firstn 8 (skipn 8 junk))) in JW.
  destruct (stk_carve psegsUS m sp (ac_sp F) (Z.to_nat (ac_sp F - sp)) STH ltac:(lia)) as [_ [jh JH]].
  replace (ac_sp F - Z.of_nat (Z.to_nat (ac_sp F - sp))) with sp in JH by lia.
   
  unfold wz. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
  eapply (ns_w_entry _ sp (Z_to_bv 64 w0) (Z_to_bv 64 w1) m FR fc); [lia| lia| exact JW| exact MEMI|].
  intros m1 JW1 MU1 WM1 MI1. apply evt_done.
  assert (STa : stk psegsUS m1 (ac_lo F) (sp + -16)) by (eapply stk_transport_disjoint; [exact STL2| exact MU1| exact WM1| cbn; lia]).
  assert (FRK01 : forall A0 cs, rw_cells psegsUS m A0 cs -> sp <= A0 -> rw_cells psegsUS m1 A0 cs).
  { intros A0 cs H HA. eapply rw_cells_transport; [exact H| exact MU1| exact WM1|]. cbn. lia. }
  assert (PR01 : presSU F (winVSU F) m m1).
  { eapply (presSU_headV F st (LA ++ LBL) m m1 _); [exact HP| exact AOK| exact MU1| exact WM1|].
    constructor; [left; cbn [fst snd]; lia| constructor]. }
  assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
  { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vcells_size. cbn. lia. }
  assert (STb : stk psegsUS m1 (sp + -16) sp).
  { pose proof (stk_of_rw_cells psegsUS m1 _ _ JW1) as X. cbn [cells_size csize Nat.add] in X.
    replace (sp + -16 + Z.of_nat 16) with sp in X by lia. exact X. }
  assert (JH1 : rw_cells psegsUS m1 sp [CB (Z.to_nat (ac_sp F - sp)) jh]) by (apply FRK01; [exact JH| lia]).
  assert (STc : stk psegsUS m1 sp (ac_sp F)).
  { pose proof (stk_of_rw_cells psegsUS m1 _ _ JH1) as X. cbn [cells_size csize] in X.
    replace (sp + Z.of_nat (Z.to_nat (ac_sp F - sp) + 0)) with (ac_sp F) in X by lia. exact X. }
  assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [eapply stk_merge; [exact STa| exact STb| lia]| exact STc| lia]).
   
  assert (ABO : arena_blocks_of d LA).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_blocks_of. exact CH. }
  assert (CEND : ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (unfold zlength in *; lia).
  assert (WB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow [(sp + -16, sp)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1
                [(sp + -16, sp)] c c LA LBL
                V REL WF CH SCR HP BRK LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX GZ
                AOK IB3 CEND ABO MU1 WM1 WB MI1 ST1 V1 REL WF
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as MC1.
  pose proof MC1 as (LA1 & LBL1 & V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & BRK1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                     & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1' & AUX1 & GZ1).
  lazymatch type of GZ1 with _ /\ _ => destruct GZ1 as [GZ1 ASTRm1] | _ => idtac end.
   
  change SIZEOF_z_stream with (Z.to_N 112).
  eapply implM_post_evt.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof librep hp
              LR_FRAME LR_VM LR_ARENA MALLOC TW F d st m1 c LA1 LBL1 (sp + -16) 112 FR fc).
    - exact AOK.
    - exact V1'.
    - exact REL1.
    - exact WF1.
    - exact CH1.
    - exact SCR1.
    - exact HP1.
    - exact BRK1.
    - exact LR1.
    - exact AEF1.
    - exact SO1.
    - exact PAY1.
    - exact CFG1.
    - exact IB11.
    - exact IB21.
    - exact IB31.
    - exact ERR1.
    - exact UP1.
    - exact UR1.
    - exact SYS1.
    - exact SB1.
    - exact MEMI1.
    - exact AUX1.
    - exact STa.
    - unfold ZALLOC_STACK, RMALLOC_STACK. lia.
    - lia.
    - apply mod16_down16. exact SP16.
    - lia.
    - exact FRM. }
  intros [ok d'] st' ms' PO.
  destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & ZC & BRK2 & CASE).
  pose proof ZC as (MI2 & ST2 & ERR2 & AUX2 & SOE & AEF2 & SO2 & PAY2 & CFG2 & UP2 & UR2 & SYS2 & SB2 & FRK2 & PR12 & RP12).
  replace (ret_pc (Z_to_bv 64 NS_RET_Z)) with (Z_to_bv 64 NS_RET_Z) by (apply bv_eq; vm_compute; reflexivity).
   
  assert (JW2 : rw_cells psegsUS m2 (sp + -16) [C8 (Z_to_bv 64 w0); C8 x1]) by (apply FRK2; [exact JW1| lia| cbn; lia]).
  assert (JH2 : rw_cells psegsUS m2 sp [CB (Z.to_nat (ac_sp F - sp)) jh]) by (apply FRK2; [exact JH1| lia| cbn [cells_size csize]; lia]).
  assert (STb2 : stk psegsUS m2 (sp + -16) sp).
  { pose proof (stk_of_rw_cells psegsUS m2 _ _ JW2) as X. cbn [cells_size csize Nat.add] in X.
    replace (sp + -16 + Z.of_nat 16) with sp in X by lia. exact X. }
  assert (STc2 : stk psegsUS m2 sp (ac_sp F)).
  { pose proof (stk_of_rw_cells psegsUS m2 _ _ JH2) as X. cbn [cells_size csize] in X.
    replace (sp + Z.of_nat (Z.to_nat (ac_sp F - sp) + 0)) with (ac_sp F) in X by lia. exact X. }
  assert (ST2' : stk psegsUS m2 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [eapply stk_merge; [exact ST2| exact STb2| lia]| exact STc2| lia]).
  assert (PR02 : presSU F (winVSU F) m m2).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR01| exact PR12]. }
  assert (FRK02 : forall A0 cs, rw_cells psegsUS m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                  rw_cells psegsUS m2 A0 cs).
  { intros A0 cs H HA HB. apply FRK2; [apply FRK01; [exact H| exact HA]| lia| exact HB]. }
  destruct ok.
  2:{  
    destruct CASE as (-> & -> & V2 & CH2 & SCR2 & HP2 & LR2).
    eapply (ns_w_null _ sp (Z_to_bv 64 w0) x1 m2 FR fc); [lia| lia| exact JW2|].
    apply evt_done. unfold new_streamA_post.
    exists t0, t1, t2, (wz 0), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m2.
    split; [reflexivity|]. split; [exact SOE|]. split; [exact FRK02|]. split; [exact PR02|].
    split; [reflexivity|]. split; [reflexivity|].
    exists LA1, LBL1.
    split; [exact V2|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact CH2|]. split; [exact SCR2|].
    split; [exact HP2|]. split; [exact BRK2|]. split; [exact LR2|]. split; [exact AEF2|]. split; [exact SO2|].
    split; [exact PAY2|]. split; [exact CFG2|].
    split; [exact IB11|]. split; [exact IB21|]. split; [exact IB31|]. split; [exact ERR2|]. split; [exact UP2|]. split; [exact UR2|].
    split; [exact SYS2|]. split; [exact SB2|].
    split; [exact MI2|]. split; [exact ST2'|]. split; [exact AUX2|].
    first [ exact GZ1
          | split; [ exact GZ1
                   | destruct ASTRm1 as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *;
                     eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells _ _ _ m1 m2);
                     [ exact RP12
                     | exact CK
                     | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range; right; left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia
                     | intros a Ha; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
                       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al; try (unfold SU_V_OFF); lia ] ] ]. }
   
  destruct CASE as (p & A & -> & -> & RBR & LIVE & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & ZB2).
  pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
  assert (G : zinl_grantP librep hp F d st c LA1 LBL1 m1 (sp + -16) 112 st' m2 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) p A).
  { unfold zinl_grantP. split; [exact ZC|]. split; [reflexivity|]. split; [exact RBR|]. split; [exact LIVE|]. split; [exact V2|].
    split; [exact REL2|]. split; [exact WF2|]. split; [exact CH2|]. split; [exact SCR2|]. split; [exact HP2|].
    split; [exact BRK2|]. split; [exact LR2| exact ZB2]. }
  destruct (zero112_split m2 A ZB2) as (Z64 & (z0 & z1 & z2 & ZH) & Z24).
  assert (FAR1 : rw_cells psegsUS m1 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
  { eapply rw_cells_transport; [exact FAR| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]. }
  assert (FAR2 : rw_cells psegsUS m2 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
  { eapply rpres_rw_cells; [exact RP12| exact FAR1
                           | unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS; right; left; cbn; lia
                           | intros a Ha; unfold vwin_al, SU_V_OFF, PDSL_STATICS in *; cbn in Ha; lia]. }
   
  eapply (ns_w_fill _ sp (A + 16) (Z_to_bv 64 w0) x1 z0 z1 z2 m2 FR fc);
    [lia| lia| lia| lia| clear - BA2; Z.div_mod_to_equations; lia| exact JW2| exact FAR2| exact ZH| exact MI2|].
  intros m3 z11 z12 z13 ZH3 MU3 WM3 MI3.
  apply evt_done. unfold new_streamA_post.
  exists t0, t1, t2, (wz (A + 16)), z11, z12, z13, a4, a5, a6, a7, t3, t4, t5, t6, m3.
  split; [reflexivity|]. split; [exact SOE|].
  assert (DJ3 : forall A0 n, sp <= A0 -> disjoint_from [(A + 16 + 64, A + 16 + 88)] A0 n) by (intros A0 n HA; cbn; lia).
  split; [intros A0 cs H HA HB; eapply rw_cells_transport; [exact (FRK02 A0 cs H HA HB)| exact MU3| exact WM3| apply DJ3; exact HA]|].
  assert (PR23 : presSU F (winVSU F) m2 m3).
  { eapply (presSU_fresh14 F st' LA1 LBL1 p A m2 m3 _); [exact HP2| exact AOK| exact RBR| exact MU3| exact WM3|].
    constructor; [cbn [fst snd]; lia| constructor]. }
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR02| exact PR23]|].
  exists p, A. split; [reflexivity|]. split; [reflexivity|]. split; [exact RBR|]. split; [exact LIVE|].
  assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2'| exact MU3| exact WM3| cbn; lia]).
  assert (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) (zgrow_c c A (16 + 112))).
  { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3|].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vcells_size. cbn. lia. }
  split.
  -  
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zinl_close2O_r2_proof.zinl_close2O_r2_proof librep hp LR_FRAME
              F d (zgrant d p (16 + 112)) st st' m1 m2 m3 _ c (zgrow_c c A (16 + 112)) LA1 LBL1
              (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) p A 112 (sp + -16)).
    + exact AOK.
    + exact IB11.
    + exact IB21.
    + exact IB31.
    + exact G.
    + lia.
    + lia.
    + first [ exact GZ1
            | split; [ exact GZ1
                     | destruct ASTRm1 as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *;
                       eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells _ _ _ m1 m2);
                       [ exact RP12
                       | exact CK
                       | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range; right; left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                         unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia
                       | intros a Ha; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
                         unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al; try (unfold SU_V_OFF); lia ] ] ].
    + exact MU3.
    + exact WM3.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zinl_close2O_r2.wgrow.
      constructor; [right; right; cbn [fst snd]; lia| constructor].
    + exact MI3.
    + exact ST3.
    + exact V3.
    + exact REL2.
    + exact WF2.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
  -  
    eapply zfresh_join.
    + eapply rw_cells_transport; [exact Z64| exact MU3| exact WM3| cbn; lia].
    + exact ZH3.
    + eapply rw_cells_transport; [exact Z24| exact MU3| exact WM3| cbn; lia].
Qed.
