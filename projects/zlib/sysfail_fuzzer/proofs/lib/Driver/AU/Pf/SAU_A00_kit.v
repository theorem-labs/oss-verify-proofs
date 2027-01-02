(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA RtCellsA Callee6a CalleeI6a CalleeF6a GlobShzA GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_zallocA A_strlenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import zinfo_siteSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 
Definition rslackA0 (A : Z) (n : nat) : list byte :=
  map (fun i => match seg_rom psegsAUS (Mem.wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n).
Lemma rslackA0_length : forall A n, length (rslackA0 A n) = n.
Proof. intros. unfold rslackA0. rewrite length_map, length_seq. reflexivity. Qed.

 
Lemma zver_rowA0 : In (SAU_ZVERSION, zlength zlibVersion_m + 1) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A.
Proof.
  assert (H : existsb (fun g => (fst g =? SAU_ZVERSION) && (snd g =? zlength zlibVersion_m + 1))
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A = true)
    by (vm_compute; reflexivity).
  apply existsb_exists in H. destruct H as ([P n] & IN & E). cbn [fst snd] in E.
  apply andb_prop in E. destruct E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst P n. exact IN.
Qed.

Lemma zver_nrelroA0 : ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA SAU_ZVERSION.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA, SAU_ZVERSION. lia. Qed.

Lemma zver_lenA0 : zlength zlibVersion_m = 3.
Proof. vm_compute. reflexivity. Qed.

Section ZStrA0.
  Context {rc : runConstT}.

   
  Definition zstr_okA0 (m : word -> option byte) (P : Z) (str : list Z) : Prop :=
    bytes_at psegsAUS m P (to_bytes str ++ Z_to_bv 8 0 :: rslackA0 (P + zlength str + 1) 7)
    /\ ~ In (Z_to_bv 8 0) (to_bytes str) /\ Forall (fun b => 0 <= b < 256) str.

  Lemma zver_romA0 : forall m, mem_inv psegsAUS m -> zstr_okA0 m SAU_ZVERSION zlibVersion_m.
  Proof.
    intros m MI. unfold SAU_ZVERSION. split; [| split].
    - apply Mem.ro_bytes_at; [exact MI| lia| vm_compute; intros H; discriminate H
                             | apply ro_bytes_b_sound; vm_compute; reflexivity].
    - cbv; intros H; decompose [or] H; try discriminate; contradiction.
    - cbv; repeat first [apply Forall_nil| apply Forall_cons; [split; [discriminate| reflexivity]|]].
  Qed.
End ZStrA0.

Section KitA0.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Local Ltac klia :=
    unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, HIGHMEM_LO, SAU_DS_FRAME,
      SAU_ZVERSION in *; lia.

  

  Lemma strlen_ok_ofA0 : forall F FB RNG (d : DS) s m c LA LBL errv,
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F RNG ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    A_strlenA.strlen_okA RNG m (ac_s1 F) SAU_ZVERSION (to_bytes zlibVersion_m)
      (rslackA0 (SAU_ZVERSION + zlength zlibVersion_m + 1) 7).
  Proof using Type.
    intros F FB RNG d s m c LA LBL errv AOK ESP FP MO.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & _).
    unfold arm_ctxA, push_fkA in HP, STK, SZ0. cbn [ac_sp ac_lo ac_L ac_lb ac_fk] in HP, STK, SZ0.
    destruct (zver_romA0 m MI) as (BA & NN & FBY).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOKs as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct GLOB as (GTAB & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_okA m SAU_ZVERSION (zlength zlibVersion_m + 1)
                GTAB zver_rowA0 zver_nrelroA0) as (SHZ & AW).
    pose proof zver_lenA0 as ZL.
    assert (LS : Z.of_nat (length (to_bytes zlibVersion_m)) = zlength zlibVersion_m)
      by (unfold to_bytes, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength; rewrite length_map; reflexivity).
    pose proof (rslackA0_length (SAU_ZVERSION + zlength zlibVersion_m + 1) 7) as LK.
    unfold A_strlenA.strlen_okA.
    split.
    { assert (E : (length (to_bytes zlibVersion_m) + S (length (rslackA0 (SAU_ZVERSION + zlength zlibVersion_m + 1) 7)))%nat
                  = length (to_bytes zlibVersion_m ++ Z_to_bv 8 0 :: rslackA0 (SAU_ZVERSION + zlength zlibVersion_m + 1) 7))
        by (rewrite length_app; reflexivity).
      rewrite E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_rdn psegsAUS m SAU_ZVERSION _ 0 _ BA (le_n _)) as R.
      cbn [skipn] in R. rewrite firstn_all, Z.add_0_r in R. exact R. }
    rewrite LS, LK. change (Z.of_nat 7) with 7. rewrite ZL in *.
    split; [exact NN|].
    split; [pose proof (Z.mod_pos_bound (- (SAU_ZVERSION + 3 + 1)) 8 ltac:(lia)); lia|].
    split; [klia|]. split; [klia|].
    split; [exact SHZ|]. split; [exact AW|]. split; [exact RTC|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobRelroHeapA.rtsl_heapA; exact HP|].
    split; [exact MI|]. split; [klia|]. split; [klia|].
    split. { unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZ0]; klia. }
    split. { eapply A_zallocA.stk_mapped; [exact STK| | |]; klia. }
    split; [left; klia|].
    split; [exact FIMG|].
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| klia| klia]. }
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMG| klia| klia]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMGS| |];
      rewrite ?shadow_of_div, ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB, SAU_ZVERSION; Z.div_mod_to_equations; lia.
  Qed.
End KitA0.
