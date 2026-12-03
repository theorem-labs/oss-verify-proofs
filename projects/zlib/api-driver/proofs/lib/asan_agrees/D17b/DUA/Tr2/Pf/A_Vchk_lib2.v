(*                          (api r2         , ASan pin          =                            , lps         ;                         ):
   D17b/DUA/Tr2/Pf/A_Vchk_lib2.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_Vchk_lib2, the second file of the
   A_V rows' shared helpers (as the UBSan U_Vchk_lib / U_Vchk_lib2 split): the VM reads at the ArmKitM2A level, under their
   11-15 names (        D17b/DUA/Sp/A_fr_V1A.v, replay count 0): u64f_eqV / u64f_fstV / u64f_sndV (l.127-133), u32f_inV
   (l.148), u32f_at_pcV (l.158), u8f_at_pcV (l.173), u64_simA (l.201). Asked for by               (row A_V5_SUB5,       ).
   The 11-15 module names KM / VU / U32 / HU are D17b/DUA/Tr2/Sp/ArmKitM2A, D17b/DUA/Tr2/Sp/A_vop_u64F, D17b/DU/Sp/U_u32,
   D17b/DU/Sp/H_u16, used here by their (partly) qualified names; no module alias is defined (importers keep theirs).
   It imports A_Vchk_lib (v5: fst_pairV / snd_pairV / u32_fun_u16V / u32_fun_inV). Definitions and lemmas only; no Section
   hypothesis. Symbol plus offset only (no address appears). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKitM2A A_vop_u64F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** the model's u64 read as its two u32 reads. Proved through the pair (a conversion `fst (u64f d) =?= _ + _`, or a
    `cbn [fst snd]` / `change` over these terms, unfolds the reads under it and does not finish: 11-15       P_u64) *)
Lemma u64f_eqV : forall (d : DS),
  ArmKitM2A.u64f d = (fst (ArmKitM2A.u32f d) + 4294967296 * fst (ArmKitM2A.u32f (snd (ArmKitM2A.u32f d))),
                      snd (ArmKitM2A.u32f (snd (ArmKitM2A.u32f d)))).
Proof. intros d. reflexivity. Qed.
Lemma u64f_fstV : forall (d : DS),
  fst (ArmKitM2A.u64f d) = fst (ArmKitM2A.u32f d) + 4294967296 * fst (ArmKitM2A.u32f (snd (ArmKitM2A.u32f d))).
Proof. intros d. rewrite (u64f_eqV d). exact (fst_pairV _ _). Qed.
Lemma u64f_sndV : forall (d : DS), snd (ArmKitM2A.u64f d) = snd (ArmKitM2A.u32f (snd (ArmKitM2A.u32f d))).
Proof. intros d. rewrite (u64f_eqV d). exact (snd_pairV _ _). Qed.

(** an in-frame u32 read at the model level: the four bytes, the cursor 4 on *)
Lemma u32f_inV : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> d_pc d + 4 <= d_fe d ->
  ArmKitM2A.u32f d = (zbyte_at (to_bytes (d_prog d)) (d_pc d) + 256 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 1)
                      + 65536 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 2) + 16777216 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 3),
                      sd_pc d (d_pc d + 4)).
Proof.
  intros d FB P0 P4. rewrite (ArmKitM2A.u32f_sim d FB) by lia.
  rewrite (u32_fun_inV (d_fe d) (to_bytes (d_prog d)) (d_pc d)) by lia.
  set (W := zbyte_at (to_bytes (d_prog d)) (d_pc d) + 256 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 1)
            + 65536 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 2) + 16777216 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 3)).
  rewrite (fst_pairV W (d_pc d + 4)), (snd_pairV W (d_pc d + 4)). reflexivity.
Qed.
Lemma u32f_at_pcV : forall (d : DS) p, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= p -> p + 4 <= d_fe d ->
  ArmKitM2A.u32f (sd_pc d p) = (zbyte_at (to_bytes (d_prog d)) p + 256 * zbyte_at (to_bytes (d_prog d)) (p + 1)
                                + 65536 * zbyte_at (to_bytes (d_prog d)) (p + 2) + 16777216 * zbyte_at (to_bytes (d_prog d)) (p + 3),
                                sd_pc d (p + 4)).
Proof.
  intros d p FB P0 P4. rewrite (u32f_inV (sd_pc d p) FB P0 P4). rewrite ArmKitM2A.sd_pc_sd_pc. reflexivity.
Qed.
Lemma u8f_at_pcV : forall (d : DS) p, p < d_fe d ->
  ArmKitM2A.u8f (sd_pc d p) = (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) p, sd_pc d (p + 1)).
Proof. intros d p LT. rewrite (ArmKitM2A.u8f_in (sd_pc d p) LT). rewrite ArmKitM2A.sd_pc_sd_pc. reflexivity. Qed.

(** dsl_vop_u64's value and record (four u16 reads) vs the model's dsl_u64 (two u32 reads) *)
Lemma u64_simA : forall (hp : option DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (ArmKitM2A.u64f d) = A_vop_u64F.u64_val4 c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (ArmKitM2A.u64f d)) (A_vop_u64F.vu4 c (to_bytes (d_prog d))) /\ vm_wf (snd (ArmKitM2A.u64f d))
  /\ snd (ArmKitM2A.u64f d) = sd_pc d (d_pc (snd (ArmKitM2A.u64f d))) /\ 0 <= fst (ArmKitM2A.u64f d) < 2^64.
Proof.
  intros hp PAY CFG d c REL WF.
  pose proof (vw_prog _ WF) as FB. pose proof (vw_cur _ WF) as CUR.
  pose proof (ArmKitM2A.u32f_range d FB ltac:(lia)) as (_ & PR1 & ES1).
  pose proof (ArmKitM2A.u32_simA hp PAY CFG d c REL WF) as (V1 & R1 & W1 & _ & _ & B1).
  assert (EP : d_prog (snd (ArmKitM2A.u32f d)) = d_prog d) by (rewrite ES1; cbn [d_prog sd_pc]; reflexivity).
  pose proof (vw_cur _ W1) as CUR1.
  pose proof (ArmKitM2A.u32f_range (snd (ArmKitM2A.u32f d)) ltac:(rewrite EP; exact FB) ltac:(lia)) as (_ & PR2 & ES2).
  pose proof (ArmKitM2A.u32_simA hp PAY CFG _ _ R1 W1) as (V2 & R2 & W2 & _ & _ & B2).
  rewrite EP in V2, R2.
  assert (EV4 : A_vop_u64F.vu4 c (to_bytes (d_prog d))
                = set_pc (set_pc c (U_u32.u32_pc c (to_bytes (d_prog d))))
                         (U_u32.u32_pc (set_pc c (U_u32.u32_pc c (to_bytes (d_prog d)))) (to_bytes (d_prog d)))).
  { unfold A_vop_u64F.vu4, A_vop_u64F.vu3, A_vop_u64F.vu2, A_vop_u64F.vu1, H_u16.u16_pc, U_u32.u32_pc. vmcbn.
    rewrite !u32_fun_u16V. reflexivity. }
  assert (EW : A_vop_u64F.u64_val4 c (to_bytes (d_prog d))
               = U_u32.u32_val c (to_bytes (d_prog d))
                 + 4294967296 * U_u32.u32_val (set_pc c (U_u32.u32_pc c (to_bytes (d_prog d)))) (to_bytes (d_prog d))).
  { unfold A_vop_u64F.u64_val4, A_vop_u64F.vu3, A_vop_u64F.vu2, A_vop_u64F.vu1, H_u16.u16_val, H_u16.u16_pc,
      U_u32.u32_val, U_u32.u32_pc. vmcbn.
    rewrite !u32_fun_u16V. cbn [fst snd]. lia. }
  rewrite (u64f_fstV d), (u64f_sndV d).
  split; [rewrite EW, V1, V2; reflexivity|].
  split; [rewrite EV4; exact R2|].
  split; [exact W2|].
  split.
  { transitivity (sd_pc (snd (ArmKitM2A.u32f d)) (d_pc (snd (ArmKitM2A.u32f (snd (ArmKitM2A.u32f d)))))); [exact ES2|].
    generalize (d_pc (snd (ArmKitM2A.u32f (snd (ArmKitM2A.u32f d))))). intros q. rewrite ES1. apply ArmKitM2A.sd_pc_sd_pc. }
  clear - B1 B2. lia.
Qed.
