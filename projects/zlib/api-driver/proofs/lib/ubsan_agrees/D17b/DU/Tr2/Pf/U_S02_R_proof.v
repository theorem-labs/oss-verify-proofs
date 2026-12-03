(*                         PROOF of the fixed statement U_S02_R.frag_R_stmtP (api r2          UBSAN, pin                     ,
   lps         ): target_run+0x1ac (repeat head) -> target_run+0x274 (loop head, payload non-empty) or target_run+0x2afc
   (teardown head, empty payload).                 11-15 plain proof (w2                       frag_R_proof, P_tr_R.v
   tr_Rpre / tr_Z1..tr_Z4 / tr_R3; UBSan twin pkg                      , U_tr_R.v) with the r2 UBSan frame (V @504, band B
   @152, rep @240, ihdr pointer @248), the r2 UBSan register file, and dsl_begin's four zallocs as CALLS of dsl_zalloc
   (the 11-15 plain image inlined them): each call is the R3 site dsl_zalloc_spec_r2 (11-15 pkg D17b/DU/Sp/U_zalloc.v:132).
   Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require EquivShared.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_memset F_allocinj.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_S02_R.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** Image-free helpers (11-15 w2 D17b/DP/Sp/P_tr_R.v :34-63, :136-157, :215-220; D17b/DU/Sp/U_libwrap.v :19-40) *)
(* ===================================================================== *)

(** V as the repeat initialisation leaves it (before dsl_begin's allocations) (P_tr_R.v:34) *)
Definition fresh_vmc (k : pconst) (an : Z) : vmc :=
  VMC (pk_pay k) (pk_pay_len k) 0 0 0 (pk_cfg k) (pk_cfg_len k) (cfg_repeats (pk_c0 k)) (cfg_terse (pk_c0 k)) (cfg_step_max (pk_c0 k))
      0 0 0 0 0 0 3 0 0 0 an 0 0 P_FNV_BASIS (pk_seed k) 0 0 (repeat hzero 16) 0 0 (repeat (Z_to_bv 8 0) 64).

(** the standing facts on the band's inputs (P_tr_R.v:39) *)
Definition pconst_ok (k : pconst) : Prop :=
  0 <= pk_c0 k < 256 /\ 0 < pk_cfg k /\ pk_cfg k + pk_cfg_len k < 2^64 /\ 0 <= pk_cfg_len k /\ 0 <= pk_pay k < 2^64 /\ 0 <= pk_pay_len k < 2^64
  /\ 0 <= pk_seed k < 2^64.

Lemma fresh_vmc_wf : forall k an, pconst_ok k -> 0 <= an < 2^31 -> vmc_wf (fresh_vmc k an).
Proof.
  intros k an (C0 & CF & CL & CL0 & PY & PL & SD) AN.
  pose proof (cfg_repeats_range (pk_c0 k) C0). pose proof (cfg_terse_range (pk_c0 k) C0). pose proof (cfg_step_max_val (pk_c0 k) C0) as [_ SM].
  unfold fresh_vmc. split; cbn; unfold zu64, zu32, zi31; try lia.
  all: try (unfold P_FNV_BASIS; lia).
  all: try reflexivity.
  all: try apply repeat_length.
  all: repeat (constructor; [unfold hzero, h_wf, zi31, zu64; lia|]); try constructor.
Qed.

(** any 648-byte chunk re-read as [16 bytes; 632 bytes] for the memset (P_tr_R.v:55) *)
Lemma v_region_split : forall m A cs, rw_cells psegs m A cs -> cells_size cs = 648%nat ->
  exists j0 j1, rw_cells psegs m A [CB 16 j0; CB 632 j1].
Proof.
  intros m A cs H S.
  assert (L : length (cells_bytes cs) = 648%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  exists (firstn 16 (cells_bytes cs)), (skipn 16 (cells_bytes cs)).
  eapply rw_cells_recast; [exact H| cbn; rewrite length_firstn, length_skipn; repeat split; lia| | cbn; rewrite S; reflexivity].
  cbn [cells_bytes cbytes app]. rewrite app_nil_r. apply firstn_skipn.
Qed.

(** memset with Z arguments (U_libwrap.v:19-40, over the built F_memset.memset_spec) *)
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

Lemma memset_specZ : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegs m dst [CB (Z.to_nat len) junk] -> mem_inv psegs m ->
  evt psegs (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memset) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(** the fresh zeroed block as header cells + payload chunk (P_tr_R.v:143) *)
Lemma blk_cells_size : forall a b n bs, 0 <= n -> Z.of_nat (cells_size [C8 a; C8 b; CB (Z.to_nat n) bs]) = 16 + n.
Proof. intros a b n bs N0. unfold cells_size. cbn [csize fold_right]. rewrite !Nat2Z.inj_add, Z2Nat.id by lia. cbn. lia. Qed.

Lemma Lz_BUF : DSL_BUF_MAX DslZlib.Lz = 65536%N. Proof. reflexivity. Qed.
Lemma Lz_LIVE : DSL_LIVE_MAX DslZlib.Lz = 4194304%N. Proof. reflexivity. Qed.
Lemma Lz_HDR : DSL_ARENA_HDR DslZlib.Lz = 16%N. Proof. reflexivity. Qed.

Lemma set_arena_wf : forall v a l, vmc_wf v -> zu64 a -> zu64 l -> vmc_wf (set_arena v a l).
Proof. intros v a l WF ZA ZL. destruct WF; split; cbn; assumption. Qed.

(* ===================================================================== *)
(** ** tr_Rpre: target_run+0x1ac -> dsl_zalloc's entry, ra = target_run+0x230 (11-15 UBSan pkg D17b/DU/Sp/U_tr_R.v:50 tr_Rpre;
       steps as the plain w2 D17b/DP/Sp/P_tr_R.v:66, on the r2 UBSan frame): sd rep -> band B @240; memset(V+16, 0, 632);
       the field stores; tramp_alloc_count -> V.alloc_base; memset(ihdr, 0, 48); a0 = V, a1 = 8192, jal dsl_zalloc *)
(* ===================================================================== *)
Lemma tr_Rpre : forall (Q : machine_state -> Prop) (SPF cfg cl rep an rp0 : Z) (k : pconst) (vold : list cell) (armed far scin scout scdict scwin : Z)
    (pad1 pad2 ihdr : list byte) (bits : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> SPF mod 16 = 0 -> 0 <= rep < 2^64 -> 0 <= an < 2^31 -> pconst_ok k ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat -> 0 <= armed < 256 -> 0 <= far < 256 ->
  0 <= scin < 2^64 -> 0 <= scout < 2^64 -> 0 <= scdict < 2^64 -> 0 <= scwin < 2^64 ->
  rw_cells psegs m (SPF + 152) (const_cellsB k rp0) -> rw_cells psegs m (SPF + 504) vold -> cells_size vold = 648%nat ->
  rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] -> mem_inv psegs m ->
  (forall (m' : mem) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     VAT psegs m' (SPF + 504) (fresh_vmc k an) ->
     rw_cells psegs m' (SPF + 152) (const_cellsB k rep) ->
     rw_cells psegs m' PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
     rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] ->
     munch [(SPF + 240, SPF + 248); (SPF + 504, SPF + 1152); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cl (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x230))) x3 (Z_to_bv 64 RATP) y5 y6 y7 x8 x9
                             (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 8192) y12 y13 y14 y15 y16 y17 x18 x21 x26 y28 y29 y30 y31)
           F (Z_to_bv 64 U_DSL_ZALLOC) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cl x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 rep) x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_REPEAT_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP16 RR AN KOK L1 L2 L3 AR FR SC1 SC2 SC3 SC4 BD V VS STC ALLOCINJ MI K.
  pose proof KOK as (C0 & CF & CL & CL0 & PY & PL & SD).
  pose proof (cfg_repeats_range (pk_c0 k) C0) as RG1. pose proof (cfg_terse_range (pk_c0 k) C0) as RG2. pose proof (cfg_step_max_val (pk_c0 k) C0) as [_ RG3].
  unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_Z1, P_REPEAT_HEAD in *. unfold PDSL_STATICS, PAEF_BLOCK, P_IHDR in *.
  pose proof (munch_refl [(SPF + 240, SPF + 248); (SPF + 504, SPF + 1152); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct (v_region_split m _ vold V VS) as (j0 & j1 & VR). clear V VS.
  apply (proj1 (rw_cells_app psegs m (SPF + 504) [CB 16 j0] [CB 632 j1])) in VR. destruct VR as [V0 V1]. cbn [cells_size csize Nat.add] in V1.
  replace (SPF + 504 + Z.of_nat 16) with (SPF + 520) in V1 by lia.
  unfold const_cellsB in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD. unfold P_IHDR, PDSL_STATICS, P_FNV_PRIME, P_FNV_BASIS, P_FMT_SHORT in BD.
  unfold statics_cells in STC.
  (* sd a0,240(sp) ; li a2,632 ; addi a0,sp,520 ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep. zstep.
  call (memset_specZ (SPF + 520) 0 632); [lia| lia| lia| lia| exact V1| exact MI|].
  change (Z.to_nat 632) with 632%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  name_mem m1.
  assert (V : VAT psegs m1 (SPF + 504) (vzero_tail (zjunk (firstn 8 j0)) (zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64))).
  { apply (vzero_recast _ _ j0). apply (proj2 (rw_cells_app psegs m1 (SPF + 504) [CB 16 j0] [CB 632 (repeat (Z_to_bv 8 0) 632)])).
    split; [exact V0|]. cbn [cells_size csize Nat.add]. replace (SPF + 504 + Z.of_nat 16) with (SPF + 520) by lia. exact POST. }
  clear V0 POST. vat_open V. unfold vzero_tail in V. vmcbn_in V.
  (* ld 184 ; sd 504 ; ld 192 ; sd 512 ; ld 176 ; sd 544 ; ld 216 ; sd 552 ; ld 168 ; sw 560 ; ld 160 ; sw 564 ; ld 152 ; sd 568 ;
     li 3 ; sw 620 ; sd s3,664 ; ld 200 ; sd 672 *)
  do 4 zstep.
  do 5 zstep.
  do 5 zstep.
  do 5 zstep.
  (* jal tramp_alloc_count *)
  zstep.
  eapply evt_cut; [eapply (allocinj_alloc_count_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bits an); [unfold PAEF_BLOCK; exact ALLOCINJ| exact AN]|].
  cbv beta. intros ms' ->. replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x210)))) with (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x210))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  (* sw a0,644 ; li a2,48 ; ld a0,248 ; li a1,0 ; jal memset(&ihdr) *)
  zstep. zstep. zstep. zstep. zstep.
  name_mem m2.
  apply (proj1 (rw_cells_app psegs m2 PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 scin); C8 (Z_to_bv 64 scout); C8 (Z_to_bv 64 scdict); C8 (Z_to_bv 64 scwin)] [CB 48 ihdr])) in STC.
  destruct STC as [ST1 ST2]. cbn [cells_size csize Nat.add] in ST2.
  assert (HPS : PDSL_STATICS = AddrU.d_dsl_alloc_armed) by reflexivity.
  call (memset_specZ (PDSL_STATICS + 40) 0 48); [unfold PDSL_STATICS; lia| lia| unfold PDSL_STATICS; lia| lia| exact ST2| exact MI|].
  change (Z.to_nat 48) with 48%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  name_mem m3.
  assert (STC : rw_cells psegs m3 PDSL_STATICS ([C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 scin); C8 (Z_to_bv 64 scout); C8 (Z_to_bv 64 scdict); C8 (Z_to_bv 64 scwin)] ++ [CB 48 (repeat (Z_to_bv 8 0) 48)])).
  { apply (proj2 (rw_cells_app psegs m3 PDSL_STATICS _ _)). split; [exact ST1| cbn [cells_size csize Nat.add]; exact POST]. }
  clear ST1 POST. cbn [app] in STC.
  try (replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x224)))) with (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x224))) by (symmetry; apply ret_pc_even; [lia| reflexivity])).
  (* add a0,sp,504 ; lui a1,0x2 ; jal dsl_zalloc *)
  zstep. zstep. zstep.
  unfold U_DSL_ZALLOC in K.
  eapply K; [| unfold const_cellsB; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]; unfold P_IHDR, PDSL_STATICS, P_FNV_PRIME, P_FNV_BASIS, P_FMT_SHORT; exact BD
            | exact STC| exact ALLOCINJ| exact MU| exact WM| exact MI].
  unfold fresh_vmc, P_FNV_BASIS. vat_close. exact V.
Qed.

(** the block a dsl_zalloc call leaves: header (next = old arena, size = total) + zeroed payload (P_tr_R.v:228) *)
Definition BC (arena total : Z) : list cell :=
  [C8 (Z_to_bv 64 arena); C8 (Z_to_bv 64 total); CB (Z.to_nat (total - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (total - 16)))].

(** what dsl_begin writes besides fresh heap: V's arena/live fields and sc_in..sc_win (pkg D17b/DU/Sp/U_tr_R.v:90 r3_win, V @504) *)
Definition r3_win (SPF : Z) (a : Z) : Prop := vwin_al (SPF + 504) a \/ PDSL_STATICS + 8 <= a < PDSL_STATICS + 40.

(** the D-state reduction whitelist (11-15 w2 D17b/DP/Sp/P_fr_lib.v:87, a tactic, no constant) *)
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.

(* ===================================================================== *)
(** ** The segment's Section.  Hypotheses (R1;                ):
       - LR_HP_NONE : the arm_machP field lr_hp_none (   ; 11-15 plain w2 D17b/DP/Sp/P_fr_rep.v:45,70 [AMP] /
         UBSan pkg D17b/DU/Sp/U_fr_rep.v:42 [AMU : arm_machU], used at :57 hs_rel_empty16; Tr2 DU ArmStmtP.v:401);
       - MALLOC : rmalloc_stmt (11-15 pkg D17b/DU/Sp/U_fr_rep.v:43, U_zcall.v:35; plain P_fr_rep.v:46);
       - dsl_zalloc_spec_r2 : dsl_zalloc_spec_stmt_r2 (R3 site                                      , the 11-15 lemma
         pkg D17b/DU/Sp/U_zalloc.v:132 dsl_zalloc_spec, used by pkg U_zcall.v:51 tr_zcall). *)
(* ===================================================================== *)
Section FrRep.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis dsl_zalloc_spec_r2 : dsl_zalloc_spec_stmt_r2.

  (* ------------------------------------------------------------------- *)
  (** ** tr_zcall: one dsl_zalloc call from dsl_begin (pkg D17b/DU/Sp/U_zcall.v:37 zcall_post, :51 tr_zcall; V @504, r2 UBSan
         register file): the site dsl_zalloc_spec_r2; both NULL paths are dead (n <= 65536, live + total <= 4194304); dsl.c's
         statics block rides through the call ([zalloc_pres]: image data) *)
  (* ------------------------------------------------------------------- *)
  Definition zcall_post (SPF ra lo B n cfg cl : Z) (x3 x8 x9 x18 x21 x26 : word) (F : bvmap 5 word) (fc : bv 32)
      (v : vmc) (d : DS) (st : PState) (LB : list block) (stc : list cell) (m : mem)
      (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p : bptr) (A : Z) (a1 a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m' : mem) (errv' : word),
      r = (true, zgrant d p (16 + n))
      /\ ms' = MS (plregs SPF cfg cl (Z_to_bv 64 ra) x3 (Z_to_bv 64 RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (A + 16)) a1 a2 a3 a4 a5 a6 a7 x18 x21 x26 t3 t4 t5 t6)
                  F (Z_to_bv 64 ra) fc None m' (seg_rom psegs)
      /\ VAT psegs m' (SPF + 504) (set_arena v A (mv_live v + (16 + n))) /\ rblock_range A (16 + n)
      /\ RHEAP st' ((p, A, 16 + n) :: LB) m'
      /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
      /\ rw_cells psegs m' PDSL_STATICS stc
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ zalloc_pres LB SPF (SPF + 504) m m'.

  Lemma tr_zcall : forall (SPF ra lo B n cfg cl : Z) (v : vmc) (d : DS) (st : PState) (LB : list block) (stc : list cell)
      (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 504) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= n <= 65536 -> 0 <= mv_live v -> mv_live v + (16 + n) <= 4194304 ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1312 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrU.img_hi <= lo ->
    lo <= SPF - ZALLOC_STACK -> SPF mod 16 = 0 -> ra mod 4 = 0 -> 0 <= ra < 2^64 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    rw_cells psegs m PDSL_STATICS stc -> cells_size stc = 88%nat ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st
          (zcall_post SPF ra lo B n cfg cl x3 x8 x9 x18 x21 x26 F fc v d st LB stc m)
          (MS (plregs SPF cfg cl (Z_to_bv 64 ra) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 n)
                      x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE NR L0 LCAP HP AUX BB B47 ST CEIL GT LO SP16 RA4 RAR ERR MI FRM STC STS.
    pose proof ATOP_lo as AL.
    assert (VA8 : (SPF + 504) mod 8 = 0) by (clear -SP16; Z.div_mod_to_equations; lia).
    assert (RA2 : ra mod 2 = 0) by (clear -RA4; Z.div_mod_to_equations; lia).
    unfold plregs.
    eapply implM_post_evt.
    { eapply (dsl_zalloc_spec_r2 DslZlib.zt DslZlib.zobj MALLOC DslZlib.Lz Lz_BUF Lz_LIVE Lz_HDR SPF (SPF + 504) n lo B v d st LB m F fc errv);
        [exact V| exact WF| exact VA8| lia| unfold VSIZE; lia| exact LIVE| lia| lia| exact HP| exact AUX| lia| exact B47| exact ST| exact CEIL| exact GT
        | exact LO| exact SP16| exact ERR| exact MI| exact FRM]. }
    cbv beta. intros r s' ms' PO. unfold dsl_zalloc_post in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & SOE & ZP & RB).
    destruct r as [[|] d']; cbv beta iota in RB.
    - destruct RB as (p & A & m2 & -> & -> & BR & LOK & HPR & MU2 & WM2 & HP' & BLK & V').
      apply evt_done. unfold zcall_post, plregs.
      exists p, A, a1, a2, a3, a4, a5, a6, a7, t0, t1, t2, t3, t4, t5, t6, m', errv'.
      rewrite (ret_pc_even ra RAR RA2).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact V'|]. split; [exact BR|]. split; [exact HP'|]. split; [exact BLK|].
      split.
      { unfold zalloc_pres in ZP. eapply rpres_rw_cells; [exact ZP| exact STC| |].
        - right; left. rewrite STS. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS. cbn. lia.
        - rewrite STS. unfold vwin_al, PDSL_STATICS, ZALLOC_STACK, RMALLOC_STACK in *. cbn. intros a Ha. lia. }
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|]. split; [exact SOE|]. exact ZP.
    - destruct RB as ([NB|NB] & _); exfalso; lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** ** tr_Z1 .. tr_Z3: one dsl_begin block each (the plain w2 D17b/DP/Sp/P_tr_R.v:233 zinl_post / :252 tr_Z1 .. tr_Z4 roles,
         on r2 UBSan where the block is a CALL): from dsl_zalloc's entry through tr_zcall, the caller's [sd a0, sc_k(s8)], and
         the next call's set-up (add a0,sp,504 ; lui a1 ; jal dsl_zalloc), to dsl_zalloc's entry again *)
  (* ------------------------------------------------------------------- *)
  Definition zinl_post (SPF lo B n ra' n' cfg cl : Z) (x3 x8 x9 x18 x21 x26 : word) (F : bvmap 5 word) (fc : bv 32)
      (v : vmc) (d : DS) (st : PState) (LB : list block) (stc' : Z -> list cell) (m : mem)
      (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p : bptr) (A : Z) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem) (errv' : word),
      r = (true, zgrant d p (16 + n))
      /\ ms' = MS (plregs SPF cfg cl (Z_to_bv 64 ra') x3 (Z_to_bv 64 RATP) y5 y6 y7 x8 x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 n')
                          y12 y13 y14 y15 y16 y17 x18 x21 x26 y28 y29 y30 y31)
                  F (Z_to_bv 64 U_DSL_ZALLOC) fc None m' (seg_rom psegs)
      /\ VAT psegs m' (SPF + 504) (set_arena v A (mv_live v + (16 + n))) /\ rblock_range A (16 + n)
      /\ RHEAP st' ((p, A, 16 + n) :: LB) m'
      /\ rw_cells psegs m' A (BC (mv_arena v) (16 + n))
      /\ rw_cells psegs m' PDSL_STATICS (stc' (A + 16))
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ rpres LB SPF (r3_win SPF) m m'.

  (** Z1: sc_in's block, n = 8192, ra target_run+0x230; [sd a0,8(s8)]; next n = 16384, ra target_run+0x240 *)
  Lemma tr_Z1 : forall (SPF lo B cfg cl : Z) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte)
      (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 504) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 8208 <= 4194304 ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1312 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrU.img_hi <= lo ->
    lo <= SPF - ZALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 8192) d) st
          (zinl_post SPF lo B 8192 (addr! (AddrU.f_target_run + 0x240)) 16384 cfg cl x3 x8 x9 x18 x21 x26 F fc v d st LB
                     (fun a => statics_cells armed far pad1 pad2 a scout scdict scwin (repeat (Z_to_bv 8 0) 48)) m)
          (MS (plregs SPF cfg cl (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x230))) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 8192)
                      x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    pose proof ATOP_lo as AL.
    eapply implM_post_evt.
    { eapply (tr_zcall SPF (addr! (AddrU.f_target_run + 0x230)) lo B 8192 cfg cl v d st LB _ m F fc errv);
        [exact V| exact WF| exact LIVE| lia| exact L0| lia| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO| exact SP16
        | reflexivity| lia| exact ERR| exact MI| exact FRM| exact STC| reflexivity]. }
    cbv beta. intros r s' ms' PO.
    destruct PO as (p & A & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t0 & t1 & t2 & t3 & t4 & t5 & t6 & m' & errv' & -> & -> & V' & BR & HP' & BLK & STC' & MI' & ST' & ERR' & AUX' & SOE & ZP).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    unfold plregs, statics_cells, zalloc_pres in *. unfold PDSL_STATICS, RERRNO, ZALLOC_STACK, RMALLOC_STACK in *.
    vat_open V'.
    assert (KEEP : True -> rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 8192)); CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])
      by (intros _; exact BLK).
    clear BLK.
    pose proof (munch_refl [(AddrU.d_dsl_alloc_armed + 8, AddrU.d_dsl_alloc_armed + 16)] m') as MU. pose proof (wmono_refl psegs m') as WM.
    (* sd a0,8(s8) ; add a0,sp,504 ; lui a1,0x4 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep.
    name_mem m3.
    pose proof (KEEP I) as BLK. clear KEEP.
    eapply rw_cells_transport in BLK; [| exact MU| exact WM| rewrite blk_cells_size by lia; cbn; lia].
    apply evt_done. unfold zinl_post, plregs. exists p, A. do 13 eexists. exists m3, errv'.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP'| exact MU| exact WM|].
             constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    split; [unfold BC; exact BLK|].
    split; [cbv beta; unfold statics_cells, PDSL_STATICS; eassumption|].
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split. { eapply rauxv_ok_frame; [exact AUX'| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor]. }
    split; [exact SOE|].
    eapply rpres_trans; [eapply rpres_weaken; [exact ZP| lia| intros b Hb; exact Hb| intros a Xa; unfold r3_win; left; exact Xa]|].
    eapply rpres_weaken; [eapply (rpres_of_munch s' ((p, A, 16 + 8192) :: LB) SPF lo (r3_win SPF)); [exact HP'| exact MU| exact WM| | exact CEIL| exact GT]
                         | lia| intros b Hb; right; exact Hb| intros a Xa; exact Xa].
    constructor; [left; cbn; intros a Ha; unfold r3_win, PDSL_STATICS; right; lia| constructor].
  Qed.

  (** Z2: sc_out's block, n = 16384, ra target_run+0x240; [sd a0,16(s8)]; next n = 32768, ra target_run+0x250 *)
  Lemma tr_Z2 : forall (SPF lo B cfg cl : Z) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte)
      (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 504) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 16400 <= 4194304 ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1312 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrU.img_hi <= lo ->
    lo <= SPF - ZALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 16384) d) st
          (zinl_post SPF lo B 16384 (addr! (AddrU.f_target_run + 0x250)) 32768 cfg cl x3 x8 x9 x18 x21 x26 F fc v d st LB
                     (fun a => statics_cells armed far pad1 pad2 scin a scdict scwin (repeat (Z_to_bv 8 0) 48)) m)
          (MS (plregs SPF cfg cl (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x240))) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 16384)
                      x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    pose proof ATOP_lo as AL.
    eapply implM_post_evt.
    { eapply (tr_zcall SPF (addr! (AddrU.f_target_run + 0x240)) lo B 16384 cfg cl v d st LB _ m F fc errv);
        [exact V| exact WF| exact LIVE| lia| exact L0| lia| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO| exact SP16
        | reflexivity| lia| exact ERR| exact MI| exact FRM| exact STC| reflexivity]. }
    cbv beta. intros r s' ms' PO.
    destruct PO as (p & A & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t0 & t1 & t2 & t3 & t4 & t5 & t6 & m' & errv' & -> & -> & V' & BR & HP' & BLK & STC' & MI' & ST' & ERR' & AUX' & SOE & ZP).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    unfold plregs, statics_cells, zalloc_pres in *. unfold PDSL_STATICS, RERRNO, ZALLOC_STACK, RMALLOC_STACK in *.
    vat_open V'.
    assert (KEEP : True -> rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 16384)); CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])
      by (intros _; exact BLK).
    clear BLK.
    pose proof (munch_refl [(AddrU.d_dsl_alloc_armed + 16, AddrU.d_dsl_alloc_armed + 24)] m') as MU. pose proof (wmono_refl psegs m') as WM.
    (* sd a0,16(s8) ; add a0,sp,504 ; lui a1,0x8 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep.
    name_mem m3.
    pose proof (KEEP I) as BLK. clear KEEP.
    eapply rw_cells_transport in BLK; [| exact MU| exact WM| rewrite blk_cells_size by lia; cbn; lia].
    apply evt_done. unfold zinl_post, plregs. exists p, A. do 13 eexists. exists m3, errv'.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP'| exact MU| exact WM|].
             constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    split; [unfold BC; exact BLK|].
    split; [cbv beta; unfold statics_cells, PDSL_STATICS; eassumption|].
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split. { eapply rauxv_ok_frame; [exact AUX'| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor]. }
    split; [exact SOE|].
    eapply rpres_trans; [eapply rpres_weaken; [exact ZP| lia| intros b Hb; exact Hb| intros a Xa; unfold r3_win; left; exact Xa]|].
    eapply rpres_weaken; [eapply (rpres_of_munch s' ((p, A, 16 + 16384) :: LB) SPF lo (r3_win SPF)); [exact HP'| exact MU| exact WM| | exact CEIL| exact GT]
                         | lia| intros b Hb; right; exact Hb| intros a Xa; exact Xa].
    constructor; [left; cbn; intros a Ha; unfold r3_win, PDSL_STATICS; right; lia| constructor].
  Qed.

  (** Z3: sc_dict's block, n = 32768, ra target_run+0x250; [sd a0,24(s8)]; next n = 32768, ra target_run+0x260 *)
  Lemma tr_Z3 : forall (SPF lo B cfg cl : Z) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte)
      (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 504) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 32784 <= 4194304 ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1312 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrU.img_hi <= lo ->
    lo <= SPF - ZALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 32768) d) st
          (zinl_post SPF lo B 32768 (addr! (AddrU.f_target_run + 0x260)) 32768 cfg cl x3 x8 x9 x18 x21 x26 F fc v d st LB
                     (fun a => statics_cells armed far pad1 pad2 scin scout a scwin (repeat (Z_to_bv 8 0) 48)) m)
          (MS (plregs SPF cfg cl (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x250))) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 32768)
                      x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    pose proof ATOP_lo as AL.
    eapply implM_post_evt.
    { eapply (tr_zcall SPF (addr! (AddrU.f_target_run + 0x250)) lo B 32768 cfg cl v d st LB _ m F fc errv);
        [exact V| exact WF| exact LIVE| lia| exact L0| lia| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO| exact SP16
        | reflexivity| lia| exact ERR| exact MI| exact FRM| exact STC| reflexivity]. }
    cbv beta. intros r s' ms' PO.
    destruct PO as (p & A & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t0 & t1 & t2 & t3 & t4 & t5 & t6 & m' & errv' & -> & -> & V' & BR & HP' & BLK & STC' & MI' & ST' & ERR' & AUX' & SOE & ZP).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    unfold plregs, statics_cells, zalloc_pres in *. unfold PDSL_STATICS, RERRNO, ZALLOC_STACK, RMALLOC_STACK in *.
    vat_open V'.
    assert (KEEP : True -> rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 32768)); CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])
      by (intros _; exact BLK).
    clear BLK.
    pose proof (munch_refl [(AddrU.d_dsl_alloc_armed + 24, AddrU.d_dsl_alloc_armed + 32)] m') as MU. pose proof (wmono_refl psegs m') as WM.
    (* sd a0,24(s8) ; add a0,sp,504 ; lui a1,0x8 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep.
    name_mem m3.
    pose proof (KEEP I) as BLK. clear KEEP.
    eapply rw_cells_transport in BLK; [| exact MU| exact WM| rewrite blk_cells_size by lia; cbn; lia].
    apply evt_done. unfold zinl_post, plregs. exists p, A. do 13 eexists. exists m3, errv'.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP'| exact MU| exact WM|].
             constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    split; [unfold BC; exact BLK|].
    split; [cbv beta; unfold statics_cells, PDSL_STATICS; eassumption|].
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split. { eapply rauxv_ok_frame; [exact AUX'| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor]. }
    split; [exact SOE|].
    eapply rpres_trans; [eapply rpres_weaken; [exact ZP| lia| intros b Hb; exact Hb| intros a Xa; unfold r3_win; left; exact Xa]|].
    eapply rpres_weaken; [eapply (rpres_of_munch s' ((p, A, 16 + 32768) :: LB) SPF lo (r3_win SPF)); [exact HP'| exact MU| exact WM| | exact CEIL| exact GT]
                         | lia| intros b Hb; right; exact Hb| intros a Xa; exact Xa].
    constructor; [left; cbn; intros a Ha; unfold r3_win, PDSL_STATICS; right; lia| constructor].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** ** tr_R3: dsl_begin's four calls with the sc_* stores, the statics' [tput], then the first loop test
         (V.pc = 0 < V.prog_len ?) -> target_run+0x274 | target_run+0x2afc; against DslZlibD.z_beginD at the musl instance
         (pkg D17b/DU/Sp/U_tr_R.v:84-132 zt_begun / begun_d / tr_R3_post / tr_R3; plain w2 D17b/DP/Sp/P_tr_R.v:703-865) *)
  (* ------------------------------------------------------------------- *)
  Definition zt_begun : DslZlib.zt :=
    {| DslZlib.zt_in_ok := true; DslZlib.zt_out_ok := true; DslZlib.zt_dict_ok := true; DslZlib.zt_win_ok := true;
       DslZlib.zt_win := arr_make (Z.of_N DslZlib.SC_WIN) 0; DslZlib.zt_ihdr := 0; DslZlib.zt_next_hid := 1;
       DslZlib.zt_heads := []; DslZlib.zt_ibufs := [] |}.

  Definition begun_d (d : DS) (p1 p2 p3 p4 : bptr) : DS :=
    sd_t (zgrant (zgrant (zgrant (zgrant d p1 8208) p2 16400) p3 32784) p4 32784) zt_begun.

  Definition tr_R3_post (SPF lo B cfg cl : Z) (x3 x21 x26 : word) (F : bvmap 5 word) (fc : bv 32) (k : pconst) (an : Z) (d : DS)
      (st : PState) (LB : list block) (armed far : Z) (pad1 pad2 : list byte) (m : mem)
      (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (m' : mem) (errv' : word),
      snd r = begun_d d p1 p2 p3 p4
      /\ ms' = MS (plregs SPF cfg cl y1 x3 (Z_to_bv 64 RATP) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 x21 x26 y28 y29 y30 y31)
                  F (Z_to_bv 64 (if 0 <? pk_pay_len k then P_LOOP_HEAD else P_TD_HEAD)) fc None m' (seg_rom psegs)
      /\ VAT psegs m' (SPF + 504) (set_arena (fresh_vmc k an) A4 90176)
      /\ rblock_range A1 8208 /\ rblock_range A2 16400 /\ rblock_range A3 32784 /\ rblock_range A4 32784
      /\ RHEAP st' ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m'
      /\ rw_cells psegs m' A1 (BC 0 8208) /\ rw_cells psegs m' A2 (BC A1 16400) /\ rw_cells psegs m' A3 (BC A2 32784) /\ rw_cells psegs m' A4 (BC A3 32784)
      /\ rw_cells psegs m' PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ rpres LB SPF (r3_win SPF) m m'.

  (** a block of an earlier call rides through a later one ([rpres] over a block list that holds it) *)
  Local Ltac inlist := cbn; repeat (first [left; reflexivity| right]).
  Local Ltac rideb ZP H blk :=
    eapply rpres_rw_cells; [exact ZP| exact H| |];
    [ unfold rclient_range; right; right; exists blk; split; [inlist| unfold BC; rewrite blk_cells_size by lia; cbn; lia]
    | unfold BC; rewrite blk_cells_size by lia; unfold r3_win, vwin_al, PDSL_STATICS; intros; lia ].

  Lemma tr_R3 : forall (SPF lo B cfg cl an : Z) (k : pconst) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    SPF + 1312 <= B -> B <= 2^47 -> SPF mod 16 = 0 -> pconst_ok k -> 0 <= an < 2^31 -> d_live d = 0 ->
    VAT psegs m (SPF + 504) (fresh_vmc k an) ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    RHEAP st LB m -> rauxv_ok m B -> stk psegs m lo SPF -> ATOP <= lo -> AddrU.img_hi <= lo -> lo <= SPF - ZALLOC_STACK ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (z_beginD raw_malloc d) st
          (tr_R3_post SPF lo B cfg cl x3 x21 x26 F fc k an d st LB armed far pad1 pad2 m)
          (MS (plregs SPF cfg cl (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x230))) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 8192)
                      x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros BB B47 SP16 KOK AN DL V STC HP AUX ST CEIL GT LO ERR MI FRM.
    pose proof ATOP_lo as AL.
    assert (LO' : lo + 8224 <= SPF) by (unfold ZALLOC_STACK, RMALLOC_STACK in LO; lia).
    pose proof (fresh_vmc_wf k an KOK AN) as WF.
    unfold z_beginD.
    (* ---- block 1 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z1 SPF lo B cfg cl (fresh_vmc k an) d st LB armed far scin scout scdict scwin pad1 pad2 m F fc errv);
        [exact V| exact WF| cbn; lia| cbn; lia| cbn; lia| exact STC| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO| exact SP16
        | exact ERR| exact MI| exact FRM]. }
    cbv beta. intros a1 d1 st1 ms1 PO.
    destruct PO as (p1 & A1 & u5 & u6 & u7 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m1 & errv1 & E & -> & V1 & BR1 & HP1 & BLK1 & STC1 & MI1 & ST1 & ERR1 & AUX1 & SOE1 & ZP1).
    injection E as Ed Ea. subst a1 d1. cbv beta in STC1.
    change (rw_cells psegs m1 A1 (BC 0 8208)) in BLK1. change (VAT psegs m1 (SPF + 504) (set_arena (fresh_vmc k an) A1 8208)) in V1.
    pose proof BR1 as (B1a & B1b & B1c & B1d & B1e).
    assert (WF1 : vmc_wf (set_arena (fresh_vmc k an) A1 8208)) by (apply set_arena_wf; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V STC HP AUX ST ERR MI.
    (* ---- block 2 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z2 SPF lo B cfg cl (set_arena (fresh_vmc k an) A1 8208) _ st1 ((p1, A1, 8208) :: LB) armed far (A1 + 16) scout scdict scwin pad1 pad2 m1 F fc errv1);
        [exact V1| exact WF1| cbn; lia| cbn; lia| cbn; lia| exact STC1| exact HP1| exact AUX1| exact BB| exact B47| exact ST1| exact CEIL| exact GT| exact LO| exact SP16
        | exact ERR1| exact MI1| exact FRM]. }
    cbv beta. intros a2 d2 st2 ms2 PO.
    destruct PO as (p2 & A2 & v5 & v6 & v7 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & m2 & errv2 & E & -> & V2 & BR2 & HP2 & BLK2 & STC2 & MI2 & ST2 & ERR2 & AUX2 & SOE2 & ZP2).
    injection E as Ed Ea. subst a2 d2. cbv beta in STC2.
    change (rw_cells psegs m2 A2 (BC A1 16400)) in BLK2. change (VAT psegs m2 (SPF + 504) (set_arena (fresh_vmc k an) A2 24608)) in V2.
    pose proof BR2 as (B2a & B2b & B2c & B2d & B2e).
    assert (BLK1' : rw_cells psegs m2 A1 (BC 0 8208)) by (rideb ZP2 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (WF2 : vmc_wf (set_arena (fresh_vmc k an) A2 24608)) by (apply set_arena_wf; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V1 WF1 STC1 HP1 AUX1 ST1 ERR1 MI1.
    (* ---- block 3 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z3 SPF lo B cfg cl (set_arena (fresh_vmc k an) A2 24608) _ st2 ((p2, A2, 16400) :: (p1, A1, 8208) :: LB) armed far (A1 + 16) (A2 + 16) scdict scwin
                    pad1 pad2 m2 F fc errv2);
        [exact V2| exact WF2| cbn; lia| cbn; lia| cbn; lia| exact STC2| exact HP2| exact AUX2| exact BB| exact B47| exact ST2| exact CEIL| exact GT| exact LO| exact SP16
        | exact ERR2| exact MI2| exact FRM]. }
    cbv beta. intros a3 d3 st3 ms3 PO.
    destruct PO as (p3 & A3 & w5 & w6 & w7 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & w29 & w30 & w31 & m3 & errv3 & E & -> & V3 & BR3 & HP3 & BLK3 & STC3 & MI3 & ST3 & ERR3 & AUX3 & SOE3 & ZP3).
    injection E as Ed Ea. subst a3 d3. cbv beta in STC3.
    change (rw_cells psegs m3 A3 (BC A2 32784)) in BLK3. change (VAT psegs m3 (SPF + 504) (set_arena (fresh_vmc k an) A3 57392)) in V3.
    pose proof BR3 as (B3a & B3b & B3c & B3d & B3e).
    assert (BLK1' : rw_cells psegs m3 A1 (BC 0 8208)) by (rideb ZP3 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegs m3 A2 (BC A1 16400)) by (rideb ZP3 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    assert (WF3 : vmc_wf (set_arena (fresh_vmc k an) A3 57392)) by (apply set_arena_wf; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V2 WF2 STC2 HP2 AUX2 ST2 ERR2 MI2.
    (* ---- block 4: sc_win, n = 32768, returns to target_run+0x260 ---- *)
    eapply implMD_bind.
    { eapply (tr_zcall SPF (addr! (AddrU.f_target_run + 0x260)) lo B 32768 cfg cl (set_arena (fresh_vmc k an) A3 57392) _ st3
                       ((p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) _ m3 F fc errv3);
        [exact V3| exact WF3| cbn; lia| lia| cbn; lia| cbn; lia| exact HP3| exact AUX3| exact BB| exact B47| exact ST3| exact CEIL| exact GT| exact LO| exact SP16
        | reflexivity| lia| exact ERR3| exact MI3| exact FRM| exact STC3| reflexivity]. }
    cbv beta. intros a4 d4 st4 ms4 PO.
    destruct PO as (p4 & A4 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t0 & t1 & t2 & t3 & t4 & t5 & t6 & m4 & errv4 & E & -> & V4 & BR4 & HP4 & BLK4 & STC4 & MI4 & ST4 & ERR4 & AUX4 & SOE4 & ZP4).
    injection E as Ed Ea. subst a4 d4.
    change (rw_cells psegs m4 A4 (BC A3 32784)) in BLK4. change (VAT psegs m4 (SPF + 504) (set_arena (fresh_vmc k an) A4 90176)) in V4.
    pose proof BR4 as (B4a & B4b & B4c & B4d & B4e).
    unfold zalloc_pres in ZP4.
    assert (BLK1' : rw_cells psegs m4 A1 (BC 0 8208)) by (rideb ZP4 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegs m4 A2 (BC A1 16400)) by (rideb ZP4 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegs m4 A3 (BC A2 32784)) by (rideb ZP4 BLK3 (p3, A3, 32784)). clear BLK3. rename BLK3' into BLK3.
    clear V3 WF3 STC3 HP3 AUX3 ST3 ERR3 MI3.
    (* the model's [tput]: no machine code *)
    cbv beta. unfold tput, DslPrimD.modify. apply implMD_modify.
    unfold fresh_vmc in V4. vat_open V4. unfold plregs, statics_cells in *. unfold PDSL_STATICS, RERRNO, ZALLOC_STACK, RMALLOC_STACK in *.
    assert (KEEP : True -> rw_cells psegs m4 A1 (BC 0 8208) /\ rw_cells psegs m4 A2 (BC A1 16400) /\ rw_cells psegs m4 A3 (BC A2 32784) /\ rw_cells psegs m4 A4 (BC A3 32784))
      by (intros _; exact (conj BLK1 (conj BLK2 (conj BLK3 BLK4)))).
    clear BLK1 BLK2 BLK3 BLK4.
    pose proof (munch_refl [(AddrU.d_dsl_alloc_armed + 32, AddrU.d_dsl_alloc_armed + 40)] m4) as MU. pose proof (wmono_refl psegs m4) as WM.
    (* ld a1,512(sp) ; ld a2,520(sp) ; sd a0,32(s8) *)
    zstep. zstep. zstep.
    name_mem m4'.
    destruct (KEEP I) as (BLK1 & BLK2 & BLK3 & BLK4). clear KEEP.
    assert (BLK1' : rw_cells psegs m4' A1 (BC 0 8208)) by (eapply rw_cells_transport; [exact BLK1| exact MU| exact WM| unfold BC; rewrite blk_cells_size by lia; cbn; lia]).
    clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegs m4' A2 (BC A1 16400)) by (eapply rw_cells_transport; [exact BLK2| exact MU| exact WM| unfold BC; rewrite blk_cells_size by lia; cbn; lia]).
    clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegs m4' A3 (BC A2 32784)) by (eapply rw_cells_transport; [exact BLK3| exact MU| exact WM| unfold BC; rewrite blk_cells_size by lia; cbn; lia]).
    clear BLK3. rename BLK3' into BLK3.
    assert (BLK4' : rw_cells psegs m4' A4 (BC A3 32784)) by (eapply rw_cells_transport; [exact BLK4| exact MU| exact WM| unfold BC; rewrite blk_cells_size by lia; cbn; lia]).
    clear BLK4. rename BLK4' into BLK4.
    assert (HP4' : RHEAP st4 ((p4, A4, 16 + 32768) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m4').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4| exact MU| exact WM|]. constructor; [| constructor].
      right; left. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
    assert (AUX4' : rauxv_ok m4' B) by (eapply rauxv_ok_frame; [exact AUX4| exact MU| exact WM|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor]).
    assert (ZP4' : rpres LB SPF (r3_win SPF) m m4').
    { eapply rpres_trans; [exact ZP1|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP2| apply Z.le_refl| intros b Hb; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP3| apply Z.le_refl| intros b Hb; right; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP4| apply Z.le_refl| intros b Hb; right; right; right; exact Hb| intros a Xa; unfold r3_win; left; exact Xa]|].
      eapply rpres_weaken; [eapply (rpres_of_munch st4 ((p4, A4, 16 + 32768) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) SPF lo (r3_win SPF));
                              [exact HP4| exact MU| exact WM| | exact CEIL| exact GT]
                           | apply Z.le_refl| intros b Hb; right; right; right; right; exact Hb| intros a Xa; exact Xa].
      constructor; [left; cbn; intros a Ha; unfold r3_win, PDSL_STATICS; right; clear -Ha; lia| constructor]. }
    clear HP4 AUX4 ZP4 MU WM.
    pose proof KOK as (C0 & CF & CL & CL0 & PY & PL & SD).
    (* bltu a2 (= V.pc = 0), a1 (= V.prog_len) -> target_run+0x274 ; else j target_run+0x2afc *)
    zstep.
    destruct (Z.ltb_spec 0 (pk_pay_len k)) as [PLp|PL0].
    - br_t Br. clear Br. apply evt_done.
      unfold tr_R3_post. exists p1, p2, p3, p4, A1, A2, A3, A4. do 19 eexists. exists m4', errv4.
      split; [reflexivity|]. split; [rewrite (proj2 (Z.ltb_lt _ _) PLp); unfold plregs, P_LOOP_HEAD; reflexivity|].
      split; [unfold fresh_vmc; vat_close; eassumption|].
      split; [exact BR1|]. split; [exact BR2|]. split; [exact BR3|]. split; [exact BR4|]. split; [exact HP4'|].
      split; [exact BLK1|]. split; [exact BLK2|]. split; [exact BLK3|]. split; [exact BLK4|].
      split; [unfold statics_cells, PDSL_STATICS; eassumption|].
      split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact AUX4'|].
      split; [rewrite SOE4, SOE3, SOE2, SOE1; reflexivity|]. exact ZP4'.
    - br_f Br. clear Br. zstep. apply evt_done.
      unfold tr_R3_post. exists p1, p2, p3, p4, A1, A2, A3, A4. do 19 eexists. exists m4', errv4.
      split; [reflexivity|]. split; [rewrite (proj2 (Z.ltb_ge _ _) PL0); unfold plregs, P_TD_HEAD; reflexivity|].
      split; [unfold fresh_vmc; vat_close; eassumption|].
      split; [exact BR1|]. split; [exact BR2|]. split; [exact BR3|]. split; [exact BR4|]. split; [exact HP4'|].
      split; [exact BLK1|]. split; [exact BLK2|]. split; [exact BLK3|]. split; [exact BLK4|].
      split; [unfold statics_cells, PDSL_STATICS; eassumption|].
      split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact AUX4'|].
      split; [rewrite SOE4, SOE3, SOE2, SOE1; reflexivity|]. exact ZP4'.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** ** Small pure lemmas (     no built DU twin; 11-15 sources named) *)
  (* ------------------------------------------------------------------- *)
  (** the band's run inputs are in range (11-15 plain w2 D17b/DP/Sp/P_fr_rep.v:51) *)
  Lemma pconst_ok_of : forall F K s,
    spctx_ok F K -> slots_inv F K s -> 0 < blk_addr (ac_buf F) -> blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP -> pconst_ok (ac_k F).
  Proof.
    intros F K s (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS) (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9) BA BE.
    pose proof ATOP_hi as AH.
    assert (SR : 0 <= seed_of (nth 1 (k_cfg K) 0) < 2^64).
    { unfold seed_of. assert (Bt : 0 <= nth 1 (k_cfg K) 0 < 256).
      { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
        exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
      assert (X : 0 <= Z.lxor 11400714819323198485 (nth 1 (k_cfg K) 0) < 2^64) by (apply PropExec.Z_lxor_range; lia).
      destruct (Z.eqb_spec (Z.lxor 11400714819323198485 (nth 1 (k_cfg K) 0)) 0); lia. }
    unfold pconst_ok. rewrite N2, N3, N4, N5, N9. unfold zlength in *. repeat split; lia.
  Qed.

  (** the empty handle table against the zeroed cells (P_fr_rep.v:68; the arm_machP field lr_hp_none,    ) *)
  Lemma hs_rel_empty16 : hs_rel hp (repeatN 16 h_empty) (repeat hzero 16).
  Proof.
    pose proof (proj2 (LR_HP_NONE 0) eq_refl) as H0.
    cbn. unfold hzero. repeat split; cbn; try reflexivity; try lia; exact H0.
  Qed.

  (** [presP] for the spine's window from a footprint inside [lo, SPF + frame) or the library-writable statics
      (11-15 plain w2 D17b/DP/Sp/P_fr_lib.v:297, the r2 UBSan frame 1312) *)
  Lemma presP_of_munch2 : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F + 1312) \/ (PLIB_W_LO <= fst iv /\ snd iv <= PLIB_W_HI)) W ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE LS MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ ac_sp F + 1312 <= x) -> ~ (PLIB_W_LO <= x < PLIB_W_HI) -> outside W x).
    { intros x Hx Nx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IH; exact F2]. }
    unfold pclient, PRELRO_LO, winF, P_TR_FRAME, plib_w, PLIB_W_LO, PLIB_W_HI, GLOBALS_TOP in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; clear -H1 H2 AL CE LS; lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      apply OUT; clear -Hr R1 R4 R5 AL CE LS; lia.
    - apply OUT; clear -HC NU AL CE LS; lia.
  Qed.

  (** [presP] out of an [rpres] whose exclusion set lies in the frame window or the library-writable statics (P_fr_lib.v:316) *)
  Lemma presP_of_rpres : forall F st L (X : Z -> Prop) m m',
    RHEAP st (ac_lb F ++ L) m -> rpres (ac_lb F) (ac_sp F) X m m' -> ATOP <= ac_sp F ->
    (forall a, X a -> winF F a \/ plib_w a) -> presP F (winF F) m m'.
  Proof.
    intros F st L X m m' HP PR CE HX a Ha HC. pose proof ATOP_lo as AL. apply PR; [exact Ha| |].
    - destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; lia| right; right; exact HC| right; left].
      unfold plib_w, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
    - intros Xa. pose proof (HX a Xa) as WU. unfold pclient, PRELRO_LO, winF, P_TR_FRAME, plib_w, ralloc_static, GLOBALS_TOP, PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + clear -H1 H2 WU AL CE. lia.
      + destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        clear -Hr R1 R4 R5 WU AL CE. lia.
      + clear -HC NU WU AL CE. lia.
  Qed.

  (** P_fr_lib.v:334 *)
  Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** ** frag_R (the fixed statement U_S02_R.frag_R_stmtP; 11-15 plain w2                          frag_R_proof, UBSan twin
         pkg D17b/DU/Sp/U_fr_rep.v:64 frag_R_proof) *)
  (* ------------------------------------------------------------------- *)
  Ltac nwin := unfold r3_win, vwin_al, PDSL_STATICS; cbn; intros; lia.
  Ltac crng := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn; lia.
  (** the same side conditions over a cleared context: only the stack bound SPBIG is needed (speed:    ) *)
  Ltac sb := lazymatch goal with H : AddrU.img_hi + 65536 <= _ |- _ => clear - H end.
  Ltac dsj := cbn; sb; lia.
  Ltac nwinS := unfold r3_win, vwin_al, PDSL_STATICS; cbn; sb; intros; lia.
  Ltac crngS := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST;
                right; left; cbn; sb; lia.
  Ltac stkS := left; sb; lia.

  (** the begun D-state is well formed (11-15 P_fr_rep.v:152, as a lemma over a small context: speed,    ) *)
  Lemma begun_wf : forall (d : DS) p1 p2 p3 p4, vm_wf d -> d_live d = 0 -> vm_wf (begun_d d p1 p2 p3 p4).
  Proof. intros d p1 p2 p3 p4 W DL. destruct W; constructor; unfold begun_d, zgrant; dvcbn; try assumption; lia. Qed.

  Lemma frag_R_proof : frag_R_stmtP zstepD zkill_def zkill_inf zser_def zser_inf hp.
  Proof.
    unfold frag_R_stmtP. intros F K d st m s sv rep x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP RH SPR SL DP DCF DA VMWF RR FRM.
    destruct RH as ((vjunk & VJ & VJS) & (armed & far & pad1 & pad2 & AR & FAR & L1 & L2 & STC) & HP & (errv & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX)).
    pose proof SP as ((A16 & CE & ALO & AAB & AB47 & INB) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & (sc2 & SCR2) & (sc3 & SCR3) & (BDC & BDA & BDB) & (line & LINE) & (loc & LOC) & SAV).
    pose proof ALLOCINJ as (AEF1 & AEF2 & AEF3 & rest & LR & AEF4).
    pose proof (vw_alloc_n _ VMWF) as AN. cbv delta [fresh_dstate] in AN. dvcbn_in AN.
    pose proof (pconst_ok_of F K s SP SL R1 R4) as KOK.
    pose proof KOK as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
    assert (SPBIG : AddrU.img_hi + 65536 <= ac_sp F) by lia.
    unfold hregsP, lregsP, wz in *.
    (* the model's head: d0 <- getD ;; putD fresh ;;; z_begin *)
    unfold rinitD. apply implM_getD. apply implMD_put_bind. cbn [dtD_begin zlib_targetDP zlib_targetD].
    set (dF := fresh_dstate _ _ _ _ _ _ _ _ _ _ _ _) in VMWF |- *.
    (* machine: rep -> band B, memset V, field stores, alloc_base, memset ihdr, the first call's set-up *)
    apply implM_prefix.
    eapply (tr_Rpre _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) rep (d_alloc_n d) (ps_rep s) (ac_k F) vjunk armed far 0 0 0 0 pad1 pad2 (repeat (Z_to_bv 8 0) 48)
                    (Z_to_bv 64 (d_sched32 d)) m FR fc);
      [lia| lia| exact A16| exact RR| lia| exact KOK| exact L1| exact L2| apply repeat_length| exact AR| rewrite FAR; lia
      | lia| lia| lia| lia| exact BDB| exact VJ| exact VJS| exact STC| exact AEF2| exact MEMI|].
    intros m1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 V1 BD1 STC1 AEF1' MU1 WM1 MI1. apply evt_done.
    assert (HP1 : RHEAP st (ac_lb F) m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|].
      constructor; [right; left; unfold PDSL_STATICS, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    assert (AUX1 : rauxv_ok m1 (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold PDSL_STATICS, RAUXV_CELL.
      constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; lia| constructor]]]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv]).
    { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]. }
    (* dsl_begin's four calls and the first loop test *)
    eapply implM_post_evt.
    { eapply (tr_R3 (ac_sp F) (ac_lo F) (ac_ab F) (ac_cfg F) (pk_cfg_len (ac_k F)) (d_alloc_n d) (ac_k F) dF st (ac_lb F) armed far 0 0 0 0 pad1 pad2 m1 FR fc errv);
        [lia| lia| exact A16| exact KOK| lia| reflexivity| exact V1| exact STC1| exact HP1| exact AUX1| exact ST1| exact CE| lia
        | unfold ZALLOC_STACK, RMALLOC_STACK; lia| exact ERR1| exact MI1| exact FRM]. }
    cbv beta. intros [[] d''] st' ms' PO. unfold tr_R3_post in PO. cbn [snd] in PO.
    destruct PO as (p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & z1 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z28 & z29 & z30 & z31
                    & m' & errv' & ED & -> & V' & BR1 & BR2 & BR3 & BR4 & HP' & BLK1 & BLK2 & BLK3 & BLK4 & STC' & MI' & ST' & ERR' & AUX' & SOE & ZP).
    pose proof BR1 as (B1a & _ & _ & B1d & _). pose proof BR2 as (B2a & _ & _ & B2d & _). pose proof BR3 as (B3a & _ & _ & B3d & _). pose proof BR4 as (B4a & _ & _ & B4d & _).
    (* the two transports every surviving chunk takes: tr_Rpre's footprint (rep slot, V, ihdr), then the calls' [rpres] *)
    assert (T : forall A cs, rw_cells psegs m A cs ->
              disjoint_from [(ac_sp F + 240, ac_sp F + 248); (ac_sp F + 504, ac_sp F + 1152); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat (cells_size cs)) ->
              rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat (cells_size cs)) ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ r3_win (ac_sp F) a) ->
              rw_cells psegs m' A cs).
    { intros A cs H D R NX. eapply rpres_rw_cells; [exact ZP| | exact R| exact NX]. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| exact D]. }
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.
    apply evt_done.
    exists z1, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z28, z29, z30, z31, FR, fc, m'.
    split; [rewrite N4; reflexivity|]. split; [exact FRM|].
    split.
    { (* BegunP *)
      exists (set_arena (fresh_vmc (ac_k F) (d_alloc_n d)) A4 90176), [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)],
             armed, far, pad1, pad2, p1, p2, p3, p4, A1, A2, A3, A4.
      rewrite ED.
      split; [exact V'|].
      split. { abstract (unfold begun_d, zgrant; subst dF; cbv delta [fresh_dstate]; dvcbn;
               unfold vm_rel, fresh_vmc; dvcbn; rewrite ?N2, ?N3, ?N4, ?N5, ?N6, ?N7, ?N8, ?N9, ?DP, ?DCF;
               repeat (split; [first [reflexivity| destruct (k_terse K); reflexivity| unfold DSL_NONE; reflexivity| unfold P_FNV_BASIS, fnv_basis; reflexivity| exact hs_rel_empty16]|]);
               reflexivity). }
      split; [exact (begun_wf dF p1 p2 p3 p4 VMWF eq_refl)|].
      unfold begun_d, zgrant. subst dF. cbv delta [fresh_dstate]. dvcbn.
      split. { (* arena_chain *)
        abstract (
        unfold BC in BLK1, BLK2, BLK3, BLK4; change (8208 - 16) with 8192 in BLK1; change (16400 - 16) with 16384 in BLK2; change (32784 - 16) with 32768 in BLK3, BLK4;
        apply (proj1 (rw_cells_app psegs m' A4 [C8 (Z_to_bv 64 A3); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK4;
        apply (proj1 (rw_cells_app psegs m' A3 [C8 (Z_to_bv 64 A2); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK3;
        apply (proj1 (rw_cells_app psegs m' A2 [C8 (Z_to_bv 64 A1); C8 (Z_to_bv 64 16400)] [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])) in BLK2;
        apply (proj1 (rw_cells_app psegs m' A1 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 8208)] [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])) in BLK1;
        destruct BLK1 as [H1 _]; destruct BLK2 as [H2 _]; destruct BLK3 as [H3 _]; destruct BLK4 as [H4 _];
        cbn; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A3; split; [exact H4|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A2; split; [exact H3|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A1; split; [exact H2|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists 0; split; [exact H1|]; reflexivity). }
      split; [reflexivity|]. split; [reflexivity|].
      split. { eapply RHEAP_perm; [exact HP'|].
               apply (Permutation_app_comm [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (ac_lb F)). }
      assert (SPLIT : forall A x y n, 0 <= n -> rw_cells psegs m' A [C8 x; C8 y; CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
                      rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).
      { intros A x y n N0 H. apply (proj1 (rw_cells_app psegs m' A [C8 x; C8 y] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in H.
        destruct H as [_ H]. cbn [cells_size csize Nat.add] in H. replace (A + Z.of_nat 16) with (A + 16) in H by lia. exact H. }
      unfold BC in BLK1, BLK2, BLK3, BLK4. change (8208 - 16) with 8192 in BLK1. change (16400 - 16) with 16384 in BLK2. change (32784 - 16) with 32768 in BLK3, BLK4.
      split; [apply (SPLIT _ _ _ 8192 ltac:(lia) BLK1)|]. split; [apply (SPLIT _ _ _ 16384 ltac:(lia) BLK2)|].
      split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK3)|]. split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK4)|].
      split; [exact AR|]. split; [exact FAR|]. split; [exact L1|]. split; [exact L2|]. split; [exact STC'|].
      (* BaseP *)
      exists errv'. unfold allocinj_cells. dvcbn. rewrite <- DCF.
      split. { abstract ((split; [| split; [| split]]);
        [ apply (T _ _ AEF1); [dsj| crngS| nwinS]
        | apply (T _ _ AEF2); [dsj| crngS| nwinS]
        | apply (T _ _ AEF3); [dsj| crngS| nwinS]
        | exists rest; split; [exact LR|];
          pose proof (T _ _ AEF4) as TA;
          replace (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096 in TA by reflexivity;
          apply TA; [cbn [disjoint_from]; clear -SPBIG; lia| unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; clear -SPBIG; lia
                    | unfold r3_win, vwin_al, PDSL_STATICS; clear -SPBIG; intros; lia] ]). }
      split. { abstract (rewrite SOE; destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6);
               exists flags, mode, tail, bufbytes; (split; [| split; [exact F2| split; [| auto]]]);
               [ apply (T _ _ F1); [dsj| crngS| nwinS]
               | pose proof (T _ _ F3) as TF;
                 replace (Z.of_nat (cells_size [CB 1024 bufbytes])) with 1024 in TF by reflexivity;
                 apply TF; [cbn [disjoint_from]; clear -SPBIG; lia| unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; clear -SPBIG; lia
                           | unfold r3_win, vwin_al, PDSL_STATICS; clear -SPBIG; intros; lia] ]). }
      assert (TB : forall A bs, bytes_at psegs m A bs -> blk_addr (ac_buf F) <= A -> A + zlength bs <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                   bytes_at psegs m' A bs).
      { intros A bs H LO HI. unfold zlength in HI. eapply rpres_bytes_at; [exact ZP| | |].
        - eapply bytes_at_transport; [exact H| exact MU1| cbn; lia].
        - right; right. exists (ac_buf F). split; [exact INB| lia].
        - nwin. }
      split. { rewrite <- DP. apply (TB _ _ PAY); [lia| unfold zlength; rewrite EquivShared.to_bytes_length; rewrite DP; unfold zlength in *; lia]. }
      split. { apply (TB _ _ CFG); [lia| unfold zlength; rewrite EquivShared.to_bytes_length; rewrite DCF; unfold zlength in *; lia]. }
      split; [exact IB1|]. split; [first [exact IB2| rewrite DCF in IB2; exact IB2]|]. split; [first [exact IB3| rewrite DP in IB3; exact IB3]|]. split; [exact ERR'|].
      split. { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
               - apply (T _ _ U1); [dsj| crngS| nwinS].
               - apply (T _ _ U2); [dsj| crngS| nwinS]. }
      split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. eapply rpres_none; [exact ZP| lia| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia| unfold r3_win, vwin_al, PDSL_STATICS; cbn; lia|].
               rewrite <- (UR a Ha). apply MU1. unfold wz. rewrite unsigned_lit by lia. cbn. lia. }
      split; [exact MI'|]. split; [exact ST'|]. exact AUX'. }
    split.
    { (* spriv *)
      unfold spriv, PCONSTS, set_rep. cbn [ps_af ps_rep].
      unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in *.
      split; [| split; [| split; [| split; [| split; [| split]]]]].
      - abstract (exists scr; apply (T _ _ SCR); [dsj| stkS| nwinS]).
      - abstract (exists sc2; apply (T _ _ SCR2); [dsj| stkS| nwinS]).
      - abstract (exists sc3; apply (T _ _ SCR3); [dsj| stkS| nwinS]).
      - abstract ((split; [| split]);
          [ apply (T _ _ BDC); [dsj| stkS| nwinS]
          | unfold const_cells in *; apply (T _ _ BDA); [dsj| stkS| nwinS]
          | eapply rpres_rw_cells; [exact ZP| exact BD1| stkS| nwinS] ]).
      - abstract (exists line; apply (T _ _ LINE); [dsj| stkS| nwinS]).
      - abstract (exists loc; apply (T _ _ LOC); [dsj| stkS| nwinS]).
      - abstract (apply (T _ _ SAV); [dsj| stkS| nwinS]). }
    (* presP *)
    eapply presP_trans.
    - eapply (presP_of_munch2 F st []); [rewrite app_nil_r; exact HP| exact CE| lia| exact MU1| exact WM1|].
      constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [right; unfold PLIB_W_LO, PLIB_W_HI; cbn; lia| constructor].
    - eapply (presP_of_rpres F st []); [rewrite app_nil_r; exact HP1| exact ZP| lia|].
      unfold r3_win, vwin_al, winF, P_TR_FRAME, plib_w, PLIB_W_LO, PLIB_W_HI, PDSL_STATICS. intros a [Xa|Xa]; [left; lia| right; left; lia].
  Qed.
End FrRep.
