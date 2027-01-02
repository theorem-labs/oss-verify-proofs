(*                          for        (                 ; api r2          PLAIN, pin            , lps         ):
   D17b/DP/Tr2/Sp/P_tr_R.v = the 11-15 D17b/DP/Sp/P_tr_R.v (the walk of target_run's repeat initialisation and dsl_begin) over
   the r2 vocabulary (     same module base name, same lemma names), split out of the proved segment proof
                                              with no proof change.
   r2 changes against 11-15: the r2 offsets (target_run+0x1a0 .. +0x39c, the zalloc blocks at +0x210 / +0x270 / +0x2cc / +0x32c,
   the loop test at +0x384); the r2 frame (Tr2/PSpFrame: frame 1328, band A @80 = const_cells k af rep with two flags, rep @216,
   V @520); the r2 registers (Tr2/PSpFrame.plregs SPF (pk_cfg k) (pk_cfg_len k): s6 cfg, s8 statics, s10 cfg_len, x27 in the
   place of the 11-15 x26; the zalloc sizes in s2 = 0x2010 and s1 = 0x4010 / 0x8010); tramp_alloc_count / tramp_alloc_raw_malloc
   for the 11-15           *.  tr_R3 also walks dsl_unreached's entry for an empty payload (target_run+0x3c00: li s3,16 ;
   beqz a0 -> target_run+0x3c84, the 11-15 P_tr_U0.tr_U0_entry step), so tr_R3_post's pc is
   (if 0 <? pk_pay_len k then P_LOOP_HEAD else P_TD_HEAD) and its s3 is (if 0 <? pk_pay_len k then x19 else 16).
   memset_specZ comes from the 11-15 D17b/DP/Sp/P_libwrap.v (r2-valid text, md5                                 , imported
   as in 11-15;         no local copy,    ).  rheap_pres_of_stack_munch: 11-15 l.161-174, unchanged.
   Section hypothesis of R3: MALLOC : rmalloc_stmt (11-15 P_tr_R.v:224). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import F_memset F_allocinj StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import P_libwrap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** The run inputs and V after the repeat initialisation (11-15 P_tr_R.v l.33-63, r2 frame) *)
(* ===================================================================== *)

(** V as the repeat initialisation leaves it (before dsl_begin's allocations): a function of the band's inputs [k], alloc_base *)
Definition fresh_vmc (k : pconst) (an : Z) : vmc :=
  VMC (pk_pay k) (pk_pay_len k) 0 0 0 (pk_cfg k) (pk_cfg_len k) (cfg_repeats (pk_c0 k)) (cfg_terse (pk_c0 k)) (cfg_step_max (pk_c0 k))
      0 0 0 0 0 0 3 0 0 0 an 0 0 P_FNV_BASIS (pk_seed k) 0 0 (repeat hzero 16) 0 0 (repeat (Z_to_bv 8 0) 64).

(** the standing facts on the band's inputs every R segment needs *)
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

(** any 648-byte chunk re-read as [16 bytes; 632 bytes] for the memset *)
Lemma v_region_split : forall m A cs, rw_cells psegs m A cs -> cells_size cs = 648%nat ->
  exists j0 j1, rw_cells psegs m A [CB 16 j0; CB 632 j1].
Proof.
  intros m A cs H S.
  assert (L : length (cells_bytes cs) = 648%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  exists (firstn 16 (cells_bytes cs)), (skipn 16 (cells_bytes cs)).
  eapply rw_cells_recast; [exact H| cbn; rewrite length_firstn, length_skipn; repeat split; lia| | cbn; rewrite S; reflexivity].
  cbn [cells_bytes cbytes app]. rewrite app_nil_r. apply firstn_skipn.
Qed.

(* ===================================================================== *)
(** ** tr_Rpre: target_run+0x1a0 (the repeat head) -> target_run+0x210 (the first inlined zalloc) *)
(* ===================================================================== *)
Lemma tr_Rpre : forall (Q : machine_state -> Prop) (SPF rep an af rp0 : Z) (k : pconst) (vold : list cell) (armed far scin scout scdict scwin : Z)
    (pad1 pad2 ihdr : list byte) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> SPF mod 16 = 0 -> 0 <= rep < 2^64 -> 0 <= an < 2^31 -> pconst_ok k ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat -> 0 <= armed < 256 -> 0 <= far < 256 ->
  0 <= scin < 2^64 -> 0 <= scout < 2^64 -> 0 <= scdict < 2^64 -> 0 <= scwin < 2^64 ->
  rw_cells psegs m (SPF + 80) (const_cells k af rp0) -> rw_cells psegs m (SPF + 520) vold -> cells_size vold = 648%nat ->
  rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     VAT psegs m' (SPF + 520) (fresh_vmc k an) ->
     rw_cells psegs m' (SPF + 80) (const_cells k af rep) ->
     rw_cells psegs m' PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
     rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] ->
     munch [(SPF + 216, SPF + 224); (SPF + 520, SPF + 1168); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x210))) x3 (Z_to_bv 64 RATP) y5 y6 y7 x8
                          (Z_to_bv 64 0x4010) y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 0x2010) x19 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 P_Z1) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 0x4010) (Z_to_bv 64 rep)
                       x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_REPEAT_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP16 RR AN KOK L1 L2 L3 AR FR SC1 SC2 SC3 SC4 BD V VS STC AEF MI K.
  pose proof KOK as (C0 & CF & CL & CL0 & PY & PL & SD).
  pose proof (cfg_repeats_range (pk_c0 k) C0) as RG1. pose proof (cfg_terse_range (pk_c0 k) C0) as RG2. pose proof (cfg_step_max_val (pk_c0 k) C0) as [_ RG3].
  unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z1, P_REPEAT_HEAD in *. unfold PDSL_STATICS, PAEF_BLOCK, P_IHDR in *.
  pose proof (munch_refl [(SPF + 216, SPF + 224); (SPF + 520, SPF + 1168); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct (v_region_split m _ vold V VS) as (j0 & j1 & VR). clear V VS.
  apply (proj1 (rw_cells_app psegs m (SPF + 520) [CB 16 j0] [CB 632 j1])) in VR. destruct VR as [V0 V1]. cbn [cells_size csize Nat.add] in V1.
  replace (SPF + 520 + Z.of_nat 16) with (SPF + 536) in V1 by lia.
  unfold const_cells in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD. unfold P_IHDR, PDSL_STATICS in BD.
  unfold statics_cells in STC.
  (* sd a0,216 ; li a2,632 ; addi a0,sp,536 ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep. zstep.
  call (memset_specZ (SPF + 536) 0 632); [lia| lia| lia| lia| exact V1| exact MI|].
  change (Z.to_nat 632) with 632%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  name_mem m1.
  assert (V : VAT psegs m1 (SPF + 520) (vzero_tail (zjunk (firstn 8 j0)) (zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64))).
  { apply (vzero_recast _ _ j0). apply (proj2 (rw_cells_app psegs m1 (SPF + 520) [CB 16 j0] [CB 632 (repeat (Z_to_bv 8 0) 632)])).
    split; [exact V0|]. cbn [cells_size csize Nat.add]. replace (SPF + 520 + Z.of_nat 16) with (SPF + 536) by lia. exact POST. }
  clear V0 POST. vat_open V. unfold vzero_tail in V. vmcbn_in V.
  (* ld 168 ; sd 520 ; ld 176 ; sd 528 ; sd s6,560 ; sd s10,568 ; ld 160 ; sw 576 ; ld 152 ; sw 580 ; ld 144 ; sd 584 ;
     li 3 ; sw 636 ; sd s9,680 ; ld 184 ; sd 688 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* jal tramp_alloc_count *)
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bits an); [unfold PAEF_BLOCK; exact AEF| exact AN]|].
  cbv beta. intros ms' ->.
  replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1fc)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1fc)))
    by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  (* sw alloc_base,660 ; li a2,48 ; ld a0,224 ; li a1,0 ; jal memset(&ihdr) *)
  zstep. zstep. zstep. zstep. zstep.
  name_mem m2.
  apply (proj1 (rw_cells_app psegs m2 PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 scin); C8 (Z_to_bv 64 scout); C8 (Z_to_bv 64 scdict); C8 (Z_to_bv 64 scwin)] [CB 48 ihdr])) in STC.
  destruct STC as [ST1 ST2]. cbn [cells_size csize Nat.add] in ST2.
  assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity.
  call (memset_specZ (PDSL_STATICS + 40) 0 48); [unfold PDSL_STATICS; lia| lia| unfold PDSL_STATICS; lia| lia| exact ST2| exact MI|].
  change (Z.to_nat 48) with 48%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  name_mem m3.
  assert (STC : rw_cells psegs m3 PDSL_STATICS ([C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 scin); C8 (Z_to_bv 64 scout); C8 (Z_to_bv 64 scdict); C8 (Z_to_bv 64 scwin)] ++ [CB 48 (repeat (Z_to_bv 8 0) 48)])).
  { apply (proj2 (rw_cells_app psegs m3 PDSL_STATICS _ _)). split; [exact ST1| cbn [cells_size csize Nat.add]; exact POST]. }
  clear ST1 POST. cbn [app] in STC.
  try (replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x210)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x210)))
         by (symmetry; apply ret_pc_even; [lia| reflexivity])).
  eapply K; [| unfold const_cells; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]; unfold P_IHDR, PDSL_STATICS; exact BD
            | exact STC| exact AEF| exact MU| exact WM| exact MI].
  unfold fresh_vmc, P_FNV_BASIS. vat_close. exact V.
Qed.

(* ===================================================================== *)
(** ** The four inlined dsl_zalloc blocks (11-15 P_tr_R.v l.131-698, r2 offsets and registers) *)
(* ===================================================================== *)

(** the D-state after a granted allocation of [t] bytes at model pointer [p] (DslPrimD.dsl_zalloc's update) *)
Definition zgrant {T H : Type} (d : dstate bptr T H) (p : bptr) (t : Z) : dstate bptr T H :=
  sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

Lemma set_arena_wf : forall v a l, vmc_wf v -> zu64 a -> zu64 l -> vmc_wf (set_arena v a l).
Proof. intros v a l WF ZA ZL. destruct WF; split; cbn; assumption. Qed.

(** the fresh zeroed block as header cells + payload chunk *)
Lemma zero_block_split : forall m A n, 0 <= n ->
  rw_cells psegs m A [CB (Z.to_nat (16 + n)) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat (16 + n)))] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
Proof.
  intros m A n N0 H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
  { eapply rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; try reflexivity. apply repeat_length.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. change (0 mod 256) with 0.
      rewrite <- !repeat_app. f_equal. lia.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

Section ZHelp.
  Context {rc : runConstT}.

(** writes confined to the stack window [lo, SP) preserve every client address of the allocator interface (11-15 P_tr_R.v
    l.161-174, unchanged) *)
Lemma rheap_pres_of_stack_munch : forall s0 LB SP lo0 W m m',
  RHEAP s0 LB m -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => lo0 <= fst iv /\ snd iv <= SP) W -> ATOP <= lo0 -> AddrP.img_hi <= lo0 ->
  rheap_pres LB SP m m'.
Proof.
  intros s0 LB SP lo0 W m m' HP MU WM FW CE GT a Ha HC. split; [| intros W0; apply WM; exact W0].
  apply MU. unfold wa. rewrite unsigned_lit by lia.
  assert (OUT : forall x, (x < lo0 \/ SP <= x) -> outside W x).
  { intros x Hx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [lia| apply IH; exact F2]. }
  apply OUT. destruct HC as [HC|[HC|HC]]; [lia| lia|].
  destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _). lia.
Qed.

Lemma rheap_pres_refl' : forall LB SP m, rheap_pres LB SP m m.
Proof. intros LB SP m a _ _. split; [reflexivity| intros W; exact W]. Qed.

(** what dsl_begin's blocks write besides fresh heap: V's arena/live fields (V+176 .. V+192) and sc_in..sc_win *)
Definition vwin_al (vA : Z) (a : Z) : Prop := vA + 176 <= a < vA + 192.
Definition r3_win (SPF : Z) (a : Z) : Prop := vwin_al (SPF + 520) a \/ PDSL_STATICS + 8 <= a < PDSL_STATICS + 40.

(** the granted path of an inlined zalloc: malloc ([rheap_pres]), then memset of the NEW block + stores inside [r3_win] *)
Lemma zinl_pres_grant : forall s0 s1 LB SPF lo0 A n p (W : list (Z * Z)) m m0 m2 m',
  RHEAP s0 LB m -> rpres LB SPF (r3_win SPF) m m0 -> rheap_pres LB SPF m0 m2 ->
  munch ((A, A + n) :: W) m2 m' -> wmono psegs m2 m' ->
  Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> r3_win SPF a) W ->
  RHEAP s1 ((p, A, n) :: LB) m' -> ATOP <= lo0 -> AddrP.img_hi <= lo0 -> lo0 <= SPF ->
  rpres LB SPF (r3_win SPF) m m'.
Proof.
  intros s0 s1 LB SPF lo0 A n p W m m0 m2 m' HP P0 PR MU WM FW HP' CE GT LO. intros a Ha HC NV.
  destruct (P0 a Ha HC NV) as [E0 W0]. destruct (PR a Ha HC) as [E1 W1].
  assert (OUTW : outside W a).
  { clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. intros In1. apply NV. apply F1. exact In1. }
  assert (OUT : outside ((A, A + n) :: W) a).
  { cbn. split; [| exact OUTW]. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP' (or_introl eq_refl)) as BR. cbn in BR.
    destruct BR as (B1 & B2 & B3 & B4 & B5).
    destruct HC as [HC|[HC|HC]].
    - lia.
    - destruct HC as [HC _]. lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP') as ND. cbn in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
      assert (NE : blk_id (p, A, n) <> blk_id b).
      { intros E. apply NI. apply in_map_iff. exists b. split; [symmetry; exact E| exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP' (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn in DJ. lia. }
  split.
  - rewrite <- E0, <- E1. apply MU. rewrite wa_unsigned by lia. exact OUT.
  - intros Wv. apply WM. apply W1. apply W0. exact Wv.
Qed.

End ZHelp.

Lemma blk_cells_size : forall a b n bs, 0 <= n -> Z.of_nat (cells_size [C8 a; C8 b; CB (Z.to_nat n) bs]) = 16 + n.
Proof. intros a b n bs N0. unfold cells_size. cbn [csize fold_right]. rewrite !Nat2Z.inj_add, Z2Nat.id by lia. cbn. lia. Qed.

Lemma Lz_BUF : DSL_BUF_MAX DslZlib.Lz = 65536%N. Proof. reflexivity. Qed.
Lemma Lz_LIVE : DSL_LIVE_MAX DslZlib.Lz = 4194304%N. Proof. reflexivity. Qed.
Lemma Lz_HDR : DSL_ARENA_HDR DslZlib.Lz = 16%N. Proof. reflexivity. Qed.

Section R3.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.

  (** the block an inlined zalloc leaves: header (next = old arena, size = total) + zeroed payload *)
  Definition BC (arena total : Z) : list cell :=
    [C8 (Z_to_bv 64 arena); C8 (Z_to_bv 64 total); CB (Z.to_nat (total - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (total - 16)))].

  (** what each inlined zalloc hands on (at the head of the next block): s0 = p = A + 16, s1 = the size register it used or keeps,
      a0 = the new live, V's arena/live updated, the new heap block, the band / statics / errno / auxv facts re-established *)
  Definition zinl_post (SPF lo B total pc : Z) (x9v : Z) (x3 x18 x19 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (v : vmc) (d : DS) (st : PState) (LB : list block) (k : pconst) (af rep : Z) (stc' : list cell) (m : word -> option byte)
      (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p : bptr) (A : Z) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : word -> option byte) (errv' : word),
      r = (true, zgrant d p total)
      /\ ms' = MS (plregs SPF (pk_cfg k) (pk_cfg_len k) y1 x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (A + 16)) (Z_to_bv 64 x9v) (Z_to_bv 64 (mv_live v + total))
                          y11 y12 y13 y14 y15 y16 y17 x18 x19 x27 y28 y29 y30 y31)
                  F (Z_to_bv 64 pc) fc None m' (seg_rom psegs)
      /\ VAT psegs m' (SPF + 520) (set_arena v A (mv_live v + total)) /\ rblock_range A total
      /\ RHEAP st' ((p, A, total) :: LB) m'
      /\ rw_cells psegs m' A (BC (mv_arena v) total)
      /\ rw_cells psegs m' (SPF + 80) (const_cells k af rep)
      /\ rw_cells psegs m' PDSL_STATICS stc'
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ rpres LB SPF (r3_win SPF) m m'.

  (** Z1: sc_in's block, target_run+0x210 -> +0x270: n = 8192 (total 0x2010 = s2), cap word @112 *)
  Lemma tr_Z1 : forall (SPF lo B af rep : Z) (k : pconst) (v : vmc) (d : DS) (st : PState) (LB : list block) (stc : list cell)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x27 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 8208 <= 4194304 ->
    rw_cells psegs m (SPF + 80) (const_cells k af rep) -> rw_cells psegs m PDSL_STATICS stc -> cells_size stc = 88%nat ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1328 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 8192) d) st
          (zinl_post SPF lo B 8208 P_Z2 0x4010 x3 (Z_to_bv 64 8208) x19 x27 F fc v d st LB k af rep stc m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 0x4010) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP BD STC STS HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z1, P_Z2, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *.
    assert (HPE : PAEF_EXT = AddrP.d_aef_ext) by reflexivity. assert (HPB : PAEF_BLOCK = AddrP.d_aef_armed) by reflexivity. assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: the call transports see the values *)
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 8192)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cells in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in BD.
    (* ld live,704 ; ld cap,112 ; add ; li s0,0 ; ld cmp,248 ; bltu (not taken) *)
    apply implM_prefix.
    zstep. zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 8192))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
    (* mv a0,s2 ; jal tramp_alloc_raw_malloc ; [there] j malloc *)
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 8192)) with 8208 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        rmalloc_post (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x230))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 0) (Z_to_bv 64 0x4010) (Z_to_bv 64 8208) x19
                     (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                     (Z_to_bv 64 (pk_cfg_len k)) x27 F fc st LB 8208 lo B _ (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 8208 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + exact HP.
        + exact AUX.
        + lia.
        + exact ST.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace (RTP + -164) with RERRNO by reflexivity. exact ERR.
        + exact MI.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace (RTP + -164) with RERRNO in ERR2 by reflexivity.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x230)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x230)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    (* everything at/above SPF and the image statics ride through malloc *)
    assert (V2 : rw_cells psegs m2 (SPF + 520) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; exact V| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegs m2 (SPF + 80) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    assert (STC2 : rw_cells psegs m2 PDSL_STATICS stc).
    { eapply rheap_pres_rw_cells; [exact HPR| exact STC|]. right; left. rewrite STS. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia. }
    clear V BD STC ST MI ERR.
    pose proof (munch_refl [(A, A + 8208); (SPF + 520 + 176, SPF + 520 + 192)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    apply implM_modify_ret.
    (* beqz a0 (not taken: A > 0) ; mv s0,a0 ; li a1,0 ; mv a2,s2 ; jal memset *)
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: values for the call transport *)
    call (memset_specZ A 0 8208); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 8208) with (Z.to_nat (16 + 8192)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
    (* ld arena,696 ; sd s2,8(s0) ; sd a0,0(s0) ; ld live,704 ; add ; sd s0,696 ; sd a0,704 ; addi s0,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the post *)
    apply evt_done. unfold zinl_post, plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z2, PDSL_STATICS, RERRNO. do 19 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 8208); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BC. change (8208 - 16) with 8192.
             apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 8208)] [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cells. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|].
    eapply (zinl_pres_grant st s' LB SPF lo A 8208 p [(SPF + 520 + 176, SPF + 520 + 192)] m m m2);
      [exact HP| apply rpres_refl| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_trans; [apply rheap_pres_refl'| eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb]].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_al. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 8208); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  (** the shared middle of Z2 .. Z4 after the size test: malloc of [total] (in s1), memset, header, V's arena/live *)
  (** Z2: sc_out's block, target_run+0x270 -> +0x2cc: n = 16384 (total 0x4010 = s1), cap word @104; stores the previous p (s0) to sc_in first *)
  Lemma tr_Z2 : forall (SPF lo B af rep : Z) (k : pconst) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far p1v scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 16400 <= 4194304 -> 0 <= p1v < 2^64 ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
    rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1328 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 16384) d) st
          (zinl_post SPF lo B 16400 P_Z3 0x4010 x3 x18 x19 x27 F fc v d st LB k af rep
                     (statics_cells armed far pad1 pad2 p1v scout scdict scwin ihdr) m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 p1v) (Z_to_bv 64 0x4010) (Z_to_bv 64 (mv_live v))
                      x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP P1R L1 L2 L3 BD STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HPE : PAEF_EXT = AddrP.d_aef_ext) by reflexivity. assert (HPB : PAEF_BLOCK = AddrP.d_aef_armed) by reflexivity.
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z2, P_Z3, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *. unfold statics_cells in STC.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(PDSL_STATICS + 8, PDSL_STATICS + 16)] m) as MU. pose proof (wmono_refl psegs m) as WM. unfold PDSL_STATICS in MU.
    unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 16384)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cells in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in BD.
    (* ld cap,104 ; add ; sd s0 -> sc_in (8(s8)) ; ld cmp,248 ; bltu (not taken) *)
    apply implM_prefix.
    zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 16384))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
    (* mv a0,s1 ; jal tramp_alloc_raw_malloc ; [there] j malloc *)
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 16384)) with 16400 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        rmalloc_post (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x28c))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 p1v) (Z_to_bv 64 0x4010) x18 x19
                     (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                     (Z_to_bv 64 (pk_cfg_len k)) x27 F fc st LB 16400 lo B _ (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 16400 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + eassumption.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace (RTP + -164) with RERRNO by reflexivity. eassumption.
        + eassumption.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace (RTP + -164) with RERRNO in ERR2 by reflexivity.
    lazymatch type of MU with munch _ m ?mx =>
      assert (P0 : rpres LB SPF (r3_win SPF) m mx)
        by (eapply (rpres_of_munch st LB SPF lo); [exact HP| exact MU| exact WM| constructor; [left; cbn; intros a Ha; right; unfold PDSL_STATICS; lia| constructor]| exact CEIL| exact GT]);
      assert (HP0 : RHEAP st LB mx)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor])
    end.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x28c)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x28c)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (V2 : rw_cells psegs m2 (SPF + 520) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; eassumption| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegs m2 (SPF + 80) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    lazymatch type of STC with rw_cells _ _ _ ?cs =>
      assert (STC2 : rw_cells psegs m2 PDSL_STATICS cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact STC| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia]) end.
    clear BD STC.
    pose proof (munch_refl [(A, A + 16400); (SPF + 520 + 176, SPF + 520 + 192)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    apply implM_modify_ret.
    (* beqz a0 (not taken: A > 0) ; mv s0,a0 ; li a1,0 ; mv a2,s1 ; jal memset *)
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: values for the call transport *)
    call (memset_specZ A 0 16400); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 16400) with (Z.to_nat (16 + 16384)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
    (* ld arena ; sd s1,8(s0) ; sd a0,0(s0) ; ld live ; add ; sd arena ; sd live ; addi s0,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold zinl_post, plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z3, PDSL_STATICS, RERRNO. do 19 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 16400); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BC. change (16400 - 16) with 16384.
             apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 16400)] [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cells. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|].
    eapply (zinl_pres_grant st s' LB SPF lo A 16400 p [(SPF + 520 + 176, SPF + 520 + 192)] m m0 m2);
      [exact HP| exact P0| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_al. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 16400); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  (** Z3: sc_dict's block, target_run+0x2cc -> +0x32c: n = 32768 (total 0x8010 -> s1 from @136), cap word @232; stores the previous p to sc_out first *)
  Lemma tr_Z3 : forall (SPF lo B af rep : Z) (k : pconst) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far p2v scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 32784 <= 4194304 -> 0 <= p2v < 2^64 ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
    rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1328 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 32768) d) st
          (zinl_post SPF lo B 32784 P_Z4 0x8010 x3 x18 x19 x27 F fc v d st LB k af rep
                     (statics_cells armed far pad1 pad2 scin p2v scdict scwin ihdr) m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 p2v) (Z_to_bv 64 0x4010) (Z_to_bv 64 (mv_live v))
                      x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP P1R L1 L2 L3 BD STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z3, P_Z4, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *. unfold statics_cells in STC.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(PDSL_STATICS + 16, PDSL_STATICS + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM. unfold PDSL_STATICS in MU.
    unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 32768)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cells in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in BD.
    (* ld cap,232 ; add ; sd s0 -> sc_out (16(s8)) ; ld s1,136 ; ld cmp,248 ; bltu (not taken) *)
    apply implM_prefix.
    zstep. zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 32768))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
    (* mv a0,s1 ; jal tramp_alloc_raw_malloc ; [there] j malloc *)
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 32768)) with 32784 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        rmalloc_post (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x2ec))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 p2v) (Z_to_bv 64 0x8010) x18 x19
                     (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                     (Z_to_bv 64 (pk_cfg_len k)) x27 F fc st LB 32784 lo B _ (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 32784 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + eassumption.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace (RTP + -164) with RERRNO by reflexivity. eassumption.
        + eassumption.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace (RTP + -164) with RERRNO in ERR2 by reflexivity.
    lazymatch type of MU with munch _ m ?mx =>
      assert (P0 : rpres LB SPF (r3_win SPF) m mx)
        by (eapply (rpres_of_munch st LB SPF lo); [exact HP| exact MU| exact WM| constructor; [left; cbn; intros a Ha; right; unfold PDSL_STATICS; lia| constructor]| exact CEIL| exact GT]);
      assert (HP0 : RHEAP st LB mx)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor])
    end.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x2ec)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x2ec)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (V2 : rw_cells psegs m2 (SPF + 520) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; eassumption| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegs m2 (SPF + 80) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    lazymatch type of STC with rw_cells _ _ _ ?cs =>
      assert (STC2 : rw_cells psegs m2 PDSL_STATICS cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact STC| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia]) end.
    clear BD STC.
    pose proof (munch_refl [(A, A + 32784); (SPF + 520 + 176, SPF + 520 + 192)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    apply implM_modify_ret.
    (* beqz a0 (not taken: A > 0) ; mv s0,a0 ; li a1,0 ; mv a2,s1 ; jal memset *)
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: values for the call transport *)
    call (memset_specZ A 0 32784); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 32784) with (Z.to_nat (16 + 32768)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
    (* ld arena ; sd s1,8(s0) ; sd a0,0(s0) ; ld live ; add ; sd arena ; sd live ; addi s0,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold zinl_post, plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z4, PDSL_STATICS, RERRNO. do 19 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BC. change (32784 - 16) with 32768.
             apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cells. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|].
    eapply (zinl_pres_grant st s' LB SPF lo A 32784 p [(SPF + 520 + 176, SPF + 520 + 192)] m m0 m2);
      [exact HP| exact P0| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_al. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  (** Z4: sc_win's block, target_run+0x32c -> +0x384: n = 32768 (total 0x8010 = s1), cap word @232; stores the previous p to sc_dict first *)
  Lemma tr_Z4 : forall (SPF lo B af rep : Z) (k : pconst) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far p3v scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 32784 <= 4194304 -> 0 <= p3v < 2^64 ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
    rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1328 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 32768) d) st
          (zinl_post SPF lo B 32784 P_LH0 0x8010 x3 x18 x19 x27 F fc v d st LB k af rep
                     (statics_cells armed far pad1 pad2 scin scout p3v scwin ihdr) m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 p3v) (Z_to_bv 64 0x8010) (Z_to_bv 64 (mv_live v))
                      x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP P1R L1 L2 L3 BD STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z4, P_LH0, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *. unfold statics_cells in STC.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(PDSL_STATICS + 24, PDSL_STATICS + 32)] m) as MU. pose proof (wmono_refl psegs m) as WM. unfold PDSL_STATICS in MU.
    unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 32768)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cells in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in BD.
    (* ld cap,232 ; add a0 ; sd s0 -> sc_dict (24(s8)) ; ld cmp,248 ; bltu (not taken) *)
    apply implM_prefix.
    zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 32768))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
    (* mv a0,s1 ; jal tramp_alloc_raw_malloc ; [there] j malloc *)
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 32768)) with 32784 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        rmalloc_post (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x348))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 p3v) (Z_to_bv 64 0x8010) x18 x19
                     (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                     (Z_to_bv 64 (pk_cfg_len k)) x27 F fc st LB 32784 lo B _ (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 32784 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + eassumption.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace (RTP + -164) with RERRNO by reflexivity. eassumption.
        + eassumption.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace (RTP + -164) with RERRNO in ERR2 by reflexivity.
    lazymatch type of MU with munch _ m ?mx =>
      assert (P0 : rpres LB SPF (r3_win SPF) m mx)
        by (eapply (rpres_of_munch st LB SPF lo); [exact HP| exact MU| exact WM| constructor; [left; cbn; intros a Ha; right; unfold PDSL_STATICS; lia| constructor]| exact CEIL| exact GT]);
      assert (HP0 : RHEAP st LB mx)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor])
    end.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x348)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x348)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (V2 : rw_cells psegs m2 (SPF + 520) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; eassumption| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegs m2 (SPF + 80) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    lazymatch type of STC with rw_cells _ _ _ ?cs =>
      assert (STC2 : rw_cells psegs m2 PDSL_STATICS cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact STC| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia]) end.
    clear BD STC.
    pose proof (munch_refl [(A, A + 32784); (SPF + 520 + 176, SPF + 520 + 192)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    apply implM_modify_ret.
    (* beqz a0 (not taken: A > 0) ; mv s0,a0 ; li a1,0 ; mv a2,s1 ; jal memset *)
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: values for the call transport *)
    call (memset_specZ A 0 32784); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 32784) with (Z.to_nat (16 + 32768)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
    (* ld arena ; sd s1,8(s0) ; sd a0,0(s0) ; ld live ; add ; sd arena ; sd live ; addi s0,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold zinl_post, plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_LH0, PDSL_STATICS, RERRNO. do 19 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BC. change (32784 - 16) with 32768.
             apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cells. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|].
    eapply (zinl_pres_grant st s' LB SPF lo A 32784 p [(SPF + 520 + 176, SPF + 520 + 192)] m m0 m2);
      [exact HP| exact P0| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_al. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** ** tr_R3: the four blocks + sc_win + the first loop test (+ dsl_unreached's entry for an empty payload), against z_beginD *)
  (* ------------------------------------------------------------------- *)
  Definition zt_begun : DslZlib.zt :=
    {| DslZlib.zt_in_ok := true; DslZlib.zt_out_ok := true; DslZlib.zt_dict_ok := true; DslZlib.zt_win_ok := true;
       DslZlib.zt_win := arr_make (Z.of_N DslZlib.SC_WIN) 0; DslZlib.zt_ihdr := 0; DslZlib.zt_next_hid := 1;
       DslZlib.zt_heads := []; DslZlib.zt_ibufs := [] |}.

  Definition begun_d (d : DS) (p1 p2 p3 p4 : bptr) : DS :=
    sd_t (zgrant (zgrant (zgrant (zgrant d p1 8208) p2 16400) p3 32784) p4 32784) zt_begun.

  Definition tr_R3_post (SPF lo B : Z) (x3 x19 x27 : word) (F : bvmap 5 word) (fc : bv 32) (k : pconst) (an af rep : Z) (d : DS)
      (st : PState) (LB : list block) (armed far : Z) (pad1 pad2 : list byte) (bits : word) (m : word -> option byte)
      (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (m' : word -> option byte) (errv' : word),
      snd r = begun_d d p1 p2 p3 p4
      /\ ms' = MS (plregs SPF (pk_cfg k) (pk_cfg_len k) y1 x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (A4 + 16)) (Z_to_bv 64 0x8010)
                          (Z_to_bv 64 (Z.b2z (0 <? pk_pay_len k))) (Z_to_bv 64 (pk_pay_len k)) (Z_to_bv 64 0) y13 y14 y15 y16 y17 y18
                          (if 0 <? pk_pay_len k then x19 else Z_to_bv 64 16) x27 y28 y29 y30 y31)
                  F (Z_to_bv 64 (if 0 <? pk_pay_len k then P_LOOP_HEAD else P_TD_HEAD)) fc None m' (seg_rom psegs)
      /\ VAT psegs m' (SPF + 520) (set_arena (fresh_vmc k an) A4 90176)
      /\ rblock_range A1 8208 /\ rblock_range A2 16400 /\ rblock_range A3 32784 /\ rblock_range A4 32784
      /\ RHEAP st' ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m'
      /\ rw_cells psegs m' A1 (BC 0 8208) /\ rw_cells psegs m' A2 (BC A1 16400) /\ rw_cells psegs m' A3 (BC A2 32784) /\ rw_cells psegs m' A4 (BC A3 32784)
      /\ rw_cells psegs m' (SPF + 80) (const_cells k af rep)
      /\ rw_cells psegs m' PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))
      /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ rpres LB SPF (r3_win SPF) m m'.

  Local Ltac rideb ZP H blk := eapply rpres_rw_cells; [exact ZP| exact H| right; right; exists blk; split; [cbn [In]; repeat (first [left; reflexivity| right])| unfold BC; rewrite blk_cells_size by lia; cbn; lia]
                                                      | unfold BC; rewrite blk_cells_size by lia; unfold r3_win, vwin_al, PDSL_STATICS; intros; lia].
  Local Ltac ridea ZP H := eapply rpres_rw_cells; [exact ZP| exact H| right; left; unfold PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                                  | unfold r3_win, vwin_al, PAEF_BLOCK, PDSL_STATICS; cbn; intros; lia].

  Lemma tr_R3 : forall (SPF lo B an af rep : Z) (k : pconst) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x27 x28 x29 x30 x31 : word),
    let v := fresh_vmc k an in
    AddrP.img_hi + RMALLOC_STACK <= SPF -> SPF + 1328 <= B -> B <= 2^47 -> SPF mod 16 = 0 -> pconst_ok k -> 0 <= an < 2^31 ->
    d_live d = 0 -> d_arena d = [] ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> 0 <= armed < 256 -> 0 <= far < 256 ->
    0 <= scin < 2^64 -> 0 <= scout < 2^64 -> 0 <= scdict < 2^64 -> 0 <= scwin < 2^64 ->
    VAT psegs m (SPF + 520) v -> rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] ->
    RHEAP st LB m -> rauxv_ok m B -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo -> lo <= SPF - RMALLOC_STACK ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (z_beginD raw_malloc d) st
          (tr_R3_post SPF lo B x3 x19 x27 F fc k an af rep d st LB armed far pad1 pad2 bits m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 0x4010) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros SP0 BB B47 SP16 KOK AN DL DA L1 L2 AR FR SC1 SC2 SC3 SC4 V BD STC AEF HP AUX ST CEIL GT LO ERR MI FRM.
    pose proof LO as LO'. unfold RMALLOC_STACK in LO', SP0.
    pose proof (fresh_vmc_wf k an KOK AN) as WF.
    unfold z_beginD.
    (* ---- block 1 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z1 SPF lo B af rep k (fresh_vmc k an) d st LB _ m F fc errv);
        [exact V| exact WF| cbn; lia| cbn; lia| cbn; lia| exact BD| exact STC| reflexivity| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO
        | exact SP16| exact ERR| exact MI| exact FRM]. }
    cbv beta. intros a1 d1 st1 ms1 PO.
    destruct PO as (p1 & A1 & u11 & u15 & u16 & u17 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v18 & v19 & v1a & v1b & m1 & errv1 & E & -> & V1 & BR1 & HP1 & BLK1 & BD1 & STC1 & MI1 & ST1 & ERR1 & AUX1 & SOE1 & ZP1).
    injection E as Ed Ea. subst a1 d1.
    change (rw_cells psegs m1 A1 (BC 0 8208)) in BLK1. change (VAT psegs m1 (SPF + 520) (set_arena (fresh_vmc k an) A1 8208)) in V1.
    assert (AEF1 : rw_cells psegs m1 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (ridea ZP1 AEF).
    pose proof BR1 as (B1a & B1b & B1c & B1d & B1e).
    assert (WF1 : vmc_wf (set_arena (fresh_vmc k an) A1 8208)) by (apply set_arena_wf; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V BD STC AEF HP AUX ST ERR MI.
    (* ---- block 2 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z2 SPF lo B af rep k (set_arena (fresh_vmc k an) A1 8208) _ st1 ((p1, A1, 8208) :: LB) armed far (A1 + 16) scin scout scdict scwin pad1 pad2 _ m1 F fc errv1);
        [exact V1| exact WF1| cbn; lia| cbn; lia| cbn; lia| lia| exact L1| exact L2| apply repeat_length| exact BD1| exact STC1| exact HP1| exact AUX1| exact BB| exact B47
        | exact ST1| exact CEIL| exact GT| exact LO| exact SP16| exact ERR1| exact MI1| exact FRM]. }
    cbv beta. intros a2 d2 st2 ms2 PO.
    destruct PO as (p2 & A2 & u21 & u25 & u26 & u27 & v21 & v22 & v23 & v24 & v25 & v26 & v27 & v28 & v29 & v2a & v2b & m2 & errv2 & E & -> & V2 & BR2 & HP2 & BLK2 & BD2 & STC2 & MI2 & ST2 & ERR2 & AUX2 & SOE2 & ZP2).
    injection E as Ed Ea. subst a2 d2.
    change (rw_cells psegs m2 A2 (BC A1 16400)) in BLK2. change (VAT psegs m2 (SPF + 520) (set_arena (fresh_vmc k an) A2 24608)) in V2.
    assert (AEF2 : rw_cells psegs m2 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (ridea ZP2 AEF1).
    assert (BLK1' : rw_cells psegs m2 A1 (BC 0 8208)) by (rideb ZP2 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    pose proof BR2 as (B2a & B2b & B2c & B2d & B2e).
    assert (WF2 : vmc_wf (set_arena (fresh_vmc k an) A2 24608)) by (apply set_arena_wf; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V1 WF1 BD1 STC1 AEF1 HP1 AUX1 ST1 ERR1 MI1.
    (* ---- block 3 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z3 SPF lo B af rep k (set_arena (fresh_vmc k an) A2 24608) _ st2 ((p2, A2, 16400) :: (p1, A1, 8208) :: LB) armed far (A2 + 16) (A1 + 16) scout scdict scwin pad1 pad2 _ m2 F fc errv2);
        [exact V2| exact WF2| cbn; lia| cbn; lia| cbn; lia| lia| exact L1| exact L2| apply repeat_length| exact BD2| exact STC2| exact HP2| exact AUX2| exact BB| exact B47
        | exact ST2| exact CEIL| exact GT| exact LO| exact SP16| exact ERR2| exact MI2| exact FRM]. }
    cbv beta. intros a3 d3 st3 ms3 PO.
    destruct PO as (p3 & A3 & u31 & u35 & u36 & u37 & v31 & v32 & v33 & v34 & v35 & v36 & v37 & v38 & v39 & v3a & v3b & m3 & errv3 & E & -> & V3 & BR3 & HP3 & BLK3 & BD3 & STC3 & MI3 & ST3 & ERR3 & AUX3 & SOE3 & ZP3).
    injection E as Ed Ea. subst a3 d3.
    change (rw_cells psegs m3 A3 (BC A2 32784)) in BLK3. change (VAT psegs m3 (SPF + 520) (set_arena (fresh_vmc k an) A3 57392)) in V3.
    assert (AEF3 : rw_cells psegs m3 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (ridea ZP3 AEF2).
    assert (BLK1' : rw_cells psegs m3 A1 (BC 0 8208)) by (rideb ZP3 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegs m3 A2 (BC A1 16400)) by (rideb ZP3 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    pose proof BR3 as (B3a & B3b & B3c & B3d & B3e).
    assert (WF3 : vmc_wf (set_arena (fresh_vmc k an) A3 57392)) by (apply set_arena_wf; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V2 WF2 BD2 STC2 AEF2 HP2 AUX2 ST2 ERR2 MI2.
    (* ---- block 4 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z4 SPF lo B af rep k (set_arena (fresh_vmc k an) A3 57392) _ st3 ((p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) armed far (A3 + 16) (A1 + 16) (A2 + 16) scdict scwin pad1 pad2 _ m3 F fc errv3);
        [exact V3| exact WF3| cbn; lia| cbn; lia| cbn; lia| lia| exact L1| exact L2| apply repeat_length| exact BD3| exact STC3| exact HP3| exact AUX3| exact BB| exact B47
        | exact ST3| exact CEIL| exact GT| exact LO| exact SP16| exact ERR3| exact MI3| exact FRM]. }
    cbv beta. intros a4 d4 st4 ms4 PO.
    destruct PO as (p4 & A4 & u41 & u45 & u46 & u47 & v41 & v42 & v43 & v44 & v45 & v46 & v47 & v48 & v49 & v4a & v4b & m4 & errv4 & E & -> & V4 & BR4 & HP4 & BLK4 & BD4 & STC4 & MI4 & ST4 & ERR4 & AUX4 & SOE4 & ZP4).
    injection E as Ed Ea. subst a4 d4.
    change (rw_cells psegs m4 A4 (BC A3 32784)) in BLK4. change (VAT psegs m4 (SPF + 520) (set_arena (fresh_vmc k an) A4 90176)) in V4.
    assert (AEF4 : rw_cells psegs m4 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (ridea ZP4 AEF3).
    assert (BLK1' : rw_cells psegs m4 A1 (BC 0 8208)) by (rideb ZP4 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegs m4 A2 (BC A1 16400)) by (rideb ZP4 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegs m4 A3 (BC A2 32784)) by (rideb ZP4 BLK3 (p3, A3, 32784)). clear BLK3. rename BLK3' into BLK3.
    pose proof BR4 as (B4a & B4b & B4c & B4d & B4e).
    clear V3 WF3 BD3 STC3 AEF3 HP3 AUX3 ST3 ERR3 MI3.
    (* the model's [tput]: no machine code *)
    cbv beta. unfold tput, DslPrimD.modify. apply implMD_modify.
    unfold fresh_vmc in V4. vat_open V4.
    unfold plregs, P_VH_OFF, P_VH_END, statics_cells in *. unfold PDSL_STATICS, PAEF_BLOCK, RERRNO, P_LOOP_HEAD, P_UNREACHED, P_TD_HEAD, P_LH0 in *.
    (* ld a1,528 ; ld a2,536 ; sd s0,32(s8) *)
    assert (KEEP : True -> rw_cells psegs m4 A1 (BC 0 8208) /\ rw_cells psegs m4 A2 (BC A1 16400) /\ rw_cells psegs m4 A3 (BC A2 32784) /\ rw_cells psegs m4 A4 (BC A3 32784))
      by (intros _; exact (conj BLK1 (conj BLK2 (conj BLK3 BLK4)))).
    clear BLK1 BLK2 BLK3 BLK4. pose proof (munch_refl [(PDSL_STATICS + 32, PDSL_STATICS + 40)] m4) as MU. pose proof (wmono_refl psegs m4) as WM. unfold PDSL_STATICS in MU.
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
    assert (HP4' : RHEAP st4 ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m4').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4| exact MU| exact WM|]. constructor; [| constructor].
      right; left. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
    assert (AUX4' : rauxv_ok m4' B) by (eapply rauxv_ok_frame; [exact AUX4| exact MU| exact WM|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor]).
    assert (ST4' : stk psegs m4' lo SPF) by (first [exact ST4| eapply stk_transport_disjoint; [exact ST4| exact MU| exact WM| cbn; lia]]). clear ST4.
    assert (ZP4' : rpres LB SPF (r3_win SPF) m m4').
    { eapply rpres_trans; [exact ZP1|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP2| apply Z.le_refl| intros b Hb; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP3| apply Z.le_refl| intros b Hb; right; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP4| apply Z.le_refl| intros b Hb; right; right; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_weaken; [eapply (rpres_of_munch st4 ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) SPF lo); [exact HP4| exact MU| exact WM| | exact CEIL| exact GT]
                           | apply Z.le_refl| intros b Hb; right; right; right; right; exact Hb| intros a Xa; exact Xa].
      constructor; [left; unfold r3_win, vwin_al, PDSL_STATICS; cbn; intros a Ha; right; lia| constructor]. }
    clear HP4 AUX4 ZP4 MU WM.
    pose proof KOK as (C0 & CF & CL & CL0 & PY & PL & SD).
    (* sltu a0,a2,a1 (a2 = pc = 0, a1 = prog_len) *)
    zstep.
    assert (POSTTAC : forall (pcv : Z) (a0w y19 : word) (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) mst,
      pcv = (if 0 <? pk_pay_len k then (addr! (AddrP.f_target_run + 0x39c)) else (addr! (AddrP.f_target_run + 0x3c84))) ->
      a0w = Z_to_bv 64 (Z.b2z (0 <? pk_pay_len k)) ->
      y19 = (if 0 <? pk_pay_len k then x19 else Z_to_bv 64 16) ->
      mst = MS (mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (A4 + 16)) (Z_to_bv 64 32784)
                    a0w (Z_to_bv 64 (pk_pay_len k)) (Z_to_bv 64 0) y13 y14 y15 y16 y17 y18
                    y19 (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                    (Z_to_bv 64 (pk_cfg_len k)) x27 y28 y29 y30 y31) F (Z_to_bv 64 pcv) fc None m4' (seg_rom psegs) ->
      tr_R3_post SPF lo B x3 x19 x27 F fc k an af rep d st LB armed far pad1 pad2 bits m
                 (tt, sd_t (zgrant (zgrant (zgrant (zgrant d p1 8208) p2 16400) p3 32784) p4 32784) zt_begun) st4 mst).
    { intros pcv a0w y19 y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 mst Epc Ea0 E19 ->.
      unfold tr_R3_post, begun_d, plregs, P_VH_OFF, P_VH_END, P_LOOP_HEAD, P_TD_HEAD, P_FNV_PRIME, P_FNV_BASIS, PDSL_STATICS, PAEF_BLOCK, RERRNO.
      exists p1, p2, p3, p4, A1, A2, A3, A4. do 16 eexists.
      split; [reflexivity|]. split; [subst pcv a0w y19; reflexivity|]. split; [unfold fresh_vmc; vat_close; exact V4|].
      split; [exact BR1|]. split; [exact BR2|]. split; [exact BR3|]. split; [exact BR4|]. split; [exact HP4'|].
      split; [exact BLK1|]. split; [exact BLK2|]. split; [exact BLK3|]. split; [exact BLK4|].
      split; [exact BD4|]. split; [unfold statics_cells; exact STC4|]. split; [exact AEF4|].
      split; [exact MI4|]. split; [exact ST4'|]. split; [exact ERR4|]. split; [exact AUX4'|].
      split; [rewrite SOE4, SOE3, SOE2, SOE1; reflexivity|]. exact ZP4'. }
    destruct (Z.ltb_spec 0 (pk_pay_len k)) as [PLp|PL0].
    - (* bltu a2,a1 -> the loop head *)
      try (replace (0 <? pk_pay_len k) with true by (symmetry; apply Z.ltb_lt; exact PLp)). cbn [Z.b2z].
      zstep. try (br_t Br; clear Br). apply evt_done.
      eapply (POSTTAC (addr! (AddrP.f_target_run + 0x39c)) (Z_to_bv 64 1) x19);
        first [reflexivity| rewrite (proj2 (Z.ltb_lt _ _) PLp); reflexivity| (match goal with |- ?g => idtac "UNSOLVED-PLp" g end; fail)].
    - (* bltu not taken ; j dsl_unreached's entry ; li s3,16 ; beqz a0 -> the teardown *)
      try (replace (0 <? pk_pay_len k) with false by (symmetry; apply Z.ltb_ge; exact PL0)). cbn [Z.b2z].
      zstep. try (br_f Br; clear Br). zstep. zstep. zstep. try (br_t Br; clear Br). apply evt_done.
      eapply (POSTTAC (addr! (AddrP.f_target_run + 0x3c84)) (Z_to_bv 64 0) (Z_to_bv 64 16));
        first [reflexivity| rewrite (proj2 (Z.ltb_ge _ _) PL0); reflexivity| (match goal with |- ?g => idtac "UNSOLVED-PL0" g end; fail)].
  Qed.
End R3.
