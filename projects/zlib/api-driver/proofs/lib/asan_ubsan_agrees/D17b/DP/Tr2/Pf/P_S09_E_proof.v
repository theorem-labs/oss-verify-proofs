(*                        (api r2          PLAIN, pin            , lps         ): the proof of segment P_S09_E =
   D17b/DP/Tr2/Seg/P_S09_E.{frag_E0a_stmtP, frag_E0_stmtP}, entry target_run+0x3cd4, exit target_run+0x3d14 (16 instructions).
   PORT of the 11-15 texts (plain-tactic sources in w2: D17b/DP/Sp/P_fr_end.v frag_E0a_proof / e0_loop / frag_E0_proof and
   their helpers; D17b/DP/Sp/P_tr_E.v statics_recast and the four walk lemmas tr_E0a / tr_E0_head / tr_E0_body / tr_E0_tail).
   r2 changes, all in the walk (read off the r2 plain pin, symbol plus offset):
   - frame Tr2/PSpFrame: 1328, band A at SPF+80 (11-15: SPF+96), V at SPF+520 (11-15: SPF+536), loop register file
     s4 = SPF+712, s5 = 1, s6 = cfg, s7 = SPF+1096, s8 = statics, s9 = FNV basis, s10 = cfg_len (fixed: no x26 binder), s11 = 255;
   - target_run+0x3cd4: the four [sd zero] of dsl_end store through s8 (11-15: s6); the ihdr pointer is band word SPF+224;
     then [jal memset] returns to target_run+0x3cf4 = P_E0;
   - target_run+0x3cf4: the release head reloads s1 := 0x4010 (band SPF+128) and s2 := 0x2010 (band SPF+120)
     (11-15: s2 := cfg); body target_run+0x3d04 ([ld s0,0(a0)], [jal free]), tail target_run+0x3d0c; exit P_S0 = target_run+0x3d14;
   - spriv has six parts (the op spill word and the line buffer are separate cells on r2); PCONSTS has the prime cell too.
   Section hypotheses = the 11-15 P_fr_end.v hypotheses carried to r2 (RULING R1,    ): FREE (rfree_stmt, unchanged name),
   and from AMP only the two fields this proof uses, as derived laws over the free librep: LR_EMPTY (lr_empty),
   LR_FA_READY (lr_fa_ready). memset: the built r2 lemma D17b/DP/F_memset.memset_spec (w2,    ), wrapped locally. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import F_allocinj RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S09_E.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** The r2 walk of target_run+0x3cd4 .. target_run+0x3d14              *)
(* ===================================================================== *)

(** memset through the built r2 contract (F_memset.memset_spec), with Z arguments (11-15 P_libwrap.memset_specZ's text) *)
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

Lemma memset_specZ : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegs m dst [CB (Z.to_nat len) junk] -> mem_inv psegs m ->
  evt psegs (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_memset) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (F_memset.memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold F_memset.memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(** the statics block is 88 bytes whatever its contents (     lets a range goal skip normalising the cells) *)
Lemma statics_cells_size : forall armed far pad1 pad2 a b c e ih, cells_size (statics_cells armed far pad1 pad2 a b c e ih) = 88%nat.
Proof. reflexivity. Qed.
(** the     extension is one 4096-byte cell (     the size as a Z literal without cbn walking a unary 4096) *)
Lemma aef_ext_size : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
Proof. reflexivity. Qed.

(** any 88-byte chunk at dsl.c's statics re-read in the [statics_cells] shape (11-15 P_tr_E.statics_recast, unchanged) *)
Lemma statics_recast : forall m cs, rw_cells psegs m PDSL_STATICS cs -> cells_size cs = 88%nat ->
  exists armed far pad1 pad2 a b c e ih,
    0 <= armed < 256 /\ 0 <= far < 256 /\ length pad1 = 3%nat /\ length pad2 = 3%nat /\ length ih = 48%nat /\
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 a b c e ih).
Proof.
  intros m cs H S.
  assert (L : length (cells_bytes cs) = 88%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  set (bs := cells_bytes cs) in *.
  exists (bv_unsigned (nth 0 bs (Z_to_bv 8 0))), (bv_unsigned (nth 4 bs (Z_to_bv 8 0))),
         (firstn 3 (skipn 1 bs)), (firstn 3 (skipn 5 bs)),
         (zjunk (firstn 8 (skipn 8 bs))), (zjunk (firstn 8 (skipn 16 bs))), (zjunk (firstn 8 (skipn 24 bs))), (zjunk (firstn 8 (skipn 32 bs))),
         (skipn 40 bs).
  pose proof (bv_unsigned_in_range 8 (nth 0 bs (Z_to_bv 8 0))) as R0. pose proof (bv_unsigned_in_range 8 (nth 4 bs (Z_to_bv 8 0))) as R4.
  unfold bv_modulus in R0, R4. cbn in R0, R4.
  split; [lia|]. split; [lia|]. split; [rewrite length_firstn, length_skipn; lia|]. split; [rewrite length_firstn, length_skipn; lia|].
  split; [rewrite length_skipn; lia|].
  unfold statics_cells. eapply rw_cells_recast; [exact H| | | cbn; rewrite S; reflexivity].
  - cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
  - cbn [cells_bytes cbytes app]. rewrite !definitions.Z_to_bv_bv_unsigned.
    pose proof (junk8_C8 (firstn 8 (skipn 8 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
    pose proof (junk8_C8 (firstn 8 (skipn 16 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
    pose proof (junk8_C8 (firstn 8 (skipn 24 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E3. cbn [cells_bytes cbytes] in E3. rewrite app_nil_r in E3.
    pose proof (junk8_C8 (firstn 8 (skipn 32 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E4. cbn [cells_bytes cbytes] in E4. rewrite app_nil_r in E4.
    rewrite E1, E2, E3, E4, app_nil_r.
    fold bs. clearbody bs. clear -L.
    do 41 (destruct bs as [|? bs]; [discriminate L|]). cbn. reflexivity.   (*      discriminate, not cbn + lia, in the 41 short cases *)
Qed.

Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_FREE, P_E0a, P_E0, P_E0_BODY, P_E0_TAIL, P_S0 in *.
Local Ltac unband H := unfold const_cells in H; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in H;
                       unfold P_IHDR, PDSL_STATICS, P_FNV_PRIME, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in H.
Local Ltac reband := unfold const_cells; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed];
                     unfold P_IHDR, PDSL_STATICS, P_FNV_PRIME, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.

(** ** tr_E0a: dsl_end — target_run+0x3cd4 -> memset's return address target_run+0x3cf4 *)
Lemma tr_E0a : forall (Q : machine_state -> Prop) (SPF cfg cfgl af rep : Z) (k : pconst) (armed far a b c e : Z) (pad1 pad2 ih : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> length ih = 48%nat ->
  rw_cells psegs m (SPF + 80) (const_cells k af rep) -> rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 a b c e ih) -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     rw_cells psegs m' (SPF + 80) (const_cells k af rep) ->
     rw_cells psegs m' PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)) ->
     munch [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_E0) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (PDSL_STATICS + 40)) y11 y12 y13 y14 y15 y16 y17 x18 x19 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 P_E0) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_E0a) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB LIH BD STC MI K. unf. unfold PDSL_STATICS in *.
  assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity.
  pose proof (munch_refl [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold PDSL_STATICS in MU.
  unfold statics_cells in STC. unband BD.
  (* sd x0 8/16/24/32(x24) ; li a2,48 ; ld a0,224(sp) ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply (proj1 (rw_cells_app psegs _ PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] [CB 48 ih])) in STC.
  destruct STC as [ST1 ST2]. cbn [cells_size csize Nat.add] in ST2.
  call (memset_specZ (PDSL_STATICS + 40) 0 48); [lia| lia| lia| lia| exact ST2| exact MI|].
  change (Z.to_nat 48) with 48%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  try (replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3cf4)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3cf4))) by (symmetry; apply ret_pc_even; [lia| reflexivity])).
  name_mem m2.
  assert (STC' : rw_cells psegs m2 PDSL_STATICS ([C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
                                          ++ [CB 48 (repeat (Z_to_bv 8 0) 48)])).
  { apply (proj2 (rw_cells_app psegs m2 PDSL_STATICS _ _)). split; [exact ST1| cbn [cells_size csize Nat.add]; exact POST]. }
  eapply K; [reband; assumption| unfold statics_cells; exact STC'| | exact WM| exact MI].
  eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

(** ** tr_E0_head: target_run+0x3cf4: b = V.arena; x9 := 0x4010, x18 := 0x2010 (band words); test *)
Lemma tr_E0_head : forall (Q : machine_state -> Prop) (SPF cfg cfgl af rep : Z) (k : pconst) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
  (mv_arena v = 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0x4010) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_S0) fc None m (seg_rom psegs))) ->
  (mv_arena v <> 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0x4010) (Z_to_bv 64 (mv_arena v)) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_E0_BODY) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_E0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF BD K0 K1. unf.
  pose proof (wf_arena v WF) as R1. unfold zu64 in R1.
  vat_open V. unband BD.
  (* ld a0,696(sp) ; ld x9,128(sp) ; ld x18,120(sp) ; beqz *)
  zstep. zstep. zstep. zstep. destruct (Z.eq_dec (mv_arena v) 0) as [E0|N0].
  - br_t Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_f Br. clear Br. apply K1. exact N0.
Qed.

(** ** tr_E0_body: target_run+0x3d04: next = b->next (x8), up to free's entry *)
Lemma tr_E0_body : forall (Q : machine_state -> Prop) (SPF cfg cfgl A next t : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  0 < A -> A + 16 <= 2^64 -> 0 <= next < 2^64 ->
  rw_cells psegs m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] ->
  evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_E0_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 next) x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_FREE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_E0_BODY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros A0 AB NR BLK K. unf.
  (* ld x8,0(x10) ; jal free *)
  zstep. zstep. exact K.
Qed.

(** ** tr_E0_tail: target_run+0x3d0c: b = next; loop test *)
Lemma tr_E0_tail : forall (Q : machine_state -> Prop) (SPF cfg cfgl next : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  0 <= next < 2^64 ->
  (next <> 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 next) x9 (Z_to_bv 64 next) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_E0_BODY) fc None m (seg_rom psegs))) ->
  (next = 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_S0) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 next) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_E0_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros NR K1 K0. unf.
  (* mv a0,s0 ; bnez s0 *)
  zstep. zstep. destruct (Z.eq_dec next 0) as [E0|N0].
  - br_f Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_t Br. clear Br. apply K1. exact N0.
Qed.

(* ===================================================================== *)
(** ** The segment proof (11-15 P_fr_end.v, frag_E0a / frag_E0 part)     *)
(* ===================================================================== *)

(** the six parts of [pactx_ok] the proof reads (stated by projection, so an appended conjunct (RULING R6) does not matter) *)
Lemma pactx_parts {rc : runConstT} : forall F, pactx_ok F ->
  ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
  /\ In (ac_buf F) (ac_lb F).
Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

Section FrEnd.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** 11-15 P_fr_end.v: [Hypothesis AMP : arm_machP ...] (graded package D17b/DP/Sp/P_fr_end.v:47); this proof uses two of its
      fields (RULING      derived laws, named after the field): LR_EMPTY = 11-15 D17b/DslSpec/ArmStmtP.v:372 lr_empty (r2
      Tr2/ArmStmtP.v:377), used as in w2 D17b/DP/Sp/P_fr_end.v:190; LR_FA_READY = 11-15 ArmStmtP.v:376 lr_fa_ready (r2
      Tr2/ArmStmtP.v:381), the 11-15 [Let LR_FA_READY] of P_fr_end.v:50 *)
  Hypothesis LR_EMPTY : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  (** 11-15 P_fr_end.v:48 [Hypothesis FREE : rfree_stmt] (11-15 D17b/DP/RMalloc_iface.v:333; r2 D17b/DP/RMalloc_iface.v:368,
      built in w2) *)
  Hypothesis FREE : rfree_stmt.

  (** one byte read two ways *)
  Lemma byte_cells_agree : forall m A x y, rw_cells psegs m A [C1 (Z_to_bv 8 x)] -> rw_cells psegs m A [CB 1 [Z_to_bv 8 y]] -> 0 <= x < 256 -> 0 <= y < 256 -> x = y.
  Proof.
    intros m A x y [[_ (_ & _ & B1)] _] [[_ (_ & _ & B2)] _] HX HY.
    specialize (B1 0%nat ltac:(cbn; lia)). specialize (B2 0%nat ltac:(cbn; lia)). cbn in B1, B2. rewrite B1 in B2.
    assert (E : bv_unsigned (Z_to_bv 8 x : bv 8) = bv_unsigned (Z_to_bv 8 y : bv 8)) by congruence.
    rewrite !USpTac.unsigned_lit8 in E by assumption. exact E.
  Qed.

  #[local] Abbreviation MINV := (MemInvP librep hp).
  Ltac crng := unfold rclient_range, rclient_write_ok, RLIBC, RCTX, RERRNO, RATP, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn; lia.
  (**      the same range goal, closed (literals only), with the context cleared first so lia does not scan it *)
  Ltac crng_closed := unfold rclient_range, rclient_write_ok, RLIBC, RCTX, RERRNO, RATP, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn;
    repeat match goal with H : _ |- _ => clear H end; lia.

  (* ------------------------------------------------------------------ *)
  (** ** frag_E0a: dsl_end *)
  (* ------------------------------------------------------------------ *)
  (** the arena chain rides across writes to image data (its cells are heap below AddrP.img_lo or above the image) *)
  Lemma arena_chain_frame_img : forall st L m m' W head ar LA,
    arena_chain psegs m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => AddrP.img_lo <= fst iv /\ snd iv <= AddrP.img_hi) W ->
    arena_chain psegs m' head ar LA.
  Proof.
    intros st L m m' W head ar LA CH HP SUB MU WM WB. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5). cbn in R4, R5.
      clear -WB R4 R5 TR E2. induction W as [|[l h] W IHW]; cbn; [exact I|]. inversion WB as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IHW; exact F2].
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma frag_E0a_proof : frag_E0a_stmtP librep hp.
  Proof.
    unfold frag_E0a_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SL DC H0 (cs & CSS & STC) FRM.
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof SP as (PA & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    destruct (pactx_parts F PA) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof SPR as ((scr & SCR) & BD & (hn & HN) & (line & LINE) & (loc & LOC) & SAV).
    unfold PCONSTS, P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in BD, HN, LINE, LOC, SAV.
    destruct BD as [BDA BDB].
    pose proof (LR_EMPTY m d (pws c) LA LBL LR H0) as [-> DB0]. rewrite app_nil_r in HP.
    destruct (statics_recast m cs STC CSS) as (armed & far & pad1 & pad2 & a & b & c0 & e & ih & AR & FAR0 & L1 & L2 & LIH & STC').
    assert (FAR : far = 1).
    { pose proof (LR_FA_READY _ _ _ _ _ LR) as FA1.
      pose proof (proj1 (Startup_kit.rw_cells_app psegs m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1] _) STC') as [_ X]. cbn [cells_size csize Nat.add] in X.
      pose proof (proj1 (Startup_kit.rw_cells_app psegs m _ [C1 (Z_to_bv 8 far)] _) X) as [X1 _].
      replace (PDSL_STATICS + Z.of_nat 4) with (PDSL_STATICS + 4) in X1 by lia.
      exact (byte_cells_agree m _ far 1 X1 FA1 FAR0 ltac:(lia)). }
    unfold lregsP in *.
    eapply (tr_E0a _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ps_af s) (ps_rep s) (ac_k F) armed far a b c0 e pad1 pad2 ih m FR fc);
      [lia| lia| exact LIH| exact BDA| exact STC'| exact MEMI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 BD' STC2 MU WM MI'. apply evt_done.
    exists y5, y6, y7, (Z_to_bv 64 (PDSL_STATICS + 40)), y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m'.
    split; [reflexivity|]. split; [exact FRM|].
    unfold PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, RERRNO in *.
    split; [| split].
    - (* EndedP *)
      exists c, LA. split; [unfold VAT in *; unfold P_V_OFF; eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold VSIZE; cbn; lia]|].
      split; [exact REL|]. split; [destruct WF; constructor; dvcbn; assumption|].
      split. { eapply (arena_chain_frame_img st); [exact CH| exact HP| intros b0 Hb0; apply in_or_app; right; exact Hb0| exact MU| exact WM|].
               constructor; [cbn; lia| constructor]. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [| constructor].
               crng. }
      split; [exists armed, far, pad1, pad2; repeat (split; [assumption|]); exact STC2|].
      exists errv. unfold aef_cells in *. dvcbn. unfold PAEF_BLOCK, PAEF_EXT, RERRNO.
      destruct AEF as (AEF1 & AEF2 & AEF3 & rest & LR' & AEF4).
      split. { split; [| split; [| split]].
        - eapply rw_cells_transport; [exact AEF1| exact MU| exact WM| cbn; lia].
        - eapply rw_cells_transport; [exact AEF2| exact MU| exact WM| cbn; lia].
        - eapply rw_cells_transport; [exact AEF3| exact MU| exact WM| cbn; lia].
        - exists rest. split; [exact LR'|]. eapply rw_cells_transport; [exact AEF4| exact MU| exact WM| try rewrite aef_ext_size; cbn; lia]. }            
      split. { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
               split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| cbn; lia]|]. split; [exact F2|].
               split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| cbn; lia]| auto]. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
      pose proof DC as (DP & DCF & _).
      split. { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite to_bytes_length. rewrite DP in *. unfold zlength in *. cbn. lia. }
      split. { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite to_bytes_length. rewrite DCF in *. unfold zlength in *. cbn. lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn; lia]|].
      split. { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2].
               split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| cbn; lia]| eapply rw_cells_transport; [exact U2| exact MU| exact WM| cbn; lia]]. }
      split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a0 Ha. rewrite <- (UR a0 Ha). apply MU. unfold wz. rewrite unsigned_lit by lia. cbn. lia. }
      split; [exact MI'|]. split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]|].
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
    - unfold spriv, PCONSTS, P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF.
      split; [| split; [| split; [| split; [| split]]]].
      + exists scr. eapply rw_cells_transport; [exact SCR| exact MU| exact WM| cbn; lia].
      + split; [exact BD'| eapply rw_cells_transport; [exact BDB| exact MU| exact WM| cbn; lia]].
      + exists hn. eapply rw_cells_transport; [exact HN| exact MU| exact WM| cbn; lia].
      + exists line. eapply rw_cells_transport; [exact LINE| exact MU| exact WM| cbn; lia].
      + exists loc. eapply rw_cells_transport; [exact LOC| exact MU| exact WM| cbn; lia].
      + eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
    - eapply (presP_of_munch2 F st LA); [exact HP| exact CE| lia| exact MU| exact WM|].
      constructor; [right; unfold PLIB_W_LO, PLIB_W_HI; cbn; lia| constructor].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** frag_E0: the arena release loop *)
  (* ------------------------------------------------------------------ *)
  Lemma bptr_eqb_true : forall p q : bptr, bptr_eqb p q = true -> p = q.
  Proof.
    intros [c1 z1] [c2 z2] E. unfold bptr_eqb in E. cbn in E. apply andb_prop in E. destruct E as [E1 E2].
    apply KEv.aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
  Qed.

  Lemma lb_remove_notin' : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
  Proof.
    intros p LB. unfold lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
    rewrite filter_cons. cbn [map In] in H. destruct (decide _) as [Y|N].
    - rewrite IH; [reflexivity|]. intros H'. apply H. right. exact H'.
    - exfalso. destruct (bptr_eqb (blk_id b) p) eqn:E.
      + apply H. left. apply bptr_eqb_true in E. exact E.
      + apply N. cbn [negb]. exact I.
  Qed.

  Lemma lb_remove_mid : forall L1 b L2, List.NoDup (map blk_id (L1 ++ b :: L2)) -> lb_remove (blk_id b) (L1 ++ b :: L2) = L1 ++ L2.
  Proof.
    intros L1 b L2 ND. pose proof (List.NoDup_remove_2 _ _ _ ltac:(rewrite map_app in ND; cbn [map] in ND; exact ND)) as NI.
    rewrite in_app_iff in NI.
    induction L1 as [|x L1 IH]; cbn [app].
    - unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
      + exfalso. unfold bptr_eqb in Y. rewrite (proj2 (KEv.aptr_eqb_eq _ _) eq_refl), Z.eqb_refl in Y. exact Y.
      + apply lb_remove_notin'. intros H. apply NI. right. exact H.
    - unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
      + f_equal. apply IH. { cbn in ND. inversion ND; assumption. } intros [H|H]; apply NI; [left; right; exact H| right; exact H].
      + exfalso. apply N. destruct (bptr_eqb (blk_id x) (blk_id b)) eqn:E; [| exact I].
        apply bptr_eqb_true in E. exfalso. apply NI. left. left. exact E.
  Qed.
  Lemma rheap_pres_rpres : forall L SP (X : Z -> Prop) m m', rheap_pres L SP m m' -> rpres L SP X m m'.
  Proof. intros L SP X m m' H a Ha HC _. exact (H a Ha HC). Qed.

  Lemma arena_chain_rpres : forall L SP X m m' head ar LA,
    arena_chain psegs m head ar LA -> rpres L SP X m m' -> (forall b, In b LA -> In b L) -> (forall a, X a -> SP <= a) -> SP >= AddrP.img_hi ->
    (forall b, In b L -> blk_addr b + blk_size b <= SP) ->
    arena_chain psegs m' head ar LA.
  Proof.
    intros L SP X m m' head ar LA CH PR SUB XS SPL BND. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - pose proof (BND _ (SUB _ (or_introl eq_refl))) as BB. cbn in BB.
      eapply rpres_rw_cells; [exact PR| exact CELLS| |].
      + right; right. exists (b', A, sz). split; [apply SUB; left; reflexivity| cbn; lia].
      + cbn. intros a Ha Xa. pose proof (XS a Xa). lia.
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  (** the release loop from its body's entry target_run+0x3d04 (x10 = the current block, non-NULL; x9 = 0x4010 and
      x18 = 0x2010 already reloaded) *)
  Lemma e0_loop : forall ar LA F K (d : DS) st (m m0 : word -> option byte) (c : vmc) head (s : pslots) sv errv
      (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) FR fc,
    spctx_ok F K -> dconst K d ->
    arena_chain psegs m head ar LA -> head <> 0 -> RHEAP st (ac_lb F ++ LA) m ->
    VAT psegs m (ac_sp F + 520) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= mv_arena c < 2^64 ->
    statics0 m -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m ->
    stk psegs m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
    spriv F s sv m -> presP F (winF F) m0 m -> frm0 fc ->
    implM psegs (free_blocksD raw_free ar d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
           ms' = MS (lregsP F y1 y5 y6 y7 y8 (wz 0x4010) y10 y11 y12 y13 y14 y15 y16 y17 (wz 0x2010) x19 y28 y29 y30 y31) FR' (wz P_S0) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ snd r = d /\ FreedP hp F d st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m')
      (MS (lregsP F x1 x5 x6 x7 x8 (wz 0x4010) (wz head) x11 x12 x13 x14 x15 x16 x17 (wz 0x2010) x19 x28 x29 x30 x31) FR (wz P_E0_BODY) fc None m (seg_rom psegs)).
  Proof.
    induction ar as [|[p t] ar IH]; intros LA F K d st m m0 c head s sv errv x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 FR fc
      SP DC CH HNZ HP V REL WF AR S0 AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX SPR PR0 FRM.
    { destruct (arena_chain_nil_inv _ _ _ _ CH) as [_ E0]. exfalso. exact (HNZ E0). }
    destruct LA as [|[[p' A] sz] LA]; [cbn in CH; contradiction|].
    cbn in CH. destruct CH as (-> & -> & -> & A0 & TR & next & CELLS & CH').
    pose proof SP as (PA & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    destruct (pactx_parts F PA) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (arena_head_range st _ m next ar LA CH' HP ltac:(intros b Hb; apply in_or_app; right; right; exact Hb)) as NR.
    assert (CFR : 0 <= ac_cfg F < 2^64).
    { pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5). pose proof ATOP_hi. unfold zlength in *. lia. }
    unfold lregsP, plregs, wz in *.
    cbn [free_blocksD].
    (* next, to free's entry *)
    apply implM_prefix.
    eapply (tr_E0_body _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) A next t m FR fc); [lia| lia| exact NR| exact CELLS|].
    apply evt_done.
    eapply implMD_bind with (Q1 := fun q st' ms' =>
        rfree_post (Z_to_bv 64 P_E0_TAIL) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (Z_to_bv 64 next) (Z_to_bv 64 0x4010)
                   (Z_to_bv 64 0x2010) x19 (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END))
                   (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 255)
                   FR fc st (ac_lb F ++ (p, A, t) :: LA) p (ac_lo F) (ac_ab F) errv m (fst q) st' ms' /\ snd q = d).
    { eapply implMD_liftP.
      - unfold rfree_stmt in FREE. unfold P_FREE.
        eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m st (ac_lb F ++ (p, A, t) :: LA) p A t (ac_lo F) (ac_ab F) errv);
          rewrite ?unsigned_lit by lia.
        + exact HP.
        + apply in_or_app. right. left. reflexivity.
        + exact AUX.
        + lia.
        + exact ST.
        + exact CE.
        + unfold RFREE_STACK. lia.
        + unfold RATP, RERRNO in *. exact ERR.
        + exact MEMI.
        + reflexivity.
        + reflexivity.
      - intros a st' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros [] d2 st2 ms2 [PO E2]. cbn [fst snd] in PO, E2. subst d2.
    unfold rfree_post in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR & FA & SOE & HEAP').
    rewrite (unsigned_lit (ac_sp F)) in ST' by lia. rewrite (unsigned_lit (ac_sp F)) in HPR by lia. rewrite (unsigned_lit RMallocRep.RATP) in ERR' by (unfold RMallocRep.RATP; lia).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    change p with (blk_id (p, A, t)) in HPR, HEAP'. rewrite (lb_remove_mid _ _ _ ND) in HPR, HEAP'.
    unfold P_E0_TAIL. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3d0c))) by lia.
    (* everything the loop carries rides across the free *)
    pose proof (rheap_pres_rpres _ _ (fun _ => False) _ _ HPR) as PR.
    assert (BND : forall b, In b (ac_lb F ++ LA) -> blk_addr b + blk_size b <= ac_sp F).
    { intros b Hb. assert (Hb' : In b (ac_lb F ++ (p, A, t) :: LA)) by (apply in_or_app; apply in_app_or in Hb; destruct Hb; [left; assumption| right; right; assumption]).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb') as (_ & _ & _ & R4 & _). lia. }
    assert (T : forall A1 cs, rw_cells psegs m A1 cs -> rclient_range (ac_lb F ++ LA) (ac_sp F) A1 (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A1 cs).
    { intros A1 cs H R. eapply rpres_rw_cells; [exact PR| exact H| exact R| intros; exact (fun x => x)]. }
    assert (CH2 : arena_chain psegs m' next ar LA).
    { eapply (arena_chain_rpres (ac_lb F ++ LA) (ac_sp F) (fun _ => False)); [exact CH'| exact PR| intros b Hb; apply in_or_app; right; exact Hb| intros a Fa; destruct Fa| lia| exact BND]. }
    assert (V2 : VAT psegs m' (ac_sp F + 520) c) by (unfold VAT in *; apply (T _ _ V); left; lia).
    unfold PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, RERRNO, RATP in *.
    assert (S02 : statics0 m').
    { destruct S0 as (armed & far & pad1 & pad2 & AR1 & FAR & L1 & L2 & STC). exists armed, far, pad1, pad2. repeat (split; [assumption|]).
      apply (T _ _ STC). rewrite statics_cells_size. crng_closed. }   (*      the goal is closed arithmetic: lia over an empty context *)
    assert (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d).
    { destruct AEF as (Q1 & Q2 & Q3 & rest & LR' & Q4). unfold aef_cells.
      split; [apply (T _ _ Q1); crng|].
      split; [apply (T _ _ Q2); crng|].
      split; [apply (T _ _ Q3); crng|].
      exists rest. split; [exact LR'|]. apply (T _ _ Q4). rewrite aef_ext_size. crng_closed. }   (*      no unary 4096 through cbn *)
    assert (SO2 : stdout_file m' (ps_so st2)).
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
      split; [apply (T _ _ F1); crng|]. split; [exact F2|].
      split; [apply (T _ _ F3); crng| auto]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof DC as (DP & DCF & _).
    assert (PAY2 : bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d))).
    { eapply rpres_bytes_at; [exact PR| exact PAY| | intros; exact (fun x => x)]. right; right. exists (ac_buf F).
      split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length. rewrite DP in *. unfold zlength in *. lia. }
    assert (CFG2 : bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))).
    { eapply rpres_bytes_at; [exact PR| exact CFG| | intros; exact (fun x => x)]. right; right. exists (ac_buf F).
      split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length. rewrite DCF in *. unfold zlength in *. lia. }
    assert (UP2 : stdout_ptr_cells m').
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2].
      split; [apply (T _ _ U1)| apply (T _ _ U2)]; crng. }
    assert (UR2 : prelro_cells0 m').
    { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. eapply rpres_none; [exact PR| lia| | intros X; exact X| apply UR; exact Ha].
      right; left. unfold ralloc_static, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, RERRNO, RATP. lia. }
    assert (SPR2 : spriv F s sv m').
    { destruct SPR as ((scr & Q1) & Q2 & (hn & Q3) & (line & Q3b) & (loc & Q4) & Q5).
      unfold spriv, PCONSTS, P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in *. destruct Q2 as [Q2a Q2b].
      split; [exists scr; apply (T _ _ Q1); left; lia|].
      split; [split; [apply (T _ _ Q2a); left; lia| apply (T _ _ Q2b); left; lia]|].
      split; [exists hn; apply (T _ _ Q3); left; lia|]. split; [exists line; apply (T _ _ Q3b); left; lia|].
      split; [exists loc; apply (T _ _ Q4); left; lia| apply (T _ _ Q5); left; lia]. }
    assert (PR2 : presP F (winF F) m0 m').
    { eapply presP_trans; [exact PR0|]. eapply (presP_of_rpres F st ((p, A, t) :: LA) (fun _ => False)); [exact HP| | lia| intros a Fa; destruct Fa].
      eapply rpres_weaken; [exact PR| lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Fa; exact Fa]. }
    clear T PR HPR V S0 AEF SO PAY CFG UP UR SPR PR0 ERR MEMI ST AUX CELLS.
    (* b = next; test *)
    apply implM_prefix.
    eapply (tr_E0_tail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) next m' FR fc); [exact NR| |].
    - (* another block *)
      intros NZ. apply evt_done.
      eapply (IH LA F K d st2 m' m0 c next s sv errv); try eassumption.
    - (* done: the arena list is exhausted too *)
      intros ->. apply evt_done.
      destruct ar as [|[b0 tb0] ar']; [| destruct LA as [|[[b' A'] sz'] LA']; cbn in CH2; [contradiction| destruct CH2 as (_ & _ & E0 & A0' & _); lia]].
      destruct (arena_chain_nil_inv _ _ _ _ CH2) as [-> _]. rewrite app_nil_r in HEAP'.
      cbn [free_blocksD]. apply implMD_ret. apply evt_done.
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3d0c))), t0, t1, t2, (Z_to_bv 64 0), (Z_to_bv 64 0), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m'.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR2| exact PR2]].
      exists c. split; [exact V2|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HEAP'|]. split; [exact S02|].
      exists errv. repeat (split; [assumption|]). exact AUX'.
  Qed.

  Lemma frag_E0_proof : frag_E0_stmtP hp.
  Proof.
    unfold frag_E0_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP EN SPR SL DC DINV FRM.
    destruct EN as (c & LA & V & REL & WF & CH & HP & S0 & (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX)).
    pose proof SP as (PA & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    destruct (pactx_parts F PA) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & BD & (hn & HN) & (line & LINE) & (loc & LOC) & SAV).
    unfold PCONSTS, P_BAND_OFF in BD. destruct BD as [BDA BDB].
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; exact Hb)) as HR.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { pose proof DC as (DP & DCF & _).
      eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
    unfold lregsP in *.
    unfold arena_releaseD. apply implM_getD.
    apply implM_prefix.
    eapply (tr_E0_head _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ps_af s) (ps_rep s) (ac_k F) c m FR fc); [lia| lia| exact V| exact WFC| exact BDA| |].
    - (* empty arena *)
      intros E0. apply evt_done. rewrite E0 in CH. destruct (d_arena d) as [|[b t] ar] eqn:EA.
      2:{ destruct LA as [|[[b' A] sz] LA']; cbn in CH; [contradiction| destruct CH as (_ & _ & E00 & A0 & _); lia]. }
      destruct (arena_chain_nil_inv _ _ _ _ CH) as [-> _]. rewrite app_nil_r in HP.
      cbn [free_blocksD]. apply implMD_ret. apply evt_done.
      exists x1, x5, x6, x7, x8, (Z_to_bv 64 0), x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|]. split; [| split; [exact SPR| apply presP_refl]].
      exists c. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact HR|]. split; [exact HP|]. split; [exact S0|].
      exists errv. repeat (split; [assumption|]). exact AUX.
    - (* at least one block *)
      intros NZ. apply evt_done.
      eapply (e0_loop (d_arena d) LA F K d st m m c (mv_arena c) s sv errv); try eassumption. apply presP_refl.
  Qed.

  (** the segment: both fixed statements of P_S09_E *)
  Lemma P_S09_E_seg : frag_E0a_stmtP librep hp /\ frag_E0_stmtP hp.
  Proof. split; [exact frag_E0a_proof| exact frag_E0_proof]. Qed.
End FrEnd.
(* Check / Print Assumptions of P_S09_E_seg: in the audit file P_S09_E_check.v (     no sentence over 2 s here) *)
