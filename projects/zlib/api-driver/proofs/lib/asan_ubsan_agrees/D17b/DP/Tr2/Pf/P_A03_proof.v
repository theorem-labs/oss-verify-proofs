(*                      (api r2          PLAIN, pin            , lps         ): THE PROOF OF SEGMENT P_A03 = ARM 3 (def_new)
   INLINED in target_run, the fixed statement Tr2/Seg/P_A03.P_A03_stmt (= Tr2/ArmStmtP.arm_stmtPxB 3).
   Port of the 11-15 D17b/DP/Sp/P_defnewO.v (plain-tactic source in w2, md5         ; top lemma def_new_O l.318) to r2:
   - the machine rows are          's r2 rows (SegPA03.P_A03_rows, the 11-15 P_defnewO_head rows at the r2 offsets);
   - librep / hp stay FREE (        R1,    , R7); the 11-15 facts derived from the concrete librepP are the shared sites of
                   (R3,    ,    ): the alloc (zinl_mallocO_r2, zinl_grantO_r2, zinl_close2O_r2), the init (deflateInit2_siteO_r2,
     with pend_close / plain_close inside it,    ), the note (note_siteG_r2), note_msg (note_msg_siteO_r2), dsl_hput
     (PendRep_r2.hput_siteL_stmt_r2), the accounting tail P_H1_ACCT (acct_tailK_r2: cnt_ok / cnt_skip / cnt_liberr and
     acct_from_tailK_r2, R3.5); memset from the built r2 D17b/DP/F_memset (   ) through the 11-15 P_libwrap wrapper (   );
   - the core lemma is arm_stmtP-shaped as in 11-15, lifted to arm_stmtPxB by the shared ArmBud_r2 (   , BK3 / BKK3);
   - PK_CFG (R6) is pactx_ok's 7th conjunct (           C1): no extra premise.
   Small pure lemmas restated under their 11-15 names with their 11-15 source (   ). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate ZApiMisc.
Import -(notations) ZIface DeflateState InflateState ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_fr_lib PA_lib PA_model PA_hnO ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_A03.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 LibRepGrant_r2 zinl_close2O_r2
     PendRep_r2 deflateInit2_siteO_r2 note_siteG_r2 note_msg_siteO_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A03_rows.   (* LAST: arm 3's r2 rows (         ) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small pure lemmas (   ), each with its 11-15 source                 *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/P_arm_lib.v l.76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** 11-15 D17b/DP/Sp/P_libwrap.v l.20-41 (memset_postZ / memset_specZ over the built r2 F_memset.memset_spec) *)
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
  pose proof (memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(** 11-15 D17b/DP/Sp/A_wantdefO.v l.67-83 *)
Lemma upd_pr_updW : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pcW : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rngW : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_feW : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_transW : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_updW.
  rewrite upd_pr_pcW, upd_pr_feW in B2. rewrite upd_pr_rngW in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma zgrant_mfW : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** 11-15 D17b/DP/Sp/PA_zsite.v l.66-86 (zgrow_wf, zgrant_fields, zgrant_dinv) *)
Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.
Lemma zgrant_fields : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. dvcbn. repeat split; reflexivity. Qed.
Lemma zgrant_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; dvcbn; try assumption.
  - apply zgrow_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

(** the D-state after a creating call (the init's grants prepended, the counter advanced): its vm_wf and its mf, in a small
    context (11-15 P_defnewO.v l.587-594 proved these inline) *)
Lemma dn_wf_init : forall (d : DS) bl a, vm_wf d -> 0 <= a < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) a).
Proof. intros d bl a W A0. destruct W; constructor; cbn; assumption. Qed.
Lemma dn_mf_init : forall (d : DS) bl a, vm_wf d -> d_alloc_n d <= a <= d_alloc_n d + 5 -> mf 5 d (sd_alloc_n (sd_blocks d bl) a).
Proof.
  intros d bl a W A0. pose proof (vw_cur _ W) as C. pose proof (vw_out_written _ W) as O.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_infO_lib.v l.101, l.139 *)
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].

(** 11-15 D17b/DP/Sp/P_zinlO.v l.157 (zinl_refusedO, the model's refusal; no machine step) *)
Lemma zinl_refusedO :
  forall (d : DS) (st : PState) (n : Z) (Q : bool * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    0 <= n <= 65536 -> 0 <= d_live d -> 4194304 < d_live d + (16 + n) ->
    evt psegs (Q (false, d) st) ms ->
    implM psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st Q ms.
Proof.
  intros d st n Q ms NR LV0 BIG K.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc.
  change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
  change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
  apply implM_getD. cbv beta zeta.
  destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
  { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
  destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
  - apply implMD_ret. exact K.
  - exfalso. apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia. cbn in LOK. lia.
Qed.

(** 11-15 D17b/DP/Sp/P_defnewO.v l.74-168 (the head's cursor and byte functions, the note's line and format) *)
Lemma dn_set_pc2 : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.
Lemma dn_u8_val0 : forall v P, u8_val v P = dn_byte v P 0.
Proof. intros v P. unfold u8_val, dn_byte. rewrite Z.add_0_r. reflexivity. Qed.
Lemma dn_u8_pc0 : forall v, mv_pc v <= mv_frame_end v -> u8_pc v = dn_pc v 1.
Proof. intros v H. unfold u8_pc, dn_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia. Qed.
Lemma dn_u8_val : forall v P k, 0 <= k -> mv_pc v <= mv_frame_end v -> u8_val (set_pc v (dn_pc v k)) P = dn_byte v P k.
Proof.
  intros v P k K0 H. unfold u8_val, dn_byte, dn_pc. vmcbn.
  destruct (Z.ltb_spec (mv_pc v + k) (mv_frame_end v)) as [LT|GE].
  - rewrite Z.min_l by lia. replace (mv_pc v + k <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - rewrite Z.min_r by lia. rewrite Z.ltb_irrefl. reflexivity.
Qed.
Lemma dn_u8_pc : forall v k, 0 <= k -> mv_pc v <= mv_frame_end v -> u8_pc (set_pc v (dn_pc v k)) = dn_pc v (k + 1).
Proof.
  intros v k K0 H. unfold u8_pc, dn_pc. vmcbn.
  destruct (Z.ltb_spec (Z.min (mv_pc v + k) (mv_frame_end v)) (mv_frame_end v)); lia.
Qed.
Lemma dn_pre_next : forall vA v P n, 0 <= n -> u8_pre vA v P -> u8_pre vA (set_pc v (dn_pc v n)) P.
Proof.
  intros vA v P n N0 (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  assert (R : mv_pc v <= dn_pc v n <= mv_frame_end v) by (unfold dn_pc; lia).
  split. { destruct WF; split; cbn; try assumption. unfold zu64 in *. lia. }
  cbn. repeat split; try assumption; lia.
Qed.
Lemma dn_nodup_app3 {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.
Lemma dn_if_b2z : forall (k : bool) (T : Type) (a b : T), (if Z.b2z k =? 0 then a else b) = (if k then b else a).
Proof. intros [|] T a b; reflexivity. Qed.
Lemma dn_land7 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
(** the wrap's three cases of the window bits, in a small context (the 11-15 text did this case split inside dn_choices_sim) *)
Lemma dn_wb_eq : forall b3 b4 : Z, 0 <= b3 < 256 -> 0 <= b4 < 256 ->
  ZArmsGen.wb_of (8 + b3 mod 8) (Z.to_N b4 mod 3)%N
  = (if b4 mod 3 =? 0 then Z.land b3 7 + 8 else if b4 mod 3 =? 1 then -8 + - Z.land b3 7 else Z.land b3 7 + 24).
Proof.
  intros b3 b4 R3 R4. rewrite (dn_land7 b3) by lia. unfold ZArmsGen.wb_of.
  replace (Z.to_N b4 mod 3)%N with (Z.to_N (b4 mod 3)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  pose proof (Z.mod_pos_bound b4 3 eq_refl) as M3.
  remember (b4 mod 3) as w eqn:Ew. clear Ew. remember (b3 mod 8) as b eqn:Eb. clear Eb.
  assert (W : w = 0 \/ w = 1 \/ w = 2) by lia. destruct W as [E|[E|E]]; subst w; cbn; lia.
Qed.
Lemma dn_ranges : forall v P, -2 <= dn_level v P <= 9 /\ -15 <= dn_wb v P <= 31 /\ 0 <= dn_ml v P <= 10 /\ 0 <= dn_st v P <= 5.
Proof.
  intros v P.
  assert (BR : forall k, 0 <= dn_byte v P k < 256).
  { intros k. unfold dn_byte. destruct (mv_pc v + k <? mv_frame_end v); [apply zbyte_at_range| lia]. }
  pose proof (BR 0) as B0. pose proof (BR 1) as B1. pose proof (BR 2) as B2. pose proof (BR 3) as B3.
  unfold dn_level, dn_wb, dn_ml, dn_st, dn_bs, dn_wrap.
  rewrite (dn_land7 (dn_byte v P 3)) by lia.
  pose proof (Z.mod_pos_bound (dn_byte v P 0) 12 eq_refl). pose proof (Z.mod_pos_bound (dn_byte v P 1) 11 eq_refl).
  pose proof (Z.mod_pos_bound (dn_byte v P 2) 6 eq_refl). pose proof (Z.mod_pos_bound (dn_byte v P 3) 8 eq_refl).
  split; [lia|]. split; [| split; lia].
  destruct (dn_byte v P 4 mod 3 =? 0); [lia|]. destruct (dn_byte v P 4 mod 3 =? 1); lia.
Qed.
Lemma dn_init_eq : forall (plain : bool) level wb0 ml st0,
  ZHooksD.zliftD raw_malloc raw_free (T:=DslZlib.zt) (H:=DslZlib.zobj) ZHooksD.req_fa ZHooksD.G0 (fun hk => if plain then Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY
                                                 else Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED (if plain then 15 else wb0) ml st0)
  = ZHooksD.zliftD raw_malloc raw_free (T:=DslZlib.zt) (H:=DslZlib.zobj) ZHooksD.req_fa ZHooksD.G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED
                                                 (if plain then 15 else wb0) (if plain then 8 else ml) (if plain then 0 else st0)).
Proof. intros [|] level wb0 ml st0; reflexivity. Qed.
Definition dn_lineO (level wb ml st0 pl rcv : Z) : list Z :=
  s"def_new lvl=" ++ sdecZ level ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml ++ s" st=" ++ sdecZ st0
  ++ s" plain=" ++ sdecZ pl ++ s" rc=" ++ sdecZ rcv ++ nl.
Lemma dn_lineO_len : forall a b c e f g, 1 <= zlength (dn_lineO a b c e f g) <= 239.
Proof.
  intros a b c e f g. unfold dn_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length a) as L1. pose proof (sdecZ_length b) as L2. pose proof (sdecZ_length c) as L3.
  pose proof (sdecZ_length e) as L4. pose proof (sdecZ_length f) as L5. pose proof (sdecZ_length g) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ c). generalize dependent (sdecZ e).
  generalize dependent (sdecZ f). generalize dependent (sdecZ g). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dn_lineO_bytes : forall a b c e f g, Forall (fun ch => 0 <= ch < 256) (dn_lineO a b c e f g).
Proof.
  intros a b c e f g. unfold dn_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
(** r2: the format's bytes in the r2 image (target_run-0x66ce,               ), by computation *)
Lemma dn_fmt_static : fmt_static_r2 P_FMT_DEF_NEW ZF_def_new_lvl = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dn_fp_calls : forall a b c e f g, fp_calls (length ZF_def_new_lvl) ZF_def_new_lvl [PA_i a; PA_i b; PA_i c; PA_i e; PA_i f; PA_i g] = [].
Proof. intros a b c e f g. vm_compute. reflexivity. Qed.
Lemma dn_rw_cells_nil : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
(** dsl_hput's D-state step, seen through mf (11-15 P_defnewO.v l.156, over the r2 PendRep_r2.u8D_r2 = A26D.u8D) *)
Lemma dn_mf0_hput : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8D_r2 dA))) dk -> d_pc dA <= d_fe dA -> mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  change (u8D_r2 dA) with (u8D dA) in E.
  pose proof (prstep_mf _ _ (u8D_prstep dA) PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** the op spill word as SOME 8 bytes (pscratch's hn part) *)
Lemma dn_hn_of_op : forall m A (w : word), rw_cells psegs m A [C8 w] -> exists hn : list byte, rw_cells psegs m A [CB 8 hn].
Proof.
  intros m A w H. exists (cells_bytes [C8 w]).
  eapply InitMem.rw_cells_recast; [exact H| | reflexivity| reflexivity].
  cbn [cells_wf cells_bytes cbytes]. rewrite app_nil_r. split; [apply length_le8| exact I].
Qed.

(** ** the arm's r2 window: V and the op spill word *)
Definition W3 (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F + P_HN_OFF <= a < ac_sp F + P_HN_OFF + 8).
Lemma winVP_W3 : forall F a, winVP F a -> W3 F a.   Proof. intros F a H. left. exact H. Qed.
Lemma W3_arm : forall F a, W3 F a -> winArmP F a.
Proof. intros F a [H|H]; unfold winVP, winArmP, P_V_OFF, P_HN_OFF, P_BAND_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia. Qed.

Section W3P.
Context {rc : runConstT}.
(** a fresh block is apart from every block of the list it joined (11-15 P_defnewO.v l.180) *)
Lemma dn_fresh_apart : forall st (LB LA LBL : list block) (b b' : block) m,
  RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof using.
  intros st LB LA LBL b b' m HP Hb'.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
  { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
  cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
  assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
  eapply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; right; left; reflexivity| | exact NE].
  apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
Qed.
(** a store inside a library block keeps what a [presP F (winVP F)] protects (11-15 P_defnewO.v l.194) *)
Lemma presP_dn_blkwrite : forall (F : actxP) st (LB L2 : list block) (b : block) m m' (q n : Z),
  pactx_ok F -> RHEAP st (ac_lb F ++ (b :: LB) ++ L2) m ->
  blk_addr b <= q -> q + n <= blk_addr b + blk_size b ->
  munch [(q, q + n)] m m' -> wmono psegs m m' -> presP F (winVP F) m m'.
Proof using.
  intros F st LB L2 b m m' q n AOK HP B1 B2 MU WM a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
  assert (INbL : In b (ac_lb F ++ (b :: LB) ++ L2)) by (apply in_or_app; right; left; reflexivity).
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
  unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - clear - H1 Q4 CE ALO B1 B2. lia.
  - destruct HC as (b' & Hb' & Hr'). pose proof (dn_fresh_apart st (ac_lb F) LB L2 b b' m HP ltac:(apply in_or_app; left; exact Hb')) as D. clear - D Hr' B1 B2. lia.
  - clear - HC Q5 B1 B2 Q1 Q3. lia.
Qed.
(** (the 11-15 P_defnewO.presP_W17V_dn over the r2 window W3: a munch inside the op spill word or V keeps what presP F (W3 F)
    protects) *)
Lemma presP_W3_dn : forall F st LA LBL m m' W,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_sp F + P_HN_OFF <= fst iv /\ snd iv <= ac_sp F + P_HN_OFF + 8)
                         \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_V_OFF + 648)) W -> presP F (W3 F) m m'.
Proof using.
  intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P, P_HN_OFF, P_V_OFF in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + 264 <= x < ac_sp F + 272) /\ ~ (ac_sp F + 520 <= x < ac_sp F + 1168))) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. lia. }
  unfold pclient, W3, winVP, plib_w, GLOBALS_TOP, P_V_OFF, P_HN_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. lia.
  - unfold ralloc_static in NU. apply OUT. lia.
Qed.
(** the arm's scratch at the end: the entry junk bands (outside W3) and the op word (pscratch over the r2 frame) *)
Lemma pscratch_W3 : forall F m m' (scr hl loc : list byte) (w : word),
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl] ->
  rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc] -> presP F (W3 F) m m' -> rw_cells psegs m' (ac_sp F + P_HN_OFF) [C8 w] ->
  pscratch F m'.
Proof using.
  intros F m m' scr hl loc w AOK S0 S1 S2 PR OPC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [exists scr; eapply (rw_cells_presP_keepO F (W3 F) m m'); [exact S0| exact PR| lia| cbn; lia| intros a Ha X; unfold W3, winVP, P_V_OFF, P_HN_OFF in X; cbn in Ha; lia]|].
  split; [exact (dn_hn_of_op m' _ w OPC)|].
  split; [exists hl; eapply (rw_cells_presP_keepO F (W3 F) m m'); [exact S1| exact PR| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia| intros a Ha X; unfold W3, winVP, P_V_OFF, P_HN_OFF, P_S_OFF in X, Ha; cbn in Ha; lia]|].
  exists loc. eapply (rw_cells_presP_keepO F (W3 F) m m'); [exact S2| exact PR| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia| intros a Ha X; unfold W3, winVP, P_V_OFF, P_HN_OFF, P_LOCALS_OFF in X, Ha; cbn in Ha; lia].
Qed.
End W3P.

(* ===================================================================== *)
(** ** THE ARM                                                           *)
(* ===================================================================== *)
Section Arm3r2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the arm-family equation (11-15 P_defnewO.v l.253; R4: dsl.c fa6ddf48 l.863-886 = op_def_new) *)
  Hypothesis Z3 : zstepD 3%N = ZArmsGen.op_def_new raw_malloc raw_free ps_so set_so_ps.
  (** malloc's contract (l.254) and __towrite's (l.256,    ) *)
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  (** the librep laws (     Tr2/ArmStmtP.arm_machP's fields lr_frame, lr_vm, lr_arena, lr_fa_ready, over the free librep;
      11-15 l.242-250 / LR_FRAME, LR_VM l.268-269 and LibRepP.lux_fa_ready at librepP) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  (** the shared sites (R3,    ,    ; 11-15 cited lemmas P_defnewO.v l.4-9) *)
  Hypothesis zinl_mallocO_r2 : zinl_mallocO_r2_stmt.
  Hypothesis zinl_grantO_r2 : zinl_grantO_r2_stmt librep hp.
  Hypothesis zinl_close2O_r2 : zinl_close2O_r2_stmt.
  Hypothesis deflateInit2_siteO_r2 : deflateInit2_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis hput_siteL_r2 : hput_siteL_stmt_r2 librep hp.
  Hypothesis cnt_ok_r2 : cnt_ok_r2_stmt.
  Hypothesis cnt_skip_r2 : cnt_skip_r2_stmt.
  Hypothesis cnt_liberr_r2 : cnt_liberr_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  (** the budget lift's two model facts (   ) *)
  Hypothesis BK3 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 3%N.
  Hypothesis BKK3 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 3%N.

  (** the model's five choices against the head's values (11-15 P_defnewO.v l.273) *)
  Lemma dn_choices_sim : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d -> mv_pc c <= mv_frame_end c ->
    let P := to_bytes (d_prog d) in
    let d5 := snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d))))))))) in
    vm_rel hp PAY CFG d5 (set_pc c (dn_pc c 5)) /\ vm_wf d5 /\ dkeep d d5 /\ prstep d d5
    /\ -2 + Z.of_N (fst (choiceD 12 d)) = dn_level c P
    /\ Z.of_N (fst (choiceD 11 (snd (choiceD 12 d)))) = dn_ml c P
    /\ Z.of_N (fst (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))) = dn_st c P
    /\ ZArmsGen.wb_of (8 + Z.of_N (fst (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))
                      (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))) = dn_wb c P.
  Proof using.
    intros PAY CFG d c REL WF PCFE P. cbv zeta.
    assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
              fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
              /\ vm_wf (snd (choiceD n dd)) /\ dkeep dd (snd (choiceD n dd)) /\ prstep dd (snd (choiceD n dd)) /\ d_prog (snd (choiceD n dd)) = d_prog d).
    { intros n dd cc R W EP Hn. pose proof (u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
      unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
      split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|]. destruct K1 as [X _]. congruence. }
    destruct (STEP 12%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
    rewrite (dn_u8_pc0 c PCFE) in R1. rewrite (dn_u8_val0 c P) in F1.
    destruct (STEP 11%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & S2 & E2).
    rewrite dn_set_pc2, (dn_u8_pc c 1) in R2 by lia. rewrite (dn_u8_val c P 1) in F2 by lia. change (1 + 1) with 2 in R2.
    destruct (STEP 6%N _ _ R2 W2 E2 eq_refl) as (F3 & R3 & W3' & K3 & S3 & E3).
    rewrite dn_set_pc2, (dn_u8_pc c 2) in R3 by lia. rewrite (dn_u8_val c P 2) in F3 by lia. change (2 + 1) with 3 in R3.
    destruct (STEP 8%N _ _ R3 W3' E3 eq_refl) as (F4 & R4 & W4 & K4 & S4 & E4).
    rewrite dn_set_pc2, (dn_u8_pc c 3) in R4 by lia. rewrite (dn_u8_val c P 3) in F4 by lia. change (3 + 1) with 4 in R4.
    destruct (STEP 3%N _ _ R4 W4 E4 eq_refl) as (F5 & R5 & W5 & K5 & S5 & E5).
    rewrite dn_set_pc2, (dn_u8_pc c 4) in R5 by lia. rewrite (dn_u8_val c P 4) in F5 by lia. change (4 + 1) with 5 in R5.
    rewrite F1, F2, F3, F4, F5.
    assert (BR : forall k, 0 <= dn_byte c P k < 256).
    { intros k. unfold dn_byte. destruct (mv_pc c + k <? mv_frame_end c); [apply zbyte_at_range| lia]. }
    pose proof (BR 0) as B0. pose proof (BR 1) as B1. pose proof (BR 2) as B2. pose proof (BR 3) as B3. pose proof (BR 4) as B4.
    split; [exact R5|]. split; [exact W5|].
    split; [eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| eapply dkeep_trans; [exact K3| eapply dkeep_trans; [exact K4| exact K5]]]]|].
    split; [eapply prstep_transW; [exact S1| eapply prstep_transW; [exact S2| eapply prstep_transW; [exact S3| eapply prstep_transW; [exact S4| exact S5]]]]|].
    rewrite !N2Z.inj_mod, !Z2N.id by lia. cbn [Z.of_N].
    unfold dn_level, dn_ml, dn_st, dn_wb, dn_bs, dn_wrap.
    split; [rewrite Z.add_comm; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    apply dn_wb_eq; [exact B3| exact B4].
  Qed.

  (** a closed comparison of numbers, by computation (11-15 P_defnewO.v l.131) *)
  Ltac zc3 := cbv; first [reflexivity | (let X := fresh in intros X; discriminate X)].
  (** a munch footprint inside the op spill word / V, for presP_W3_dn *)
  (** accountD as modify (SpinePure.accountD_eq holds by reflexivity: a change, no rewrite of the whole goal) *)
  Ltac acct_change := unfold accountD, DslPrimD.modify.
  Ltac fw3 := repeat (apply Forall_cons; [cbn [fst snd]; unfold P_V_OFF, P_HN_OFF; first [left; lia| right; lia]|]); apply Forall_nil.

  (** THE CORE: arm 3 in the arm_stmtP form (11-15 P_defnewO.v l.318 def_new_O), over the free librep / hp *)
  Theorem def_new_O_r2 : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 3%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    destruct PSCR as ((scr & SB0) & (hn & SBH) & (hl & SB1) & (loc & SB2)).
    (* the op spill word [SPF+264, SPF+272) as one word *)
    pose proof (rw_cells_cb_words m (ac_sp F + P_HN_OFF) [] 1 hn [] SBH) as OPC0. cbn [zcells zjunks app map firstn skipn] in OPC0.
    set (w264 := zjunk _) in OPC0.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 3%N d) with (zstepD 3%N d).
    rewrite Z3. unfold ZArmsGen.op_def_new.
    unfold arm_regsP. change (P_ARM_ENTRY 3) with P_DN_ENTRY. unfold wz in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & _ & PTOP).
    pose proof REL as (F1 & F2 & Frest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV & _ & EB & ENB).
    set (P := to_bytes (d_prog d)) in *.
    destruct BAND as (af & rp & PC).
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite F1; unfold u8ro; subst P; exact PAY).
    assert (PCFE : mv_pc c <= mv_frame_end c) by (destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X).
    (* ==== the model: the five choices (pure D steps) ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_choice 12) (choiceD 12)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 6) (choiceD 6)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 3) (choiceD 3)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
    pose proof (dn_choices_sim (ac_pay F) (ac_cfg F) d c REL WF PCFE) as CS. cbv zeta in CS. fold P in CS.
    destruct CS as (REL5 & WF5 & K05 & PS05 & EQL & EQM & EQS & EQW).
    remember (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))) as d5 eqn:ED5.
    (* the model's four values as names (no rewrite of the whole model:    's Qed size); EQL .. EQW bridge them to the
       machine's dn_* values where the two meet (the init's argument equations, the note's arguments, dsl_hput's size) *)
    set (lvlM := -2 + Z.of_N (fst (choiceD 12 d))) in *.
    set (mlM := Z.of_N (fst (choiceD 11 (snd (choiceD 12 d))))) in *.
    set (stM := Z.of_N (fst (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d))))))) in *.
    set (wbM := ZArmsGen.wb_of (8 + Z.of_N (fst (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))
                               (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d))))))))))) in *.
    (* ==== +0xa0c: the five choice bytes (the machine) ==== *)
    apply implM_prefix'.
    eapply (op3_reads _ (ac_sp F) c P m FR fc);
      [clear - AL AH CE ALO; lia| unfold P_TR_FRAME; clear - AAB AB47; lia| exact V| exact PB| exact MEMI| exact PRE| rewrite F1, F2; clear -PTOP CE ALO AL; unfold zlength in *; lia|].
    intros m1 z11 z13 z14 V1 PB1 MI1 MU1 WM1. apply evt_done.
    set (c5 := set_pc c (dn_pc c 5)) in *.
    assert (PRE5 : u8_pre (ac_sp F + P_V_OFF) c5 P) by (subst c5; apply dn_pre_next; [lia| exact PRE]).
    assert (NB5 : mv_nbits c5 = 0) by (subst c5; vmcbn; rewrite ENB; exact NB0).
    assert (LIVE5 : 0 <= mv_live c5 <= 4194304) by (subst c5; vmcbn; rewrite ELV; exact (vw_live _ WF)).
    destruct PC as [PCa PCb].
    assert (PC1 : PCONSTS m1 (ac_sp F) (ac_k F) af rp).
    { split; [eapply rw_cells_transport; [exact PCa| exact MU1| exact WM1| rewrite const_cells_size; unfold P_BAND_OFF, P_V_OFF; cbn; lia]
             | eapply rw_cells_transport; [exact PCb| exact MU1| exact WM1| unfold P_PRIME_OFF, P_V_OFF; cbn; lia]]. }
    assert (OPC1 : rw_cells psegs m1 (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 w264)]).
    { eapply rw_cells_transport; [exact OPC0| exact MU1| exact WM1| unfold P_HN_OFF, P_V_OFF; cbn; lia]. }
    (* the D side up to the flag *)
    pose proof REL as (_ & _ & EPCd & _ & EFEd & _).
    assert (PCd : d_pc d <= d_fe d) by (rewrite <- EPCd, <- EFEd; exact PCFE).
    pose proof REL5 as (_ & _ & EPC5 & _ & EFE5 & _).
    assert (PC5 : d_pc d5 <= d_fe d5).
    { rewrite <- EPC5, <- EFE5. destruct PRE5 as (_ & _ & _ & _ & _ & X & _). exact X. }
    assert (DI5 : dinv d5) by (eapply prstep_dinv; [exact PS05| exact PCd| exact DI]).
    assert (MF05 : mf 0 d d5) by (apply prstep_mf; [exact PS05| exact PCd]).
    (* ==== plain <- dsl_flag (the model) ==== *)
    pose proof K05 as (K5P & _).
    eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d5 c5 REL5 WF5) as (KF6 & REL6 & WF6 & K6). rewrite K5P in KF6, REL6. fold P in KF6, REL6.
    pose proof (flagD_mf d5 PC5) as MF6. pose proof (flagD_dinv d5 DI5) as DI6.
    destruct (flagD d5) as [kpl d6] eqn:EF6. cbn [fst snd] in KF6, REL6, WF6, K6, MF6, DI6 |- *.
    set (c6 := flag_vmc c5 P) in *.
    assert (MF06 : mf 0 d d6) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF05| exact MF6| lia| lia]).
    assert (K06 : dkeep d d6) by (eapply dkeep_trans; [exact K05| exact K6]).
    pose proof K06 as (E6P & E6C & E6F & E6H & E6T & E6A & E6B & E6S & E6N & E6OB & E6OW & E6DG & E6TE).
    assert (EHV6 : mv_h c6 = mv_h c /\ mv_arena c6 = mv_arena c /\ mv_live c6 = mv_live c)
      by (subst c6 c5; unfold flag_vmc; vmcbn; repeat split; reflexivity).
    destruct EHV6 as (EHV6 & EAR6 & ELV6).
    pose proof REL6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELD6 & _).
    assert (EL5 : mv_live c5 = mv_live c) by (subst c5; vmcbn; reflexivity).
    (* ==== +0x184c: the op save, the flag, the cap compare (the machine) ==== *)
    apply implM_prefix'.
    eapply (op3_flag_cap _ (ac_sp F) 3 c5 P (ac_k F) af rp (Z_to_bv 64 w264) m1 FR fc);
      [clear - AL AH CE ALO; lia| unfold P_TR_FRAME; clear - AAB AB47; lia| lia| exact V1| exact PB1| exact MI1| exact PRE5
      | subst c5; vmcbn; rewrite F1, F2; clear -PTOP CE ALO AL; unfold zlength in *; lia
      | exact NB5| exact PC1| exact LIVE5| exact OPC1| |].
    - (* ===== the cap refuses: the model's new_stream is false: SKIP (+0x2470, then the rc-2 entry) ===== *)
      intros m2 z10 z11' z12 z13' z14' z19 BIG V2 PB2 MI2 OPC2 PC2 MU2 WM2. fold c6 in V2.
      apply evt_done.
      lazymatch goal with
      | |- implM _ _ _ _ ?ms0 => eapply implMD_bind with (Q1 := fun r s' ms' => r = (false, d6) /\ s' = st /\ ms' = ms0)
      end.
      { eapply (zinl_refusedO d6 st 112); [lia| rewrite <- ELD6, ELV6, ELV; exact (proj1 (vw_live _ WF))
                                          | rewrite <- ELD6, ELV6; rewrite EL5 in BIG; clear - BIG; lia|].
        apply evt_done. repeat split; reflexivity. }
      cbv beta. intros ok dd st' ms' (ER & -> & ->). injection ER as -> ->.
      cbn [negb]. apply implMD_ret. apply evt_done. cbn [fst snd].
      assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      assert (MU02 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 576, ac_sp F + P_V_OFF + 584); (ac_sp F + P_HN_OFF, ac_sp F + P_HN_OFF + 8)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| exact MU2]. unfold sub_fp; cbn [outside]; clear; intros; lia. }
      assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU02| exact WM02| unfold P_V_OFF, P_HN_OFF; cbn; lia]).
      assert (BAND2 : PCONSTS_any F m2) by (exists af, rp; exact PC2).
      assert (MC2 : MemInvPc librep hp F d6 st m2 c6).
      { abstract (eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d6 st m m2 _ c c6 LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND2| exact MU02| exact WM02| exact MI2| exact ST2| exact V2| exact REL6| exact WF6
                    | exact E6A| exact E6H| exact E6T| exact E6B| exact E6P| exact E6C| exact E6S| exact E6N| exact EAR6| exact EHV6];
          try (eapply arena_chain_blocks_of; exact CH);
          try (unfold wbelow, P_LOCALS_OFF, P_V_OFF, P_HN_OFF; repeat constructor; cbn; lia);
          unfold zlength in *; lia). }
      assert (PR02 : presP F (W3 F) m m2).
      { eapply (presP_W3_dn F st LA LBL m m2 _); [exact HP| exact AOK| exact MU02| exact WM02| fw3]. }
      pose proof (pscratch_W3 F m m2 scr hl loc (Z_to_bv 64 3) AOK SB0 SB1 SB2 PR02 OPC2) as PSCR2.
      assert (PRA2 : presP F (winArmP F) m m2) by (eapply presP_weakenO; [exact (W3_arm F)| exact PR02]).
      assert (AF2 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      acct_change. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F (3%N) d d6 m m2 st c6 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC2 PSCR2 PRA2 DI6 AF2)
        as (WFC6 & V2'' & MEMI2' & SP0 & SPB & PRM & TK).
      eapply (op3_t2 _ (ac_sp F) 3 c6 (ac_k F) af rp m2 FR fc); [exact SP0| exact SPB| clear; lia| exact WFC6| exact V2''| exact OPC2| exact PC2| exact MEMI2'|].
      intros m3 y10 y11 y12 V3 MU3 WM3 MI3.
      eapply (cnt_skip_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c6 FR fc WFC6 m3 3); [exact V3| exact MU3| exact WM3| exact MI3|].
      apply TK. exact FRM.
    - (* ===== the cap passes: the inlined alloc ===== *)
      intros m2 z11' z12 z13' z14' FIT V2 PB2 MI2 OPC2 PC2 MU2 WM2. fold c6 in V2.
      assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      assert (MU02 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 576, ac_sp F + P_V_OFF + 584); (ac_sp F + P_HN_OFF, ac_sp F + P_HN_OFF + 8)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| exact MU2]. unfold sub_fp; cbn [outside]; clear; intros; lia. }
      assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU02| exact WM02| unfold P_V_OFF, P_HN_OFF; cbn; lia]).
      assert (BAND2 : PCONSTS_any F m2) by (exists af, rp; exact PC2).
      assert (MC2 : MemInvPc librep hp F d6 st m2 c6).
      { abstract (eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d6 st m m2 _ c c6 LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND2| exact MU02| exact WM02| exact MI2| exact ST2| exact V2| exact REL6| exact WF6
                    | exact E6A| exact E6H| exact E6T| exact E6B| exact E6P| exact E6C| exact E6S| exact E6N| exact EAR6| exact EHV6];
          try (eapply arena_chain_blocks_of; exact CH);
          try (unfold wbelow, P_LOCALS_OFF, P_V_OFF, P_HN_OFF; repeat constructor; cbn; lia);
          unfold zlength in *; lia). }
      assert (PR02 : presP F (W3 F) m m2).
      { eapply (presP_W3_dn F st LA LBL m m2 _); [exact HP| exact AOK| exact MU02| exact WM02| fw3]. }
      pose proof MC2 as (LA2 & LBL2 & errv2 & _ & _ & _ & _ & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & _ & _ & AUX2).
      pose proof (LR_FA_READY _ _ _ _ _ LR2) as FAR2.
      assert (LIV6 : 0 <= d_live d6) by (rewrite <- ELD6, ELV6, ELV; exact (proj1 (vw_live _ WF))).
      assert (FIT6 : d_live d6 + (16 + 112) <= 4194304) by (rewrite <- ELD6, ELV6; rewrite EL5 in FIT; clear - FIT; lia).
      (* ==== ok <- new_stream (the model's dsl_zalloc), at the alloc wrapper's callee level ==== *)
      apply evt_done.
      eapply implMD_bind.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) 112 d6 st (ac_lb F ++ LA2 ++ LBL2) m2 FR fc errv2);
          first [exact HP2| exact AUX2| exact ST2| exact ERR2| exact MI2| exact AB47| exact LIV6| exact FIT6| idtac].
        all: try (unfold ZINL_STACK_P, RMALLOC_STACK; lia).
        all: unfold P_TR_FRAME in *; lia. }
      cbv beta. intros ok dd st3 ms3 PO. unfold zinl_mal_postO in PO.
      destruct PO as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & m3 & errv3 & p & A & -> & ER & MAL).
      injection ER as -> ->.
      rewrite (ret_pc_even P_DN_RET_MALLOC) by (unfold P_DN_RET_MALLOC; cbn; lia).
      cbn [negb].
      rewrite (dn_init_eq kpl lvlM wbM mlM stM).
      pose proof MAL as (MI3 & ST3 & ERR3 & AUX3 & HPR & FAE & SOE & BR & HEAP3 & (junk & BLK3)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      (* V, the band, the hook byte and the op word at the alloc's return *)
      assert (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c6) by (unfold VAT in *; eapply rheap_pres_rw_cells; [exact HPR| exact V2| left; unfold P_V_OFF; lia]).
      destruct PC2 as [PCa2 PCb2].
      assert (PCa3 : rw_cells psegs m3 (ac_sp F + P_BAND_OFF) (const_cells (ac_k F) af rp))
        by (eapply rheap_pres_rw_cells; [exact HPR| exact PCa2| left; unfold P_BAND_OFF; lia]).
      assert (PCb3 : rw_cells psegs m3 (ac_sp F + P_PRIME_OFF) [C8 (Z_to_bv 64 P_FNV_PRIME)])
        by (eapply rheap_pres_rw_cells; [exact HPR| exact PCb2| left; unfold P_PRIME_OFF; lia]).
      assert (FAR3 : rw_cells psegs m3 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
      { eapply rheap_pres_rw_cells; [exact HPR| exact FAR2|]. right; left. cbn [cells_size csize].
        split; [zc3|]. split; [zc3|]. split; [first [left; zc3| right; zc3]|]. split; [first [left; zc3| right; zc3]|].
        split; first [left; zc3| right; zc3]. }
      assert (OPC3 : rw_cells psegs m3 (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 3)])
        by (eapply rheap_pres_rw_cells; [exact HPR| exact OPC2| left; unfold P_HN_OFF; lia]).
      pose proof (flag_pre_next _ _ _ PRE5) as (WFC6 & _). fold c6 in WFC6.
      (* ==== +0x18a4: back from the alloc; memset(A, 0, 128) (the machine) ==== *)
      apply implM_prefix'.
      eapply (op3_d2a _ (ac_sp F) A (u8_val c5 P) m3 FR fc); [clear - AL AH CE ALO; lia| unfold P_TR_FRAME; clear - AAB AB47; lia| lia| exact (u8_val_range c5 P)|].
      eapply evt_cut; [eapply (memset_specZ A 0 128); [clear - BA1 BA4 AL AH; lia| clear; lia| clear - BA1 BA4 AL AH; lia| clear; lia| exact BLK3| exact MI3]|].
      intros ms4 (k0 & k1 & k2 & ka1 & ka2 & ka3 & ka4 & ka5 & ka6 & ka7 & k3 & k4 & k5 & k6 & m3' & -> & MUms & WMms & MIms & ZB).
      rewrite (ret_pc_even P_DN_RET_MEMSET) by (unfold P_DN_RET_MEMSET; cbn; lia).
      change (0 mod 256) with 0 in ZB. change (Z.to_nat 128) with 128%nat in ZB.
      assert (V3' : VAT psegs m3' (ac_sp F + P_V_OFF) c6).
      { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MUms| exact WMms| rewrite vcells_size; unfold VSIZE, P_V_OFF; cbn; lia]. }
      assert (PC3' : PCONSTS m3' (ac_sp F) (ac_k F) af rp).
      { split; [eapply rw_cells_transport; [exact PCa3| exact MUms| exact WMms| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia]
               | eapply rw_cells_transport; [exact PCb3| exact MUms| exact WMms| unfold P_PRIME_OFF; cbn; lia]]. }
      assert (FAR3' : rw_cells psegs m3' (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
      { eapply rw_cells_transport; [exact FAR3| exact MUms| exact WMms| cbn; unfold PDSL_STATICS in *; clear - BA4 BA5 BA1; lia]. }
      assert (OPC3' : rw_cells psegs m3' (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 3)]).
      { eapply rw_cells_transport; [exact OPC3| exact MUms| exact WMms| unfold P_HN_OFF; cbn; lia]. }
      (* ==== +0x18bc: the four link stores (the machine) ==== *)
      eapply (op3_d2b _ (ac_sp F) A c6 (ac_k F) af rp m3' FR fc);
        [clear - AL AH CE ALO; lia| unfold P_TR_FRAME; clear - AAB AB47; lia| lia| clear - BA4 CE ALO AL; lia| exact BA5| exact V3'| exact WFC6| exact MIms
        | rewrite ELV6; rewrite EL5 in FIT; clear - FIT; lia| exact PC3'| exact FAR3'| exact ZB|].
      intros m4 y10 V4 BH4 BP4 PC4 FAR4 MU34 WM34 MI4.
      assert (BLK4 : rw_cells psegs m4 A [C8 (Z_to_bv 64 (mv_arena c6)); C8 (Z_to_bv 64 (16 + 112)); CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))]).
      { apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena c6)); C8 (Z_to_bv 64 128)] [CB 112 (repeat (Z_to_bv 8 0) 112)])).
        split; [exact BH4|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP4. }
      assert (MU24 : munch [(A, A + (16 + 112)); (ac_sp F + P_V_OFF + 176, ac_sp F + P_V_OFF + 192)] m3 m4).
      { eapply munch_trans; [eapply munch_weaken; [| exact MUms]| eapply munch_weaken; [| exact MU34]]; unfold sub_fp; cbn [outside]; clear; intros; lia. }
      assert (WM24 : wmono psegs m3 m4) by (eapply wmono_trans; [exact WMms| exact WM34]).
      assert (G : zinl_grantP librep hp F d6 st c6 LA2 LBL2 m2 (ac_sp F) 112 st3 m4 errv3 p A).
      { abstract (eapply (zinl_grantO_r2 LR_FRAME LR_ARENA F d6 st st3 m2 m3 m4 c6 LA2 LBL2 errv2 errv3 (ac_sp F) 112 p A);
          first [exact AOK| exact V2| exact REL6| exact WF6| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
                | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact MI2| exact AUX2| exact ST2| exact A16| exact FIT6| exact MAL
                | exact MU24| exact WM24| exact MI4| exact BLK4| exact V4| idtac];
          try (unfold ZINL_STACK_P, RMALLOC_STACK; lia);
          lia). }
      (* ==== +0x18e4: the two hook stores; the init's branch (the machine) ==== *)
      assert (OPC4 : rw_cells psegs m4 (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 3)]).
      { eapply rw_cells_transport; [exact OPC3'| exact MU34| exact WM34| unfold P_HN_OFF, P_V_OFF; cbn; clear - BA4 CE ALO AL; lia]. }
      eapply (op3_hooks _ (ac_sp F) A (Z.land (u8_val c5 P) 1) (Z_to_bv 64 (mv_arena c6)) (Z_to_bv 64 128) m4 FR fc);
        [clear - AL AH CE ALO; lia| unfold P_TR_FRAME; clear - AAB AB47; lia| lia| clear - BA4 CE ALO AL; lia
        | replace (Z.land (u8_val c5 P) 1) with (u8_val c5 P mod 2) by (symmetry; exact (Z.land_ones (u8_val c5 P) 1 ltac:(lia)));
          pose proof (Z.mod_pos_bound (u8_val c5 P) 2 ltac:(lia)) as X; clear - X; lia
        | exact MI4| exact BH4| exact BP4|].
      intros m5 w10 w11 w12 pcv PCV BLK5 MU45 WM45 MI5.
      (* ==== the pending-grant invariant at the memory after the hook stores (zinl_close2O_r2) ==== *)
      set (d7 := zgrant d6 p (16 + 112)) in *.
      set (c7 := zgrow_c c6 A (16 + 112)) in *.
      pose proof (zgrant_fields d6 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
      fold d7 in G_ar, G_h, G_t, G_bl, G_pg, G_cf, G_sc, G_an, G_lv, G_pc, G_fe, G_ob, G_rg.
      pose proof G as (ZC & _ & _ & _ & REL7 & WF7 & _ & _ & HP4 & _). fold d7 c7 in REL7, WF7.
      pose proof ZC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & KEEP24 & PR24 & _).
      assert (ST3' : stk psegs m3' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MUms| exact WMms| cbn; clear - BA4 CE ALO AL; lia]).
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3'| exact MU34| exact WM34| cbn; clear - BA4 CE ALO AL; unfold P_V_OFF; lia]).
      assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST4| exact MU45| exact WM45| cbn; clear - BA4 CE ALO AL; lia]).
      assert (BAND5 : PCONSTS_any F m5).
      { exists af, rp. destruct PC4 as [PCa4 PCb4].
        split; [eapply rw_cells_transport; [exact PCa4| exact MU45| exact WM45| rewrite const_cells_size; unfold P_BAND_OFF; cbn; clear - BA4 CE ALO AL; lia]
               | eapply rw_cells_transport; [exact PCb4| exact MU45| exact WM45| unfold P_PRIME_OFF; cbn; clear - BA4 CE ALO AL; lia]]. }
      assert (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) c7).
      { unfold VAT in *. eapply rw_cells_transport; [exact V4| exact MU45| exact WM45| rewrite vcells_size; unfold VSIZE, P_V_OFF; cbn; clear - BA4 CE ALO AL; lia]. }
      assert (OPC5 : rw_cells psegs m5 (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 3)]).
      { eapply rw_cells_transport; [exact OPC4| exact MU45| exact WM45| unfold P_HN_OFF; cbn; clear - BA4 CE ALO AL; lia]. }
      assert (MG : MemInvPc (librepG librep) hp F d7 st3 m5 c7).
      { abstract (eapply (zinl_close2O_r2 librep hp LR_FRAME F d6 d7 st st3 m2 m4 m5 [(A + 80, A + 96)] c6 c7 LA2 LBL2 errv3 p A 112 (ac_sp F));
          first [exact AOK| exact IB12| exact IB22| exact IB32| exact G| exact MU45| exact WM45| exact MI5| exact ST5| exact BAND5| exact V5| exact REL7| exact WF7
                | exact G_ar| exact G_h| exact G_t| exact G_bl| exact G_pg| exact G_cf| exact G_sc| exact G_an| idtac];
          try (subst c7; unfold zgrow_c; vmcbn; reflexivity);
          try (unfold wgrow; constructor; [right; right; cbn; clear; lia| constructor]);
          lia). }
      pose proof MG as (LAg & LBLg & errvg & Vg & RELg & WFg & BANDg & CHg & SCRg & HPg & LRG & AEFg & SOg & PAYg & CFGg & IB1g & IB2g & IB3g & ERRg & UPg & URg & MEMIg & STg & AUXg).
      assert (EAR7 : mv_arena c7 = A) by (subst c7; unfold zgrow_c; vmcbn; reflexivity).
      set (pv := A + 16) in *.
      assert (ZS : rw_cells psegs m5 pv ZdStmtDP.fresh_zstream_cells).
      { pose proof (proj1 (rw_cells_app psegs m5 A [C8 (Z_to_bv 64 (mv_arena c6)); C8 (Z_to_bv 64 128)] _) BLK5) as [_ X].
        cbn [cells_size csize Nat.add] in X. replace (A + Z.of_nat 16) with (A + 16) in X by lia. exact X. }
      assert (DI7 : dinv d7) by (subst d7; apply zgrant_dinv; [exact DI6| clear; lia| exact FIT6]).
      assert (RNG : -2 <= dn_level c P <= 9 /\ -15 <= dn_wb c P <= 31 /\ 0 <= dn_ml c P <= 10 /\ 0 <= dn_st c P <= 5) by (apply dn_ranges).
      destruct RNG as (LVR & WBR & MLR & STR).
      assert (LVRm : -2 <= lvlM <= 9) by (rewrite EQL; exact LVR).
      assert (WBRm : -15 <= wbM <= 31) by (rewrite EQW; exact WBR).
      assert (MLRm : 0 <= mlM <= 10) by (rewrite EQM; exact MLR).
      assert (STRm : 0 <= stM <= 5) by (rewrite EQS; exact STR).
      (* ==== the init's rows, either way of the flag as one (the machine) ==== *)
      eapply (op3_e _ (ac_sp F) pv (dn_level c P) (dn_wb c P) (dn_ml c P) (dn_st c P) (Z.land (u8_val c5 P) 1) pcv m5 FR fc); [clear - AL AH CE ALO; lia| unfold P_TR_FRAME; clear - AAB AB47; lia| exact PCV|].
      apply evt_done.
      assert (EPL : Z.land (u8_val c5 P) 1 = Z.b2z kpl) by (rewrite <- (proj1 (dn_flag_zero c5 P NB5)); symmetry; exact KF6).
      rewrite EPL. rewrite !dn_if_b2z.
      (* ==== the init (the model's one deflateInit2_m with the flag's arguments), at deflateInit2_'s callee level ==== *)
      eapply implMD_bind.
      { eapply (deflateInit2_siteO_r2 F d7 st3 m5 c7 pv lvlM (if kpl then 15 else wbM) (if kpl then 8 else mlM) (if kpl then 0 else stM));
          [ exact AOK| exact MG| exact DI7| exact (vw_sched32 _ WFg)| pose proof (vw_alloc_n _ WFg) as X; clear - X; lia
          | unfold ZdStmtDP.ZD_TICKS; rewrite G_an, E6N; clear - RM1 RM2 RM3; lia| exact (vw_cfg _ WFg)| exact (di_ids _ DI7)
          | exists p, (d_arena d6); exact G_ar| rewrite EAR7; reflexivity| exact ZS
          | clear - LVRm; lia| destruct kpl; clear - WBRm; lia| destruct kpl; clear - MLRm; lia| destruct kpl; clear - STRm; lia
          | destruct kpl; vm_compute; reflexivity| exact FRM
          | reflexivity| rewrite EQL; reflexivity| reflexivity| rewrite EQW; reflexivity| rewrite EQM; reflexivity| rewrite EQS; reflexivity
          | reflexivity| reflexivity ]. }
      cbv beta. intros [os zr] d8 st8 ms8 PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m8 & nb & -> & FRM01 & RCR & ED1 & AN1 & IDS1 & NDnb & PR58 & OS).
      unfold ZdStmtDP.ZD_TICKS in AN1.
      pose proof (vw_alloc_n _ WFg) as RAN7.
      (* the D-state after the init *)
      assert (E8 : d_h d8 = d_h d7 /\ d_t d8 = d_t d7 /\ d_blocks d8 = nb ++ d_blocks d7 /\ d_arena d8 = d_arena d7 /\ d_prog d8 = d_prog d7
                   /\ d_cfg d8 = d_cfg d7 /\ d_pc d8 = d_pc d7 /\ d_fe d8 = d_fe d7 /\ d_out_bytes d8 = d_out_bytes d7) by (rewrite ED1; repeat split; reflexivity).
      destruct E8 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1 & Eob1).
      assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d7) -> fst x <> b).
      { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DI7) as [FI _].
        pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
      assert (DI1 : dinv d8).
      { assert (AN8 : 0 <= d_alloc_n d8 < 2^31) by (clear - AN1 RAN7 G_an E6N RM2; lia).
        rewrite ED1. destruct DI7 as [W7 L7 Ar7 H07 HB7 [FI ND]]. constructor; cbn; try assumption.
        - apply dn_wf_init; [exact W7| exact AN8].
        - split.
          + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
            eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
          + rewrite map_app. apply dn_nodup_app3; [exact NDnb| exact ND|].
            intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
      assert (MF71 : mf 5 d7 d8).
      { assert (AN78 : d_alloc_n d7 <= d_alloc_n d8 <= d_alloc_n d7 + 5) by (clear - AN1; lia).
        rewrite ED1. apply dn_mf_init; [exact WFg| exact AN78]. }
      replace (ret_pc (Z_to_bv 64 (if kpl then P_DN_RET_INIT1 else P_DN_RET_INIT2))) with (Z_to_bv 64 (if kpl then P_DN_RET_INIT1 else P_DN_RET_INIT2))
        by (destruct kpl; apply bv_eq; vm_compute; reflexivity).
      cbv beta iota.
      (* ==== facts for the rest of the arm: the D frame, the output room, the op word, the window ==== *)
      assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (vw_cur _ WF6) as (_ & X & _); exact X).
      assert (PC7 : d_pc d7 <= d_fe d7) by (pose proof (vw_cur _ WFg) as (_ & X & _); exact X).
      assert (MF07 : mf 0 d d7).
      { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF06| exact (zgrant_mfW d6 p (16 + 112) PC6)| clear; lia| clear; lia]. }
      assert (OBD : d_out_bytes d8 = d_out_bytes d) by (rewrite Eob1, G_ob, E6OB; reflexivity).
      assert (OB8 : d_out_bytes d8 + 239 < 2^63) by (rewrite OBD; clear - RM3; lia).
      assert (WBP : -15 <= (if kpl then 15 else dn_wb c P) <= 31) by (clear - WBR; destruct kpl; lia).
      assert (PLR : 0 <= (if kpl then 1 else 0) <= 1) by (clear; destruct kpl; lia).
      assert (MU45' : munch [(A + 80, A + 80 + 16)] m4 m5) by (replace (A + 80 + 16) with (A + 96) by (clear; lia); exact MU45).
      assert (PR45 : presP F (winVP F) m4 m5).
      { eapply (presP_dn_blkwrite F st3 LA2 LBL2 (p, A, 16 + 112) m4 m5 (A + 80) 16);
          [exact AOK| exact HP4| cbn [blk_addr blk_size fst snd]; clear; lia| cbn [blk_addr blk_size fst snd]; clear; lia| exact MU45'| exact WM45]. }
      assert (OPC8 : rw_cells psegs m8 (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 3)]).
      { eapply (rw_cells_presP_keepO F (fun _ => False) m5 m8); [exact OPC5| exact PR58| unfold P_HN_OFF; lia| cbn; unfold P_HN_OFF; lia| intros a Ha X; exact X]. }
      assert (PR08 : presP F (W3 F) m m8).
      { eapply presP_trans; [exact PR02|]. eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W3 F)| exact PR24]|].
        eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W3 F)| exact PR45]| eapply presP_weakenO; [| exact PR58]]. intros a X; destruct X. }
      (* ==== back from the init (either call): the note's arguments (the machine) ==== *)
      rewrite <- (dn_if_b2z kpl Z P_DN_RET_INIT2 P_DN_RET_INIT1).
      apply implM_prefix'.
      eapply (op3_f _ (ac_sp F) (dn_level c P) (dn_wb c P) (dn_ml c P) (dn_st c P) (Z.b2z kpl) (zr_rc zr) m8 FR1 fc1); [clear - AL AH CE ALO; lia| unfold P_TR_FRAME; clear - AAB AB47; lia|].
      apply evt_done.
      rewrite !dn_if_b2z.
      destruct os as [ds|].
      + (* ======== Z_OK: the stream is pending ======== *)
        destruct OS as (RC0 & GZ0 & PP & PL & MP1).
        (* ==== the note (the pending view P: its frame and vm laws,    ) ==== *)
        eapply implMD_bind.
        { eapply (note_siteG_r2 PP hp (pl_frame _ _ _ _ _ _ _ _ PL) (pl_vm _ _ _ _ _ _ _ _ PL) TW
                    F (ac_sp F) d8 st8 m8 c7 ZF_def_new_lvl _
                    [PA_i lvlM; PA_i (if kpl then 15 else wbM); PA_i mlM; PA_i stM; PA_i (if kpl then 1 else 0); PA_i (zr_rc zr)]
                    P_FMT_DEF_NEW [] []);
            [ exact AOK | exact MP1 | apply dn_rw_cells_nil; clear - AAB AB47 AL AH CE ALO; lia | cbn; clear; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
            | cbn [u64s map app]; apply bytes_at_nil; clear - AAB AB47 AL AH CE ALO; lia
            | exact dn_fmt_static
            | cbn [args_static_r2 arg_static_r2 app]; split; [rewrite EQL; li17 LVR|]; split; [rewrite EQW; li17 WBP|]; split; [rewrite EQM; li17 MLR|];
              split; [rewrite EQS; li17 STR|]; split; [li17 PLR|]; split; [li17 RCR| exact I]
            | unfold nl; apply U_zlinesD.zline_def_new; [clear - LVRm; lia| clear - WBRm; destruct kpl; lia| clear - MLRm; lia| clear - STRm; lia| clear - PLR; lia| clear - RCR; lia]
            | apply dn_fp_calls
            | apply dn_lineO_len
            | apply dn_lineO_bytes
            | unfold zlength; cbn [length Z.of_nat]; clear - AAB AB47 AL AH CE ALO; lia
            | exact OB8
            | exact FRM01 ]. }
        cbv beta. intros [] d9 st9 ms9 PO9.
        destruct PO9 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MP9 & FRc9 & PR89 & MU89 & WM89).
        cbn [snd] in Ed9, MP9. subst d9.
        set (l1 := s"def_new lvl=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply dn_lineO_len).
        assert (DI9 : dinv (vnote_d_r2 true l1 d8)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB8| exact DI1]).
        assert (MF09 : mf 6 d (vnote_d_r2 true l1 d8)).
        { replace 6 with (0 + (5 + 1)) by reflexivity.
          eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF71| apply vnote_d_mf; [clear - LL1; lia| rewrite Epc1, Efe1; exact PC7]| clear; lia| clear; lia]| clear; lia| clear; lia]. }
        assert (OPC9 : rw_cells psegs m9 (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 3)]).
        { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact OPC8| exact PR89| unfold P_HN_OFF; lia| cbn; unfold P_HN_OFF; lia
                                                          | intros a Ha X; unfold winVP, P_V_OFF, P_HN_OFF in X, Ha; cbn in Ha; clear - Ha X; lia]. }
        pose proof MP9 as (_ & _ & _ & _ & _ & _ & BAND9 & _). destruct BAND9 as (af9 & rp9 & PC9).
        (* ==== rc = 0: dsl_hput(V, K_DEF, s, wb + 64) ==== *)
        cbv beta iota. rewrite RC0, Z.eqb_refl.
        rewrite (ret_pc_even P_DN_RET_NOTE) by (unfold P_DN_RET_NOTE; cbn; lia).
        apply implM_prefix'.
        eapply (op3_g _ (ac_sp F) pv (if kpl then 15 else dn_wb c P) 0 (ac_k F) af9 rp9 m9 FR9 fc9);
          [clear - AL AH CE ALO; lia| unfold P_TR_FRAME; clear - AAB AB47; lia| clear; lia| clear - WBP; lia| exact PC9| intros _| intros X; exfalso; apply X; reflexivity].
        apply evt_done.
        (* dsl_hput's size word: the machine's wb back to the model's (the remaining model is small here) *)
        rewrite <- EQW.
        eapply implMD_bind.
        { eapply (hput_siteL_r2 PP F (vnote_d_r2 true l1 d8) st9 m9 _ K_DEF (ZO_def (zr_strm zr) ds) pv ((if kpl then 15 else wbM) + WB_BIAS) nb (ac_sp F) []);
            [ exact PL| exact AOK| exact MP9| exact DI9| apply dn_rw_cells_nil; clear - AAB AB47 AL AH CE ALO; lia| cbn; clear; lia| exact A16| unfold ARM_STACK_P, KILL_STACK_P; clear; lia
            | left; split; [reflexivity| exists (zr_strm zr), ds; reflexivity]| unfold WB_BIAS; clear - WBRm; destruct kpl; lia
            | unfold P_DN_RET_HPUT; rewrite unsigned_lit by lia; reflexivity| exact FRM9 ]. }
        cbv beta. intros slot d10 st10 ms10 PO10. unfold hputL_post_r2 in PO10.
        destruct PO10 as (ra10 & h0 & h1 & h2 & ha0 & ha1 & ha2 & ha3 & ha4 & ha5 & ha6 & ha7 & h3 & h4 & h5 & h6 & FR10 & fc10 & m10 & dk & c10 & -> & FRM10 & MC10 & FRc10 & PR910
                         & Eslot & KF10 & DK10 & Ed10 & DI10 & SL16 & PW10).
        rewrite (ret_pc_even P_DN_RET_HPUT) by (unfold P_DN_RET_HPUT; cbn; lia).
        assert (MF10 : mf 6 d d10).
        { rewrite Ed10. replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF09| eapply dn_mf0_hput; [exact KF10|]| clear; lia| clear; lia].
          pose proof (vw_cur _ (di_wf _ DI9)) as (_ & X & _). exact X. }
        assert (OPC10 : rw_cells psegs m10 (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 3)]).
        { eapply (rw_cells_presP_keepO F (winVP F) m9 m10); [exact OPC9| exact PR910| unfold P_HN_OFF; lia| cbn; unfold P_HN_OFF; lia
                                                            | intros a Ha X; unfold winVP, P_V_OFF, P_HN_OFF in X, Ha; cbn in Ha; clear - Ha X; lia]. }
        assert (PR010 : presP F (W3 F) m m10).
        { eapply presP_trans; [exact PR08|].
          eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W3 F)| exact PR89]| eapply presP_weakenO; [exact (winVP_W3 F)| exact PR910]]. }
        pose proof (pscratch_W3 F m m10 scr hl loc (Z_to_bv 64 3) AOK SB0 SB1 SB2 PR010 OPC10) as PSCR10.
        assert (PRA10 : presP F (winArmP F) m m10) by (eapply presP_weakenO; [exact (W3_arm F)| exact PR010]).
        assert (AF10 : arm_frame d d10) by (eapply mf_arm_frame; [exact MF10| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia]).
        pose proof MC10 as (_ & _ & _ & _ & _ & _ & BAND10 & _). destruct BAND10 as (af10 & rp10 & PC10).
        (* ==== ret DSL_OK, the accounting: +0x2ab8 ; +0x1ea0 ; +0x1f70 (the rc-0 fold) ; then P_H1_ACCT's rc-0 entry ==== *)
        apply implMD_ret. apply evt_done. cbn [fst snd].
        acct_change. apply implMD_modify.
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F (3%N) d d10 m m10 st10 c10 DSL_OK AOK NOK NLE NSK ltac:(unfold DSL_OK; lia) MC10 PSCR10 PRA10 DI10 AF10)
          as (WFC10 & V10' & MEMI10' & SP0 & SPB & PRM & TK).
        eapply (op3_t0 _ (ac_sp F) 3 c10 (ac_k F) af10 rp10 m10 FR10 fc10); [exact SP0| exact SPB| clear; lia| exact WFC10| exact V10'| exact OPC10| exact PC10| exact MEMI10'|].
        intros m11 e10 e11 V11 MU11 WM11 MI11.
        rewrite PKC.
        eapply (cnt_ok_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c10 FR10 fc10 WFC10 m11 3); [exact V11| exact MU11| exact WM11| exact MI11|].
        apply TK. exact FRM10.
      + (* ======== the init failed: no stream ======== *)
        destruct OS as (RCN & -> & MC1 & (ma & MSG & MSGC)).
        (* ==== the note (the plain relation) ==== *)
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d8 st8 m8 c7 ZF_def_new_lvl _
                    [PA_i lvlM; PA_i (if kpl then 15 else wbM); PA_i mlM; PA_i stM; PA_i (if kpl then 1 else 0); PA_i (zr_rc zr)]
                    P_FMT_DEF_NEW [] []);
            [ exact AOK | exact MC1 | apply dn_rw_cells_nil; clear - AAB AB47 AL AH CE ALO; lia | cbn; clear; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
            | cbn [u64s map app]; apply bytes_at_nil; clear - AAB AB47 AL AH CE ALO; lia
            | exact dn_fmt_static
            | cbn [args_static_r2 arg_static_r2 app]; split; [rewrite EQL; li17 LVR|]; split; [rewrite EQW; li17 WBP|]; split; [rewrite EQM; li17 MLR|];
              split; [rewrite EQS; li17 STR|]; split; [li17 PLR|]; split; [li17 RCR| exact I]
            | unfold nl; apply U_zlinesD.zline_def_new; [clear - LVRm; lia| clear - WBRm; destruct kpl; lia| clear - MLRm; lia| clear - STRm; lia| clear - PLR; lia| clear - RCR; lia]
            | apply dn_fp_calls
            | apply dn_lineO_len
            | apply dn_lineO_bytes
            | unfold zlength; cbn [length Z.of_nat]; clear - AAB AB47 AL AH CE ALO; lia
            | exact OB8
            | exact FRM01 ]. }
        cbv beta. intros [] d9 st9 ms9 PO9.
        destruct PO9 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR89 & MU89 & WM89).
        cbn [snd] in Ed9, MC9. subst d9.
        set (l1 := s"def_new lvl=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply dn_lineO_len).
        assert (DI9 : dinv (vnote_d_r2 true l1 d8)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB8| exact DI1]).
        assert (MF89 : mf 1 d8 (vnote_d_r2 true l1 d8)) by (apply vnote_d_mf; [clear - LL1; lia| rewrite Epc1, Efe1; exact PC7]).
        assert (MF09 : mf 6 d (vnote_d_r2 true l1 d8)).
        { replace 6 with (0 + (5 + 1)) by reflexivity.
          eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF71| exact MF89| clear; lia| clear; lia]| clear; lia| clear; lia]. }
        assert (OB9 : d_out_bytes (vnote_d_r2 true l1 d8) + 239 < 2^63).
        { pose proof (mf_out_bytes _ _ _ MF89) as X. rewrite OBD in X. clear - X RM3. lia. }
        assert (OPC9 : rw_cells psegs m9 (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 3)]).
        { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact OPC8| exact PR89| unfold P_HN_OFF; lia| cbn; unfold P_HN_OFF; lia
                                                          | intros a Ha X; unfold winVP, P_V_OFF, P_HN_OFF in X, Ha; cbn in Ha; clear - Ha X; lia]. }
        pose proof MC9 as (_ & _ & _ & _ & _ & _ & BAND9 & _). destruct BAND9 as (af9 & rp9 & PC9).
        assert (MSG9 : rw_cells psegs m9 (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]).
        { change AddrP.o_z_stream__msg with 48 in MSGC |- *.
          eapply rw_cells_transport; [exact MSGC| exact MU89| exact WM89|].
          unfold noteW_G_r2; cbn; unfold P_V_OFF; subst pv; clear - CE AL AH ALO BA1 BA2 BA3 BA4 BA5; lia. }
        (* ==== rc <> 0: +0x27d4 (the loop registers), note_msg(V, s) at +0x2a54 ==== *)
        cbv beta iota.
        rewrite (ret_pc_even P_DN_RET_NOTE) by (unfold P_DN_RET_NOTE; cbn; lia).
        apply implM_prefix'.
        eapply (op3_g _ (ac_sp F) pv (if kpl then 15 else dn_wb c P) (zr_rc zr) (ac_k F) af9 rp9 m9 FR9 fc9);
          [clear - AL AH CE ALO; lia| unfold P_TR_FRAME; clear - AAB AB47; lia| exact RCR| clear - WBP; lia| exact PC9| intros X; exfalso; exact (RCN X)| intros _].
        apply evt_done.
        eapply implMD_bind.
        { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F (vnote_d_r2 true l1 d8) st9 m9 _ (zr_strm zr) pv ma);
            [ exact AOK| exact MC9| exact MSG| exact MSG9| subst pv; clear - BA2; Z.div_mod_to_equations; lia
            | subst pv; clear - BA1; lia| subst pv; clear - CE AL AH ALO BA4; lia| exact OB9| exact FRM9 ]. }
        cbv beta. intros [] d11 st11 ms11 PO11.
        destruct PO11 as (j0 & j1 & j2 & ja0 & ja1 & ja2 & ja3 & ja4 & ja5 & ja6 & ja7 & j3 & j4 & j5 & j6 & FR11 & fc11 & m11 & -> & FRM11 & Ed11 & MC11 & FRc11 & PR911 & MU911 & WM911).
        cbn [snd] in Ed11, MC11. subst d11.
        set (l2 := nm_lineP_r2 (zr_strm zr)) in *.
        rewrite (ret_pc_even P_DN_RET_MSG) by (unfold P_DN_RET_MSG; cbn; lia).
        assert (LL2 : zlength l2 <= 239).
        { subst l2. unfold nm_lineP_r2. destruct (zs_msg (zr_strm zr) =? _); [unfold zlength; cbn; clear; lia|]. unfold zlength. rewrite length_firstn. clear; lia. }
        assert (DI11 : dinv (vnote_d_r2 true l2 (vnote_d_r2 true l1 d8))) by (apply vnote_d_dinv; [exact LL2| exact OB9| exact DI9]).
        assert (MF011 : mf 7 d (vnote_d_r2 true l2 (vnote_d_r2 true l1 d8))).
        { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF09| apply vnote_d_mf; [exact LL2|]| clear; lia| clear; lia].
          pose proof (vw_cur _ (di_wf _ DI9)) as (_ & X & _). exact X. }
        assert (OPC11 : rw_cells psegs m11 (ac_sp F + P_HN_OFF) [C8 (Z_to_bv 64 3)]).
        { eapply (rw_cells_presP_keepO F (winVP F) m9 m11); [exact OPC9| exact PR911| unfold P_HN_OFF; lia| cbn; unfold P_HN_OFF; lia
                                                            | intros a Ha X; unfold winVP, P_V_OFF, P_HN_OFF in X, Ha; cbn in Ha; clear - Ha X; lia]. }
        assert (PR011 : presP F (W3 F) m m11).
        { eapply presP_trans; [exact PR08|].
          eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W3 F)| exact PR89]| eapply presP_weakenO; [exact (winVP_W3 F)| exact PR911]]. }
        pose proof (pscratch_W3 F m m11 scr hl loc (Z_to_bv 64 3) AOK SB0 SB1 SB2 PR011 OPC11) as PSCR11.
        assert (PRA11 : presP F (winArmP F) m m11) by (eapply presP_weakenO; [exact (W3_arm F)| exact PR011]).
        assert (AF11 : arm_frame d (vnote_d_r2 true l2 (vnote_d_r2 true l1 d8))) by (eapply mf_arm_frame; [exact MF011| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia]).
        pose proof MC11 as (_ & _ & _ & _ & _ & _ & BAND11 & _). destruct BAND11 as (af11 & rp11 & PC11).
        (* ==== ret DSL_LIBERR, the accounting: +0x2a60 (the rc-1 fold), then P_H1_ACCT's rc-1 entry ==== *)
        apply implMD_ret. apply evt_done. cbn [fst snd].
        acct_change. apply implMD_modify.
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F (3%N) d (vnote_d_r2 true l2 (vnote_d_r2 true l1 d8)) m m11 st11 _ DSL_LIBERR AOK NOK NLE NSK
                    ltac:(unfold DSL_LIBERR; lia) MC11 PSCR11 PRA11 DI11 AF11)
          as (WFC11 & V11' & MEMI11' & SP0 & SPB & PRM & TK).
        eapply (op3_t1 _ (ac_sp F) 3 _ (ac_k F) af11 rp11 m11 FR11 fc11); [exact SP0| exact SPB| clear; lia| exact WFC11| exact V11'| exact OPC11| exact PC11| exact MEMI11'|].
        intros m12 e10 e11 e12 V12 MU12 WM12 MI12.
        rewrite PKC.
        eapply (cnt_liberr_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) _ FR11 fc11 WFC11 m12 3); [exact V12| exact MU12| exact WM12| exact MI12|].
        apply TK. exact FRM11.
  Qed.

  (** THE SEGMENT: the fixed statement P_A03_stmt (= arm_stmtPxB 3), by the shared budget lift (   ) *)
  Theorem P_A03_proof : P_A03_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A03_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 3%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 3%N def_new_O_r2) BK3 BKK3).
  Qed.

End Arm3r2.
