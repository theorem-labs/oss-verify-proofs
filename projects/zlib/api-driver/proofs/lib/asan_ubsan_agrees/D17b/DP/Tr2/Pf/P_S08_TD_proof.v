(*                         (api r2          PLAIN, pin             plain         , lps         ): the proof of segment
   P_S08_TD = D17b/DP/Tr2/Seg/P_S08_TD.v (md5         ): frag_TD_head / TD_ohead / TD1_body / TD_itail / TD_otail / TD2_body /
   TD2_tail _stmtP, collected in [P_S08_TD_segment] at the end.
   Route: the 11-15 D17b/DP/Sp/P_fr_td.v (fragment proofs) and D17b/DP/Sp/P_tr_TD.v (walk), same steps, r2 numbers.
   r2 walk (read off the plain pin, symbol + offset): target_run+0x3c84 .. target_run+0x3cd0 (21 instructions), exit
   target_run+0x3cd4; i in s0, k in s1, &V.h[i] in s2, 16 in s3; the inner-loop bound &V.h[16] = SPF+1096 is s7, the outer
   bound 1 is s5; V = SPF+520, &V.h[0] = SPF+712 (s4); frame 1328. dsl_hclear (dsl_hclear+0x0 .. dsl_hclear+0x40) has the
   11-15 shape (kind 3 -> j deflateEnd, kind 4 -> j inflateEnd).
   Section hypotheses (        R1,    , R3,    ,    ,    ):
   - the arm_machP laws LR_FRAME, LR_CLEAR, LR_KINDS, LR_HP_NONE, AM_KILL_DEF, AM_KILL_INF (11-15: fields of Hypothesis AMP,
     D17b/DP/Sp/P_fr_td.v:44; r2 field texts: D17b/DP/Tr2/ArmStmtP.v:345,358,388,392,402,404);
   - the R3 sites P_dsl_hclear_seg_r2 (owner       ; 11-15 D17b/DP/Sp/P_hclear.v:44), minvK_reframe_r2 (owner       ; 11-15
     D17b/DP/Sp/P_fr_td.v:130), minv_reframe_clear_r2 (owner       ; 11-15 D17b/DP/Sp/P_fr_td.v:181): their [_stmt]
     definitions are imported from                                 <name>.v = module
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.<name> (   ).
   Imported BUILT w2 module (   ): D17b/DP/Tr2/Pf/P_fr_lib.vo (md5                                 ; .v         , after
              C1: pactx_ok's 7th conjunct pk_cfg (ac_k F) = ac_cfg F, destructed below as PKC; Tr2/ArmStmtP.v 4b15e327).
   Local pure lemmas (   ), 11-15 sources: hclear_list (P_hclear.v:30), hs_rel_nth_error (P_fr_td.v:90), hs_rel_clear (:98),
   set_nth_split (:117), pws_hclear (:121), Z_nat_N (:233), pws_nthN (:236), slot_facts (:242). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import P_dsl_hclear_seg_r2 minvK_reframe_r2 minv_reframe_clear_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S08_TD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** The handle list with slot [i] cleared (11-15 D17b/DP/Sp/P_hclear.v:30; P_hclear is not built for r2) *)
(* ===================================================================== *)
Definition hclear_list (hs : list (Z * Z * Z)) (i : nat) : list (Z * Z * Z) := firstn i hs ++ hzero :: skipn (S i) hs.

(* ===================================================================== *)

(* ===================================================================== *)
(** ** The r2 walk: register-only loop control (11-15 P_tr_TD.v:23-93)  *)
(* ===================================================================== *)
Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_BASIS, P_TD_HEAD, P_TD_OHEAD, P_TD_ISTEP, P_TD_ITAIL, P_TD_OTAIL, P_TD2_STEP, P_TD2_TAIL, P_E0a in *.

(** target_run+0x3c84: a0 := 64; target_run+0x3c88: s0 := 0; s1 := a0; s2 := s4 (= SPF+712) -> target_run+0x3c94 *)
Lemma tr_TD_head : forall (Q : machine_state -> Prop) (SPF cfg L : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 64) (Z_to_bv 64 64) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TD_ISTEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD_HEAD) fc None m (seg_rom psegs)).
Proof. intros. unf. zstep. zstep. zstep. zstep. assumption. Qed.

(** target_run+0x3c88 (k in a0): s0 := 0; s1 := a0; s2 := s4 -> target_run+0x3c94 *)
Lemma tr_TD_ohead : forall (Q : machine_state -> Prop) (SPF cfg L k : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TD_ISTEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD_OHEAD) fc None m (seg_rom psegs)).
Proof. intros. unf. zstep. zstep. zstep. assumption. Qed.

(** target_run+0x3ca8: s2 += 24; s0 := (int)(s0 + 1); s2 <> s7 (= SPF+1096) -> target_run+0x3c94, else target_run+0x3cb4 *)
Lemma tr_TD_itail : forall (Q : machine_state -> Prop) (SPF cfg L k i : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
  0 <= SPF -> SPF + 1328 <= 2^64 -> 0 <= i < 16 ->
  (i + 1 < 16 -> evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (i + 1)) (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 712 + 24 * (i + 1))) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD_ISTEP) fc None m (seg_rom psegs))) ->
  (i + 1 = 16 -> evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 16) (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD_OTAIL) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 712 + 24 * i)) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD_ITAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB IR K1 K2. unf.
  zstep. zstep. zstep.
  destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - br_f Br. clear Br. replace (SPF + 712 + 24 * i + 24) with (SPF + 1096) by lia.
    match goal with |- context [Z_to_bv 64 (bv_swrap 32 (i + 1))] => rewrite (swrap32_id (i + 1)) by lia | _ => idtac end.
    replace (i + 1) with 16 by lia. apply K2. exact E16.
  - br_t Br. clear Br. replace (SPF + 712 + 24 * i + 24) with (SPF + 712 + 24 * (i + 1)) by lia.
    match goal with |- context [Z_to_bv 64 (bv_swrap 32 (i + 1))] => rewrite (swrap32_id (i + 1)) by lia | _ => idtac end.
    apply K1. lia.
Qed.

(** target_run+0x3cb4: a0 := (int)(s1 - 1); 1 <u s1 (s5 = 1) -> target_run+0x3c88, else s0 := 0 -> target_run+0x3cc0 *)
Lemma tr_TD_otail : forall (Q : machine_state -> Prop) (SPF cfg L k : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
  1 <= k <= 64 ->
  (1 < k -> evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 k) (Z_to_bv 64 (k - 1)) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD_OHEAD) fc None m (seg_rom psegs))) ->
  (k = 1 -> evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD2_STEP) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD_OTAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros KR K1 K2. unf.
  zstep. match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
  replace (k + -1) with (k - 1) by lia || idtac.
  zstep. destruct (Z.eq_dec k 1) as [E1|N1].
  - br_f Br. clear Br. zstep. subst k. cbn. replace (1 - 1) with 0 by lia || idtac. apply K2. reflexivity.
  - br_t Br. clear Br. apply K1. lia.
Qed.

(** target_run+0x3ccc: s0 := (int)(s0 + 1); s0 <> s3 (= 16) -> target_run+0x3cc0, else target_run+0x3cd4 *)
Lemma tr_TD2_tail : forall (Q : machine_state -> Prop) (SPF cfg L i : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
  0 <= i < 16 ->
  (i + 1 < 16 -> evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (i + 1)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD2_STEP) fc None m (seg_rom psegs))) ->
  (i + 1 = 16 -> evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 16) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 P_E0a) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD2_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros IR K1 K2. unf.
  zstep. match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
  zstep. destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - br_f Br. clear Br. rewrite E16. apply K2. exact E16.
  - br_t Br. clear Br. apply K1. lia.
Qed.

(* ===================================================================== *)
(** ** Handle lists in the two vocabularies (    local pure lemmas)      *)
(* ===================================================================== *)
Lemma set_nth_split {A} : forall (l : list A) i v, (i < length l)%nat -> set_nth i l v = firstn i l ++ v :: skipn (S i) l.
Proof. induction l as [|x l IH]; intros [|i] v H; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. Qed.

Lemma pws_hclear : forall c i, (i < length (mv_h c))%nat -> pws (set_h c (hclear_list (mv_h c) i)) = set_nth i (pws c) 0.
Proof.
  intros c i H. unfold pws, hclear_list. cbn [mv_h set_h]. rewrite (set_nth_split (map _ (mv_h c)) i 0) by (rewrite length_map; exact H).
  rewrite map_app, firstn_map. cbn [map app]. rewrite skipn_map. reflexivity.
Qed.

Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

Lemma pws_nthN : forall c i kd p n, 0 <= i -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> nthN (Z.to_N i) (pws c) 0 = p.
Proof.
  intros c i kd p n Hi NTH. rewrite nthN_nth, Z_nat_N by lia. unfold pws. apply nth_error_nth. rewrite nth_error_map, NTH. reflexivity.
Qed.

Section FrTd.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the arm_machP laws this segment uses (   ; 11-15: the fields of Hypothesis AMP, P_fr_td.v:44; r2 texts Tr2/ArmStmtP.v) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
        librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
        kill_stmtP librep hp P_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
        kill_stmtP librep hp P_INFLATE_END (zkill_inf z st) pv F i d.
  (** the R3 sites (statements above; files in                                 ) *)
  Hypothesis P_dsl_hclear_seg_r2 : P_dsl_hclear_seg_r2_stmt.
  Hypothesis minvK_reframe_r2 : minvK_reframe_r2_stmt librep hp.
  Hypothesis minv_reframe_clear_r2 : minv_reframe_clear_r2_stmt librep hp.

  #[local] Abbreviation KILL := (z_killD zkill_def zkill_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).

  (* ------------------------------------------------------------------ *)
  (** ** the two loop bodies' walks (11-15 P_tr_TD.v:96-192)            *)
  (* ------------------------------------------------------------------ *)
  (** target_run+0x3c94: a0 := kind(i); a0 <> s1 -> target_run+0x3ca8; else a0 := &V, a1 := i, jal dsl_hclear (ra = target_run+0x3ca8) *)
  Lemma tr_TD_istep : forall (Q : machine_state -> Prop) (SPF cfg L k i : Z) (v : vmc) (kd p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
    AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> SPF mod 16 = 0 -> 1 <= k <= 64 -> 0 <= i < 16 ->
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m -> nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) ->
    (* exit A: no match, nothing happens *)
    (kd <> k -> forall y10 : word,
       evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) y10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 712 + 24 * i)) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_TD_ITAIL) fc None m (seg_rom psegs))) ->
    (* exit B: match, a kind without destructor: slot cleared, back at target_run+0x3ca8 *)
    (kd = k -> k <> 3 -> k <> 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + 520) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + 712 + 24 * i, SPF + 712 + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg L (Z_to_bv 64 P_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 712 + 24 * i)) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_TD_ITAIL) fc None m' (seg_rom psegs))) ->
    (* exit C: match, K_DEF: at deflateEnd's entry, ra = target_run+0x3ca8 *)
    (kd = k -> k = 3 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + 520) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + 712 + 24 * i, SPF + 712 + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg L (Z_to_bv 64 P_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 712 + 24 * i)) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (* exit D: match, K_INF *)
    (kd = k -> k = 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + 520) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + 712 + 24 * i, SPF + 712 + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg L (Z_to_bv 64 P_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 712 + 24 * i)) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_INFLATE_END) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (SPF + 712 + 24 * i)) (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TD_ISTEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB SP16 KR IR V WF MI NTH KA KB KC KD. unf.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    pose proof V as V0.
    apply (proj1 (VAT_hsplit psegs m (SPF + 520) v HL)) in V. destruct V as (VLO & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (SPF + 520 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    replace (SPF + 520 + 192 + 24 * i) with (SPF + 712 + 24 * i) in VE by lia.
    remember (SPF + 712 + 24 * i) as hA eqn:EhA.
    (* lw kind(i) ; bne kind,k -> target_run+0x3ca8 *)
    zstep. rewrite (sx32_small kd) by lia. zstep.
    destruct (Z.eq_dec kd k) as [EK|NK].
    2:{ br_t Br. clear Br. subst hA. apply (KA NK). }
    br_f Br. clear Br. subst kd.
    (* addi a0 = &V ; mv a1 = i ; jal dsl_hclear *)
    zstep. zstep. zstep. clear VLO VH1 VE VH2 VHI.
    eapply (P_dsl_hclear_seg_r2 _ (SPF + 520) i v k p n m F fc); [exact V0| exact WF| lia| unfold VSIZE; lia| exact MI| lia| exact NTH| | | |].
    - intros E0. exfalso. lia.
    - intros _ N3 N4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ca8)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ca8))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      eapply (KB eq_refl N3 N4); [exact V'| replace (SPF + 712 + 24 * i) with (SPF + 520 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E3 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA. unfold P_HCLR_DEFLATE_END_r2, P_DEFLATE_END in *.
      eapply (KC eq_refl E3); [exact V'| replace (SPF + 712 + 24 * i) with (SPF + 520 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA. unfold P_HCLR_INFLATE_END_r2, P_INFLATE_END in *.
      eapply (KD eq_refl E4); [exact V'| replace (SPF + 712 + 24 * i) with (SPF + 520 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
  Qed.

  (** target_run+0x3cc0: a0 := &V, a1 := i, jal dsl_hclear (ra = target_run+0x3ccc), unconditionally *)
  Lemma tr_TD2_step : forall (Q : machine_state -> Prop) (SPF cfg L i : Z) (v : vmc) (kd p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
    AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> SPF mod 16 = 0 -> 0 <= i < 16 ->
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m -> nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) ->
    (kd = 0 -> forall y10 y11 y12 : word,
       evt psegs Q (MS (plregs SPF cfg L (Z_to_bv 64 P_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_TD2_TAIL) fc None m (seg_rom psegs))) ->
    (kd <> 0 -> kd <> 3 -> kd <> 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + 520) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + 712 + 24 * i, SPF + 712 + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg L (Z_to_bv 64 P_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_TD2_TAIL) fc None m' (seg_rom psegs))) ->
    (kd = 3 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + 520) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + 712 + 24 * i, SPF + 712 + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg L (Z_to_bv 64 P_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (kd = 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + 520) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + 712 + 24 * i, SPF + 712 + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg L (Z_to_bv 64 P_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_INFLATE_END) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg L x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TD2_STEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB SP16 IR V WF MI NTH KA KB KC KD. unf.
    (* addi a0 = &V ; mv a1 = i ; jal dsl_hclear *)
    zstep. zstep. zstep.
    eapply (P_dsl_hclear_seg_r2 _ (SPF + 520) i v kd p n m F fc); [exact V| exact WF| lia| unfold VSIZE; lia| exact MI| lia| exact NTH| | | |].
    - intros E0 y11 y12. replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ccc)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ccc))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      apply (KA E0).
    - intros N0 N3 N4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ccc)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ccc))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      eapply (KB N0 N3 N4); [exact V'| replace (SPF + 712 + 24 * i) with (SPF + 520 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E3 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. unfold P_HCLR_DEFLATE_END_r2, P_DEFLATE_END in *.
      eapply (KC E3); [exact V'| replace (SPF + 712 + 24 * i) with (SPF + 520 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. unfold P_HCLR_INFLATE_END_r2, P_INFLATE_END in *.
      eapply (KD E4); [exact V'| replace (SPF + 712 + 24 * i) with (SPF + 520 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** register-only loop control (11-15 P_fr_td.v:51-85)             *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_TD_head_proof : frag_TD_head_stmtP.
  Proof.
    unfold frag_TD_head_stmtP. intros. unfold lregsP, wz, P_VH_OFF.
    eapply (tr_TD_head _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) m FR fc). apply evt_done. reflexivity.
  Qed.

  Lemma frag_TD_ohead_proof : frag_TD_ohead_stmtP.
  Proof.
    unfold frag_TD_ohead_stmtP. intros. unfold lregsP, wz, P_VH_OFF.
    eapply (tr_TD_ohead _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) k m FR fc). apply evt_done. reflexivity.
  Qed.

  Lemma frag_TD_itail_proof : frag_TD_itail_stmtP.
  Proof.
    unfold frag_TD_itail_stmtP. intros F k i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc SP0 SPB IR.
    unfold lregsP, wz, P_VH_OFF, P_TR_FRAME in *.
    eapply (tr_TD_itail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) k i m FR fc); [exact SP0| exact SPB| exact IR| |].
    - intros LT. apply evt_done. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity.
    - intros E16. apply evt_done. assert (I15 : i = 15) by lia. subst i.
      replace (ac_sp F + 712 + 24 * (15 + 1)) with (ac_sp F + 1096) by lia. reflexivity.
  Qed.

  Lemma frag_TD_otail_proof : frag_TD_otail_stmtP.
  Proof.
    unfold frag_TD_otail_stmtP. intros F k m x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 FR fc KR.
    unfold lregsP, wz.
    eapply (tr_TD_otail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) k m FR fc); [exact KR| |].
    - intros LT. apply evt_done. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity.
    - intros E1. apply evt_done. subst k. reflexivity.
  Qed.

  Lemma frag_TD2_tail_proof : frag_TD2_tail_stmtP.
  Proof.
    unfold frag_TD2_tail_stmtP. intros F i m x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 FR fc IR.
    unfold lregsP, wz.
    eapply (tr_TD2_tail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) i m FR fc); [exact IR| |].
    - intros LT. apply evt_done. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity.
    - intros E16. apply evt_done. assert (I15 : i = 15) by lia. subst i. reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** handle lists in the two vocabularies (    local; 11-15 P_fr_td.v:90-104, 242-264) *)
  (* ------------------------------------------------------------------ *)
  Lemma hs_rel_nth_error : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  Lemma hs_rel_clear : forall hs cs i, hs_rel hp hs cs -> (i < length cs)%nat ->
    hs_rel hp (set_nth i hs h_empty) (hclear_list cs i).
  Proof.
    pose proof (proj2 (LR_HP_NONE 0) eq_refl) as H0.
    induction hs as [|e hs IH]; intros [|c cs] [|i] R Hi; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [_ R']. unfold hclear_list. cbn. split; [| exact R']. unfold h_rel, hzero. cbn. repeat split; try lia. exact H0.
    - destruct R as [R1 R']. unfold hclear_list in *. cbn. split; [exact R1|]. apply (IH cs i R'). lia.
  Qed.

  (** what slot i of V holds, and what the library representation says about it *)
  Lemma slot_facts : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_error _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth, Z_nat_N by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (LR_KINDS m d ps LA LBL _ LR IN) as (KD & KI & K0 & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the first loop's body (11-15 P_fr_td.v:266-391)                *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_TD1_body_proof : frag_TD1_body_stmtP zkill_def zkill_inf librep hp.
  Proof.
    unfold frag_TD1_body_stmtP. intros F K d st m s sv k i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc
      SP MI SPR DC DINV KR IR FRM.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof SP as ((A16 & CE & ALO & AAB & AB47 & INB & PKC) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM). pose proof (proj1 SP) as AOK.
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_VH_OFF, P_TD_ITAIL, P_TD2_TAIL in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    destruct (slot_facts F d c m (pws c) LA LBL i REL WF LR IR) as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold lregsP, plregs, wz in *.
    (* the model's head: handle_at is pure *)
    unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply implM_prefix.
    eapply (tr_TD_istep _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) k i c kd p n m FR fc); [lia| lia| exact A16| exact KR| exact IR| exact V| exact WFC| exact MEMI| exact NTH| | | |].
    - (* exit A: kind <> k, nothing happens *)
      intros NK y10. apply evt_done. rewrite (proj2 (Z.eqb_neq _ _) NK). apply implMD_ret. apply evt_done.
      exists x1, x5, x6, x7, y10, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presP_refl|]. split; [exact DINV|].
      unfold td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_neq _ _) NK). reflexivity.
    - (* exit B: kind = k without destructor: slot cleared *)
      intros EK N3 N4 m' y11 y12 y13 V' MU WM MI'. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      assert (NLP : lib_payload (h_p e0) = false).
      { destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try reflexivity; exfalso.
        - apply N3. rewrite <- EK. apply (proj2 KD). exists z, ds. reflexivity.
        - apply N4. rewrite <- EK. apply (proj2 KI). exists z, st0. reflexivity. }
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MINV' : MINV F (hclr (Z.to_N i) d) st m').
      { eapply (minv_reframe_clear_r2 LR_FRAME LR_CLEAR F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact NLP| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply hs_rel_clear; [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try discriminate NLP.
      all: apply implMD_ret; apply evt_done.
      all: exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ca8))), x5, x6, x7, (Z_to_bv 64 p), y11, y12, y13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [exact MINV'|].
      all: split; [eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]|].
      all: split; [eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]|].
      all: split; [apply dinv_clear_slot; exact DINV|].
      all: unfold td1_rel; subst e0; rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK); unfold hclear_rel; right; split; [rewrite <- EKD; lia| constructor; [reflexivity| apply incl_refl]].
    - (* exit C: K_DEF: deflateEnd by the destructor premise *)
      intros EK E3 m' y11 y12 y13 V' MU WM MI'. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      destruct (proj1 KD ltac:(unfold K_DEF; lia)) as (z & ds & EP). rewrite EP. rewrite EP in HPP.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MK : MemInvPKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH). eapply (minvK_reframe_r2 LR_FRAME F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply hs_rel_clear; [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      pose proof (AM_KILL_DEF F d (Z.to_N i) z ds p EP) as KS. unfold kill_stmtP in KS.
      eapply implMD_mono.
      { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact A16
                         | reflexivity| reflexivity| unfold P_TD_ITAIL; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2 & STK2 & DINV' & KF & WV2).
      unfold P_TD_ITAIL. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3ca8))) by lia.
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ca8))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split. { eapply spriv_presP_none; [| exact PR2| lia| lia].
               eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]. }
      split. { eapply presP_trans; [| apply presP_none_winF; exact PR2].
               eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]. }
      split; [exact DINV'|].
      unfold td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK). unfold hclear_rel. right. split; [rewrite <- EKD; lia| exact KF].
    - (* exit D: K_INF: inflateEnd *)
      intros EK E4 m' y11 y12 y13 V' MU WM MI'. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      destruct (proj1 KI ltac:(unfold K_INF; lia)) as (z & st0 & EP). rewrite EP. rewrite EP in HPP.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MK : MemInvPKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH). eapply (minvK_reframe_r2 LR_FRAME F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply hs_rel_clear; [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      pose proof (AM_KILL_INF F d (Z.to_N i) z st0 p EP) as KS. unfold kill_stmtP in KS.
      eapply implMD_mono.
      { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact A16
                         | reflexivity| reflexivity| unfold P_TD_ITAIL; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2 & STK2 & DINV' & KF & WV2).
      unfold P_TD_ITAIL. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3ca8))) by lia.
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ca8))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split. { eapply spriv_presP_none; [| exact PR2| lia| lia].
               eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]. }
      split. { eapply presP_trans; [| apply presP_none_winF; exact PR2].
               eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]. }
      split; [exact DINV'|].
      unfold td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK). unfold hclear_rel. right. split; [rewrite <- EKD; lia| exact KF].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the second loop's body (11-15 P_fr_td.v:392-516)               *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_TD2_body_proof : frag_TD2_body_stmtP zkill_def zkill_inf librep hp.
  Proof.
    unfold frag_TD2_body_stmtP. intros F K d st m s sv i x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 FR fc
      SP MI SPR DC DINV IR FRM.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof SP as ((A16 & CE & ALO & AAB & AB47 & INB & PKC) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM). pose proof (proj1 SP) as AOK.
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_VH_OFF, P_TD_ITAIL, P_TD2_TAIL in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    destruct (slot_facts F d c m (pws c) LA LBL i REL WF LR IR) as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold lregsP, plregs, wz in *.
    unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply implM_prefix.
    eapply (tr_TD2_step _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) i c kd p n m FR fc); [lia| lia| exact A16| exact IR| exact V| exact WFC| exact MEMI| exact NTH| | | |].
    - (* exit A: empty slot, nothing happens *)
      intros K00 y10 y11 y12. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) K00). apply implMD_ret. apply evt_done.
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ccc))), x5, x6, x7, y10, y11, y12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presP_refl|]. split; [exact DINV|].
      unfold hclear_rel. left. split; [| reflexivity].
      pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0 ltac:(subst e0; rewrite nthN_nth; apply nth_In; pose proof (vw_h_len _ WF); rewrite Z_nat_N by lia; lia)) as H00.
      apply H00. subst e0. rewrite <- EKD. exact K00.
    - (* exit B: a kind without destructor: slot cleared *)
      intros N0 N3 N4 m' y11 y12 y13 V' MU WM MI'. apply evt_done.
      rewrite (proj2 (Z.eqb_neq kd 0) N0). apply implMD_modify_bind. unfold z_killD.
      assert (NLP : lib_payload (h_p e0) = false).
      { destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try reflexivity; exfalso.
        - apply N3. apply (proj2 KD). exists z, ds. reflexivity.
        - apply N4. apply (proj2 KI). exists z, st0. reflexivity. }
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MINV' : MINV F (hclr (Z.to_N i) d) st m').
      { eapply (minv_reframe_clear_r2 LR_FRAME LR_CLEAR F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact NLP| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply hs_rel_clear; [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try discriminate NLP.
      all: apply implMD_ret; apply evt_done.
      all: exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ccc))), x5, x6, x7, (Z_to_bv 64 p), y11, y12, y13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [exact MINV'|].
      all: split; [eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]|].
      all: split; [eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]|].
      all: split; [apply dinv_clear_slot; exact DINV|].
      all: unfold hclear_rel; right; split; [subst e0; rewrite <- EKD; lia| constructor; [reflexivity| apply incl_refl]].
    - (* exit C: K_DEF: deflateEnd by the destructor premise *)
      intros E3 m' y11 y12 y13 V' MU WM MI'. apply evt_done.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      destruct (proj1 KD ltac:(unfold K_DEF; lia)) as (z & ds & EP). rewrite EP. rewrite EP in HPP.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MK : MemInvPKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH). eapply (minvK_reframe_r2 LR_FRAME F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply hs_rel_clear; [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      pose proof (AM_KILL_DEF F d (Z.to_N i) z ds p EP) as KS. unfold kill_stmtP in KS.
      eapply implMD_mono.
      { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact A16
                         | reflexivity| reflexivity| unfold P_TD2_TAIL; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2 & STK2 & DINV' & KF & WV2).
      unfold P_TD2_TAIL. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3ccc))) by lia.
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ccc))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split. { eapply spriv_presP_none; [| exact PR2| lia| lia].
               eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]. }
      split. { eapply presP_trans; [| apply presP_none_winF; exact PR2].
               eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]. }
      split; [exact DINV'|].
      unfold hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
    - (* exit D: K_INF: inflateEnd *)
      intros E4 m' y11 y12 y13 V' MU WM MI'. apply evt_done.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      destruct (proj1 KI ltac:(unfold K_INF; lia)) as (z & st0 & EP). rewrite EP. rewrite EP in HPP.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MK : MemInvPKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH). eapply (minvK_reframe_r2 LR_FRAME F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply hs_rel_clear; [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      pose proof (AM_KILL_INF F d (Z.to_N i) z st0 p EP) as KS. unfold kill_stmtP in KS.
      eapply implMD_mono.
      { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact A16
                         | reflexivity| reflexivity| unfold P_TD2_TAIL; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2 & STK2 & DINV' & KF & WV2).
      unfold P_TD2_TAIL. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3ccc))) by lia.
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3ccc))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split. { eapply spriv_presP_none; [| exact PR2| lia| lia].
               eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia]. }
      split. { eapply presP_trans; [| apply presP_none_winF; exact PR2].
               eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]. }
      split; [exact DINV'|].
      unfold hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
  Qed.

  (** ** the segment: the seven fixed statements of D17b/DP/Tr2/Seg/P_S08_TD *)
  Theorem P_S08_TD_segment :
    frag_TD_head_stmtP /\ frag_TD_ohead_stmtP /\ frag_TD1_body_stmtP zkill_def zkill_inf librep hp /\ frag_TD_itail_stmtP
    /\ frag_TD_otail_stmtP /\ frag_TD2_body_stmtP zkill_def zkill_inf librep hp /\ frag_TD2_tail_stmtP.
  Proof.
    split; [exact frag_TD_head_proof|]. split; [exact frag_TD_ohead_proof|]. split; [exact frag_TD1_body_proof|].
    split; [exact frag_TD_itail_proof|]. split; [exact frag_TD_otail_proof|]. split; [exact frag_TD2_body_proof|].
    exact frag_TD2_tail_proof.
  Qed.
End FrTd.
(* Print Assumptions P_S08_TD_segment: in the audit file P_S08_TD_assume.v (kept out of this file: the command alone takes ~2 s,    ) *)
