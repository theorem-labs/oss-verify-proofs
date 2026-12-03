(*           (               ),             the small helpers of the r2 arm-4 top lemma (P_A04_proof.v), each an 11-15 lemma
   restated over the r2 vocabulary (            small pure lemmas with no built r2 twin, proved here; source named at each),
   plus four new ones (pconsts_cfg4, boundedD_facts4, presP_zstrm4, f-free locals split). No hypothesis in this file.
   Built against       (RULING    ). Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_fr_lib PA_minv PA_lib PA_model PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require note_msg_siteO_r2.   (* nm_lineP_r2, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_def_site_stmtO_r2.   (* hnWinO_r2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the byte reader and the bounded u16 (model side)                    *)
(* ===================================================================== *)
(** the head's operand byte is the model's u8 (11-15 P_dparams.v:93 obyte_u8_4) *)
Lemma obyte_u8_4 : forall (v : vmc) (P : list byte), obyte (mv_frame_end v) P (mv_pc v) = (u8_val v P, u8_pc v).
Proof. intros v P. unfold obyte, u8_val, u8_pc. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.

(** hn | DEF_USED stays a u64 (11-15 P_dparams.v:101 lor256_u64_4) *)
Lemma lor256_u64_4 : forall h, 0 <= h < 2^64 -> 0 <= Z.lor h 256 < 2^64.
Proof.
  intros h Hh. assert (N0 : 0 <= Z.lor h 256) by (apply Z.lor_nonneg; lia). split; [exact N0|].
  assert (P0 : 0 < Z.lor h 256).
  { destruct (Z.eq_dec (Z.lor h 256) 0) as [E|NE]; [| lia]. exfalso. apply Z.lor_eq_0_iff in E. lia. }
  apply (proj2 (Z.log2_lt_pow2 (Z.lor h 256) 64 P0)).
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
  - destruct (Z.eq_dec h 0) as [->|NH]; [cbn; lia|]. apply (proj1 (Z.log2_lt_pow2 h 64 ltac:(lia))). lia.
  - cbn. lia.
Qed.

(** the machine's u16 value / pc (11-15 D17b/DP/Sp/PA_mut.v:56-57, over      's P_u16_u64.u16_fun) *)
Definition u16_val (v : vmc) (payload : list byte) : Z := fst (u16_fun (mv_frame_end v) payload (mv_pc v)).
Definition u16_pc (v : vmc) (payload : list byte) : Z := snd (u16_fun (mv_frame_end v) payload (mv_pc v)).

(** (11-15 PA_mut.v:135 u16_two_u8) *)
Lemma u16_two_u8 : forall c P,
  u16_val c P = u8_val c P + 256 * u8_val (set_pc c (u8_pc c)) P /\ u16_pc c P = u8_pc (set_pc c (u8_pc c)).
Proof.
  intros c P. unfold u16_val, u16_pc, u16_fun. rewrite !(u8_val_obyte _ P), !(u8_pc_obyte _ P). vmcbn.
  destruct (obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
  destruct (obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
Qed.

Section U16Sim.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Abbreviation REL := (vm_rel hp PAY CFG).
  (** (11-15 PA_mut.v:143 u16_sim) *)
  Lemma u16_sim : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u16D d) = u16_val c (to_bytes (d_prog d)) /\ REL (snd (u16D d)) (set_pc c (u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (u16D d)) /\ dkeep d (snd (u16D d)).
  Proof.
    intros d c R WF. unfold u16D.
    pose proof (u8_sim hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1). destruct (u8D d) as [a d1]. cbn [fst snd] in *.
    pose proof (u8_sim hp PAY CFG d1 _ R1 W1) as (A2 & R2 & W2 & K2). destruct (u8D d1) as [b d2]. cbn [fst snd] in *.
    pose proof (u16_two_u8 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|]. split; [| split; [exact W2| eapply dkeep_trans; [exact K1| exact K2]]].
    rewrite EP. replace (set_pc c (u8_pc (set_pc c (u8_pc c)))) with (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) by reflexivity.
    exact R2.
  Qed.

  (** the model's bounded draw at cap 16384 is the machine's u16 mod 16385 (11-15 P_dparams.v:217 bounded_sim4) *)
  Lemma bounded_sim4 : forall (d : DS) c, REL d c -> vm_wf d ->
    Z.of_N (fst (boundedD 16384%N d)) = u16_val c (to_bytes (d_prog d)) mod 16385
    /\ REL (snd (boundedD 16384%N d)) (set_pc c (u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (boundedD 16384%N d)) /\ dkeep d (snd (boundedD 16384%N d)).
  Proof.
    intros d c R WF. unfold boundedD.
    pose proof (u16_sim d c R WF) as (A & R1 & W1 & K1). destruct (u16D d) as [x d1]. cbn [fst snd] in *. subst x.
    pose proof (vw_cur _ WF) as CUR. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [B _]. fold (u16_val c (to_bytes (d_prog d))) in B.
    split; [| split; [exact R1| split; [exact W1| exact K1]]].
    rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
  Qed.
End U16Sim.

(** NEW (in place of 11-15 boundedD_prstep4 + prstep_mf / prstep_dinv): the bounded draw is two u8 draws *)
Lemma boundedD_facts4 : forall cap (d : DS), d_pc d <= d_fe d ->
  mf 0 d (snd (boundedD cap d)) /\ (dinv d -> dinv (snd (boundedD cap d))).
Proof.
  intros cap d PC. unfold boundedD, u16D.
  pose proof (u8D_prstep d) as A. destruct (u8D d) as [a d1] eqn:E1. cbn [snd] in A.
  pose proof (prstep_mf _ _ A PC) as M1.
  assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
  pose proof (u8D_prstep d1) as B. destruct (u8D d1) as [b d2] eqn:E2. cbn [snd] in B |- *.
  pose proof (prstep_mf _ _ B PC1) as M2.
  split.
  - replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M1| exact M2| lia| lia].
  - intros D. exact (prstep_dinv _ _ B PC1 (prstep_dinv _ _ A PC D)).
Qed.

(* ===================================================================== *)
(** ** the note's line, note_msg's line                                    *)
(* ===================================================================== *)
(** dsl.c "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n" (11-15 P_dparams.v:234-257) *)
Definition params_line4 (lvl st rc pend bits : Z) : list Z :=
  s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
  ++ s" bits=" ++ sdecZ bits ++ nl.

Lemma zline_def_params4 : forall lvl st rc pend bits,
  -2^31 <= lvl < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  renders ZF_def_params_lvl [PA_i lvl; PA_i st; PA_i rc; PA_u pend; PA_i bits] (params_line4 lvl st rc pend bits).
Proof. intros. unfold params_line4, nl. pp_zline. Qed.

Lemma params_line4_len : forall lvl st rc pend bits, 1 <= zlength (params_line4 lvl st rc pend bits) <= 239.
Proof.
  intros. unfold params_line4, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length lvl) as L1. pose proof (sdecZ_length st) as L2. pose proof (sdecZ_length rc) as L3.
  pose proof (udecZ_length pend) as L4. pose proof (sdecZ_length bits) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ lvl). generalize dependent (sdecZ st). generalize dependent (sdecZ rc).
  generalize dependent (udecZ pend). generalize dependent (sdecZ bits). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma params_line4_bytes : forall lvl st rc pend bits, Forall (fun ch => 0 <= ch < 256) (params_line4 lvl st rc pend bits).
Proof.
  intros. unfold params_line4, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** note_msg's line is at most one clipped line (11-15 P_dparams.v:260 nm_line_len4, over note_msg_siteO_r2.nm_lineP_r2) *)
Lemma nm_line_len4 : forall z, zlength (note_msg_siteO_r2.nm_lineP_r2 z) <= 239.
Proof.
  intros z. unfold note_msg_siteO_r2.nm_lineP_r2. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.

(* ===================================================================== *)
(** ** the frame's constant band, numbers                                  *)
(* ===================================================================== *)
(** NEW (the r2 arm reloads s6 from band word 16, target_run+0x2c2c): the band's cfg word at SPF + 208 (11-15 P_dparams.v:268
    pconsts_prime4's method) *)
Lemma pconsts_cfg4 : forall (m : mem) SPF k af rp, PCONSTS m SPF k af rp ->
  rw_cells psegs m (SPF + 208) [C8 (Z_to_bv 64 (pk_cfg k))].
Proof.
  intros m SPF k af rp [PC _]. unfold P_BAND_OFF, const_cells in PC.
  match type of PC with rw_cells _ _ _ ?l =>
    pose proof (proj1 (rw_cells_app psegs m (SPF + 80) (firstn 16 l) (skipn 16 l)) PC) as [_ X]
  end.
  cbn [firstn skipn cells_size csize Nat.add] in X. change (Z.of_nat 128) with 128 in X.
  pose proof (proj1 (rw_cells_app psegs m (SPF + 80 + 128) [_] _) X) as [Y _].
  replace (SPF + 208) with (SPF + 80 + 128) by lia. exact Y.
Qed.

(** (11-15 P_infO_lib.v mod64_mod32_gdO; P_dquery.v:88 / :97 sx32_u32_low11 / sx32_i32_low11; :106 pend_cells11; :116 rc_ok11) *)
Lemma mod64_mod32_gd4 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

Lemma sx32_u32_low4 : forall p, 0 <= p < 2^32 -> bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p.
Proof.
  intros p Hp. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia.
Qed.

Lemma sx32_i32_low4 : forall b, -2^31 <= b < 2^31 -> bv_unsigned (sx32 (Z_to_bv 64 b)) mod 2^32 = b mod 2^32.
Proof.
  intros b Hb. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *. Z.div_mod_to_equations. nia.
Qed.

Lemma pend_cells4 : forall ds rcv p b, DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

Lemma rc_ok4 : forall r, (if r =? 0 then 0 else 1) = rc_okZ r.
Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

(* ===================================================================== *)
(** ** monad steps                                                         *)
(* ===================================================================== *)
(** (11-15 P_arm_lib.v implMD_bind_cps; P_infO_lib.v implMD_ret_bind17; P_dquery.v:127 implMD_hd_get11) *)
Lemma implMD_bind_cps4 : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

Lemma implMD_ret_bind4 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.

Lemma implMD_hd_get4 : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms -> implM psegs (bindD (ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

(* ===================================================================== *)
(** ** cells                                                               *)
(* ===================================================================== *)
(** (11-15 P_infO_lib.v rw_cells_nil17, rw_cells_C8_eqO, zjunk4_rangeO, junk4_le4O; P_dquery.v:143 / :147 rw_cat11 / rw_band11) *)
Lemma rw_cells_nil4 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Lemma rw_cells_C8_eq4 : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Lemma zjunk4_range4 : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.

Lemma junk4_le4 : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
Proof.
  intros bs L. unfold le4. pose proof (zjunk4_range4 bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.

Lemma rw_cat4 : forall m A A2 cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (rw_cells_app psegs m A cs1 cs2)). split; assumption. Qed.

Lemma rw_band4 : forall m A cs N, rw_cells psegs m A cs -> cells_size cs = N -> exists bs, rw_cells psegs m A [CB N bs].
Proof.
  intros m A cs N R E.
  assert (R' : rw_cells psegs m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegs m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

(** NEW: the 56-byte locals band [SPF+1168, SPF+1224) as pend (u32) | 48 bytes | bits (u32) *)
Lemma locals_split4 : forall m A (loc : list byte), rw_cells psegs m A [CB 56 loc] ->
  exists (j0 j3 : word) (mid : list byte), rw_cells psegs m A [C4 j0] /\ rw_cells psegs m (A + 4) [CB 48 mid]
    /\ rw_cells psegs m (A + 52) [C4 j3].
Proof.
  intros m A loc R.
  pose proof (rw_cells_split_CB psegs m A [] 56 loc [] [4; 48; 4]%nat R ltac:(reflexivity)) as S. cbn [mk_CB_cells app] in S.
  lazymatch type of S with rw_cells _ _ _ (CB 4 ?a :: CB 48 ?b :: CB 4 ?cc :: _) =>
    set (x0 := a) in S; set (x1 := b) in S; set (x2 := cc) in S end.
  assert (L0 : length x0 = 4%nat) by (destruct S as [[W _] _]; cbn in W; tauto).
  assert (L2 : length x2 = 4%nat) by (destruct S as [[W _] _]; cbn in W; tauto).
  assert (S' : rw_cells psegs m A [C4 (Z_to_bv 64 (zjunk x0)); CB 48 x1; C4 (Z_to_bv 64 (zjunk x2))]).
  { eapply rw_cells_recast; [exact S| cbn; repeat split; try exact I; destruct S as [[W _] _]; cbn in W; tauto| | reflexivity].
    cbn [cells_bytes cbytes app]. rewrite (junk4_le4 x0 L0), (junk4_le4 x2 L2). rewrite !app_nil_r. reflexivity. }
  pose proof (proj1 (rw_cells_app psegs m A [_] _) S') as [Y0 Yr]. cbn [cells_size csize Nat.add] in Yr. change (Z.of_nat 4) with 4 in Yr.
  pose proof (proj1 (rw_cells_app psegs m (A + 4) [_] _) Yr) as [Y1 Y2]. cbn [cells_size csize Nat.add] in Y2. change (Z.of_nat 48) with 48 in Y2.
  replace (A + 4 + 48) with (A + 52) in Y2 by lia.
  exists (Z_to_bv 64 (zjunk x0)), (Z_to_bv 64 (zjunk x2)), x1. split; [exact Y0| split; [exact Y1| exact Y2]].
Qed.

(* ===================================================================== *)
(** ** windows and frames                                                  *)
(* ===================================================================== *)
(** the windows: want_def's at hn = SPF + 280, and V, lie in winArmP (11-15 P_dquery.v:155 / :157, r2 offsets) *)
Lemma hn280_arm : forall F a, hnWinO_r2 F (ac_sp F + 280) a -> winArmP F a.
Proof. intros F a [H|[_ H]]; unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia. Qed.
Lemma winVP_arm : forall F a, winVP F a -> winArmP F a.
Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.

(** an element of two halves of a NoDup list (11-15 PA_supd.nodup_app_both, restated) *)
Lemma nodup_app_both4 : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|]. inversion ND as [|y' l' NI ND']; subst.
  destruct H1 as [<-|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND' H1 H2)].
Qed.

Section Frames.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** presP for the whole arm window from stores below SPF, in winArmP's three bands, or in the scratch tail
      (11-15 P_dquery.v:285 presP_armA, the r2 bands [SPF, +80), [SPF+264, +272), [SPF+280, +1224)) *)
  Lemma presP_armA4 : forall F st LA LBL m m' W S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F <= fst iv /\ snd iv <= ac_sp F + 80)
                              \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 272)
                              \/ (ac_sp F + 280 <= fst iv /\ snd iv <= ac_sp F + 1224) \/ In iv S) W ->
    scr_ivs LA S -> presP F (winArmP F) m m'.
  Proof.
    intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F <= x < ac_sp F + 80) /\ ~ (ac_sp F + 264 <= x < ac_sp F + 272)
                                             /\ ~ (ac_sp F + 280 <= x < ac_sp F + 1224)))
                            -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|[F1|[F1|F1]]]]; try lia. pose proof (H4 _ F1). cbn in *. lia. }
    unfold pclient, winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [right; split; [lia| split; [intros X; apply H2; left; exact X| split; intros X; apply H2; right; [left| right]; exact X]]|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT; [lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); lia.
    - unfold ralloc_static in NU. apply OUT; [lia|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
  Qed.

  (** NEW: stores inside a NON-SCRATCH arena block (a library stream's z_stream) keep presP for any window: the caller's blocks,
      the frame and the image data are apart from it (11-15 got this inside PA_refileOG.refile_def_outG and minvc_cur4O) *)
  Lemma presP_zstrm4 : forall F st LA LBL m m' (Wn : Z -> Prop) (b : block) l h,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> In b (lib_arena LA) ->
    blk_addr b <= l -> h <= blk_addr b + blk_size b ->
    munch [(l, h)] m m' -> wmono psegs m m' -> presP F Wn m m'.
  Proof.
    intros F st LA LBL m m' Wn b l h HP AOK Hb L H MU WM a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & R5).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - lia.
    - destruct HC as (b0 & Hb0 & Hr0). assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb0).
      destruct (bptr_eq_dec (blk_id b) (blk_id b0)) as [E|NE].
      + pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
        pose proof (nodup_map_inj blk_id _ b b0 ND HbL Hb0L E) as <-.
        rewrite map_app in ND. exfalso. apply (nodup_app_both4 _ _ (blk_id b) ND (in_map _ _ _ Hb0)).
        rewrite map_app. apply in_or_app. left. apply in_map. apply In_lib_arena. exact Hb.
      + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HbL Hb0L NE). lia.
    - unfold ralloc_static in NU. lia.
  Qed.

  (** the invariant's re-frame over stores up to SPF + 1224 (the locals band):       's PA_fr_lib.minvc_step with that bound,
      the same proof (11-15 P_dquery.v:169 minvc_step1240, the r2 locals end 1224) *)
  Lemma minvc_step1224 : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                            (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc),
    pactx_ok F -> MemInvPc librep hp F d st m c -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1224) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvPc librep hp F d' st m' c'.
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' AOK MC BAND' MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHV. apply (AMU_vm m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (AMU_frame m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** re-packaging after a fragment that touched V / the stack only but CHANGED the handle table, the representation of the new
      D-state supplied at the OLD memory (11-15 D17b/DP/Sp/A_sitesHP.v:126 minvc_reframe_h; the frame law as a premise) *)
  Lemma minvc_reframe_h4 : forall (LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    librep m d' (pws c') LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    pactx_ok F -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvPc librep hp F d' st m' c'.
  Proof.
    intros LR_FRAME F d d' st m m' W c c' LA LBL errv V REL WF CH SCR HP LR' AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
           AOK BAND' MU WM WB MI' ST' V' REL' WF' EAR EA ET EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { apply (LR_FRAME m m' d' (pws c') LA LBL LR'); [| unfold arena_blocks_of; rewrite EA; exact (arena_chain_blocks_of _ _ _ _ CH)].
             intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.
End Frames.

(* ===================================================================== *)
(** ** the D-state after hstore / a note                                   *)
(* ===================================================================== *)
(** (11-15 D17b/DslSpec/ArmGrowP.v:38 hstore_dinv, :48 hstore_mf0; A_sitesHP.v d_h_sd_h, nthN_set_nthN_same; P_infO_lib.v
    vnote_d_pcfeO) *)
Lemma hstore_dinv4 : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf04 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma d_h_sd_h4 : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros d h. destruct d; reflexivity. Qed.
Lemma nthN_set_nthN_same4 : forall {A} (l : list A) i (a d0 : A), (N.to_nat i < length l)%nat -> nthN i (set_nthN i l a) d0 = a.
Proof. intros A l i a d0 Hi. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact Hi. Qed.
Lemma vnote_d_pcfe4 : forall fold l (d : DS), d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d
  /\ d_out_bytes (vnote_d fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
