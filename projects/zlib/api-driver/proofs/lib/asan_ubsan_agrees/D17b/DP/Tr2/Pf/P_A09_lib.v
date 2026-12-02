(*                       arm 9's own model helpers on r2,                                              (the note's line and
   its rendering, rc_ok9, bits18_9), plus small pure 11-15 helpers proved locally UNDER THEIR 11-15 NAMES (           ,    ;
   their modules are image-dependent and not built for r2): P_dquery.v l.88-103 (sx32_u32_low11, sx32_i32_low11), l.106-113
   (pend_cells11), l.157 (winVP_arm11, over the r2 Tr2 windows), P_infO_lib.v l.111-116 (rw_cells_nil17), l.139 (li17).
   dprime_line9_len (needs PA_model.sdecZ_length) and q9_u8 (needs P_aflag.u8_val) wait for       's Tr2/Sp twins. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A9_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_model.   (*         sdecZ_length, udecZ_length *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** the note's line: dsl.c fa6ddf48 l.1081-1082 "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d\n" (P_dprimeO_lib.v) *)
Definition dprime_line9 (bits value rc pend pbits : Z) : list Z :=
  s"def_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
  ++ s" pbits=" ++ sdecZ pbits ++ nl.

Lemma dprime_line9_renders : forall bits value rc pend pbits,
  -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
  renders ZF_def_prime_bits [PA_i bits; PA_i value; PA_i rc; PA_u pend; PA_i pbits] (dprime_line9 bits value rc pend pbits).
Proof. intros. unfold dprime_line9, nl. apply A9_zlines.zline_def_prime; assumption. Qed.

Lemma dprime_line9_len : forall bits value rc pend pbits, 1 <= zlength (dprime_line9 bits value rc pend pbits) <= 239.
Proof.
  intros. unfold dprime_line9, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length bits) as L1. pose proof (PA_model.sdecZ_length value) as L2. pose proof (PA_model.sdecZ_length rc) as L3.
  pose proof (PA_model.udecZ_length pend) as L4. pose proof (PA_model.sdecZ_length pbits) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ bits). generalize dependent (sdecZ value). generalize dependent (sdecZ rc).
  generalize dependent (udecZ pend). generalize dependent (sdecZ pbits). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

(** (x mod 2^64) mod 2^32 = x mod 2^32 (11-15 P_infO_lib.mod64_mod32_gdO, restated for li17) *)
Lemma mod64_mod32_gdO : forall x, x mod 2^64 mod 2^32 = x mod 2^32.
Proof. intros x. apply Z.mod_mod_divide. exists (2^32). reflexivity. Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].

Lemma dprime_line9_bytes : forall bits value rc pend pbits, Forall (fun ch => 0 <= ch < 256) (dprime_line9 bits value rc pend pbits).
Proof.
  intros. unfold dprime_line9, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the exit's s11 = (rc != 0) is the model's rc_okZ (P_dprimeO_lib.rc_ok9) *)
Lemma rc_ok9 : forall r, (if r =? 0 then 0 else 1) = rc_okZ r.
Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

(** the model's bits: Z.of_N (choice 18) of a byte is the byte mod 18 (P_dprimeO_lib.bits18_9) *)
Lemma bits18_9 : forall b, 0 <= b < 256 -> b mod 18 = Z.of_N (Z.to_N b mod 18).
Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

(** ** small pure helpers, 11-15 names (   ) *)
Lemma sx32_u32_low11 : forall p, 0 <= p < 2^32 -> bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p.
Proof.
  intros p Hp. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia.
Qed.

Lemma sx32_i32_low11 : forall b, -2^31 <= b < 2^31 -> bv_unsigned (sx32 (Z_to_bv 64 b)) mod 2^32 = b mod 2^32.
Proof.
  intros b Hb. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *. Z.div_mod_to_equations. nia.
Qed.

Lemma pend_cells11 : forall ds rcv p b, DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** a C8 cell as its eight bytes (P_dquery.v l.136-140,    ) *)
Lemma rw_cells_C8_CB11 : forall m A w, rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (le8 w)].
Proof.
  intros m A w H. pose proof (rw_cells_merge psegs m A [] [C8 w] [] H) as X. cbn [cells_size csize cells_bytes cbytes app Nat.add] in X.
  rewrite app_nil_r in X. exact X.
Qed.

(** cell-list joins and the band recast (P_dquery.v l.143-152,    ) *)
Lemma rw_cat11 : forall m A A2 cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (rw_cells_app psegs m A cs1 cs2)). split; assumption. Qed.

Lemma rw_band11 : forall m A cs N, rw_cells psegs m A cs -> cells_size cs = N -> exists bs, rw_cells psegs m A [CB N bs].
Proof.
  intros m A cs N R E.
  assert (R' : rw_cells psegs m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegs m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

(** V's window is inside the arm's window (P_dquery.winVP_arm11, over Tr2's winVP / winArmP) *)
Lemma winVP_arm11 : forall F a, winVP F a -> winArmP F a.
Proof. intros F a H. unfold winVP, winArmP in *. right; right. unfold P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.
