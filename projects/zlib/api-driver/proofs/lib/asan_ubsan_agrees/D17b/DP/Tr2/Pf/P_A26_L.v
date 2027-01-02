(*                       ARM 26 (OP_CHECKSUM), r2 PLAIN: the arm-local frame lemmas of the top lemma (split off P_A26_proof.v so
   they build before the        twins exist). Sources: 11-15 D17b/DP/Sp/P_cksumO.v out_band26 l.80-90 and presP_out26 l.99-117
   (retargeted to the r2 bands);     copies under the same names: rw_cells_nil17 (11-15 P_infO_lib.v l.111), implMD_bind_cps
   (11-15 P_arm_lib.v l.76). (presP_weakenO / rw_cells_presP_keepO: from the built twin              ,     ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the outgoing band [SP, SP + 80) as one cell again (11-15 out_band26, l.80-90; r2: 48 + four words) *)
(* ===================================================================== *)
Lemma out_band26 : forall (m : mem) (SP : Z) (jl : list byte) (w0 w1 w2 w3 : word),
  rw_cells psegs m SP [CB 48 jl] -> rw_cells psegs m (SP + 48) [C8 w0; C8 w1; C8 w2; C8 w3] ->
  exists scr, rw_cells psegs m SP [CB 80 scr].
Proof.
  intros m SP jl w0 w1 w2 w3 K R.
  assert (X : rw_cells psegs m SP ([CB 48 jl] ++ [C8 w0; C8 w1; C8 w2; C8 w3])).
  { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact K|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 48) with 48. exact R. }
  destruct (rw_cells_forget psegs m SP _ X) as (scr & Y). cbn [app cells_size csize Nat.add] in Y. exists scr. exact Y.
Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v l.111,    ) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** (11-15 D17b/DP/Sp/P_arm_lib.v l.76,    ) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** the op index is a 64-bit value *)
Lemma op26_range : 0 <= 26 < 2^64.
Proof. lia. Qed.

(** the op spill word as the 8 junk bytes pscratch hands back *)
Lemma hn_cb8 : forall (m : mem) (A : Z) (w : word), rw_cells psegs m A [C8 w] -> exists hn, rw_cells psegs m A [CB 8 hn].
Proof. intros m A w H. destruct (rw_cells_forget psegs m A _ H) as (hn & Y). exists hn. exact Y. Qed.

(* ===================================================================== *)
(** ** the arm's window (11-15 presP_out26, l.99-117; r2 winArmP)          *)
(* ===================================================================== *)
Section Win26.
Context {rc : runConstT}.

(** a munch inside [lo, SPF + 80) u [SPF + 264, SPF + 272) u [SPF + 280, SPF + 1224) keeps what a [presP F (winArmP F)] protects *)
Lemma presP_out26 : forall F st LA LBL m m' W,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F + 80) \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 272)
                            \/ (ac_sp F + 280 <= fst iv /\ snd iv <= ac_sp F + 1224)) W ->
  presP F (winArmP F) m m'.
Proof.
  intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F + 80 <= x < ac_sp F + 264) \/ (ac_sp F + 272 <= x < ac_sp F + 280)
                           \/ ac_sp F + 1224 <= x) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. lia. }
  unfold pclient, winArmP, plib_w, GLOBALS_TOP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF, PRELRO_LO, PRELRO_HI,
    PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. lia.
  - unfold ralloc_static in NU. apply OUT. lia.
Qed.

(** V's window is inside the arm's *)
Lemma winVP_arm : forall F a, winVP F a -> winArmP F a.
Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.

End Win26.
