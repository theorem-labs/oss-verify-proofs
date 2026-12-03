(*                          (                      ,                     ): D17b/DP/Tr2/Sp/SerKindsBaseP.v = the SHARED Tr2 retarget
   header of the r2 PLAIN serializer kind theorems (the arm_machP fields am_ser_raw / am_ser_zbuf / am_ser_inf / am_ser_def):
   kinds 1 / 2 (this seat, Tr2/Sp/P_serrawT.v), K_INF (         , Tr2/Sp/P_serinf.v), K_DEF (         , Tr2/Sp/P_serdef.v).
   THE FORM (agreed with               for the DU twin): each theorem is GENERIC in librep / hp (       R7) and its type is
   Tr2/ArmStmtP.ser_stmtP librep hp K_<kind> <streamf>, with streamf = ser_bytes_streamf (kinds 1 / 2),
   ser_inf_streamf ZArmsModel.ZSI, ser_def_streamf ZArmsModel.ZSD (ZSD / ZSI = D17b/DslSpec/ZSerPub's ser_def_pub /
   ser_inf_pub, the fa6ddf48 public-only serializer,          's adopted model). Section of each glue file:
     Context {rc : runConstT}. Variable librep hp.
     Hypothesis LR_FRAME : LR_FRAME_law librep.  Hypothesis LR_VM : LR_VM_law librep.   (note_siteG_r2's shapes = the
       arm_machP fields lr_frame / lr_vm word for word)
     kinds 1 / 2: Hypothesis LR_BYTES : LR_BYTES_law librep (= the field lr_bytes word for word, below);
     K_INF / K_DEF: the zlib contracts as Section hypotheses (    ; the build's Tr2/Sp Zd / Zi statement records or the
       published R3 sites, e.g. deflatePending_siteO_r2 / deflateBound_siteO_r2), plus the stream-rep link at the slot word
       as an     librep fact (                    <Theme>_r2.v).
   Shared pieces below (r2 frame: S at SPF + P_S_OFF = SPF + 280, 20 written bytes; dsl_serialize's frame 48 bytes below sp,
   the walks' footprint stated as (sp - 64, sp)): presP_ser, pconsts_any_frame, to_bytes_unsigned_pr. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Export note_siteG_r2.   (* LAST: LR_FRAME_law, LR_VM_law *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the arm_machP field lr_bytes (Tr2/ArmStmtP l.383) as a shape over any representation [P] *)
Definition LR_BYTES_law (P : mem -> DS -> list Z -> list block -> list block -> Prop) : Prop :=
  forall m d ps LA LBL i o bs, P m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.

(** (A26.to_bytes_unsigned, restated; 11-15 D17b/DP/Sp/P_serrawT.v:51) *)
Lemma to_bytes_unsigned_pr : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.

(** the constant band rides across a footprint that avoids its two words (r2 band A [SPF+80, +264), the prime @272) *)
Lemma pconsts_any_frame : forall F m m' W,
  PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BAND_OFF) 184 -> disjoint_from W (ac_sp F + P_PRIME_OFF) 8 -> PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & PCa & PCb) MU WM D1 D2. exists af, rp. split.
  - eapply rw_cells_transport; [exact PCa| exact MU| exact WM| rewrite const_cells_size; exact D1].
  - eapply rw_cells_transport; [exact PCb| exact MU| exact WM| exact D2].
Qed.

(** dsl_serialize's footprint (below sp; the 20 written bytes of S) preserves the caller's memory outside V and S
    (11-15 D17b/DP/Sp/P_serrawT.v:80, over the r2 frame) *)
Lemma presP_ser {rc : runConstT} : forall F st L m m',
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F ->
  munch [(ac_sp F - 64, ac_sp F); (ac_sp F + P_S_OFF, ac_sp F + P_S_OFF + 20)] m m' -> wmono psegs m m' ->
  presP F (winVSP F) m m'.
Proof.
  intros F st L m m' HP AOK MU WM a Ha HC. pose proof ATOP_lo as AL.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn [outside].
  destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winVSP, winVP, P_V_OFF, P_S_OFF in *.
  - refine (conj _ (conj _ I)); lia.
  - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
    refine (conj _ (conj _ I)); lia.
  - unfold GLOBALS_TOP in HC. refine (conj _ (conj _ I)); lia.
Qed.
