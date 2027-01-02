(*                      (api r2          PLAIN, pin                     , lps         ): segment P_A21 = ARM 21 (inf_query) of
   target_run, the proof of                's P_A21_stmt (=                          21).                 11-15 proof
   D17b/DP/Sp/P_queryO.v (query_O, l.211-654, w2 source) with the r2 code changes:
   - the r2 op (RULING R4,                            ): want_inf; NULL -> SKIP; inflateMark; note "inf_query mark=%ld\n";
     DSL_LIBERR iff mark = -65536. No flag read, no CodesUsed / SyncPoint / Validate / Undermine, no slot re-filed;
   - the machine: src/P_A21_walk.v (q21_s0 .. q21_s3), the op spill at SPF+264 BEFORE want_inf, V = SPF + 520;
   - the shared pieces are the published sites (        R3,    ,    ): want_inf_site_stmtO_r2 (         ), inflateMark_siteO_r2
     (this seat), note_siteG_r2 (      ), acct_tailK_r2's og_t26c0_r2 / tail_rc2_r2 / og_t3788b_r2 / tail_generic_r2 /
     acct_from_tailK_r2 (      ), ArmBud_r2.arm_stmtPxB_of0 (         , proved), the built          Tr2/Pf/P_fr_lib
     (minv_reframe, presP_trans, presP_mono, arena_chain_blocks_of).
   Small pure lemmas restated here under their 11-15 names (          ), only where       has no built twin: implMD_bind_cps
   (P_arm_lib.v:76; Tr2/Sp/P_arm_lib not built), rw_cells_nil17 (P_infO_lib.v:111). r1 (this revision): the other     copies
   of r0 (853fe8ca) are replaced by the built twins, used qualified: Tr2/Sp/PA_fr_lib.implM_prefix', Tr2/Sp/PA_hnO.
   rw_cells_presP_keepO, Tr2/Sp/PA_model.{sdecZ_length, vnote_d_mf, vnote_d_dinv} (note_siteG_r2 f71c4441's vnote_d_r2 is a
   notation for PA_model.vnote_d). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_model PA_hnO PA_fr_lib.   (*     twins, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op21_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 note_siteG_r2 want_inf_site_stmtO_r2 inflateMark_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A21.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** PART 1: the machine pieces of arm 21 on the r2 plain pin (from src/P_A21_walk.v; listing in its header,
       repeated here:                                                                                          *)
(*   +0xcac sd s3,264(sp) ; add a0,sp,520 ; li a1,0 ; jal want_inf                          (q21_s0)
     +0xcbc bnez a0,+0xcc4 ; [+0xcc0 j +0x2470] ; +0xcc4 jal inflateMark                   (q21_s1)
     +0xcc8 mv s0,a0 ; auipc+add a1 = fmt ; add a0,sp,520 ; mv a2,s0 ; jal dsl_note         (q21_s2)
     +0xce0 lui a0,        ; xor a0,s0,a0 ; seqz s11,a0 ; j +0x3960                         (q21_s3)
     then       's og_t3788b_r2 (+0x3960) / og_t26c0_r2 (+0x2470) and the accounting tail. *)
Definition P_Q_ENTRY : Z := (addr! (AddrP.f_target_run + 0xcac)).       (** = P_ARM_ENTRY 21 *)
Definition P_Q_RET_WI : Z := (addr! (AddrP.f_target_run + 0xcbc)).      (** ra of the jal want_inf *)
Definition P_Q_CALL_MARK : Z := (addr! (AddrP.f_target_run + 0xcc4)).   (** the jal inflateMark *)
Definition P_Q_RET_MARK : Z := (addr! (AddrP.f_target_run + 0xcc8)).    (** ra of the jal inflateMark *)
Definition P_Q_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0xce0)).    (** ra of the jal dsl_note *)
Definition P_T3960 : Z := (addr! (AddrP.f_target_run + 0x3960)).        (** s8 / s5 / s4 / s3 again, then P_ACCT *)
Definition P_T2470 : Z := (addr! (AddrP.f_target_run + 0x2470)).        (** the SKIP block: rc 2 into V, then P_CNT_SKIP *)
Definition P_Q_WANT_INF : Z := AddrP.f_want_inf.
Definition P_Q_MARK : Z := AddrP.f_inflateMark.
Definition P_Q_NOTE : Z := AddrP.f_dsl_note.
Definition P_FMT_INF_QUERY : Z := AddrP.a_target_run_19.   (** "inf_query mark=%ld\n" (read off the pin) *)


Lemma P_Q_ENTRY_arm : P_Q_ENTRY = P_ARM_ENTRY 21.
Proof. vm_compute. reflexivity. Qed.

(** +0xcac: the op spill, then want_inf(V, NULL) *)
Lemma q21_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 x19] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_Q_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_Q_WANT_INF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_Q_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold P_Q_ENTRY, P_Q_RET_WI, P_Q_WANT_INF in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd s3,264(sp) ; add a0,sp,520 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0xcbc: back from want_inf (a0 = the stream word): the NULL test; NULL -> the SKIP block, else inflateMark(s) *)
Lemma q21_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_T2470) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_Q_RET_MARK) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_Q_MARK) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_Q_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR KS KC. unfold P_Q_RET_WI, P_Q_RET_MARK, P_Q_MARK, P_T2470 in *.
  (* bnez a0,+0xcc4 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
    (* j +0x2470 *)
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
    (* jal inflateMark *)
    zstep. exact (KC PNZ).
Qed.

(** +0xcc8: back from inflateMark (a0 = mark): s0 := mark ; dsl_note(V, fmt, mark) *)
Lemma q21_s2 : forall (Q : machine_state -> Prop) (SP : Z) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_Q_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 r x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_FMT_INF_QUERY) r
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_Q_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_Q_RET_MARK) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_Q_RET_MARK, P_Q_RET_NOTE, P_Q_NOTE, P_FMT_INF_QUERY in *.
  (* mv s0,a0 ; auipc a0 ; add a1,a0,-10 ; add a0,sp,520 ; mv a2,s0 ; jal dsl_note *)
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** (11-15 P_queryO_head.land64_nz21, unchanged) *)
Lemma land64_nz21 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** [seqz] of (mark xor -65536) as the walk computes it (lui         = -65536 sign-extended) *)
Lemma seqz_mark21 : forall mark, -2^63 <= mark < 2^63 ->
  Z.b2z (Z.lxor (Z.land mark 18446744073709551615) 18446744073709486080 <? 1) = (if mark =? - 65536 then 1 else 0).
Proof.
  intros mark R. destruct (Z.eqb_spec mark (- 65536)) as [E|NE].
  - subst mark. vm_compute. reflexivity.
  - change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    assert (U : 0 <= mark mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
    assert (NU : mark mod 2^64 <> 18446744073709486080).
    { intros H. apply NE. destruct (Z.lt_ge_cases mark 0).
      - rewrite <- (Z.mod_add mark 1 (2^64)) in H by lia. rewrite Z.mod_small in H by lia. lia.
      - rewrite Z.mod_small in H by lia. lia. }
    assert (NN : 0 <= Z.lxor (mark mod 2^64) 18446744073709486080) by (apply Z.lxor_nonneg; lia).
    assert (NZ : Z.lxor (mark mod 2^64) 18446744073709486080 <> 0) by (intros H; apply NU; apply Z.lxor_eq_0_iff; exact H).
    destruct (Z.ltb_spec (Z.lxor (mark mod 2^64) 18446744073709486080) 1); [lia| reflexivity].
Qed.

(** +0xce0: back from dsl_note (s0 = mark): s11 := (mark == -65536), then j +0x3960 *)
Lemma q21_s3 : forall (Q : machine_state -> Prop) (mark : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= mark < 2^63 ->
  (forall y10 : word,
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 mark) x9 y10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if mark =? - 65536 then 1 else 0)) x28 x29 x30 x31)
           F (Z_to_bv 64 P_T3960) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 mark) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_Q_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MR K. unfold P_T3960, P_Q_RET_NOTE in *.
  (* lui a0,        ; xor a0,s0,a0 ; seqz s11,a0 ; j +0x3960 *)
  zstep. zstep. zstep.
  rewrite (seqz_mark21 mark MR).
  zstep. eapply K.
Qed.

(* ===================================================================== *)
(** ** PART 2: the segment                                                   *)
(* ===================================================================== *)

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small pure lemmas (RULING    , each under its 11-15 name)           *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/P_arm_lib.v:76) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.


(** (11-15 D17b/DP/Sp/P_infO_lib.v:111) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.



(** the note's format and line (dsl.c fa6ddf48 l.1395) *)
Definition FMT_inf_query_mark : list Z := str "inf_query mark=%ld" ++ [10; 0].   (* with its NUL, as Printf_fmts *)
Definition query_line_r2 (mark : Z) : list Z := s"inf_query mark=" ++ sdecZ mark ++ nl.

Lemma line_inf_query_mark : forall mark, -2^63 <= mark < 2^63 ->
  renders FMT_inf_query_mark [PA_li mark] (query_line_r2 mark).
Proof. intros mark R. unfold FMT_inf_query_mark, query_line_r2, nl. pp_line. Qed.


Lemma query_line_r2_len : forall mark, 1 <= zlength (query_line_r2 mark) <= 239.
Proof.
  intros mark. unfold query_line_r2, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length mark) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ mark). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma query_line_r2_bytes : forall mark, Forall (fun ch => 0 <= ch < 256) (query_line_r2 mark).
Proof.
  intros. unfold query_line_r2, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Section W21.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.


  (** the op spill's store (one interval [SPF+264, SPF+272)) keeps everything a [presP] outside that word protects *)
  Lemma presP_spill21 : forall F st L m m',
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch [(ac_sp F + 264, ac_sp F + 272)] m m' -> wmono psegs m m' ->
    presP F (fun a => ac_sp F + 264 <= a < ac_sp F + 272) m m'.
  Proof.
    intros F st L m m' HP AOK MU WM a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    destruct HC as [[H1 H2]|[HC|[HC _]]].
    - exact H2.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP, PRELRO_LO in HC. lia.
  Qed.

  (** cells at/above SPF ride across the three windows the arm's callees leave (want_inf with hn = NULL: V; inflateMark:
      nothing; dsl_note: V) *)
  Lemma keep_hn0 : forall F m m' A cs,
    rw_cells psegs m A cs -> presP F (hnWinO F 0) m m' -> ac_sp F <= A ->
    (A + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF \/ ac_sp F + P_V_OFF + 648 <= A) -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    rw_cells psegs m' A cs.
  Proof.
    intros F m m' A cs R PR LA D HI. eapply PA_hnO.rw_cells_presP_keepO; [exact R| exact PR| exact LA| exact HI|].
    intros a Ha [X|[X _]]; [unfold winVP in X; lia| apply X; reflexivity].
  Qed.
  Lemma keep_none : forall F m m' A cs,
    rw_cells psegs m A cs -> presP F (fun _ => False) m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    rw_cells psegs m' A cs.
  Proof. intros F m m' A cs R PR LA HI. eapply PA_hnO.rw_cells_presP_keepO; [exact R| exact PR| exact LA| exact HI|]. intros a _ X; exact X. Qed.
  Lemma keep_V : forall F m m' A cs,
    rw_cells psegs m A cs -> presP F (winVP F) m m' -> ac_sp F <= A ->
    (A + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF \/ ac_sp F + P_V_OFF + 648 <= A) -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    rw_cells psegs m' A cs.
  Proof.
    intros F m m' A cs R PR LA D HI. eapply PA_hnO.rw_cells_presP_keepO; [exact R| exact PR| exact LA| exact HI|].
    intros a Ha X. unfold winVP in X. lia.
  Qed.

  (** an 8-byte word cell as an 8-byte junk cell (pscratch's hn cell) *)
  Lemma c8_cb8 : forall m A (w : word), rw_cells psegs m A [C8 w] -> exists hn, rw_cells psegs m A [CB 8 hn].
  Proof.
    intros m A w H. pose proof (rw_cells_merge psegs m A [] [C8 w] [] H) as Y. cbn [app cells_size csize Nat.add] in Y.
    eexists. exact Y.
  Qed.
End W21.

Section Arm21r2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the Section hypotheses: the 11-15 query_O's (P_queryO.v l.160-192), carried to r2 (        R1,    , R3, R4,    ,    ) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.                                  (* 11-15 l.190 LR_FRAME (lr_frame_ok),     *)
  Hypothesis LR_VM : LR_VM_law librep.                                        (* 11-15 l.191 LR_VM (lr_vm_ok),     *)
  Hypothesis TW : towrite_stmt.                                               (* 11-15 l.185 TW,     *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.  (* 11-15 l.187 WI, R3 *)
  Hypothesis inflateMark_siteO_r2 : inflateMark_siteO_r2_stmt librep hp.      (* 11-15 l.186 ZI (zi_mark), R7 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                              (* 11-15 A_noteGO.note_siteG (l.580), R3 *)
  Hypothesis og_t26c0_r2 : og_t26c0_r2_stmt.                                  (* 11-15 P_infO_lib.og_t26c0 (l.331), R3 / R5 *)
  Hypothesis tail_rc2_r2 : tail_rc2_r2_stmt.                                  (* 11-15 P_tails.tail_rc2 (l.332) *)
  Hypothesis og_t3788b_r2 : og_t3788b_r2_stmt.                                (* 11-15 P_infO_lib.og_t3788 (l.651) *)
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.                          (* 11-15 P_tails.tail_generic (l.652) *)
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.          (* 11-15 l.192 ACCT (acct_from_tailK) *)
  Hypothesis Z21 : zstepD 21%N = op_inf_query_r2 raw_malloc raw_free ps_so set_so_ps.   (* 11-15 l.188 Z21, R4 *)
  Hypothesis BK21 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.            
  Hypothesis BKK21 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.           

  Theorem query_r2_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 21%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    destruct PSCR as ((scr & SB0) & (hn0 & SB1) & (hl & SB2) & (loc & SB3)).
    unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SB1, SB2, SB3.
    (* the spill word as one C8 cell *)
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 hn0 [] SB1) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. set (w264 := zjunk _) in SBw.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 21%N d) with (zstepD 21%N d).
    rewrite Z21. unfold op_inf_query_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- P_Q_ENTRY_arm. unfold wz in *.
    (* ==== +0xcac: the op spill ; want_inf(V, NULL) ==== *)
    apply PA_fr_lib.implM_prefix'.
    eapply (q21_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| exact MEMI| exact SBw|].
    intros m1 SP1 MU1 WM1 MI1.
    apply evt_done.
    (* the relation at m1 (the spill word is outside every part of it) *)
    assert (WB1 : wbelow [(ac_sp F + 264, ac_sp F + 272)] (ac_lo F) (ac_sp F + 1168)) by (unfold wbelow; repeat constructor; cbn; lia).
    assert (BAND1 : PCONSTS_any F m1).
    { destruct BAND as (af & rp & PCA & PCB). exists af, rp. split.
      - eapply rw_cells_transport; [exact PCA| exact MU1| exact WM1|]. rewrite const_cells_size. unfold P_BAND_OFF. cbn [disjoint_from]. repeat split. lia.
      - eapply rw_cells_transport; [exact PCB| exact MU1| exact WM1|]. unfold P_PRIME_OFF. cbn. repeat split. lia. }
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. unfold VSIZE, P_V_OFF. cbn [disjoint_from]. repeat split. lia. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn [disjoint_from]; repeat split; lia]).
    assert (IB4 : ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (unfold zlength in *; lia).
    destruct (minv_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv
                V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND1 AOK IB3 IB4
                (arena_chain_blocks_of _ _ _ _ CH) MU1 WM1 WB1 MI1 ST1 V1 REL WF
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [c1 MC1].
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    (* the three pscratch bands other than the spill word, at m1 *)
    assert (SB0_1 : rw_cells psegs m1 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact SB0| exact MU1| exact WM1| cbn; repeat split; lia]).
    assert (SB2_1 : rw_cells psegs m1 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SB2| exact MU1| exact WM1| cbn; repeat split; lia]).
    assert (SB3_1 : rw_cells psegs m1 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB3| exact MU1| exact WM1| cbn; repeat split; lia]).
    assert (PRS1 : presP F (winArmP F) m m1).
    { eapply presP_mono; [| exact (presP_spill21 F st (LA ++ LBL) m m1 HP AOK MU1 WM1)].
      intros a Ha. cbv beta in Ha. unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF. lia. }
    (* ==== want_inf ==== *)
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m1 c1 LA1 LBL1 errv1 0);
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1
              | exact PAY1| exact CFG1| exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'
              | exact DI| exact RM1| (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even P_Q_RET_WI) by (unfold P_Q_RET_WI; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    (* the arm's own cells at m2 *)
    assert (SP2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 21))]) by (eapply keep_hn0; [exact SP1| exact PR2| lia| cbn; unfold P_V_OFF; lia| cbn; lia]).
    assert (SB0_2 : rw_cells psegs m2 (ac_sp F) [CB 80 scr]) by (eapply keep_hn0; [exact SB0_1| exact PR2| lia| cbn; unfold P_V_OFF; lia| cbn; lia]).
    assert (SB2_2 : rw_cells psegs m2 (ac_sp F + 280) [CB 240 hl]) by (eapply keep_hn0; [exact SB2_1| exact PR2| lia| cbn; unfold P_V_OFF; lia| cbn; lia]).
    assert (SB3_2 : rw_cells psegs m2 (ac_sp F + 1168) [CB 56 loc]) by (eapply keep_hn0; [exact SB3_1| exact PR2| lia| cbn; unfold P_V_OFF; lia| cbn; lia]).
    assert (PRA2 : presP F (winArmP F) m m2).
    { eapply presP_trans; [exact PRS1|]. eapply presP_mono; [| exact PR2].
      intros a [Ha|[Ha _]]; [unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia| exfalso; apply Ha; reflexivity]. }
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF2) as OBX; clear -OBX RM3; lia).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    (* ==== +0xcbc: the NULL test ==== *)
    apply PA_fr_lib.implM_prefix'.
    eapply (q21_s1 _ (ac_sp F) pv m2 FR2 fc2); [lia| lia| exact PVR| |].
    - (* ===== want_inf gave NULL: DSL_SKIP (+0x2470, then the skip counter) ===== *)
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (PSCR2 : pscratch F m2).
      { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF.
        split; [exists scr; exact SB0_2| split; [exact (c8_cb8 _ _ _ SP2)| split; [exists hl; exact SB2_2| exists loc; exact SB3_2]]]. }
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 21%N d d2 m m2 st2 c2 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia)
                  MC2 PSCR2 PRA2 DI2 AF2) as (WFC2 & V2' & MEMI2' & SP0 & SPB & PRM2 & TK).
      destruct BAND2 as (af2 & rp2 & PCS2).
      eapply (og_t26c0_r2 _ (ac_sp F) c2 21 m2 FR2 fc2); [lia| unfold P_TR_FRAME; lia| lia| exact MEMI2'| exact WFC2| exact V2'| exact SP2|].
      eapply (tail_rc2_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c2 FR2 fc2 WFC2 m2 21 (ac_k F) af2 rp2); [lia| exact V2'| exact PCS2| exact MEMI2'|].
      eapply TK. exact FRM2.
    - (* ===== want_inf gave the stream at pv: inflateMark, the note ===== *)
      intros PNZ. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      apply PA_fr_lib.implM_prefix'.
      (* ==== inflateMark at sp = SPF ==== *)
      eapply evt_cut.
      { replace (Z_to_bv 64 pv) with (wz (nthN slot (pws c2) 0)) by (rewrite PWSL; reflexivity).
        eapply (inflateMark_siteO_r2 F d2 st2 m2 c2 slot z ist hnv); [exact AOK| exact MC2| exact SLT| exact NTH| | exact FRM2].
        unfold P_Q_RET_MARK. vm_compute. reflexivity. }
      cbv beta. intros ms3 (MK & u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & fc3 & m3 & -> & FRM3 & MC3 & PR3).
      rewrite (ret_pc_even P_Q_RET_MARK) by (unfold P_Q_RET_MARK; cbn; lia).
      set (mark := InflateApi2.inflateMark_m ist) in *.
      eapply (q21_s2 _ (ac_sp F) (Z_to_bv 64 mark) m3 FR2 fc3); [lia| lia|].
      apply evt_done.
      (* ==== the note (sp = SPF, no frame cells, no stack words) ==== *)
      change (s"inf_query mark=" ++ sdecZ mark ++ nl) with (query_line_r2 mark).
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d2 st2 m3 c2 FMT_inf_query_mark (query_line_r2 mark) [PA_li mark]
                  P_FMT_INF_QUERY [] []);
          [ exact AOK | exact MC3 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil17; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [split; [exact MK| rewrite Z_to_bv_unsigned; reflexivity]| exact I]
          | apply line_inf_query_mark; exact MK
          | vm_compute; reflexivity
          | apply query_line_r2_len
          | apply query_line_r2_bytes
          | match goal with |- context [zlength ?l] => change (zlength l) with 0 end; lia
          | exact OB2
          | exact FRM3 ]. }
      cbv beta. intros [] d4 st4 ms4 PO4.
      destruct PO4 as (o0 & o1 & o2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & o3 & o4 & o5 & o6 & FR4 & fc4 & m4 & -> & FRM4 & Ed4 & MC4 & FRc4 & PR4 & MU4 & WM4).
      cbn [snd] in Ed4, MC4. subst d4.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      rewrite (ret_pc_even P_Q_RET_NOTE) by (unfold P_Q_RET_NOTE; cbn; lia).
      eapply (q21_s3 _ mark m4 FR4 fc4); [exact MK|]. intros y10.
      (* ==== the accounting: +0x3960, then the generic tail ==== *)
      pose proof (query_line_r2_len mark) as LL.
      set (d6 := vnote_d_r2 true (query_line_r2 mark) d2) in *.
      set (c6 := vnote_vmc_f_r2 true (query_line_r2 mark) c2 (zlength (query_line_r2 mark)) (vnote_emitted_r2 c2 (zlength (query_line_r2 mark)))) in *.
      assert (DI6 : dinv d6) by (apply PA_model.vnote_d_dinv; [lia| exact OB2| exact DI2]).
      assert (MF06 : mf 2 d d6).
      { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF2| apply PA_model.vnote_d_mf; [lia| exact PC2]| lia| lia]. }
      assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (SP4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 21))]).
      { eapply keep_V; [eapply keep_none; [exact SP2| exact PR3| lia| cbn; lia]| exact PR4| lia| cbn; unfold P_V_OFF; lia| cbn; lia]. }
      assert (PSCR4 : pscratch F m4).
      { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF.
        split; [| split; [exact (c8_cb8 _ _ _ SP4)| split]].
        - exists scr. eapply keep_V; [eapply keep_none; [exact SB0_2| exact PR3| lia| cbn; lia]| exact PR4| lia| cbn; unfold P_V_OFF; lia| cbn; lia].
        - exists hl. eapply keep_V; [eapply keep_none; [exact SB2_2| exact PR3| lia| cbn; lia]| exact PR4| lia| cbn; unfold P_V_OFF; lia| cbn; lia].
        - exists loc. eapply keep_V; [eapply keep_none; [exact SB3_2| exact PR3| lia| cbn; lia]| exact PR4| lia| cbn; unfold P_V_OFF; lia| cbn; lia]. }
      assert (PRA4 : presP F (winArmP F) m m4).
      { eapply presP_trans; [exact PRA2|]. eapply presP_trans.
        - eapply presP_mono; [| exact PR3]. intros a [].
        - eapply presP_mono; [| exact PR4]. intros a Ha. unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
      assert (RCB : 0 <= (if mark =? - 65536 then DSL_LIBERR else DSL_OK) <= 2) by (unfold DSL_LIBERR, DSL_OK; destruct (mark =? - 65536); lia).
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 21%N d d6 m m4 st4 c6 (if mark =? - 65536 then DSL_LIBERR else DSL_OK) AOK NOK NLE NSK RCB
                  MC4 PSCR4 PRA4 DI6 AF6) as (WFC6 & V6 & MEMI6 & _ & _ & PRM6 & TK6).
      pose proof MC4 as (LA4 & LBL4 & errv4 & V4 & REL4 & WF4 & BAND4 & _).
      destruct BAND4 as (af4 & rp4 & PCS4).
      eapply (og_t3788b_r2 _ (ac_sp F) (ac_k F) af4 rp4 21 m4 FR4 fc4); [lia| unfold P_TR_FRAME; lia| lia| exact MEMI6| exact PCS4| exact SP4|].
      change (if mark =? - 65536 then 1 else 0) with (if mark =? - 65536 then DSL_LIBERR else DSL_OK).
      eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c6 FR4 fc4 WFC6 m4 21 (if mark =? - 65536 then DSL_LIBERR else DSL_OK));
        [lia| exact RCB| exact V6| exact PRM6| exact MEMI6|].
      eapply TK6. exact FRM4.
  Qed.

  (** THE SEGMENT:                's statement, by the shared budget lift (RULING    , sites/ArmBud_r2.v) *)
  Theorem P_A21_proof : P_A21_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A21_stmt.
    exact (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 21%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 21%N query_r2_core) BK21 BKK21).
  Qed.
End Arm21r2.
