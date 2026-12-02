(*                      (api r2          UBSAN, pin                     , lps         ): segment U_A21 = ARM 21 (inf_query)
   of target_run on the r2 UBSan pin, the proof of                's U_A21_stmt (= D17b/DU/Tr2/ArmStmtP.arm_stmtPxB 21).
   Route (       , UBSan section: dsl_step is inlined in the r2 UBSan target_run, so the walk has the PLAIN shape): the 11-15
   plain proof D17b/DP/Sp/P_queryO.v (query_O, l.211-654) and its machine pieces D17b/DP/Sp/P_queryO_head.v (op21_s0 ..
   op21_s7), carried to r2 UBSan with the r2 code changes:
   - the r2 op (RULING R4,                            ,          ): want_inf; NULL -> SKIP; inflateMark; note
     "inf_query mark=%ld\n"; DSL_LIBERR iff mark = -65536. No flag read, no CodesUsed / SyncPoint / Validate / Undermine, no
     slot re-filed (11-15 op21_s1 .. op21_s5 collapse to u21_s1 / u21_s2);
   - the r2 UBSan machine (symbol + offset, read off the frozen pin,                               ):
       +0x1254 add a0,sp,504 ; li a1,0 ; jal want_inf                                         (u21_s0)
       +0x1260 bnez a0,+0x1268 ; [+0x1264 j +0x2178] ; +0x1268 jal inflateMark                (u21_s1)
       +0x126c mv s0,a0 ; auipc+add a1 = fmt ; add a0,sp,504 ; mv a2,s0 ; jal dsl_note         (u21_s2)
       +0x1284 lui a0,        ; xor a0,s0,a0 ; seqz s10,a0 ; j +0x2944                         (u21_s3)
       +0x2178 li s10,2 ; j +0x2944                                                            (u21_t2178)
     then the shared UBSan accounting tail target_run+0x2944 (op in s5, rc in s10; exit P_ARM_EXIT = +0x29a0). The arm writes
     no memory itself (no op spill: the op index stays in s5), so the frame is the three callees' windows only;
   - V = SPF + 504, frame 1312 (D17b/DU/Tr2/PSpFrame).
   The shared pieces are Section hypotheses (        R1,    , R3,    ,    ,    ,    ,    ;                 section 2), each
   the statement of a published file:
     LR_FRAME, LR_VM : the arm_machP fields lr_frame / lr_vm as laws over the free librep (   ; 11-15 P_queryO.v:169-178, 190-191:
       the srep_*/trep frame laws and LR_FRAME / LR_VM = lr_frame_ok / lr_vm_ok of the concrete librepP);
     TW : towrite_stmt (11-15 P_queryO.v:185;    );
     want_inf_site_stmtO_r2 :                                           (11-15 WI, P_queryO.v:187);
     inflateMark_siteO_r2 :                                         (11-15 ZI's zi_mark + LibRepP, P_queryO.v:186, 365-396; R7);
     note_siteG_r2 :                                  (11-15 A_noteGO.note_siteG, P_queryO.v:580);
     acct_post_generic_r2 :                                 (11-15 ACCT = P_infO_lib.acct_from_tailK + P_tails.tail_generic /
       tail_rc2, P_queryO.v:192, 328-333, 646-653);
     Z21 : zstepD 21 = Op21_r2.op_inf_query_r2P (11-15 Z21, P_queryO.v:188; R4);
     BK21, BKK21 : bud_keep / blk_keep at 21 (   ; the lift                             , proved).
   Small pure lemmas restated here under their 11-15 names (RULING    ): implMD_bind_cps (P_arm_lib.v:76), implM_prefix'
   (PA_fr_lib.v:105), rw_cells_nil17 (P_infO_lib.v:111), rw_cells_presP_keepO (PA_hnO.v:67), presP_trans (P_fr_lib.v:334),
   presP_weakenO (PA_fr_lib.v:42), udigits_aux_length / udecZ_length / sdecZ_length (PA_model.v:67-79), vnote_d_mf /
   vnote_d_dinv (PA_model.v:172 / 183, over note_siteG_r2's vnote_d_r2, word for word PA_model.vnote_d), seqz_mark21 /
   land64_nz21 (         's r2 plain walk, P_queryO_head.v:359). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmKitP ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op21_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 want_inf_site_stmtO_r2 inflateMark_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A21.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** The machine pieces of arm 21 on the r2 UBSan pin (symbol + offset)  *)
(* ===================================================================== *)
Definition U21_ENTRY : Z := (addr! (AddrU.f_target_run + 0x1254)).      (** = P_ARM_ENTRY 21 *)
Definition U21_RET_WI : Z := (addr! (AddrU.f_target_run + 0x1260)).     (** ra of the jal want_inf *)
Definition U21_RET_MARK : Z := (addr! (AddrU.f_target_run + 0x126c)).   (** ra of the jal inflateMark *)
Definition U21_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x1284)).   (** ra of the jal dsl_note *)
Definition U21_T2178 : Z := (addr! (AddrU.f_target_run + 0x2178)).      (** the SKIP block: li s10,2 ; j P_ACCT *)
Definition U21_FMT : Z := AddrU.a_target_run_37.                         (** "inf_query mark=%ld\n" (read off the pin) *)

Lemma U21_ENTRY_arm : U21_ENTRY = P_ARM_ENTRY 21.
Proof. vm_compute. reflexivity. Qed.

(** +0x1254: want_inf(V, NULL) *)
Lemma u21_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U21_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WANT_INF) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U21_ENTRY, U21_RET_WI, P_WANT_INF in *.
  (* add a0,sp,504 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x1260: back from want_inf (a0 = the stream word): the NULL test; NULL -> the SKIP block, else inflateMark(s) *)
Lemma u21_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U21_T2178) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U21_RET_MARK) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_INFLATEMARK_r2) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR KS KC. unfold U21_RET_WI, U21_RET_MARK, P_INFLATEMARK_r2, U21_T2178 in *.
  (* bnez a0,+0x1268 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
    (* j +0x2178 *)
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
    (* jal inflateMark *)
    zstep. exact (KC PNZ).
Qed.

(** +0x126c: back from inflateMark (a0 = mark): s0 := mark ; dsl_note(V, fmt, mark) *)
Lemma u21_s2 : forall (Q : machine_state -> Prop) (SP : Z) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U21_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 r x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U21_FMT) r
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_NOTE_r2) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_RET_MARK) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U21_RET_MARK, U21_RET_NOTE, P_DSL_NOTE_r2, U21_FMT in *.
  (* mv s0,a0 ; auipc a0 ; add a1,a0,1866 ; add a0,sp,504 ; mv a2,s0 ; jal dsl_note *)
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** (         's r2 plain walk; 11-15 P_queryO_head.land64_nz21, unchanged) *)
Lemma land64_nz21 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** (         's r2 plain walk) [seqz] of (mark xor -65536) as the walk computes it (lui         = -65536 sign-extended) *)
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

(** +0x1284: back from dsl_note (s0 = mark): s10 := (mark == -65536), then j P_ACCT (the accounting tail, rc in s10) *)
Lemma u21_s3 : forall (Q : machine_state -> Prop) (mark : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= mark < 2^63 ->
  (forall y10 : word,
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 mark) x9 y10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if mark =? - 65536 then 1 else 0)) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 mark) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MR K. unfold P_TAIL_GENERIC, U21_RET_NOTE in *.
  (* lui a0,        ; xor a0,s0,a0 ; seqz s10,a0 ; j +0x2944 *)
  zstep. zstep. zstep.
  rewrite (seqz_mark21 mark MR).
  zstep. eapply K.
Qed.

(** +0x2178: the SKIP block: s10 := 2 (DSL_SKIP), then j P_ACCT *)
Lemma u21_t2178 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_T2178) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_TAIL_GENERIC, U21_T2178 in *.
  (* li s10,2 ; j +0x2944 *)
  zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** small pure lemmas (RULING    , each under its 11-15 name)           *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/P_arm_lib.v:76) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v:105) *)
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v:111) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** (11-15 D17b/DP/Sp/PA_model.v:67-79) *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

(** (11-15 D17b/DP/Sp/PA_model.v:172, over vnote_d_r2 = PA_model.vnote_d word for word) *)
Lemma vnote_d_mf : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

(** (11-15 D17b/DP/Sp/PA_model.v:183, over vnote_d_r2) *)
Lemma vnote_d_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d_r2. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(** the note's format (with its NUL, as Printf_fmts writes formats) and line (dsl.c fa6ddf48 l.1395; the pin's 20 bytes at
    U21_FMT) *)
Definition FMT_inf_query_mark : list Z := str "inf_query mark=%ld" ++ [10; 0].
Definition query_line_r2 (mark : Z) : list Z := s"inf_query mark=" ++ sdecZ mark ++ nl.

Lemma line_inf_query_mark : forall mark, -2^63 <= mark < 2^63 ->
  renders FMT_inf_query_mark [PA_li mark] (query_line_r2 mark).
Proof. intros mark R. unfold FMT_inf_query_mark, query_line_r2, nl. pp_line. Qed.

Lemma query_line_r2_len : forall mark, 1 <= zlength (query_line_r2 mark) <= 239.
Proof.
  intros mark. unfold query_line_r2, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length mark) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ mark). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma query_line_r2_bytes : forall mark, Forall (fun ch => 0 <= ch < 256) (query_line_r2 mark).
Proof.
  intros. unfold query_line_r2, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma rc21_eq : forall mark, (if mark =? - 65536 then DSL_LIBERR else DSL_OK) = (if mark =? - 65536 then 1 else 0).
Proof. intros mark. unfold DSL_LIBERR, DSL_OK. destruct (mark =? - 65536); reflexivity. Qed.

Section FrameU21.
  Context {rc : runConstT}.

  (** (11-15 D17b/DP/Sp/PA_hnO.v:67) cells at/above SPF outside the window ride across a [presP] *)
  Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

  (** (11-15 D17b/DP/Sp/P_fr_lib.v:334) *)
  Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

  (** (11-15 D17b/DP/Sp/PA_fr_lib.v:42) *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW H a Ha HC. apply H; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
  Qed.

  (** the five scratch bands of [pscratch] (r2 UBSan: [SPF, +48), [SPF+64, +96), [SPF+144, +152), [SPF+264, +504),
      [SPF+1152, +1208)) lie outside V ([SPF+504, +1152)): they ride across a [presP] of V's window *)
  Lemma pscratch_presP_V : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' AOK ((s1 & S1) & (s2 & S2) & (s3 & S3) & (s4 & S4) & (s5 & S5)) PR.
    pose proof AOK as (A16 & ATL & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in AAB.
    unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists s1| split; [exists s2| split; [exists s3| split; [exists s4| exists s5]]]];
      (eapply rw_cells_presP_keepO; [eassumption| exact PR| lia| cbn; lia| intros a Ha; unfold winVP, P_V_OFF; cbn in Ha; lia]).
  Qed.

  Lemma winVP_arm : forall F a, winVP F a -> winArmP F a.
  Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. right; right; right. lia. Qed.
End FrameU21.

(* ===================================================================== *)
(** ** The arm                                                             *)
(* ===================================================================== *)
Section ArmU21.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the arm_machP fields lr_frame / lr_vm as laws over the free librep (   ; 11-15 P_queryO.v:169-178, 190-191) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  (** (11-15 P_queryO.v:185;    ) *)
  Hypothesis TW : towrite_stmt.
  (** the shared sites (R3,    ):                  <name>.v *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.          (* 11-15 WI, P_queryO.v:187 *)
  Hypothesis inflateMark_siteO_r2 : inflateMark_siteO_r2_stmt librep hp.              (* 11-15 ZI (zi_mark), P_queryO.v:186 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                                      (* 11-15 A_noteGO.note_siteG, P_queryO.v:580 *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.              (* 11-15 ACCT, P_queryO.v:192 *)
  (** the r2 model op (R4) and the budget lift's two keep facts (   ) *)
  Hypothesis Z21 : zstepD 21%N = op_inf_query_r2P.                                     (* 11-15 Z21, P_queryO.v:188 *)
  Hypothesis BK21 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.
  Hypothesis BKK21 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.

  Theorem query_U21 : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 21%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & ATL & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    assert (SP0 : AddrU.img_hi <= ac_sp F) by lia.
    assert (SPB : ac_sp F + 1312 <= 2^64) by lia.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 21%N d) with (zstepD 21%N d).
    rewrite Z21. unfold op_inf_query_r2P, op_inf_query_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- U21_ENTRY_arm. unfold wz in *.
    (* ==== +0x1254: want_inf(V, NULL) ==== *)
    apply implM_prefix'. eapply (u21_s0 _ (ac_sp F) m FR fc); [lia| lia|]. apply evt_done.
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO
              | exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST
              | exact DI| exact RM1| (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    unfold wz in *.
    rewrite (ret_pc_even U21_RET_WI) by (unfold U21_RET_WI; cbn; lia).
    (* the frame facts at m2 *)
    assert (PR2V : presP F (winVP F) m m2).
    { eapply presP_weakenO; [| exact PR2]. intros a [X|[X _]]; [exact X| exfalso; apply X; reflexivity]. }
    assert (PSCR2 : pscratch F m2) by (eapply pscratch_presP_V; [exact AOK| exact PSCR| exact PR2V]).
    assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    pose proof (mf_pc _ _ _ MF2) as MP2. pose proof (mf_fe _ _ _ MF2) as MFE2. pose proof (mf_out_bytes _ _ _ MF2) as MOB2.
    destruct w as [[[[slot hnv] z] ist]|].
    - (* ===== want_inf gave the stream at pv: inflateMark, the note ===== *)
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). subst pv.
      cbn beta iota zeta.
      apply implM_prefix'.
      eapply (u21_s1 _ (ac_sp F) (nthN slot (pws c2) 0) m2 FR2 fc2); [lia| lia| lia| intros PZ; exfalso; lia| intros PNZ].
      (* ==== inflateMark(s) ==== *)
      eapply evt_cut.
      { eapply (inflateMark_siteO_r2 F d2 st2 m2 c2 slot z ist hnv);
          [exact AOK| exact MC2| exact SLT| exact NTH| unfold U21_RET_MARK; vm_compute; reflexivity| exact FRM2]. }
      cbv beta. intros ms5 [MK5 (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & fc5 & m5 & -> & FRM5 & MC5 & PR5)].
      rewrite (ret_pc_even U21_RET_MARK) by (unfold U21_RET_MARK; cbn; lia).
      set (mark := InflateApi2.inflateMark_m ist) in *.
      eapply (u21_s2 _ (ac_sp F) (Z_to_bv 64 mark) m5 FR2 fc5); [lia| lia|].
      apply evt_done.
      (* ==== dsl_note(V, fmt, mark) at sp = SPF, no stack word, frame [] ==== *)
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d2 st2 m5 c2 FMT_inf_query_mark (query_line_r2 mark)
                  [PA_li mark] U21_FMT [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | apply line_inf_query_mark; exact MK5
          | vm_compute; reflexivity
          | apply query_line_r2_len
          | apply query_line_r2_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | lia
          | exact FRM5 ].
        split; [split; [exact MK5| rewrite Z_to_bv_unsigned; reflexivity]| exact I]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6
                       & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      unfold wz in *.
      rewrite (ret_pc_even U21_RET_NOTE) by (unfold U21_RET_NOTE; cbn; lia).
      pose proof (query_line_r2_len mark) as LL1.
      assert (DI6 : dinv (vnote_d_r2 true (query_line_r2 mark) d2)) by (apply vnote_d_dinv; [lia| lia| exact DI2]).
      assert (MF26 : mf 1 d2 (vnote_d_r2 true (query_line_r2 mark) d2)) by (apply vnote_d_mf; [lia| lia]).
      assert (AF6 : arm_frame d (vnote_d_r2 true (query_line_r2 mark) d2)).
      { eapply mf_arm_frame; [exact (mf_trans 1 1 _ _ _ MF2 MF26 ltac:(lia) ltac:(lia))| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
      assert (PR56 : presP F (winVP F) m2 m6).
      { eapply presP_trans; [eapply presP_weakenO; [| exact PR5]; intros a []| exact PR6]. }
      assert (PR06 : presP F (winVP F) m m6) by (eapply presP_trans; [exact PR2V| exact PR56]).
      assert (PSCR6 : pscratch F m6) by (eapply pscratch_presP_V; [exact AOK| exact PSCR2| exact PR56]).
      assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_weakenO; [exact (winVP_arm F)| exact PR06]).
      (* ==== ret rc ; the accounting: +0x1284 seqz s10 ; the generic tail +0x2944 ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (u21_s3 _ mark m6 FR6 fc6); [exact MK5|]. intros y10.
      rewrite (rc21_eq mark).
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 21%N d (vnote_d_r2 true (query_line_r2 mark) d2) m m6 st6 _
                (if mark =? - 65536 then 1 else 0)).
      unfold acct_pre.
      split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
      split; [destruct (mark =? - 65536); lia|]. split; [cbn; lia|].
      split; [exact MC6|]. split; [exact PSCR6|]. split; [exact PRA6|]. split; [exact DI6|]. split; [exact AF6| exact FRM6].
    - (* ===== want_inf gave NULL: SKIP (+0x2178, then the generic tail with s10 = 2) ===== *)
      subst pv. cbn beta iota zeta.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (u21_s1 _ (ac_sp F) 0 m2 FR2 fc2); [lia| lia| lia| intros _| intros PNZ; exfalso; exact (PNZ eq_refl)].
      eapply u21_t2178.
      change DSL_SKIP with 2.
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 21%N d d2 m m2 st2 c2 2).
      unfold acct_pre.
      split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
      split; [lia|]. split; [cbn; lia|].
      split; [exact MC2|]. split; [exact PSCR2|]. split; [eapply presP_weakenO; [exact (winVP_arm F)| exact PR2V]|].
      split; [exact DI2|]. split; [exact AF2| exact FRM2].
  Qed.

  (** THE SEGMENT:                's statement (the xB form), by the shared budget lift (   , sites/du/ArmBud_r2.v) *)
  Theorem U_A21_proof : U_A21_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A21_stmt.
    exact (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 21%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 21%N query_U21) BK21 BKK21).
  Qed.
End ArmU21.

Print Assumptions U_A21_proof.
