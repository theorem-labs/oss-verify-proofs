(*                          (api r2          UBSAN, pin                     , lps         ): PROOF of the fixed statement
   D17b/DU/Tr2/Seg/U_V_stmts.v V_snap_stmt (the VM frame's       sub 0 or the clamped fetch, entered at target_run+0x3ac, left at
   the join target_run+0x29a4), row U_V1_HEAD (                ). The route: the 11-15 D17b/DP/Sp/P_fr_vsnap.v (V_snap_proof,
   snap_loop, snap_slot) over the walks D17b/DP/Sp/P_tr_Vs.v, the same steps with the r2 UBSan offsets, frame (D17b/DU/Tr2/PSpFrame)
   and register roles (        UBSan section: dsl_step is inlined, the r2 UBSan walk has the plain shape).
   Part 1: the machine walks of the     's own code (target_run+0x3ac .. +0x498), port of P_tr_Vs.v.
   Part 2: pure helpers with no built r2 UBSan twin (          ), under their 11-15 names, each with its 11-15 source line.
   Part 3: the Section. Variables: the eight free ones (               ). Hypotheses (R1: the 11-15 proof's, carried to r2):
     AMP               : arm_machP ...            11-15 D17b/DP/Sp/P_fr_vsnap.v:47
     TW                : towrite_stmt             11-15 P_fr_vsnap.v:48
     note_siteP_r2     : note_siteP_r2_stmt       R3 site                                  (             ); 11-15 P_fr_note.v:423
                                                  (note_siteP), used as NOTE P_fr_vsnap.v:53
     ser_siteP_r2      : ser_siteP_r2_stmt        R3 site                                 (             ); 11-15 P_fr_vobj.v:197
                                                  (ser_siteP), used P_fr_vsnap.v:166; proved in sites/du/ser_siteP_r2_proof.v
   minv_reframe (11-15 P_fr_lib.v:444, used P_fr_vsnap.v:272, :369) and minvc_reframe (11-15 PA_fr_lib.v:347 = P_fr_vobj.v:96,
   used P_fr_vsnap.v:162) are NOT hypotheses: they are proved in the built       D17b/DU/Tr2/Sp/P_fr_lib and PA_fr_lib (   ).
   r2 UBSan code changes (symbol + offset): see Part 1's header. Built modules imported (       ):      's D17b/DU/Tr2 vocabulary,
   D17b/DU/Tr2/Seg/{SegBase, U_V_stmts}, D17b/DU/Tr2/Sp/P_fr_lib (      ) and PA_fr_lib (minvc_reframe, by its full name),
   DP/Sp/PSpMD, Common/Startup_kit, the PrintfL layer, and the DU site texts above.
   Print Assumptions V_snap_proof (check text D17b/DU/Tr2/Pf/Chk_U_V1_HEAD.v): the 13 kernel primitives PrimArray.array,
   PrimInt63.{eqb, int, land, leb, lor, lsl, lsr, ltb, sub}, PrimString.{get, length, string}. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_fr_lib.   (* minvc_reframe only, by its full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.   (*       's DU twin of 11-15 P_fr_lib (     switched to it) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2 ser_siteP_r2 minv_reframe_r2 minvc_reframe_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** * Part 1: the walks of target_run's dsl_snap (target_run+0x3ac .. target_run+0x498), port of 11-15 D17b/DP/Sp/P_tr_Vs.v.
    r2 UBSan changes (read off the r2 UBSan pin): V at SPF+504, &V.h[0] = s6 = SPF+696, &V.h[16] = s9 = SPF+1080 (DU plregs);
    the live count runs in a1 (pointer a0, scratch a2; 11-15: t0 / a0 / a1); the digest line's format is LOADED from band A
    word SPF+120 ([ld a1,120(sp)] at target_run+0x3e8; 11-15: auipc); no suffix-string registers (11-15 s1 / s2): the slot
    line sets a6 itself (target_run+0x45c / +0x468); the slot index is s0, the slot pointer s1; the dsl_ser S struct at
    SPF+264 (P_S_OFF; 11-15: SPF+296); the FNV prime is LOADED from band B word SPF+256 ([ld a2,256(sp)] at
    target_run+0x44c; 11-15: the register s4); the scratch band is 48 bytes [SPF, SPF+48).
    Image-free helpers of the image-dependent 11-15 modules P_tr_Vc / P_tr_Vo are copied under their 11-15 names with their
    source lines: live_hit / live_cnt / live_cnt_range (P_tr_Vc.v:539-543), P_STR_EMPTY / P_STR_TRUNC / sfx_str
    (P_tr_Vo.v:24-25; r2 UBSan AddrU names of the "" and " trunc" strings target_run loads), ser_h' (P_tr_Vo.v:342); the two
    slot-line formats P_FMT_SNAP_SLOT_NONE / P_FMT_SNAP_SLOT (11-15 PSpFrame names; r2 UBSan AddrU names).               *)
(* ===================================================================== *)

(** ** the     's r2 UBSan labels (target_run + offset) *)
Definition P_SNAP_LOOP : Z := (addr! (AddrU.f_target_run + 0x3b4)).   Definition P_SNAP_LOADS : Z := (addr! (AddrU.f_target_run + 0x3c8)).
Definition P_SNAP_INIT : Z := (addr! (AddrU.f_target_run + 0x3f0)).   Definition P_SNAP_ITER : Z := (addr! (AddrU.f_target_run + 0x3f8)).
Definition P_SNAP_RET : Z := (addr! (AddrU.f_target_run + 0x41c)).    Definition P_SNAP_NOSER_RA : Z := (addr! (AddrU.f_target_run + 0x438)).
Definition P_SNAP_NEXT : Z := (addr! (AddrU.f_target_run + 0x48c)).

(** ** the slot-line formats and suffix strings target_run loads (r2 UBSan AddrU names) *)
Definition P_FMT_SNAP_SLOT_NONE : Z := AddrU.a_target_run_10.   (** "     slot=%d kind=%d ser=-\n" (target_run+0x424) *)
Definition P_FMT_SNAP_SLOT : Z := AddrU.a_target_run_13.        (** "     slot=%d kind=%d ser=%lu/%016llx%s\n" (target_run+0x478) *)

(** ** helpers (11-15 P_tr_Vo.v:24-25, :342; P_tr_Vc.v:539-543) *)
Definition P_STR_EMPTY : Z := AddrU.a_target_run_12.      Definition P_STR_TRUNC : Z := AddrU.a_target_run_11.
Definition sfx_str (trunc : bool) : Z := if trunc then P_STR_TRUNC else P_STR_EMPTY.
Definition ser_h' (h t : Z) : Z := (Z.lxor h t * P_FNV_PRIME) mod 2^64.
Definition live_hit (kind kd : Z) : bool := negb (kd =? 0) && ((kind =? 0) || (Z.land kd 4294967295 =? kind)).
Fixpoint live_cnt (kind : Z) (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | (kd, _, _) :: t => (if live_hit kind kd then 1 else 0) + live_cnt kind t end.
Lemma live_cnt_range : forall kind hs, 0 <= live_cnt kind hs <= Z.of_nat (length hs).
Proof. intros kind hs. induction hs as [|[[kd p] n] hs IH]; cbn [live_cnt length]; [lia|]. destruct (live_hit kind kd); lia. Qed.

Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_JOIN, P_DSL_VNOTE, P_DSL_SERIALIZE, P_V_SNAP, P_FMT_SNAP,
                         P_FMT_SNAP_SLOT_NONE, P_FMT_SNAP_SLOT, P_STR_EMPTY, P_STR_TRUNC, P_SNAP_LOOP, P_SNAP_LOADS, P_SNAP_INIT, P_SNAP_ITER,
                         P_SNAP_RET, P_SNAP_NOSER_RA, P_SNAP_NEXT, P_BAND_OFF, P_BANDB_OFF in *.

(** ** the live count target_run+0x3b4 .. +0x3c4: a0 walks the cells from &V.h[|pre|] to s9 = &V.h[16], a1 accumulates
    "kind != 0", a2 scratch (11-15 P_tr_Vs.v:29) *)
Lemma tr_snap_loop : forall (post pre : list (Z * Z * Z)) (Q : machine_state -> Prop) (SPF cfg cfgl hA acc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> hA = SPF + 696 + 24 * Z.of_nat (length pre) ->
  rw_cells psegs m hA (hcells post) ->
  (length pre + length post = 16)%nat -> post <> [] ->
  Forall (fun e : Z * Z * Z => let '(kd, _, _) := e in 0 <= kd < 2^31) post ->
  0 <= acc <= Z.of_nat (length pre) ->
  (forall y12 : word,
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 1080)) (Z_to_bv 64 (acc + live_cnt 0 post)) y12 x13 x14
                          x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_SNAP_LOADS) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hA) (Z_to_bv 64 acc) x12 x13 x14
                       x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_SNAP_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction post as [|e post IH]; intros pre Q SPF cfg cfgl hA acc m F fc x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31
    SP0 SPB EhA RW LEN NE FA ACC K; [exfalso; apply NE; reflexivity|].
  unf.
  change (e :: post) with ([] ++ e :: post) in RW. apply (proj1 (hcells_split3 psegs _ _ [] e post)) in RW. destruct RW as (_ & VE & RW2). cbn [Datatypes.length Z.of_nat] in VE, RW2.
  rewrite Z.mul_0_r, Z.add_0_r in VE, RW2. unfold hcell in VE.
  destruct e as [[kd p] n]. apply Forall_cons_iff in FA. destruct FA as [KD FA]. cbn [fst snd] in KD.
  cbn [Datatypes.length] in LEN.
  (* lw a2 ; addi a0 ; snez a2 ; addw a1 *)
  zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep.
  assert (BE : Z.b2z (0 <? kd) = (if live_hit 0 kd then 1 else 0)).
  { unfold live_hit. cbn [Z.eqb orb andb]. destruct (Z.ltb_spec 0 kd); destruct (Z.eqb_spec kd 0); cbn; lia. }
  rewrite BE.
  set (b := if live_hit 0 kd then 1 else 0) in *.
  assert (BR : 0 <= b <= 1) by (subst b; destruct (live_hit 0 kd); lia).
  rewrite (swrap32_id (acc + b)) by lia.
  (* bne a0,s9 *)
  zstep.
  destruct post as [|e' post'].
  - cbn [Datatypes.length Nat.add] in LEN. br_f Br. clear Br. cbn [live_cnt] in K. rewrite Z.add_0_r in K. subst b.
    replace (hA + 24) with (SPF + 1080) by lia. apply K.
  - cbn [Datatypes.length Nat.add] in LEN. br_t Br. clear Br.
    eapply (IH (pre ++ [(kd, p, n)]) Q SPF cfg cfgl (hA + 24)); try first [exact SP0| exact SPB| discriminate| exact FA| lia].
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + replace (hA + 24) with (hA + Z.of_nat 24) by lia. exact RW2.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. pose proof (live_cnt_range 0 (e' :: post')) as LR. lia.
    + intros y12. cbn [live_cnt] in K. subst b. rewrite <- Z.add_assoc. apply K.
Qed.

(** ** V_snap head, target_run+0x3ac -> the digest line's [jal dsl_vnote] (ra target_run+0x3f0): a1 := live (the count),
    a2..a7 the six state words, live on the stack at SPF, a1 := the digest format (band A, SPF+120) (11-15 P_tr_Vs.v:72) *)
Lemma tr_VS_head : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (k : pconst) (af rep : Z) (v : vmc) (z0 : Z) (scr : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> VAT psegs m (SPF + 504) v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m SPF [C8 (Z_to_bv 64 z0); CB 40 scr] ->
  rw_cells psegs m (SPF + P_BAND_OFF) (const_cells k af rep) ->
  let live := live_cnt 0 (mv_h v) in
  (forall m', munch [(SPF, SPF + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' SPF [C8 (Z_to_bv 64 live); CB 40 scr] -> VAT psegs m' (SPF + 504) v ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_SNAP_INIT) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 P_FMT_SNAP)
                          (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 (mv_steps v)) (Z_to_bv 64 (mv_n_ok v)) (Z_to_bv 64 (mv_n_liberr v)) (Z_to_bv 64 (mv_n_skip v))
                          (Z_to_bv 64 (mv_last_rc v)) x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_SNAP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI SCR BA. cbv zeta. intros K. unf. unfold const_cells in BA.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  pose proof (wf_digest v WF) as R1. pose proof (wf_steps v WF) as R2. pose proof (wf_n_ok v WF) as R3. pose proof (wf_n_liberr v WF) as R4.
  pose proof (wf_n_skip v WF) as R5. pose proof (wf_last_rc v WF) as R6. unfold zu64, zi31 in R1, R2, R3, R4, R5, R6.
  pose proof (munch_refl [(SPF, SPF + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* li a1,0 ; mv a0,s6 *)
  zstep. zstep.
  pose proof V as V0. apply (proj1 (VAT_hsplit psegs _ (SPF + 504) v HL)) in V0. destruct V0 as (VLO & VH & VHI).
  assert (E696 : SPF + 696 = SPF + 696 + 24 * Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  assert (ACC0 : 0 <= 0 <= Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  eapply (tr_snap_loop (mv_h v) [] Q SPF cfg cfgl (SPF + 696)); [exact SP0| exact SPB| exact E696| replace (SPF + 696) with (SPF + 504 + 192) by lia; exact VH
    | rewrite HL; reflexivity| intros E0; rewrite E0 in HL; cbn in HL; lia
    | eapply Forall_impl; [| exact HWF]; intros [[kd' p'] n'] H; cbn in H |- *; unfold zi31, zu64 in H; lia
    | exact ACC0|].
  intros y12. unf. rewrite Z.add_0_l.
  pose proof (live_cnt_range 0 (mv_h v)) as GR. rewrite HL in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
  set (live := live_cnt 0 (mv_h v)) in *.
  clear VLO VH VHI. vat_open V.
  (* lw last_rc ; ld digest steps ok err skip ; addi a0 ; sd live ; ld a1 (band A: the digest format) ; jal *)
  zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [exact MU| exact WM| exact MI| exact SCR| vat_close; exact V].
Qed.

(** target_run+0x3f0: i := 0 (s0) ; ptr := s6 = &V.h[0] (s1) (11-15 P_tr_Vs.v:109) *)
Lemma tr_VS_init : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 (SPF + 696)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_SNAP_ITER) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_SNAP_INIT) fc None m (seg_rom psegs)).
Proof. intros until x31. intros K. unf. zstep. zstep. exact K. Qed.

(** the [j target_run+0x48c] stub after the ser=- line (11-15 P_tr_Vs.v:116) *)
Lemma tr_N_stub : forall (Q : machine_state -> Prop) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evt psegs Q (MS R F (Z_to_bv 64 P_SNAP_NEXT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS R F (Z_to_bv 64 P_SNAP_NOSER_RA) fc None m (seg_rom psegs)).
Proof. intros Q R F fc m K. unf. zstep. exact K. Qed.

(** target_run+0x48c: ptr += 24 (s1) ; i++ (s0) ; ptr != s9 -> the next slot | -> join (via the [j] at target_run+0x498)
    (11-15 P_tr_Vs.v:122) *)
Lemma tr_VS_next : forall (Q : machine_state -> Prop) (SPF cfg cfgl i : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> 0 <= i < 16 ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (i + 1)) (Z_to_bv 64 (SPF + 696 + 24 * (i + 1))) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26
                       x28 x29 x30 x31) F (Z_to_bv 64 (if i + 1 <? 16 then P_SNAP_ITER else P_JOIN)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 696 + 24 * i)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26
                       x28 x29 x30 x31) F (Z_to_bv 64 P_SNAP_NEXT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB IR K. unf.
  zstep. replace (SPF + 696 + 24 * i + 24) with (SPF + 696 + 24 * (i + 1)) by lia.
  zstep. rewrite (swrap32_id (i + 1)) by lia.
  zstep. destruct (Z.lt_ge_cases (i + 1) 16) as [LT|GE].
  - br_t Br. clear Br. replace (i + 1 <? 16) with true in K by (symmetry; apply Z.ltb_lt; lia). exact K.
  - br_f Br. clear Br. replace (i + 1 <? 16) with false in K by (symmetry; apply Z.ltb_ge; lia). zstep. exact K.
Qed.

(** ** one slot of the      loop, target_run+0x3f8: dead -> target_run+0x48c unchanged | S := {basis, 0, 0}; at
    [jal dsl_serialize] (ra target_run+0x41c) (11-15 P_tr_Vs.v:138) *)
Lemma tr_VS_iter : forall (Q : machine_state -> Prop) (SPF cfg cfgl i kd p n h0 n0 t0 : Z) (rest : list byte) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> VAT psegs m (SPF + 504) v -> vmc_wf v -> mem_inv psegs m -> 0 <= i < 16 ->
  nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> rw_cells psegs m (SPF + 264) (ser_cells h0 n0 t0 rest) ->
  (kd = 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 696 + 24 * i)) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                          x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_SNAP_NEXT) fc None m (seg_rom psegs))) ->
  (kd <> 0 -> forall m', rw_cells psegs m' (SPF + 264) (ser_cells P_FNV_BASIS 0 0 rest) -> munch [(SPF + 264, SPF + 284)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     VAT psegs m' (SPF + 504) v ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_SNAP_RET) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 696 + 24 * i)) (Z_to_bv 64 kd) (Z_to_bv 64 p) (Z_to_bv 64 n)
                          (Z_to_bv 64 (SPF + 264)) x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_SERIALIZE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 696 + 24 * i)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26
                       x28 x29 x30 x31) F (Z_to_bv 64 P_SNAP_ITER) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI IR NTH HS KD KL. unf. unfold ser_cells in HS.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (munch_refl [(SPF + 264, SPF + 284)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof V as V0.
  apply (proj1 (VAT_hsplit psegs m (SPF + 504) v HL)) in V0. destruct V0 as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegs m (SPF + 504 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  replace (SPF + 504 + 192 + 24 * i) with (SPF + 696 + 24 * i) in VE by lia.
  remember (SPF + 696 + 24 * i) as hA eqn:EhA.
  (* lw a0 (kd) ; beqz a0 *)
  zstep. rewrite (sx32_small kd) by lia. zstep.
  destruct (Z.eq_dec kd 0) as [K0|KN].
  { br_t Br. clear Br. subst kd. apply (KD eq_refl). }
  br_f Br. clear Br.
  (* ld a1 (p) ; ld a2 (n) ; sd s3 (basis) ; sd 0 ; sw 0 ; addi a3 ; jal *)
  clear VLO VH1 VH2 VHI. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (KL KN); [exact HS| exact MU| exact WM| exact MI|].
  unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia].
Qed.

(** ** after dsl_serialize, target_run+0x41c: r != 0 -> the ser=- line (ra target_run+0x438) | close + the slot line (ra
    target_run+0x48c); r2 UBSan: the prime is read from band B (SPF+256), the suffix is set in a6 (11-15 P_tr_Vs.v:175) *)
Lemma tr_VS_ret : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (k : pconst) (rep : Z) (i r kd p n h n' t : Z) (rest : list byte) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> VAT psegs m (SPF + 504) v -> vmc_wf v -> mem_inv psegs m -> 0 <= i < 16 ->
  nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> rw_cells psegs m (SPF + 264) (ser_cells h n' t rest) ->
  rw_cells psegs m (SPF + P_BANDB_OFF) (const_cellsB k rep) ->
  0 <= h < 2^64 -> 0 <= n' < 2^64 -> (t = 0 \/ t = 1) -> 0 <= r < 2^64 ->
  (r <> 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_SNAP_NOSER_RA) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 696 + 24 * i)) (Z_to_bv 64 (SPF + 504))
                          (Z_to_bv 64 P_FMT_SNAP_SLOT_NONE) (Z_to_bv 64 i) (Z_to_bv 64 kd) x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (r = 0 -> forall m', rw_cells psegs m' (SPF + 264) (ser_cells (ser_h' h t) n' t rest) -> munch [(SPF + 264, SPF + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     VAT psegs m' (SPF + 504) v ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_SNAP_NEXT) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 696 + 24 * i)) (Z_to_bv 64 (SPF + 504))
                          (Z_to_bv 64 P_FMT_SNAP_SLOT) (Z_to_bv 64 i) (Z_to_bv 64 kd) (Z_to_bv 64 n') (Z_to_bv 64 (ser_h' h t)) (Z_to_bv 64 (sfx_str (negb (t =? 0))))
                          x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_SNAP_RET) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 696 + 24 * i)) (Z_to_bv 64 r) x11 x12 x13 x14
                       x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_SNAP_RET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI IR NTH HS BB HR NR TR RR KN KS. unf. unfold ser_cells in HS. unfold const_cellsB in BB.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (munch_refl [(SPF + 264, SPF + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof V as V0.
  apply (proj1 (VAT_hsplit psegs m (SPF + 504) v HL)) in V0. destruct V0 as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegs m (SPF + 504 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  replace (SPF + 504 + 192 + 24 * i) with (SPF + 696 + 24 * i) in VE by lia.
  remember (SPF + 696 + 24 * i) as hA eqn:EhA. clear VLO VH1 VH2 VHI.
  (* beqz a0 (r) *)
  zstep.
  destruct (Z.eq_dec r 0) as [R0|RN].
  2:{ br_f Br. clear Br. (* lw a3 (kd) ; auipc ; addi a1 (fmt) ; addi a0 ; mv a2,s0 ; jal *)
      zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. apply (KN RN). }
  br_t Br. clear Br. subst r.
  (* lw a0 (t) ; ld a1 (h) ; snez a2 ; xor a1 ; ld a2 (prime, band B) ; mul a5 ; sd a5 (h') *)
  zstep. rewrite (sx32_small t) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
  replace (Z.b2z (0 <? t)) with t in * by (destruct TR as [-> | ->]; reflexivity).
  replace (Z_to_bv 64 (Z.lxor h t * 1099511628211) : word) with (Z_to_bv 64 (ser_h' h t) : word) in * by (unfold ser_h', P_FNV_PRIME; apply Z_to_bv_mod64).
  (* beqz a0 (t) ; [t <> 0: auipc ; addi a6 (" trunc") ; j] [t = 0: auipc ; addi a6 ("")] ;
     target_run+0x470: lw a3 (kd) ; ld a4 (n) ; auipc ; addi a1 (fmt) ; addi a0 ; mv a2,s0 ; jal *)
  zstep.
  destruct (Z.eq_dec t 0) as [T0|T1].
  - br_t Br. clear Br. zstep. zstep. zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
    subst t. cbn [Z.eqb negb sfx_str] in KS. unf. eapply (KS eq_refl); [exact HS| exact MU| exact WM| exact MI|].
    unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia].
  - br_f Br. clear Br. zstep. zstep. zstep. zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (t =? 0) with false in KS by (symmetry; apply Z.eqb_neq; exact T1). cbn [negb sfx_str] in KS. unf. eapply (KS eq_refl); [exact HS| exact MU| exact WM| exact MI|].
    unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia].
Qed.

(* ===================================================================== *)
(** * Part 2: pure helpers with no built r2 UBSan twin (          ), under their 11-15 names                             *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/P_fr_u0.v:46 *)
Lemma implMD_bind_eval : forall {A B} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (d : DS) (a : A) (d' : DS) st Q ms,
  m0 d st = Monad.mret (a, d') st -> implM psegs (k a d') st Q ms -> implM psegs (bindD m0 k d) st Q ms.
Proof. intros A B m0 k d a d' st Q ms E H. unfold implM, bindD, Monad.mbind in *. rewrite E. cbn [Monad.mret ebind fst snd]. exact H. Qed.

(** 11-15 D17b/DP/Sp/P_vop_lib.v:31 *)
Lemma bindD_pure_eval : forall {A B} (h : DS -> A * DS) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) d s,
  bindD (pureD h) f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B h f d s. unfold bindD, pureD. rewrite Monad.mbind_mret. destruct (h d); reflexivity. Qed.

(** 11-15 P_vop_lib.v:171-179 (ser_val: the site file's, sites/du/ser_siteP_r2.v = P_vop_lib.v:161) *)
Definition ser_refuses (p : option DslZlib.zobj) : bool :=
  match p with Some (DslZlib.ZO_def _ ds) => dslp_win13 ds | _ => false end.
Lemma z_serD_eval : forall zser_def zser_inf kind p n (d : DS) s, ser_refuses p = false ->
  @z_serD PState bptr ps_so set_so_ps zser_def zser_inf kind p n d s = Monad.mret (ser_val zser_def zser_inf d p n, d) s.
Proof.
  intros zser_def zser_inf kind p n d s NR. unfold z_serD, ser_val.
  destruct p as [[bs|bs|z ds|z st]|]; try reflexivity; cbn [ser_refuses] in NR; try (rewrite NR; cbv iota);
    (unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget; rewrite bindD_pure_eval; reflexivity).
Qed.

(** 11-15 D17b/DP/Sp/P_fr_note.v:82-100 (renderer lengths) *)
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
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

(** 11-15 P_fr_note.v:114 (vnote_d_same), over the site's vnote_d_r2 (sites/du/note_siteG_r2.v = 11-15 vnote_d) *)
Lemma vnote_d_same : forall fold l (d : DS),
  d_arena (vnote_d_r2 fold l d) = d_arena d /\ d_h (vnote_d_r2 fold l d) = d_h d /\ d_t (vnote_d_r2 fold l d) = d_t d
  /\ d_blocks (vnote_d_r2 fold l d) = d_blocks d /\ d_prog (vnote_d_r2 fold l d) = d_prog d /\ d_cfg (vnote_d_r2 fold l d) = d_cfg d
  /\ d_sched32 (vnote_d_r2 fold l d) = d_sched32 d /\ d_alloc_n (vnote_d_r2 fold l d) = d_alloc_n d
  /\ d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d /\ d_live (vnote_d_r2 fold l d) = d_live d.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
(** 11-15 D17b/DP/Sp/P_fr_vop.v:97, over vnote_d_r2 (as              's r2 plain copy) *)
Lemma dconst_vnote_d : forall K b l (d : DS), dconst K d -> dconst K (vnote_d_r2 b l d).
Proof. intros K b l d H. unfold vnote_d_r2. destruct (d_terse d); [| destruct (_ <? _)]; unfold dconst in *; dvcbn; exact H. Qed.
(** 11-15 P_fr_vsnap.v:104, over vnote_d_r2 *)
Lemma vnote_d_out_bytes : forall b l (d : DS), d_out_bytes (vnote_d_r2 b l d) = d_out_bytes d + zlength l.
Proof. intros b l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; reflexivity. Qed.

(** 11-15 D17b/DP/Sp/P_tr_Vo.v:43-80: the S struct over the line buffer, [CB 240] re-read as h / n / truncated / 220 junk, and back *)
Lemma junk4_C4 : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (zjunk bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le4. rewrite app_nil_r.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  assert (R : 0 <= zjunk bs < 2^32).
  { unfold zjunk. rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma line_recast_ser : forall m A (line : list byte), rw_cells psegs m A [CB 240 line] ->
  rw_cells psegs m A (ser_cells (zjunk (firstn 8 line)) (zjunk (firstn 8 (skipn 8 line))) (zjunk (firstn 4 (skipn 16 line))) (skipn 20 line)).
Proof.
  intros m A line H.
  assert (L : length line = 240%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold ser_cells. eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn. rewrite length_skipn. lia.
  - change (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line))); C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line)))); C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line)))); CB 220 (skipn 20 line)])
      with (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line)))] ++ cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line))))] ++ cells_bytes [C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line))))] ++ (skipn 20 line ++ [])).
    rewrite !junk8_C8, junk4_C4 by (rewrite ?length_firstn, ?length_skipn; lia). cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
    assert (E : forall l : list byte, firstn 8 l ++ (firstn 8 (skipn 8 l) ++ (firstn 4 (skipn 16 l) ++ skipn 20 l)) = l).
    { intros l. replace (skipn 20 l) with (skipn 4 (skipn 16 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 4 (skipn 16 l)).
      replace (skipn 16 l) with (skipn 8 (skipn 8 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 8 (skipn 8 l)). apply firstn_skipn. }
    rewrite ?app_assoc_reverse, <- ?app_assoc. first [apply E| symmetry; apply E].
Qed.
Lemma ser_recast_line : forall m A h n t rest, rw_cells psegs m A (ser_cells h n t rest) ->
  rw_cells psegs m A [CB 240 (le8 (Z_to_bv 64 h) ++ le8 (Z_to_bv 64 n) ++ le4 (Z_to_bv 64 t) ++ rest)].
Proof.
  intros m A h n t rest H.
  assert (L : length rest = 220%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, length_le4, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes ser_cells]. rewrite !app_nil_r, ?app_assoc_reverse, <- ?app_assoc. reflexivity.
Qed.

(** the scratch band's first word (the digest line's stack argument): 11-15 P_fr_vobj.v:312 (scr_recast2), :326 (scr2_recast),
    :163 (rw2_bytes_at) for the r2 UBSan 48-byte scratch band and ONE stored word (11-15: 96 bytes, two words) *)
Lemma scr_recast1 : forall m A (scr : list byte), rw_cells psegs m A [CB 48 scr] ->
  exists (z0 : Z) (rest : list byte), rw_cells psegs m A [C8 (Z_to_bv 64 z0); CB 40 rest].
Proof.
  intros m A scr H.
  assert (L : length scr = 48%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([] ++ CB (8 * 1) (firstn 8 scr) :: [CB 40 (skipn 8 scr)])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R. cbn [app] in R.
  pose proof (zjunks_length 1 (firstn 8 scr)) as LZ.
  destruct (zjunks 1 (firstn 8 scr)) as [|z0 [|z1 l]]; cbn in LZ; try lia.
  exists z0, (skipn 8 scr). exact R.
Qed.
Lemma scr1_recast : forall m A (w0 : word) (rest : list byte), rw_cells psegs m A [C8 w0; CB 40 rest] ->
  rw_cells psegs m A [CB 48 (le8 w0 ++ rest)].
Proof.
  intros m A w0 rest H.
  assert (L : length rest = 40%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.
Lemma rw1_bytes_at : forall m A (w0 : word) (rest : list byte),
  rw_cells psegs m A [C8 w0; CB 40 rest] -> bytes_at psegs m A (u64s [w0]).
Proof.
  intros m A w0 rest H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegs m A (u64s [w0]) (rest ++ [])) ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

(** 11-15 D17b/DP/Sp/P_fr_vsnap.v:92 *)
Lemma count_live_rel : forall (hp : option DslZlib.zobj -> Z -> Prop) (dh : list (handle DslZlib.zobj)) (mh : list (Z * Z * Z)),
  hs_rel hp dh mh -> Z.of_N (count_live dh) = live_cnt 0 mh.
Proof.
  intros hp dh. unfold count_live. induction dh as [|e dh IH]; intros [|[[kd p] n] mh] R; cbn [hs_rel] in R; try contradiction.
  - reflexivity.
  - destruct R as [[Ek [_ [_ En]]] R']. subst kd. cbn [live_cnt]. unfold live_hit. cbn [Z.eqb orb andb].
    destruct (negb (h_kind e =? 0)) eqn:EB.
    + rewrite list_basics.list.filter_cons_True by (rewrite EB; exact I). cbn [DslBytes.lengthN]. rewrite N2Z.inj_succ, (IH mh R').
      rewrite Bool.andb_true_r. lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite EB; exact id). rewrite (IH mh R'). rewrite Bool.andb_true_r. lia.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_vobj.v:291 (ser_close at the zlib target's limits: DSL_SER_MAX = 4194304) *)
Lemma ser_close_facts : forall (L : dsl_limits) (stream : list Z), DSL_SER_MAX L = 4194304%N ->
  let acc := firstn (Z.to_nat 4194304) stream in
  let t := (if zlength stream <=? 4194304 then 0 else 1) in
  sr_n (ser_close L stream) = N.of_nat (length acc)
  /\ sr_h (ser_close L stream) = ser_h' (DslBytes.fnv64 acc) t
  /\ sr_trunc (ser_close L stream) = negb (zlength stream <=? 4194304).
Proof.
  intros L stream EL. cbv zeta. unfold ser_close. rewrite EL.
  rewrite lsplitN_firstn_skipn. change 4194304%N with (Z.to_N 4194304). rewrite (Z_N_nat 4194304).
  assert (LS : length (@skipn DslBytes.byte (Z.to_nat 4194304) stream) = (length stream - Z.to_nat 4194304)%nat) by apply length_skipn.
  unfold zlength. cbv zeta.
  destruct (@skipn DslBytes.byte (Z.to_nat 4194304) stream) as [|b rest'] eqn:SK; cbn [length] in LS.
  - replace (Z.of_nat (length stream) <=? 4194304) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold ser_h', DslBytes.fnv_step, P_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
  - replace (Z.of_nat (length stream) <=? 4194304) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold ser_h', DslBytes.fnv_step, P_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_td.v:233-238 *)
Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

(** the three words of the r2 UBSan constant bands across a footprint that misses them *)
Ltac band_tr B MU WM :=
  let BC := fresh "BC" in let BA := fresh "BA" in let BB := fresh "BB" in
  pose proof B as (BC & BA & BB);
  split; [| split];
  [ eapply rw_cells_transport; [exact BC| exact MU| exact WM| cbn; lia]
  | eapply rw_cells_transport; [exact BA| exact MU| exact WM| cbn; lia]
  | eapply rw_cells_transport; [exact BB| exact MU| exact WM| cbn; lia] ].

(* ===================================================================== *)
(** * Part 3: the Section (11-15 P_fr_vsnap.v:38-420)                                                                    *)
(* ===================================================================== *)
Section FrVsnap.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** 11-15 P_fr_vsnap.v:47 *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  (** 11-15 P_fr_vsnap.v:48 *)
  Hypothesis TW : towrite_stmt.
  (** the dsl_vnote calls at target_run+0x3ec, +0x434, +0x488 (11-15 P_fr_note.v:423 note_siteP, used P_fr_vsnap.v:53;
      R3 site D17b/DU/Tr2/Sites/note_siteP_r2) *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.
  (** the dsl_serialize call at target_run+0x418 (11-15 P_fr_vobj.v:197 ser_siteP, used P_fr_vsnap.v:166; R3 site
      D17b/DU/Tr2/Sites/ser_siteP_r2) *)
  Hypothesis ser_siteP_r2 : ser_siteP_r2_stmt.
  (* minv_reframe (11-15 P_fr_lib.v:444, used P_fr_vsnap.v:272, :369) and minvc_reframe (11-15 PA_fr_lib.v:347, used
     P_fr_vsnap.v:162) are PROVED in the built       D17b/DU/Tr2/Sp/PA_fr_lib (RULING      imported, no site premise) *)

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation SER := (ser_siteP_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP).

  Ltac reframe_sides :=
    lazymatch goal with
    | |- pactx_ok _ => assumption
    | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
    | |- wbelow _ _ _ => unfold wbelow; repeat constructor; cbn; unfold P_LOCALS_OFF; lia
    | |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.wbelow _ _ _ =>
        unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold P_LOCALS_OFF; lia
    | |- Forall _ _ => repeat constructor; cbn; unfold P_LOCALS_OFF; lia
    | |- stk _ _ _ _ => eapply stk_transport_disjoint; [eassumption| eassumption| eassumption| cbn; lia]
    | |- PCONSTS_any _ _ => idtac
    | |- vm_rel _ _ _ _ _ => idtac
    | |- vm_wf _ => idtac
    | |- _ <= _ => unfold zlength in *; lia
    | |- _ => idtac
    end.

  Ltac close_note ra ED3 :=
    cbv beta; intros [[] ?d3] ?st3 ?ms3 PO;
    destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
    cbn [snd] in *; rewrite (ret_pc_even ra) by (cbn; lia).

  (* ------------------------------------------------------------------ *)
  (** ** frame and model facts (    copies)                              *)
  (* ------------------------------------------------------------------ *)
  (** 11-15 D17b/DP/Sp/P_fr_loop.v:51 (r2 UBSan frame 1312, AddrU) *)
  Lemma minv_machine : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrU.img_hi + 65536 <= ac_sp F /\ ac_sp F + 1312 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof.
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_td.v:90-127 (U_S08_TD's r2 UBSan copy) *)
  Lemma hs_rel_nth_error : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  (** 11-15 P_fr_td.v:242 *)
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
    pose proof (lr_kinds _ _ _ _ _ _ _ AMP m d ps LA LBL _ LR IN) as (KD & KI & K0 & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.

  (* presP_of_munch, presP_mono, presP_refl, presP_trans, minv_reframe:       's built D17b/DU/Tr2/Sp/P_fr_lib (11-15 P_fr_lib.v) *)

  (** 11-15 P_fr_vobj.v:150 *)
  Lemma rw_cells_presP : forall F (Wn : Z -> Prop) m m' A cs,
    presP F Wn m m' -> rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs PR [[Hwf HB] HW0] LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  (** 11-15 P_fr_vsnap.v:107, over vnote_d_r2 *)
  Lemma dinv_after_note : forall F (d : DS) b l st m, dinv d -> MINV F (vnote_d_r2 b l d) st m -> dinv (vnote_d_r2 b l d).
  Proof.
    intros F d b l st m DI (c & LA & LBL & errv & _ & _ & WF & _).
    pose proof (vnote_d_same b l d) as (EA & EH & ET & EB & EP & EC & ES & EN & EPC & EFE & EL).
    destruct DI as [W L A H0 HB HID]. constructor; [exact WF| rewrite EL, EA; exact L| rewrite EA; exact A| rewrite EH; exact H0| rewrite EH; exact HB| rewrite EB, EN; exact HID].
  Qed.

  (** the three frame bands outside the window V / S that dsl_serialize may write *)
  Lemma pconsts_presVS : forall F m m' k af rep, presP F (winVSP F) m m' -> ac_sp F + P_TR_FRAME <= 2^64 ->
    PCONSTS m (ac_sp F) k af rep -> PCONSTS m' (ac_sp F) k af rep.
  Proof.
    intros F m m' k af rep PR SPB (BC & BA & BB). unfold P_TR_FRAME in SPB.
    split; [| split]; (eapply (rw_cells_presP F (winVSP F)); [exact PR| eassumption| unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; lia
      | cbn; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; lia
      | cbn; unfold winVSP, winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; intros a Ha X; lia]).
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** one slot of the      loop (11-15 P_fr_vsnap.v:117-300)           *)
  (* ------------------------------------------------------------------ *)
  Definition slot_post (F : actxP) (K : spconst) (s : pslots) (sv : svregs) (m0 : mem) (d0 : DS) (i : Z)
      (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsP F y1 y5 y6 y7 (wz i) (wz (ac_sp F + 696 + 24 * i)) y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y28 y29 y30 y31)
               FR' (wz P_SNAP_NEXT) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m' /\ dconst K (snd r) /\ dinv (snd r)
      /\ d_out_bytes (snd r) <= d_out_bytes d0 + 239.

  Lemma snap_slot : forall F K (d : DS) st m s sv (i : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_ok F K -> MINV F d st m -> spriv F s sv m -> dconst K d -> dinv d -> d_out_bytes d + 239 < 2^63 -> frm0 fc -> 0 <= i < 16 ->
    implM psegs (snap_slotD ps_so set_so_ps TGT (Z.to_N i) d) st (slot_post F K s sv m d i)
      (MS (lregsP F x1 x5 x6 x7 (wz i) (wz (ac_sp F + 696 + 24 * i)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31)
          FR (wz P_SNAP_ITER) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros SP MI SPR DC DI OB FRM IR.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof DC as (DP & DCF & DR & DT & DSM).
    unfold lregsP, plregs, wz, P_V_OFF, P_TR_FRAME, ARM_STACK_P in *.
    pose proof SPR as ((scr & SCR) & (sc2 & SC2) & (sc3 & SC3) & BAND & (line & LINE) & (loc & LOC) & SAV).
    unfold P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in LINE, LOC, SAV.
    apply line_recast_ser in LINE.
    (* the model: handle_at *)
    unfold snap_slotD. unfold handle_at. apply implMD_pure_bind. cbn [fst snd].
    destruct (slot_facts F d c m (pws c) LA LBL i REL WF LR IR) as (kd & p & n & NTH & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
    rewrite <- EKD. apply implM_prefix.
    eapply (tr_VS_iter _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) i kd p n _ _ _ (skipn 20 line) c m FR fc); [lia| lia| exact V| exact WFC| exact MEMI| exact IR| exact NTH| exact LINE| |].
    - (* dead slot *)
      intros K0'. rewrite K0'. cbn [Z.eqb]. apply evt_done. apply implMD_ret. apply evt_done.
      unfold slot_post, lregsP, plregs, wz. do 21 eexists. split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|].
      cbn [fst snd]. split; [apply presP_refl|]. split; [exact DC|]. split; [exact DI| lia].
    - (* live slot: serialize, then one of the two lines *)
      intros KNZ m5 HS5 MU5 WM5 MI5 V5. replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact KNZ). apply evt_done.
      cbn [dtD_serialize zlib_targetDP zlib_targetD].
      set (e := nthN (Z.to_N i) (d_h d) h_empty) in *.
      eapply (implMD_bind_eval _ _ d (ser_val zser_def zser_inf d (h_p e) (h_n e)) d st); [apply z_serD_eval; unfold ser_refuses; destruct (h_p e) as [[bs|bs|z ds|z ist]|] eqn:EPe; try reflexivity;
        exact (lr_ser_nowin13 _ _ _ _ _ _ _ AMP m d (pws c) LA LBL (Z.to_N i) z ds LR EPe)|].
      assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU5| exact WM5| cbn; lia]).
      assert (BAND5 : PCONSTS m5 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)) by (unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *; band_tr BAND MU5 WM5).
      assert (MIC5 : MemInvPc librep hp F d st m5 c).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.minvc_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d st m m5 _ c c LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU5| exact WM5| exact MI5| exact ST5| exact V5| reflexivity].
        all: reframe_sides. exists (ps_af s), (ps_rep s). exact BAND5. }
      pose proof (SER F K d st m5 c i kd p n (skipn 20 line) P_SER_RA_SNAP x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 (ac_sp F + 696 + 24 * i)) x14 x15 x16 x17
                    x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                    (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 16) (Z_to_bv 64 1) x28 x29 x30 x31 FR fc
                    SP DC DI MIC5 HS5 IR NTH KNZ (or_introl eq_refl) FRM) as SITE.
      cbv zeta in SITE. fold e in SITE. destruct SITE as (EKe & ENe & EV).
      assert (PR5 : presP F (winF F) m m5).
      { eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU5| exact WM5| unfold wbelow, P_TR_FRAME; repeat constructor; cbn; lia]. }
      assert (SCR5 : rw_cells psegs m5 (ac_sp F) [CB 48 scr]) by (eapply rw_cells_transport; [exact SCR| exact MU5| exact WM5| cbn; lia]).
      assert (SC25 : rw_cells psegs m5 (ac_sp F + 64) [CB 32 sc2]) by (eapply rw_cells_transport; [exact SC2| exact MU5| exact WM5| cbn; lia]).
      assert (SC35 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3]) by (eapply rw_cells_transport; [exact SC3| exact MU5| exact WM5| cbn; lia]).
      assert (LOC5 : rw_cells psegs m5 (ac_sp F + 1152) [CB 56 loc]) by (eapply rw_cells_transport; [exact LOC| exact MU5| exact WM5| cbn; lia]).
      assert (SAV5 : rw_cells psegs m5 (ac_sp F + 1208) (sv_cells sv)) by (eapply rw_cells_transport; [exact SAV| exact MU5| exact WM5| unfold sv_cells, saves_cells; cbn; lia]).
      apply implM_prefix. unfold wz in EV. unfold P_SER_RA_SNAP in EV |- *.
      eapply evt_cut; [exact EV|]. clear EV.
      intros ms6 (r & u0 & u1 & u2 & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3 & u4 & u5 & u6 & FR6 & fc6 & m6 & -> & FRM6 & MI6 & PRS6 & REST6 & CASE6).
      pose proof MI6 as MI6c. destruct MI6 as (c6 & LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BANDA6 & CH6 & SC6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
      pose proof (minv_machine F K d st m6 c6 LA6 LBL6 SP DC V6 REL6 WF6 CH6 HP6) as (WFC6 & _).
      assert (PRS6F : presP F (winF F) m5 m6) by (eapply presP_mono; [| exact PRS6]; unfold winVSP, winVP, winF, P_V_OFF, P_S_OFF, P_TR_FRAME; intros a Ha; lia).
      assert (VSOUT : forall A0 n0, ac_sp F <= A0 -> (A0 + n0 <= ac_sp F + 264 \/ ac_sp F + 1152 <= A0) -> forall a, A0 <= a < A0 + n0 -> ~ winVSP F a)
        by (intros A0 n0 HA0 HN a Ha X; unfold winVSP, winVP, P_V_OFF, P_S_OFF in X; lia).
      assert (SCR6 : rw_cells psegs m6 (ac_sp F) [CB 48 scr]) by (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SCR5| lia| cbn; lia| apply VSOUT; cbn; lia]).
      assert (SC26 : rw_cells psegs m6 (ac_sp F + 64) [CB 32 sc2]) by (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SC25| lia| cbn; lia| apply VSOUT; cbn; lia]).
      assert (SC36 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]) by (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SC35| lia| cbn; lia| apply VSOUT; cbn; lia]).
      assert (LOC6 : rw_cells psegs m6 (ac_sp F + 1152) [CB 56 loc]) by (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact LOC5| lia| cbn; lia| apply VSOUT; cbn; lia]).
      assert (SAV6 : rw_cells psegs m6 (ac_sp F + 1208) (sv_cells sv)).
      { eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SAV5| lia| unfold sv_cells, saves_cells; cbn; lia| apply VSOUT; unfold sv_cells, saves_cells; cbn; lia]. }
      assert (BAND6 : PCONSTS m6 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)) by (eapply pconsts_presVS; [exact PRS6| unfold P_TR_FRAME; lia| exact BAND5]).
      (* S after the call *)
      assert (HS6 : exists h6 n6 t6, rw_cells psegs m6 (ac_sp F + 264) (ser_cells h6 n6 t6 (skipn 20 line)) /\ 0 <= h6 < 2^64 /\ 0 <= n6 < 2^64 /\ (t6 = 0 \/ t6 = 1) /\ 0 <= r < 2^64
                    /\ match ser_val zser_def zser_inf d (h_p e) (h_n e) with
                       | Some stream => r = 0 /\ h6 = DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream) /\ n6 = zlength (firstn (Z.to_nat 4194304) stream)
                                        /\ t6 = (if zlength stream <=? 4194304 then 0 else 1)
                       | None => r = 1 end).
      { unfold P_S_OFF in REST6. replace (ac_sp F + 264 + 20) with (ac_sp F + 284) in REST6 by lia.
        destruct (ser_val zser_def zser_inf d (h_p e) (h_n e)) as [stream|].
        - destruct CASE6 as [R0 PSN]. unfold PS_cellsN, P_S_OFF, wz in PSN. cbv zeta in PSN.
          exists (DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream)), (zlength (firstn (Z.to_nat 4194304) stream)), (if zlength stream <=? 4194304 then 0 else 1).
          pose proof (KitFacts.fnv_fold_range (firstn (Z.to_nat 4194304) stream) DslBytes.fnv_basis ltac:(unfold DslBytes.fnv_basis; lia)) as FR64.
          assert (LF : zlength (firstn (Z.to_nat 4194304) stream) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
          pose proof (zlength_nonneg' (firstn (Z.to_nat 4194304) stream)) as LF0.
          split.
          { unfold ser_cells. change ([C8 (Z_to_bv 64 ?a); C8 (Z_to_bv 64 ?b); C4 (Z_to_bv 64 ?t); CB 220 ?rs]) with ([C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 b); C4 (Z_to_bv 64 t)] ++ [CB 220 rs]).
            apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact PSN|]. cbn [cells_size csize Nat.add]. replace (ac_sp F + 264 + Z.of_nat 20) with (ac_sp F + 284) by lia. exact REST6. }
          split; [unfold DslBytes.fnv64 in *; exact FR64|]. split; [lia|]. split; [destruct (zlength stream <=? 4194304); lia|]. split; [lia|].
          split; [exact R0|]. split; [reflexivity|]. split; reflexivity.
        - destruct CASE6 as [R1 PS0']. exists P_FNV_BASIS, 0, 0.
          split.
          { unfold ser_cells, wz, P_S_OFF in *. change ([C8 (Z_to_bv 64 P_FNV_BASIS); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 220 (skipn 20 line)]) with ([C8 (Z_to_bv 64 P_FNV_BASIS); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ++ [CB 220 (skipn 20 line)]).
            apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact PS0'|]. cbn [cells_size csize Nat.add]. replace (ac_sp F + 264 + Z.of_nat 20) with (ac_sp F + 284) by lia. exact REST6. }
          unfold P_FNV_BASIS. split; [lia|]. split; [lia|]. split; [left; reflexivity|]. split; [lia| exact R1]. }
      destruct HS6 as (h6 & n6 & t6 & HS6 & H6R & N6R & T6R & RR & CASE).
      (* slot i of the NEW cell record *)
      destruct (slot_facts F d c6 m6 (pws c6) LA6 LBL6 i REL6 WF6 LR6 IR) as (kd6 & p6 & n6' & NTH6 & EKD6 & _ & _ & EN6' & _).
      assert (EK6 : kd6 = kd) by (rewrite EKD6, EKD; reflexivity). rewrite EK6 in NTH6. clear EK6 EKD6.
      pose proof (udecZ_length i) as LN1. pose proof (sdecZ_length kd) as LN2.
      pose proof BAND6 as (_ & _ & BB6).
      eapply (tr_VS_ret _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_k F) (ps_rep s) i r kd p6 n6' h6 n6 t6 (skipn 20 line) c6 m6 FR6 fc6);
        [lia| lia| exact V6| exact WFC6| exact MEMI6| exact IR| exact NTH6| exact HS6| exact BB6| exact H6R| exact N6R| exact T6R| exact RR| |].
      + (* ser=- *)
        intros RNZ. destruct (ser_val zser_def zser_inf d (h_p e) (h_n e)) as [stream|]; [destruct CASE as [R0 _]; exfalso; lia|].
        apply evt_done.
        assert (SPR6 : spriv F s sv m6).
        { split; [exists scr; exact SCR6|]. split; [exists sc2; exact SC26|]. split; [exists sc3; exact SC36|]. split; [exact BAND6|].
          split; [eexists; unfold P_S_OFF; apply ser_recast_line; exact HS6|]. split; [exists loc; exact LOC6| exact SAV6]. }
        eapply implM_post_evt.
        { eapply (NOTE F K d st m6 s sv FMT_snap_slot_noser _ [PA_i (Z.of_N (Z.to_N i)); PA_i kd] P_FMT_SNAP_SLOT_NONE []);
            [ exact SP | exact MI6c | exact SPR6 | exact DC
            | vm_compute; reflexivity
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; rewrite !Z2N.id by lia; split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| exact I]]
            | apply line_snap_slot_noser; lia
            | vm_compute; reflexivity
            | unfold zlength, udecN; rewrite !length_app; rewrite ?Z2N.id by lia; cbn [length DslBytes.s]; lia
            | unfold udecN; rewrite ?Z2N.id by lia; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM6 ]. }
        close_note (addr! (AddrU.f_target_run + 0x438)) ED3.
        eapply tr_N_stub. apply evt_done.
        unfold slot_post, lregsP, plregs, wz. do 21 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
        split; [eapply presP_trans; [exact PR5| eapply presP_trans; [exact PRS6F| exact PR3]]|].
        cbn [fst snd]. split; [rewrite ED3; apply dconst_vnote_d; exact DC|]. split; [rewrite ED3; eapply dinv_after_note; [exact DI| rewrite <- ED3; exact MI3]|].
        rewrite ED3, vnote_d_out_bytes. unfold zlength. rewrite length_firstn. lia.
      + (* the slot line *)
        intros R0 m7 HS7 MU7 WM7 MI7 V7. destruct (ser_val zser_def zser_inf d (h_p e) (h_n e)) as [stream|]; [| exfalso; lia].
        destruct CASE as (_ & EH6 & EN6 & ET6).
        apply evt_done.
        destruct (ser_close_facts (dtD_limits TGT) stream eq_refl) as (SRN & SRH & SRT). rewrite SRN, SRH, SRT. rewrite <- ET6, <- EH6.
        set (acc := firstn (Z.to_nat 4194304) stream) in *. clearbody acc.
        set (h' := ser_h' h6 t6) in *.
        set (gN := N.of_nat (length acc)) in *.
        assert (EG : Z.of_N gN = n6) by (subst gN; rewrite nat_N_Z, EN6; unfold zlength; reflexivity).
        assert (HR7 : 0 <= h' < 2^64) by (subst h'; unfold ser_h'; apply Z.mod_pos_bound; lia).
        subst t6. destruct (zlength stream <=? 4194304) eqn:ZLE; cbn [negb Z.eqb sfx_str] in h' |- *.
        all: lazymatch goal with |- context [hex16 ?hh ++ ?sx ++ [10]] =>
               pose (sfx := sx); change (hex16 hh ++ sx ++ [10]) with (hex16 hh ++ sfx ++ [10]) end.
        1: pose (sfxw := P_STR_EMPTY). 2: pose (sfxw := P_STR_TRUNC).
        all: assert (LSFX : zlength sfx <= 16) by (subst sfx; cbv; discriminate).
        all: assert (ASFX : arg_static_r2 (Z_to_bv 64 sfxw) (PA_s sfx)) by (subst sfx sfxw; vm_compute; reflexivity).
        all: assert (BSFX : Forall (fun c0 : Z => 0 <= c0 < 256) sfx) by (subst sfx; repeat first [apply bytes_ok_s| apply bytes_ok_nil]).
        all: clearbody sfx.
        all: assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU7| exact WM7| cbn; lia]).
        all: assert (BAND7 : PCONSTS m7 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)) by (unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *; band_tr BAND6 MU7 WM7).
        all: assert (LOC7 : rw_cells psegs m7 (ac_sp F + 1152) [CB 56 loc]) by (eapply rw_cells_transport; [exact LOC6| exact MU7| exact WM7| cbn; lia]).
        all: assert (SAV7 : rw_cells psegs m7 (ac_sp F + 1208) (sv_cells sv)) by (eapply rw_cells_transport; [exact SAV6| exact MU7| exact WM7| unfold sv_cells, saves_cells; cbn; lia]).
        all: assert (SCR7 : rw_cells psegs m7 (ac_sp F) [CB 48 scr]) by (eapply rw_cells_transport; [exact SCR6| exact MU7| exact WM7| cbn; lia]).
        all: assert (SC27 : rw_cells psegs m7 (ac_sp F + 64) [CB 32 sc2]) by (eapply rw_cells_transport; [exact SC26| exact MU7| exact WM7| cbn; lia]).
        all: assert (SC37 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3]) by (eapply rw_cells_transport; [exact SC36| exact MU7| exact WM7| cbn; lia]).
        all: assert (MINV7 : MINV F d st m7) by
         (eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d st m6 m7 _ c6 c6 LA6 LBL6 errv6);
            try first [exact V6| exact REL6| exact WF6| exact CH6| exact SC6| exact HP6| exact LR6| exact AEF6| exact SO6| exact PAY6| exact CFG6| exact IB16| exact IB26| exact IB36
                      | exact ERR6| exact UP6| exact UR6| exact AUX6| exact AOK| exact MU7| exact WM7| exact MI7| exact ST7| exact V7| reflexivity];
          reframe_sides; exists (ps_af s), (ps_rep s); exact BAND7).
        all: assert (SPR7 : spriv F s sv m7) by
         (split; [exists scr; exact SCR7|]; split; [exists sc2; exact SC27|]; split; [exists sc3; exact SC37|]; split; [exact BAND7|];
          split; [eexists; unfold P_S_OFF; apply ser_recast_line; exact HS7|]; split; [exists loc; exact LOC7| exact SAV7]).
        all: pose proof (udecZ_length (Z.of_N gN)) as LN5; pose proof (hex16_length h') as LN6.
        all: eapply implM_post_evt.
        1,3: eapply (NOTE F K d st m7 s sv FMT_snap_slot _ [PA_i (Z.of_N (Z.to_N i)); PA_i kd; PA_lu (Z.of_N gN); PA_lu h'; PA_s sfx] P_FMT_SNAP_SLOT []);
            [ exact SP | exact MINV7 | exact SPR7 | exact DC
            | vm_compute; reflexivity
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; rewrite !Z2N.id by lia;
              split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [lia| split; [lia| split; [exact ASFX| exact I]]]]]
            | apply line_snap_slot; lia
            | vm_compute; reflexivity
            | unfold zlength, udecN; rewrite !length_app, LN6; rewrite ?Z2N.id by lia; cbn [length DslBytes.s]; unfold zlength in LSFX; lia
            | unfold udecN; rewrite ?Z2N.id by lia; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_hex16| exact BSFX| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM6
            | .. ].
        all: close_note (addr! (AddrU.f_target_run + 0x48c)) ED3.
        all: apply evt_done.
        all: unfold slot_post, lregsP, plregs, wz; do 21 eexists; split; [reflexivity|]; split; [exact FRM3|]; split; [exact MI3|]; split; [exact SPR3|].
        all: split; [eapply presP_trans; [exact PR5| eapply presP_trans; [exact PRS6F| eapply presP_trans; [| exact PR3]]]|].
        2,4: cbn [fst snd]; split; [rewrite ED3; apply dconst_vnote_d; exact DC|]; split; [rewrite ED3; eapply dinv_after_note; [exact DI| rewrite <- ED3; exact MI3]|]; rewrite ED3, vnote_d_out_bytes; unfold zlength; rewrite length_firstn; lia.
        all: eapply (presP_of_munch F st (LA6 ++ LBL6)); [exact HP6| lia| exact MU7| exact WM7| unfold wbelow, P_TR_FRAME; repeat constructor; cbn; lia].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the slot loop: [mrep_aux cnt i snap_slotD], cnt slots to go from slot i (i in s0, &V.h[i] in s1) to the join
      (11-15 P_fr_vsnap.v:304-339) *)
  (* ------------------------------------------------------------------ *)
  Definition loop_post (F : actxP) (s : pslots) (sv : svregs) (m0 : mem) (r : list unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsP F y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y28 y29 y30 y31) FR' (wz P_JOIN) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m'.

  Lemma snap_loop : forall cnt F K sv m0 (i : Z) acc (d : DS) st s
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    spctx_ok F K -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i ->
    frm0 fc -> MINV F d st m -> spriv F s sv m -> presP F (winF F) m0 m -> dinv d -> dconst K d ->
    d_out_bytes d + 239 * Z.of_nat cnt < 2^63 ->
    implM psegs (mrep_aux cnt (Z.to_N i) (snap_slotD ps_so set_so_ps TGT) acc d) st (loop_post F s sv m0)
      (MS (lregsP F x1 x5 x6 x7 (wz i) (wz (ac_sp F + 696 + 24 * i)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31)
          FR (wz P_SNAP_ITER) fc None m (seg_rom psegs)).
  Proof.
    induction cnt as [|cnt IH]; intros F K sv m0 i acc d st s x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc m
      SP Hcnt Hsum Hi FRM MI SPR PR DI DC OB; [lia|].
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    pose proof MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    cbn [mrep_aux]. eapply implMD_bind.
    - eapply (snap_slot F K d st m s sv i); try eassumption; lia.
    - intros [] d1 st1 ms1 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y21 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & FRM1 & MI1 & SPR1 & PR1 & DC1 & DI1 & OB1).
      cbn [fst snd] in *. unfold lregsP, wz in *.
      apply implM_prefix. eapply (tr_VS_next _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) i); [lia| lia| lia|].
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      + (* that was the last slot *)
        replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [mrep_aux].
        apply evt_done. apply implMD_ret. apply evt_done.
        unfold loop_post, lregsP, plregs, wz. do 23 eexists. split; [reflexivity|]. split; [exact FRM1|]. split; [exact MI1|]. split; [exact SPR1|].
        eapply presP_trans; [exact PR| exact PR1].
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        apply evt_done.
        eapply (IH F K sv m0 (i + 1)); try eassumption; try lia.
        eapply presP_trans; [exact PR| exact PR1].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** sub 0:      (11-15 P_fr_vsnap.v:344)                           *)
  (* ------------------------------------------------------------------ *)
  Lemma V_snap_proof : V_snap_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold V_snap_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HS & Erest).
    pose proof (vw_out_bytes _ WF) as ROB. pose proof (vw_digest _ WF) as RDG. pose proof (vw_steps _ WF) as RS1. pose proof (vw_n_ok _ WF) as RS2.
    pose proof (vw_n_liberr _ WF) as RS3. pose proof (vw_n_skip _ WF) as RS4. pose proof (vw_last_rc _ WF) as RS5. pose proof (vw_budget _ WF) as RS6. pose proof (vw_step_max _ WF) as RS7.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsP, plregs, wz, P_V_OFF, P_TR_FRAME, ARM_STACK_P in *.
    pose proof SPR as ((scr & SCR) & (sc2 & SC2) & (sc3 & SC3) & BAND & (line & LINE) & (loc & LOC) & SAV).
    destruct (scr_recast1 m (ac_sp F) scr SCR) as (z0 & scr' & SCR').
    pose proof BAND as (_ & BA & _).
    (* d <- getD ;; the digest line *)
    unfold dsl_snapD. apply implM_getD.
    apply implM_prefix.
    eapply (tr_VS_head _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_k F) (ps_af s) (ps_rep s) c z0 scr' m FR fc); [lia| lia| exact V| exact WFC| exact MEMI| exact SCR'| exact BA|].
    intros m2 MU2 WM2 MI2 SCR2 V2. apply evt_done.
    eapply implMD_bind.
    {
      assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU2| exact WM2| cbn; lia]).
      assert (BAND2 : PCONSTS m2 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)) by (unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *; band_tr BAND MU2 WM2).
      assert (MINV2 : MINV F d st m2).
      { eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d st m m2 _ c c LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU2| exact WM2| exact MI2| exact ST2| exact V2| reflexivity].
        all: reframe_sides. exists (ps_af s), (ps_rep s). exact BAND2. }
      assert (SPR2 : spriv F s sv m2).
      { split; [eexists; apply scr1_recast; exact SCR2|].
        split; [exists sc2; eapply rw_cells_transport; [exact SC2| exact MU2| exact WM2| cbn; lia]|].
        split; [exists sc3; eapply rw_cells_transport; [exact SC3| exact MU2| exact WM2| cbn; lia]|].
        split; [exact BAND2|].
        split; [exists line; eapply rw_cells_transport; [exact LINE| exact MU2| exact WM2| unfold P_S_OFF; cbn; lia]|].
        split; [exists loc; eapply rw_cells_transport; [exact LOC| exact MU2| exact WM2| unfold P_LOCALS_OFF; cbn; lia]|].
        eapply rw_cells_transport; [exact SAV| exact MU2| exact WM2| unfold P_SAVES_OFF, sv_cells, saves_cells; cbn; lia]. }
      pose proof (count_live_rel hp (d_h d) (mv_h c) HS) as EGL.
      set (gL := count_live (d_h d)) in *.
      pose proof (live_cnt_range 0 (mv_h c)) as GR. rewrite (wf_h_len c WFC) in GR. unfold NHANDLES in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
      rewrite <- EGL in *.
      pose proof (rw1_bytes_at m2 (ac_sp F) _ _ SCR2) as BB1.
      pose proof (hex16_length (d_digest d)) as LN1. pose proof (udecZ_length (d_steps d)) as LN2. pose proof (udecZ_length (d_n_ok d)) as LN3.
      pose proof (udecZ_length (d_n_liberr d)) as LN4. pose proof (udecZ_length (d_n_skip d)) as LN5. pose proof (sdecZ_length (d_last_rc d)) as LN6. pose proof (udecZ_length (Z.of_N gL)) as LN7.
      assert (OB0 : d_out_bytes d + 239 < 2^63) by lia.
      rewrite E24, E12, E13, E14, E15, E17.
      eapply (NOTE F K d st m2 s sv FMT_snap_digest _ [PA_lu (d_digest d); PA_lu (d_steps d); PA_lu (d_n_ok d); PA_lu (d_n_liberr d); PA_lu (d_n_skip d); PA_i (d_last_rc d); PA_u (Z.of_N gL)]
                P_FMT_SNAP [Z_to_bv 64 (Z.of_N gL)]);
        [ exact SP | exact MINV2 | exact SPR2 | exact DC
        | vm_compute; reflexivity
        | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia;
          split; [lia| split; [lia| split; [lia| split; [lia| split; [lia| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| apply Z.mod_small; lia]| exact I]]]]]]]
        | unfold udecN; apply line_snap_digest; lia
        | vm_compute; reflexivity
        | unfold zlength, udecN; rewrite !length_app, LN1; cbn [length DslBytes.s]; lia
        | unfold udecN; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | exact BB1 | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB0 | exact FRM ]. }
    (* after the digest line: the 16 slots, then ret tt *)
    cbv beta. intros [] d1 st1 ms1 PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
    cbn [snd] in *. rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x3f0))) by (cbn; lia).
    assert (DC1 : dconst K d1) by (rewrite ED3; apply dconst_vnote_d; exact DC).
    assert (DI1 : dinv d1) by (rewrite ED3; eapply dinv_after_note; [exact DI| rewrite <- ED3; exact MI3]).
    assert (OB1 : d_out_bytes d1 + 239 * 16 < 2^63) by (rewrite ED3, vnote_d_out_bytes; unfold zlength; rewrite length_firstn; lia).
    eapply implMD_bind.
    { apply implM_prefix. eapply (tr_VS_init _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F))). apply evt_done.
      unfold mrep. change (N.to_nat (DSL_HANDLES (dtD_limits TGT))) with 16%nat. change 0%N with (Z.to_N 0).
      replace (ac_sp F + 696) with (ac_sp F + 696 + 24 * 0) by lia.
      assert (PR03 : presP F (winF F) m m3).
      { eapply presP_trans; [| exact PR3]. eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU2| exact WM2| unfold wbelow, P_TR_FRAME; repeat constructor; cbn; lia]. }
      eapply (snap_loop 16 F K sv m 0 [] d1 st1 s); try eassumption; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; try lia.
      }
    cbv beta. intros l d2 st2 ms2 (y1 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16' & y17 & y18 & y21 & y28 & y29 & y30 & y31 & FR4 & fc4 & m4 & -> & FRM4 & MI4 & SPR4 & PR4).
    cbn [snd] in *. apply implMD_ret. apply evt_done.
    unfold vpost. do 23 eexists. split; [reflexivity|]. split; [exact FRM4|]. split; [exact MI4|]. split; [exact SPR4|].
    exact PR4.
  Qed.
End FrVsnap.
