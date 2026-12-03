(*                        (api r2          UBSAN, pin             ubsan         , lps         ): the proof of segment U_S03_L,
   D17b/DU/Tr2/Seg/U_S03_L.v (frag_L0x_stmtP + frag_L0_stmtP; statement md5                                 , the w2 copy and the
   tr-plan copy agree).                 11-15 plain                        (frag_L0x_proof l.186, frag_L0_proof l.200) and
   D17b/DP/Sp/P_tr_L.v (tr_LH l.146) with the r2 UBSan values (       , UBSan section: dsl_step inlined, plain shape).
   The r2 UBSan loop head, target_run+0x274 .. +0x29c (11 instructions, read off the pin, symbol + offset):
     +0x274 ld a0 <- V.step_max ; +0x278 ld a1 <- V.budget ; +0x27c bltu a1,a0 -> +0x284 ; +0x280 j +0x2a6c (budget spent) ;
     +0x284 add a0,sp,504 (&V) ; +0x288 jal dsl_frame_hdr ; +0x28c ld a1 <- V.budget ; +0x290 sw zero -> V.nbits ;
     +0x294 add a1,a1,1 ; +0x298 sd a1 -> V.budget ; +0x29c bne a0,s7 (s7 = 255) -> +0x2d8 (dispatch), else +0x2a0 (VM frame).
   UBSan differences from the plain route: V at SPF+504; the loop head carries no flag in a0 (the statement's registers);
   dsl_frame_hdr is NOT a leaf on UBSan (a 32-byte frame below SPF, saved ra/s0/s1/s2, calls dsl_fetch): its contract is the
   11-15 UBSan one (U_frame_hdr.dsl_frame_hdr_spec), the site dsl_frame_hdr_spec_r2, so the walk's footprint holds
   (SPF-32, SPF) and the walk hands the stack fact [stk] over to its exits (the 11-15 UBSan tr_L0 shape).
   Section hypotheses (        R1, R3,    ,    ):
     AMP                    : arm_machP ..   (11-15 D17b/DP/Sp/P_fr_loop.v:46;      P_S03_L takes AMP as in 11-15)
     dsl_frame_hdr_spec_r2  : site                                          (11-15         D17b/DU/Sp/U_frame_hdr.v:83)
     minv_reframe_r2        : site                                    (           ; 11-15 D17b/DP/Sp/P_fr_lib.v:444)
   Local pure lemmas (   ), under their 11-15 names, each with its 11-15 source in a comment. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_frame_hdr_spec_r2 minv_reframe_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S03_L.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* =================================================================== *)
(** ** Local pure lemmas (   ) *)
(* =================================================================== *)
(** 11-15 D17b/DP/Sp/P_fr_lib.v:87-116: reduction whitelists for the D-state and the cell record, and [vm_rel] field by field *)
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbn_in E1; dvcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:37 (over the site's footprint form, [Forall]) *)
Lemma wbelow_disjoint : forall W lo hi A n, Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W -> (A + n <= lo \/ hi <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi A n HW HA. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:43 *)
Lemma wbelow_outside : forall W lo hi x, Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W -> (x < lo \/ hi <= x) -> outside W x.
Proof.
  intros W lo hi x HW Hx. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:56 *)
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  intros W A n A' n' D H1 H2. induction W as [|[l h] W IH]; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:118 *)
Lemma VAT_lengths : forall m vA c, VAT psegs m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
Proof.
  intros m vA c [[W _] _]. unfold vcells in W. apply cells_wf_app in W. destruct W as [_ W]. cbn in W. tauto.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:199 *)
Lemma zbyte_at_to_bytes : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:209 *)
Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

(** 11-15 D17b/DP/Sp/P_frame_hdr.v (hbyte_range; U_frame_hdr.v:45), over the site's [hbyte_r2] *)
Lemma hbyte_range : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte_r2 pl payload pc) < 256 /\ pc <= snd (hbyte_r2 pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold hbyte_r2. destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

(** 11-15 D17b/DP/Sp/P_frame_hdr.v (frame_hdr_fun_bounds; U_frame_hdr.v:53), over the site's [frame_hdr_fun_r2] *)
Lemma frame_hdr_fun_bounds : forall pl payload pc0, 0 <= pc0 <= pl ->
  0 <= hdr_raw_r2 pl payload pc0 < 256 /\ pc0 <= hdr_pc_r2 pl payload pc0 <= hdr_fe_r2 pl payload pc0 /\ hdr_fe_r2 pl payload pc0 <= pl.
Proof.
  intros pl payload pc0 H0. unfold hdr_raw_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2.
  pose proof (hbyte_range pl payload pc0 H0) as [R1 P1].
  destruct (hbyte_r2 pl payload pc0) as [raw pc1]; cbn [fst snd] in R1, P1.
  pose proof (hbyte_range pl payload pc1 ltac:(lia)) as [R2 P2].
  destruct (hbyte_r2 pl payload pc1) as [lenb pc2]; cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3].
    destruct (hbyte_r2 pl payload pc2) as [lo pc3]; cbn [fst snd] in R3, P3.
    pose proof (hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4].
    destruct (hbyte_r2 pl payload pc3) as [hi pc4]; cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo + 256 * hi) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_loop.v:140 *)
Lemma hbyte_fetchZ : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
  hbyte_r2 (zlength prog) (to_bytes prog) p = fetchZ prog p.
Proof.
  intros prog p FB Hp. unfold hbyte_r2, fetchZ. destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
  rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_loop.v:147 *)
Lemma fetchZ_snd : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

(** 11-15 D17b/DP/Sp/P_fr_loop.v:150 *)
Lemma frame_hdr_fun_hdrZ : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
  frame_hdr_fun_r2 (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
Proof.
  intros prog pc FB Hpc. unfold frame_hdr_fun_r2, hdrZ.
  rewrite (hbyte_fetchZ prog pc) by assumption. pose proof (fetchZ_snd prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
  rewrite (hbyte_fetchZ prog p1) by (try assumption; lia). pose proof (fetchZ_snd prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
  destruct (lenb =? 255).
  - rewrite (hbyte_fetchZ prog p2) by (try assumption; lia). pose proof (fetchZ_snd prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
    rewrite (hbyte_fetchZ prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
  - reflexivity.
Qed.

(* =================================================================== *)
(** ** The r2 UBSan machine walks of the loop head (target_run+0x274) *)
(* =================================================================== *)
(** 11-15 D17b/DP/Sp/P_tr_L.v:130: the record after the loop head (header, budget++, nbits := 0) *)
Definition l0_vmc (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc_r2 v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

(** 11-15 D17b/DP/Sp/P_tr_L.v:144, r2 UBSan: dsl_frame_hdr's (V+16, V+40) and its frame (SPF-32, SPF), budget (V+72), nbits (V+580) *)
Definition lh_fp (SPF : Z) : list (Z * Z) := [(SPF + 520, SPF + 544); (SPF - 32, SPF); (SPF + 576, SPF + 584); (SPF + 1084, SPF + 1088)].

(** the budget-spent half of 11-15 P_tr_L.v:146 tr_LH (exit 1): +0x274 .. +0x280, memory untouched *)
Lemma tr_LX : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> VAT psegs m (SPF + 504) v -> vmc_wf v -> mem_inv psegs m ->
  mv_step_max v <= mv_budget v ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
         F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_LOOP_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI EXH K.
  unfold plregs, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_LOOP_HEAD, P_UNREACHED in *.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. unfold zu64 in R1, R2.
  vat_open V.
  (* ld a0 step_max ; ld a1 budget ; bltu a1,a0 (not taken) ; j +0x2a6c *)
  zstep. zstep. zstep. br_f Br. clear Br. zstep.
  exact K.
Qed.

(** 11-15 D17b/DP/Sp/P_tr_L.v:146 tr_LH, the live half (exits 2 and 3), r2 UBSan: budget test, dsl_frame_hdr (a call with its
    own frame below SPF: the 11-15 UBSan contract), nbits := 0, budget++, branch on raw == 255 *)
Section Walk.
  Hypothesis dsl_frame_hdr_spec_r2 : dsl_frame_hdr_spec_r2_stmt.

  Lemma tr_LH : forall (Q : machine_state -> Prop) (SPF cfg cfgl lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 ->
    VAT psegs m (SPF + 504) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre_r2 (SPF + 504) v payload ->
    stk psegs m lo SPF -> lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
    mv_budget v < mv_step_max v ->
    (* exit 2: a VM frame (raw = 255) -> target_run+0x2a0 *)
    (forall (m' : word -> option byte) (y12 y13 : word), hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) = 255 ->
       VAT psegs m' (SPF + 504) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 255) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_VOP_HEAD) fc None m' (seg_rom psegs))) ->
    (* exit 3: a library op (raw <> 255) -> the dispatch target_run+0x2d8 *)
    (forall (m' : word -> option byte) (y12 y13 : word), hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) <> 255 ->
       VAT psegs m' (SPF + 504) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hdr_raw_r2 (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_DISPATCH) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_LOOP_HEAD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB V PB MI PRE ST LO32 PLO BLT K2 K3.
    unfold plregs, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_LOOP_HEAD, P_VOP_HEAD, P_DISPATCH, P_HDR_RA in *.
    pose proof PRE as (WF & AL8 & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (munch_refl (lh_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold lh_fp in MU.
    pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4.
    unfold zu64 in R1, R2, R3, R4.
    vat_open V.
    (* ld a0 step_max ; ld a1 budget ; bltu a1,a0 (taken) -> +0x284 *)
    zstep. zstep. zstep. br_t Br. clear Br.
    (* add a0,sp,504 ; jal dsl_frame_hdr *)
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SPF + 504) v) by (vat_close; exact V) end. clear V.
    call (dsl_frame_hdr_spec_r2 SPF (SPF + 504) v payload lo); [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| lia| exact PLO|].
    clear V1. try clear PB. rename PC into V. rename PC0 into PB. rename POST into ST. rename MI0 into MI.
    pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    vat_open V. unfold hdr_post_vmc_r2 in V. vmcbn_in V.
    (* ld a1 budget ; sw zero nbits ; add a1,a1,1 ; sd a1 budget ; bne a0,s7 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (hdr_raw_r2 (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
    - br_f Br. clear Br. rewrite E255.
      eapply K2; [exact E255| unfold l0_vmc, hdr_post_vmc_r2; vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
    - br_t Br. clear Br.
      eapply K3; [exact N255| unfold l0_vmc, hdr_post_vmc_r2; vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
  Qed.
End Walk.

(* =================================================================== *)
(** ** The segment *)
(* =================================================================== *)
Section SegL.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** 11-15 D17b/DP/Sp/P_fr_loop.v:46 (   ) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  (** sites (R3) *)
  Hypothesis dsl_frame_hdr_spec_r2 : dsl_frame_hdr_spec_r2_stmt.
  Hypothesis minv_reframe_r2 : minv_reframe_r2_stmt librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:163 *)
  Lemma arena_head_range : forall st L m head ar LA,
    arena_chain psegs m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) -> 0 <= head < 2^64.
  Proof.
    intros st L m head [|[b t] ar] [|[[b' A] sz] LA] CH HP SUB; cbn in CH; try contradiction; [lia|].
    destruct CH as (_ & Esz & -> & A0 & TR & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & _). cbn in R4.
    pose proof ATOP_hi. lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:175 *)
  Lemma hs_rel_wf : forall hs cs, hs_rel hp hs cs -> Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall h_wf cs.
  Proof.
    induction hs as [|e hs IH]; intros [|c cs] R W; cbn in R; try contradiction; [constructor|].
    destruct c as [[k p] n]. destruct R as [(E1 & E2 & E4 & E3) R']. inversion W as [|e' hs' [W1 W2] W3]; subst.
    constructor; [| apply IH; assumption]. unfold h_wf, zi31, zu64. lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:182 *)
  Lemma vm_rel_wf : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    0 <= PAY < 2^64 -> 0 <= CFG < 2^64 -> zlength (d_prog d) < 2^64 -> zlength (d_cfg d) < 2^64 ->
    0 <= mv_arena c < 2^64 -> length (mv_scratch c) = 64%nat ->
    vmc_wf c.
  Proof.
    intros PAY CFG d c R W PR CR PL CL AR SL.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    destruct W. pose proof (hs_rel_length _ _ _ E27) as HL.
    split; unfold zu64, zu32, zi31; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18, ?E19,
      ?E20, ?E21, ?E22, ?E23, ?E24, ?E25, ?E26, ?E28, ?E29; try (unfold zlength in *; lia).
    all: try (destruct (d_terse d); cbn; lia); try (destruct (d_saw_liberr d); cbn; lia); try (destruct (d_failed d); cbn; lia).
    all: try (unfold NHANDLES; rewrite <- HL; exact vw_h_len); try (eapply hs_rel_wf; [exact E27| exact vw_h]); try exact SL.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:230 *)
  Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:284, r2 UBSan frame 1312 *)
  Lemma presP_of_munch : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + 1312) W ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winF, P_TR_FRAME, PRELRO_LO in *; [lia| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP in HC. lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:340, r2 UBSan spriv *)
  Lemma spriv_band : forall F s sv m, spriv F s sv m -> PCONSTS_any F m.
  Proof. intros F s sv m (_ & _ & _ & B & _). exists (ps_af s), (ps_rep s). exact B. Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:362, r2 UBSan bands: the spine-private cells are [SPF, SPF+504) and [SPF+1152, SPF+1312) *)
  Lemma spriv_frame : forall F s sv m m' W,
    spriv F s sv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F) 504 -> disjoint_from W (ac_sp F + 1152) 160 ->
    spriv F s sv m'.
  Proof.
    intros F s sv m m' W ((scr & S1) & (sc2 & S2) & (sc3 & S3) & (C1 & C2 & C3) & (line & S4) & (loc & S5) & S6) MU WM D1 D2.
    unfold spriv, PCONSTS. unfold P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc2. eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc3. eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - split; [| split].
      + eapply rw_cells_transport; [exact C1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
      + eapply rw_cells_transport; [exact C2| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
      + eapply rw_cells_transport; [exact C3| exact MU| exact WM|]. rewrite const_cellsB_size. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists line. eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists loc. eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| cbn; lia| cbn; lia].
    - eapply rw_cells_transport; [exact S6| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| cbn; lia| cbn; lia].
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_loop.v:51, r2 UBSan frame 1312 *)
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
    - eapply (vm_rel_wf (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_loop.v:166 (the UBSan fetch precondition and the stack separation of the 11-15 UBSan tr_L0) *)
  Lemma l0_pre : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ fetch_pre_r2 (ac_sp F + 504) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    unfold P_V_OFF in *. split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.

  Ltac open_minv MI :=
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).

  (** the side goals [minv_reframe_r2] leaves, by shape (11-15 P_fr_loop.v reframe_sides) *)
  Ltac reframe_sides :=
    lazymatch goal with
    | |- pactx_ok _ => assumption
    | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
    | |- Forall _ _ => unfold lh_fp; repeat constructor; cbn; lia
    | |- PCONSTS_any _ _ => idtac
    | |- vm_rel _ _ _ _ _ => idtac
    | |- vm_wf _ => idtac
    | |- _ <= _ => unfold zlength in *; lia
    | |- _ => idtac
    end.

  (* ------------------------------------------------------------------ *)
  (** ** frag_L0x: the budget is spent *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_L0x_proof : frag_L0x_stmtP librep hp.
  Proof.
    unfold frag_L0x_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc SP MI DC EXH.
    open_minv MI.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    unfold lregsP, wz, P_V_OFF in *.
    eapply (tr_LX _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c m FR fc); [lia| lia| exact V| exact WFC| exact MEMI| rewrite E10, E11; exact EXH|].
    apply evt_done. rewrite E10, E11. reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** frag_L0: a live iteration's head *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_L0_proof : frag_L0_stmtP librep hp.
  Proof.
    unfold frag_L0_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc SP MI SPR DC LIVE VR.
    open_minv MI.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. pose proof SP as (_ & _ & _ & _ & _ & FB1 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR.
    unfold loop_live in LIVE. apply andb_prop in LIVE. destruct LIVE as [L1 L2]. apply Z.ltb_lt in L1. apply Z.ltb_lt in L2.
    pose proof (frame_hdr_fun_hdrZ (d_prog d) (d_pc d) ltac:(rewrite DP; exact FB1) ltac:(lia)) as HF.
    pose proof (frame_hdr_fun_bounds (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as (HB1 & HB2 & HB3).
    unfold l0_d, hdr_d.
    destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    assert (HR : hdr_raw_r2 (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) = raw) by (unfold hdr_raw_r2; rewrite HF; try rewrite EH; reflexivity).
    assert (HPC : hdr_pc_r2 (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) = pc') by (unfold hdr_pc_r2; rewrite HF; try rewrite EH; reflexivity).
    assert (HFE : hdr_fe_r2 (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) = fe') by (unfold hdr_fe_r2; rewrite HF; try rewrite EH; reflexivity).
    rewrite HR in HB1. rewrite HPC, HFE in HB2. rewrite HFE in HB3.
    cbv beta iota zeta.
    unfold lregsP, wz, P_V_OFF in *.
    assert (HRc : hdr_raw_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (rewrite E2, E3; exact HR).
    eapply (tr_LH dsl_frame_hdr_spec_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| exact V| exact PB| exact MEMI| exact PRE| exact ST| lia| exact PLO| rewrite E10, E11; lia| |].
    (* the two exits share the closing below; [pcx] is the exit's cut point *)
    all: intros m' y12 y13 ERAW V' PB' ST' MU WM MI'.
    all: apply evt_done; exists y12, y13, x14, x15, x16, x17, m'.
    all: rewrite HRc in ERAW; try rewrite HRc.
    all: split; [rewrite E11; first [ rewrite ERAW; reflexivity | rewrite (proj2 (Z.eqb_neq raw 255) ERAW); reflexivity ]|].
    all: split; [exact HB1|].
    all: split; [| split].
    (* MemInvP at the new memory *)
    1, 4: eapply (minv_reframe_r2 (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d _ st m m' _ c (l0_vmc c (to_bytes (d_prog d))) LA LBL errv);
            try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                      | exact ERR| exact UP| exact UR| exact AUX| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
    all: try reframe_sides.
    (* spriv / presP / the three remaining reframe goals, in order *)
    all: lazymatch goal with
         | |- PCONSTS_any _ _ =>
             eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold lh_fp; cbn; lia| unfold lh_fp; cbn; lia]
         | |- vm_rel _ _ _ _ _ =>
             unfold l0_vmc, hdr_post_vmc_r2; rewrite E2, E3, HPC, HFE; vm_rel_from REL
         | |- vm_wf _ =>
             unfold l0_vmc, hdr_post_vmc_r2; destruct WF; constructor; dvcbn; try assumption; try lia; (dvcbn_in vw_cur; lia)
         | |- spriv _ _ _ _ =>
             eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold lh_fp; cbn; lia| unfold lh_fp; cbn; lia]
         | |- presP _ _ _ _ =>
             eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold lh_fp; repeat constructor; cbn; lia]
         end.
  Qed.

  (** the segment: both fragment statements of U_S03_L *)
  Lemma U_S03_L_proof : frag_L0x_stmtP librep hp /\ frag_L0_stmtP librep hp.
  Proof. split; [exact frag_L0x_proof| exact frag_L0_proof]. Qed.
End SegL.
(* Print Assumptions U_S03_L_proof: in the separate check file Chk_U_S03_L.v (kernel primitives only). *)
