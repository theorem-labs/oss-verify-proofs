(*           for        (claim                       ;    ,    ,    ;       's word       )            (api r2          UBSAN, lps         ):                           = the DU twin of         's plain                           (        ), same names (librepPend, srep_of, pend_intro, file_pend, ..., pend_laws_librepPend with       's fixed statement), over         (DUImg, DU RMalloc*, DU RDriver_iface),             {PSpFrame, ArmStmtP, LibRepP (         )},                   , the DU        twins (P_hclear -> U_hclear, H_hputP -> H_hput),                DU frame edits: V = SPF + 504 (plain 520), V end SPF + 1152 (plain 1168), pactx_ok 6 conjuncts (ctx_nl_ok's last split); r2: the deflate block premise (dsk_blk) DROPPED on DU from hput_siteL_stmt, file_pend, librepPend_file and pend_laws_librepPend (    's              ,                unused, slot_blk := True). Proofs otherwise         's. Print Assumptions of pend_laws_librepPend carries functional_extensionality_dep from the 11-15                        (   ). The plain file's own header follows. *)
(*                     (      's direction       ,                           ):                          , the r2 twin of the
   11-15 D17b/DP/Sp/A_hputLP.v (w2 plain-tactic source) lines 46-316, SAME names: hput_e, srep_of, librepPend, hputL_post,
   hput_siteL_stmt, srep_of_frame, librepPend_frame, librepPend_vm, pend_intro, bmap_app_in, srep_of_map, srep_of_remap, file_pend,
   lrat_frame, lrat_vm, ids_ok_addnb, dinv_blocks, addnb_sdb, pend_shape, kill_frame_addnb, agree_munch, strm_apart; Section HputL
   with the 11-15 Variables (srep_def srep_inf trep tfp) and Hypotheses (srep_def_frame, srep_inf_frame, trep_frame, trep_fp,
   srep_def_map, srep_inf_map, AM_KILL_DEFX, AM_KILL_INFX). r2 rules: the vocabulary D17b/DslSpec/{ArmStmtP,LibRepP} ->
   D17b/DP/Tr2/{ArmStmtP,LibRepP}; V = ac_sp F + 520 (11-15: 536, 1 x); V's end + 1168 (11-15: 1184, 1 x); pactx_ok's 7th
   conjunct (           C1, 1 destructs). The 11-15 Theorem hput_siteL is dropped (      's generic D17b/DP/Tr2/Sp/A_hputG).
   NEW: Theorem pend_laws_librepPend (      's fixed statement), the PendRep_r2.pend_laws of librepPend at librepP / hpP. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model P_aflag P_mut_lib U_hclear H_hput.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Import ZKillPend.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import PendRep_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation KILLDP := (z_killD zkillD_defP zkillD_infP : Z -> option DslZlib.zobj -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit).

(** the handle dsl_hput files (A_sites.hput_e, restated) *)
Notation hput_e := hput_e_r2 (only parsing).   (*              ,      PendRep_r2.hput_e_r2 is the 11-15 body *)

Section HputL.
  Context {rc : runConstT}.
  (** M2's representation predicates (LibRepP's Variables) *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  (** a library payload's representation at word [pv] (slot_rep's two library cases) *)
  Definition srep_of (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (o : DslZlib.zobj) : Prop :=
    match o with
    | ZO_def z ds => srep_def m L HA pv z ds
    | ZO_inf z st => srep_inf m L HA pv z st
    | _ => False
    end.

  (** THE PENDING REPRESENTATION of the library stream [o] at word [pv] whose grants are [nb]: the table is [nb ++ bl0],
      the library's heap list [NL ++ LBL0] ([NL] the grants' blocks); librepPx of the table WITHOUT the grants; the new
      stream represented over the full block map at the same header map; its z_stream a lib_arena payload, apart from
      trep's footprint and from every occupied slot's word *)
  Definition librepPend (o : DslZlib.zobj) (pv n : Z) (nb : list (N * (bptr * Z))) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
    exists (NL LBL0 : list block) (bl0 : list (N * (bptr * Z))) (HA : Z -> option Z),
      LBL = NL ++ LBL0 /\ lbl_rel nb NL /\ d_blocks d = nb ++ bl0
      /\ LIBX m (sd_blocks d bl0) ps LA LBL0 HA
      /\ lib_payload (Some o) = true /\ Permutation (map fst nb) (obj_blks (Some o))
      /\ (forall b x, In b (map fst nb) -> In x bl0 -> fst x <> b)
      /\ in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) /\ 0 < pv < 2^64
      /\ srep_of m (bmap (nb ++ bl0) (NL ++ LBL0)) HA pv o
      /\ (forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False)
      /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv)
      /\ zt_obj_ok (d_t d) o n.   (* P revision 3 (          , GZNUL_P): ztinv: the stream's header pointer agrees with the table;
                                 E7.0f (ztinv r7): at the handle's n, the one dsl_hput files it with *)

  (** the post: the stream filed in slot [slot] (dsl_hput's choice), dsl_hclear's victim killed first ([dk]: the kill's
      D-state, as A_sites.hputA_post), the ordinary invariant over librepP, the new slot's word = [pv] *)
  Definition hputL_post (F : actxP) (d : DS) (m : mem) (sp : Z) (frame : list cell) (kind : Z) (o : DslZlib.zobj) (pv n : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : N * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (dk : DS) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvPc LIB hpP F d' st' m' c' /\ rw_cells psegs m' sp frame /\ presP F (winVP F) m m'
        /\ slot = Z.to_N (fst (u8D d) mod 16)
        /\ kill_frame (hclr slot (snd (u8D d))) dk /\ dinv dk
        /\ d' = sd_h dk (set_nthN slot (d_h dk) (hput_e kind o n)) /\ dinv d'
        /\ (slot < 16)%N /\ nthN slot (pws c') 0 = pv.

  (** THE SITE: dsl_hput(&V, kind, s = pv, n) of the pending library stream [o], from inside an arm (dsl_step's frame at [sp],
      A_sites.hput_siteA's premises), the destructors as arm_machU's am_kill_def / am_kill_inf at the instance *)
  Definition hput_siteL_stmt : Prop :=
    forall F (d : DS) st m c (kind : Z) (o : DslZlib.zobj) (pv n : Z) (nb : list (N * (bptr * Z))) (sp : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc (librepPend o pv n nb) hpP F d st m c -> dinv d ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 ->
    ac_sp F - ARM_STACK_P + KILL_STACK_P + 48 <= sp ->
    ((kind = K_DEF /\ exists z ds, o = ZO_def z ds) \/ (kind = K_INF /\ exists z st0, o = ZO_inf z st0)) ->
    0 <= n < 2^64 -> bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_hput DslZlib.Lz KILLDP kind (Some o) n d) st
      (hputL_post F d m sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 504)) (wz kind) (wz pv) (wz n) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz U_DSL_HPUT) fc None m (seg_rom psegs)).

  (* ------------------------------------------------------------------- *)
  (** *** the pending representation's laws (note_siteA's LR_FRAME / LR_VM) and its introduction after a call *)
  (* ------------------------------------------------------------------- *)
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.

  Lemma srep_of_frame : forall m m' L HA pv o, srep_of m L HA pv o ->
    (forall a, fp_strm pv a \/ fp_blks L (obj_blks (Some o)) a -> m' (wa a) = m (wa a)) -> srep_of m' L HA pv o.
  Proof.
    intros m m' L HA pv o SR AG. destruct o as [bs|bs|z ds|z st]; cbn in SR |- *; try contradiction.
    - eapply srep_def_frame; [exact SR| exact AG].
    - eapply srep_inf_frame; [exact SR| exact AG].
  Qed.

  Lemma librepPend_frame : forall o pv n nb m m' d ps LA LBL, librepPend o pv n nb m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librepPend o pv n nb m' d ps LA LBL.
  Proof.
    intros o pv n nb m m' d ps LA LBL (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO) AG _.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LR|]. split; [exact EB|].
    split. { eapply (lrx_frame srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp); [exact LX|].
             intros a Ha. apply AG. destruct Ha as [(b & Hb & R)|Ha]; [left; exists b; split; [apply in_or_app; right; exact Hb| exact R]| right; exact Ha]. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PVR|].
    split; [| split; [exact TA| split; [exact DW| exact ZO]]].
    eapply srep_of_frame; [exact SR|]. intros a [Ha|Ha]; apply AG.
    - right; left. eapply in_lib_arena_strm; eassumption.
    - left. eapply fp_blks_in_block. exact Ha.
  Qed.

  Lemma librepPend_vm : forall o pv n nb m d d' ps LA LBL, librepPend o pv n nb m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librepPend o pv n nb m d' ps LA LBL.
  Proof.
    intros o pv n nb m d d' ps LA LBL (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO) Eh Et Eb Ea.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LR|]. split; [rewrite Eb; exact EB|].
    split. { eapply lrx_vm; [exact LX| | |]; destruct d, d'; cbn in *; congruence. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PVR|].
    split; [exact SR|]. split; [rewrite Et; exact TA| split; [rewrite Eh; exact DW| rewrite Et; exact ZO]].
  Qed.

  (** THE INTRODUCTION after an init / copy call: the old representation at the old memory, agreement on its footprint,
      the call's grants and the new stream's representation at the new memory *)
  Lemma pend_intro : forall m m' (d d' : DS) ps LA LBL HA (o : DslZlib.zobj) pv n (nb : list (N * (bptr * Z))) (NL : list block),
    LIBX m d ps LA LBL HA ->
    (forall a, lib_fp tfp d ps LA LBL HA a -> m' (wa a) = m (wa a)) ->
    lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
    lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blks (Some o)) ->
    in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) -> 0 < pv < 2^64 ->
    srep_of m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv o ->
    (forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False) ->
    (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv) ->
    zt_obj_ok (d_t d) o n ->   (* P revision 3 (          , GZNUL_P): ztinv; E7.0f: at the hput's n *)
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = nb ++ d_blocks d ->
    librepPend o pv n nb m' d' ps LA (NL ++ LBL).
  Proof.
    intros m m' d d' ps LA LBL HA o pv n nb NL LX AG LR FRS LP PM IA PVR SR TA DW ZO Eh Et Eb.
    exists NL, LBL, (d_blocks d), HA. split; [reflexivity|]. split; [exact LR|]. split; [exact Eb|].
    split. { eapply lrx_vm; [eapply (lrx_frame_fine srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame); [exact LX| exact AG]| | |];
             destruct d, d'; cbn in *; congruence. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PVR|].
    split; [exact SR|]. split; [rewrite Et; exact TA| split; [rewrite Eh; exact DW| rewrite Et; exact ZO]].
  Qed.

  (** the grants' ids are looked up in front: the rest of the table does not matter for the pending stream *)
  Lemma bmap_app_in : forall nb NL X Y b, lbl_rel nb NL -> In b (map fst nb) -> bmap (nb ++ X) (NL ++ Y) b = bmap nb NL b.
  Proof.
    induction nb as [|[i [p n]] nb IH]; intros [|blk NL] X Y b Hr Hin; cbn in Hr, Hin |- *; try contradiction.
    destruct (N.eqb_spec i b) as [->|NE]; [reflexivity|].
    apply IH; [tauto| destruct Hin as [E|Hin]; [exfalso; apply NE; exact E| exact Hin]].
  Qed.

  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.

  Lemma srep_of_map : forall m L L' HA pv o, srep_of m L HA pv o ->
    (forall b, In b (obj_blks (Some o)) -> L' b = L b) -> srep_of m L' HA pv o.
  Proof.
    intros m L L' HA pv o SR HL. destruct o as [bs|bs|z ds|z st]; cbn in SR, HL |- *; try contradiction.
    - eapply srep_def_map; [exact SR| exact HL].
    - eapply srep_inf_map; [exact SR| exact HL].
  Qed.

  (** the pending stream under any rest of the table *)
  Lemma srep_of_remap : forall m nb NL X Y X' Y' HA pv o, lbl_rel nb NL -> Permutation (map fst nb) (obj_blks (Some o)) ->
    srep_of m (bmap (nb ++ X) (NL ++ Y)) HA pv o -> srep_of m (bmap (nb ++ X') (NL ++ Y')) HA pv o.
  Proof.
    intros m nb NL X Y X' Y' HA pv o LR PM SR. eapply srep_of_map; [exact SR|]. intros b Hb.
    assert (Hn : In b (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
    rewrite (bmap_app_in nb NL X' Y' b LR Hn), (bmap_app_in nb NL X Y b LR Hn). reflexivity.
  Qed.

  (** FILING the pending stream into an empty slot of a table without its grants (LibRepP.lu_replace, memory unchanged) *)
  Lemma file_pend : forall m (dc : DS) ps LA LBL0 HA (slot : nat) (e' : handle DslZlib.zobj) pv (nb : list (N * (bptr * Z))) NL o,
    LIBX m dc ps LA LBL0 HA -> (slot < 16)%nat -> nth slot (d_h dc) h_empty = h_empty -> lbl_rel nb NL ->
    (forall b x, In b (map fst nb) -> In x (d_blocks dc) -> fst x <> b) -> Permutation (map fst nb) (obj_blks (Some o)) ->
    h_p e' = Some o -> h_kind e' = kind_of (Some o) -> lib_payload (Some o) = true ->
    in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) -> 0 < pv < 2^64 ->
    srep_of m (bmap (nb ++ d_blocks dc) (NL ++ LBL0)) HA pv o ->
    (forall a, fp_strm pv a -> tfp (d_t dc) LA HA a -> False) ->
    (* rev4 (LUX_WORDS_P): the new word differs from every other occupied slot's (librepPend carries it) *)
    (forall j, (j < 16)%nat -> j <> slot -> h_p (nth j (d_h dc) h_empty) <> None -> nth j ps 0 <> pv) ->
    zt_obj_ok (d_t dc) o (h_n e') ->   (* P revision 3 (          , GZNUL_P): ztinv: librepPend carries it (E7.0f: at e''s n) *)
    LIBX m (sd_blocks (sd_h dc (set_nth slot (d_h dc) e')) (nb ++ d_blocks dc)) (set_nth slot ps pv) LA (NL ++ LBL0) HA.
  Proof.
    intros m dc ps LA LBL0 HA slot e' pv nb NL o LX Hs HE LR FRS PM EP EK LP IA PVR SR TA WD ZO.
    eapply (lu_replace srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame m m dc ps LA LBL0 HA slot e' pv nb NL);
      [exact LX| exact Hs| exact LR| exact FRS| | intros; reflexivity| | | | exact (zt_obj_slot _ _ _ ZO EP)
      | LibRepP.btn   (* route X on P (          ): the new content is a stream *)
      | unfold LibRepP.slot_blk; exact I   (* DU: slot_blk := True (DU LibRepP,          's difference (2)) *)].
    - rewrite HE, EP. cbn [h_p obj_blks app]. rewrite app_nil_r. exact PM.
    - unfold slot_rep. rewrite EK, EP. split; [reflexivity|]. split; [cbn; exact PVR|].
      destruct o as [bs|bs|z ds|z st]; cbn in LP, SR |- *; try discriminate LP; (split; [exact IA| exact SR]).
    - intros _ a FS TF. exact (TA a FS TF).
    - intros _. exact WD.
  Qed.

  (** the x form's representation (fixed arena list and header map) and its two laws *)
  Lemma lrat_frame : forall LA0 HA m m' d ps LA LBL, librepPat srep_def srep_inf trep tfp LA0 HA m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librepPat srep_def srep_inf trep tfp LA0 HA m' d ps LA LBL.
  Proof.
    intros LA0 HA m m' d ps LA LBL [E X] AG _. split; [exact E|].
    eapply (lrx_frame srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp); [exact X| exact AG].
  Qed.
  Lemma lrat_vm : forall LA0 HA m d d' ps LA LBL, librepPat srep_def srep_inf trep tfp LA0 HA m d ps LA LBL ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    librepPat srep_def srep_inf trep tfp LA0 HA m d' ps LA LBL.
  Proof. intros LA0 HA m d d' ps LA LBL [E X] Eh Et Eb _. split; [exact E|]. eapply lrx_vm; eassumption. Qed.

  (** the grants in front of a smaller table keep the block-id invariant *)
  Lemma ids_ok_addnb : forall (nb X Y : list (N * (bptr * Z))) n, ids_ok (nb ++ Y) n -> ids_ok X n ->
    (forall b x, In b (map fst nb) -> In x X -> fst x <> b) -> ids_ok (nb ++ X) n.
  Proof.
    intros nb X Y n [F1 N1] [F2 N2] FR. split.
    - apply Forall_app. split; [| exact F2]. apply Forall_app in F1. exact (proj1 F1).
    - rewrite map_app in N1 |- *. apply NoDup_app_remove_r in N1.
      assert (FR' : forall b, In b (map fst nb) -> In b (map fst X) -> False).
      { intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FR b x Hb Hx Ex). }
      clear FR. revert N1 N2 FR'. generalize (map fst X) as l2. generalize (map fst nb) as l1.
      intros l1 l2 Na Nb FR'. induction l1 as [| a l IH]; [exact Nb|]. inversion Na as [| ? ? Hn Na']; subst. cbn [app]. constructor.
      + intros Hin. apply in_app_or in Hin as [Hin | Hin]; [exact (Hn Hin)|]. exact (FR' a (or_introl eq_refl) Hin).
      + apply IH; [exact Na'|]. intros b Hb Hb'. exact (FR' b (or_intror Hb) Hb').
  Qed.

  (** the grants-free view [sd_blocks d bl] of a D-state and the grants put back in front *)
  Lemma dinv_blocks : forall (d : DS) bl, dinv d -> ids_ok bl (d_alloc_n d) -> dinv (sd_blocks d bl).
  Proof. intros d bl [W L A H0 B I] IO. constructor; cbn; try assumption. destruct W; constructor; cbn; assumption. Qed.
  Lemma addnb_sdb : forall nb (d : DS) bl, d_blocks d = nb ++ bl -> addnb nb (sd_blocks d bl) = d.
  Proof. intros nb d bl E. unfold addnb. destruct d; cbn in *. rewrite E. reflexivity. Qed.
  Lemma pend_shape : forall nb (d : DS) bl X, d_blocks d = nb ++ bl -> sd_blocks (sd_h (sd_blocks d bl) X) (nb ++ d_blocks (sd_blocks d bl)) = sd_h d X.
  Proof. intros nb d bl X E. destruct d; cbn in *. rewrite E. reflexivity. Qed.
  Lemma kill_frame_addnb : forall nb (dc dk : DS), kill_frame dc dk -> kill_frame (addnb nb dc) (addnb nb dk).
  Proof.
    intros nb dc dk [E S]. constructor.
    - rewrite d_blocks_addnb. unfold addnb. rewrite E at 1. reflexivity.
    - rewrite !d_blocks_addnb. intros x Hx. apply in_app_or in Hx as [Hx|Hx]; apply in_or_app; [left; exact Hx| right; exact (S x Hx)].
  Qed.

  (** stores below the arm's frame (a [wbelow] window) leave the heap blocks, the non-scratch arena and dsl.c's statics alone *)
  Lemma agree_munch : forall F st LA LBL m m' W, RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' ->
    wbelow W (ac_lo F) (ac_sp F + 1152) ->
    forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a).
  Proof.
    intros F st LA LBL m m' W HP AOK MU WB a Ha. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *. apply MU.
    assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
    { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
      - destruct Ha as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
      - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
    unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia].
  Qed.

  (** two z_streams at the payload words of two heap blocks are apart unless the words agree *)
  Lemma strm_apart : forall s L m (B1 B2 : block) p1 p2 a, RHEAP s L m -> In B1 L -> In B2 L ->
    p1 = blk_addr B1 + 16 -> p2 = blk_addr B2 + 16 -> 16 + 112 <= blk_size B1 -> 16 + 112 <= blk_size B2 -> p1 <> p2 ->
    p1 <= a < p1 + 112 -> ~ (p2 <= a < p2 + 112).
  Proof.
    intros s L m B1 B2 p1 p2 a HP H1 H2 E1 E2 S1 S2 NE Ra Rb.
    assert (NB : B1 <> B2) by (intros <-; apply NE; lia).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    pose proof (ids_apart_vals L B1 B2 ND H1 H2 NB) as NI.
    apply (rheap_apart s L m B1 B2 a HP H1 H2 NI); lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** THE SITE *)
  (* ------------------------------------------------------------------- *)
  (** the destructors in the x form (LibRepP.kill_stmtPx: the arena list and the header map ride through, so the pending stream's
      representation, read at the same map, can be filed after the kill) = DslZlibClosed's KILL_DEF_U / KILL_INF_U at the
      instance; kill_stmtU_of_x gives arm_machU's fields from them *)
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtPx srep_def srep_inf trep tfp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtPx srep_def srep_inf trep tfp P_INFLATE_END (zkillD_infP z st) pv F i d.

  (* ------------------------------------------------------------------- *)
  (** *** NEW r2: the kill survival of the pending view (PendRep_r2.pl_kill_def / pl_kill_inf): the 11-15 kill branch of
      hput_siteL (A_hputLP.v l.461-642 / l.643-825) as a statement of its own: the destructor of ANOTHER slot's library stream
      runs at the x form (AM_KILL_DEFX / AM_KILL_INFX) over the grants-free table at the widened context F' (the grants' blocks
      NL join the caller's), the grants ride through (ZKillPend.implM_addnb), and the pending stream survives (presA / presP) *)
  (* ------------------------------------------------------------------- *)
  (** a cleared slot holds no payload, in range or past the end of the list *)
  Lemma hp_nth_set_nth_empty : forall (l : list (handle DslZlib.zobj)) j, h_p (nth j (set_nth j l h_empty) h_empty) = None.
  Proof.
    intros l j. destruct (Nat.lt_ge_cases j (length l)) as [Hl|Hl].
    - rewrite nth_set_nth_same by exact Hl. reflexivity.
    - rewrite nth_overflow by (rewrite length_set_nth; exact Hl). reflexivity.
  Qed.

  (** the grants-free table and the grants put back *)
  Lemma sdb_addnb_back : forall nb (dk : DS), sd_blocks (addnb nb dk) (d_blocks dk) = dk.
  Proof. intros nb dk. destruct dk; reflexivity. Qed.

  (** the widened context of the destructor: the pending grants' blocks are the caller's *)
  Definition ctx_nl (F : actxP) (NL : list block) : actxP :=
    ACTX (ac_sp F) (ac_gp F) (ac_buf F) (ac_lb F ++ NL) (ac_pay F) (ac_cfg F) (ac_lo F) (ac_ab F) (ac_k F).

  Lemma ctx_nl_ok : forall F NL, pactx_ok F -> pactx_ok (ctx_nl F NL).
  Proof.
    intros F NL (A16 & CE & ALO & AAB & AB47 & INB). unfold pactx_ok, ctx_nl; cbn [ac_sp ac_lo ac_ab ac_buf ac_lb ac_k ac_cfg].
    repeat (split; [assumption|]). apply in_or_app; left; exact INB.
  Qed.

  Lemma presP_nl : forall F NL W m m', presP (ctx_nl F NL) W m m' -> presP F W m m'.
  Proof.
    intros F NL W m m' PR a Ha HC. apply PR; [exact Ha|]. unfold pclient, ctx_nl in *. cbn [ac_sp ac_lb] in *.
    destruct HC as [HC|[(b & Hb & Rb)|HC]]; [left; exact HC| right; left; exists b; split; [apply in_or_app; left; exact Hb| exact Rb]| right; right; exact HC].
  Qed.

  Lemma pend_kill_def : forall o pv n nb F d i z ds pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtP (librepPend o pv n nb) hpP P_DEFLATE_END (zkillD_defP z ds) pv' F i d.
  Proof.
    intros o pv n nb F d i z ds pv' EP. unfold kill_stmtP.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM.
    destruct MK as (errv & V & REL & WF & BAND & CH & SCR & HP & LRP & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LRP as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO).
    set (dc := sd_blocks d bl0) in *.
    set (F' := ctx_nl F NL).
    assert (AOK' : pactx_ok F') by (apply ctx_nl_ok; exact AOK).
    assert (HPK : RHEAP s (ac_lb F' ++ LA ++ LBL0) m).
    { eapply RHEAP_perm; [exact HP|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
    assert (IO1 : ids_ok (nb ++ bl0) (d_alloc_n d)) by (rewrite <- EB; exact (di_ids _ DINV)).
    assert (IO0 : ids_ok bl0 (d_alloc_n d)).
    { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1. exact (NoDup_app_remove_l _ _ N1). }
    assert (DINVc : dinv dc) by (apply dinv_blocks; [exact DINV| exact IO0]).
    assert (WFc : vm_wf dc) by (destruct WF; constructor; assumption).
    assert (MKc : MemInvPKc (librepPat srep_def srep_inf trep tfp LA HA) hpP F' i pv' dc s m c LA LBL0).
    { exists errv. repeat (split; [first [exact V| exact REL| exact WFc| exact BAND| exact CH| exact SCR| exact HPK| exact (conj eq_refl LX)
                                         | exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                                         | exact MEMI| exact ST]|]). exact AUX. }
    (* the victim's blocks are not the grants *)
    assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (def_blks ds)).
    { apply Forall_forall. intros b' Hb Hn. pose proof (LibRepP.lux_perm LX) as PMX.
      assert (Hb' : In b' (obj_blks (h_p (nth (N.to_nat i) (d_h dc) h_empty)))) by (change (d_h dc) with (d_h d); rewrite <- nthN_nth, EP; exact Hb).
      destruct (proj1 (in_map_iff fst bl0 b') (slot_ids_in _ _ _ _ PMX Hb')) as (x & Ex & Hx).
      exact (FRS b' x Hn Hx Ex). }
    assert (ED : hclr i d = addnb nb (hclr i dc)).
    { rewrite <- hclr_addnb. f_equal. symmetry. apply addnb_sdb. exact EB. }
    rewrite ED.
    pose proof (AM_KILL_DEFX F' dc i z ds pv' EP LA HA) as KSt. unfold kill_stmtP in KSt.
    eapply implMD_mono.
    { eapply (implM_addnb nb psegs (zkillD_defP z ds) (hclr i dc) s _ _ (zkillD_def_addnb nb z ds FA)).
      eapply (KSt s); first [exact AOK'| exact MKc| exact DINVc| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM]. }
    cbv beta. intros [[] dk] st2 ms2 (r0 & Er & PO). destruct r0 as [[] dk0]. unfold liftnb in Er. cbn [fst snd] in Er. injection Er as Edk. subst dk.
    unfold kill_postP in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
    pose proof MIc2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    destruct LR2 as [-> LX2].
    pose proof (kf_sub _ _ KF2) as DKB.
    pose proof (kf_eq _ _ KF2) as EDK.
    assert (DKT : d_t dk0 = d_t d) by (rewrite EDK; reflexivity).
    assert (DKH : d_h dk0 = set_nthN i (d_h d) h_empty) by (rewrite EDK; reflexivity).
    assert (DKT' : d_t (addnb nb dk0) = d_t d) by (rewrite <- DKT; destruct dk0; reflexivity).
    assert (DKH' : d_h (addnb nb dk0) = set_nthN i (d_h d) h_empty) by (rewrite <- DKH; destruct dk0; reflexivity).
    (* the victim's z_stream sits in a payload arena block; its word is not the pending one *)
    assert (HL16 : length (d_h d) = 16%nat) by exact (vw_h_len d WF).
    assert (HI : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hl|Hl]; [exact Hl|].
      exfalso. rewrite nthN_nth, nth_overflow in EP by lia. discriminate EP. }
    assert (HLC : length (pws c) = 16%nat).
    { unfold pws. rewrite length_map. pose proof REL as RR. unfold vm_rel in RR.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
      match goal with H : hs_rel _ _ _ |- _ => rewrite <- (hs_rel_length _ _ _ H) end.
      unfold hclr. cbn [d_h sd_h]. rewrite set_nthN_set_nth, length_set_nth. exact HL16. }
    assert (VIC : exists B0, In B0 (lib_arena LA) /\ pv' = blk_addr B0 + 16 /\ 16 + 112 <= blk_size B0).
    { pose proof (LibRepP.lux_slot_rep LX) as SLX. destruct (SLX (N.to_nat i) HI) as (_ & _ & R).
      change (d_h dc) with (d_h d) in R. rewrite <- nthN_nth, EP in R. destruct R as [(B0 & HB0 & EB0 & RB0) _].
      exists B0. split; [exact (LibRepP.pay_arena_sub _ _ HB0)|].
      rewrite set_nthN_set_nth, nth_set_nth_same in EB0 by lia.
      split; [exact EB0|]. cbv [SIZEOF_z_stream] in RB0. lia. }
    assert (NEP : pv' <> pv).
    { intros E. apply (DW (N.to_nat i) HI); [rewrite <- nthN_nth, EP; discriminate|].
      rewrite set_nthN_set_nth, nth_set_nth_same by lia. exact E. }
    (* the pending stream survived the destructor *)
    assert (SR2 : srep_of m2 (bmap (nb ++ bl0) (NL ++ LBL0)) HA pv o).
    { eapply srep_of_frame; [exact SR|]. intros a Ha. destruct Ha as [Ha|(b' & B & Hb & EBb & Ra)].
      - destruct IA as (Bp & HBp & EBp & RBp). destruct VIC as (B0 & HB0 & EB0 & RB0).
        unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha, RBp.
        apply PA2.
        + exists Bp. split; [apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp)| lia].
        + apply (strm_apart s (ac_lb F ++ LA ++ NL ++ LBL0) m Bp B0 pv pv' a HP); try lia.
          * apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp).
          * apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact HB0.
      - assert (Hn : In b' (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
        rewrite (bmap_app_in nb NL bl0 LBL0 b' LRn Hn) in EBb. pose proof (bmap_In _ _ _ _ EBb) as HBn.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact HBn))
          as (R1 & _ & _ & R4 & _).
        refine (proj1 (PR2 a ltac:(lia) _)). unfold pclient. cbn [ac_lb]. right. left. exists B. split; [apply in_or_app; right; exact HBn| exact Ra]. }
    assert (SR3 : srep_of m2 (bmap (nb ++ d_blocks dk0) (NL ++ LBL2)) HA pv o) by (eapply srep_of_remap; [exact LRn| exact PM| exact SR2]).
    assert (DINVk : dinv (addnb nb dk0)).
    { unfold addnb. apply dinv_blocks; [exact DINV2|]. pose proof (di_ids _ DINV2) as IOk.
      assert (DKN : d_alloc_n dk0 = d_alloc_n d) by (rewrite EDK; reflexivity). rewrite DKN in IOk |- *.
      apply (ids_ok_addnb nb (d_blocks dk0) bl0 (d_alloc_n d) IO1 IOk). intros b' x Hb Hx. exact (FRS b' x Hb (DKB x Hx)). }
    assert (KFk : kill_frame (addnb nb (hclr i dc)) (addnb nb dk0)) by (apply kill_frame_addnb; exact KF2).
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    assert (WFk : vm_wf (addnb nb dk0)) by (destruct WF2; constructor; assumption).
    { cbn [snd]. exists LA, (NL ++ LBL2), errv2.
      do 6 (split; [first [exact V2| exact REL2| exact WFk| exact BAND2| exact CH2| exact SCR2]|]).
      split.
      { eapply RHEAP_perm; [exact HP2|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
      split; [| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact UR2
                                          | exact MEMI2| exact ST2]|]); exact AUX2].
      { exists NL, LBL2, (d_blocks dk0), HA. split; [reflexivity|]. split; [exact LRn|]. split; [apply d_blocks_addnb|].
        split; [rewrite sdb_addnb_back; exact LX2|]. split; [exact LP|]. split; [exact PM|].
        split; [intros b' x Hb Hx; exact (FRS b' x Hb (DKB x Hx))|]. split; [exact IA|]. split; [exact PVR|].
        split; [exact SR3|]. split; [intros a Ha Ht; apply (TA a Ha); rewrite DKT' in Ht; exact Ht|].
        split; [| rewrite DKT'; exact ZO].
        intros j Hj HN. rewrite DKH', set_nthN_set_nth in HN.
        destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE]; [exfalso; exact (HN (hp_nth_set_nth_empty (d_h d) (N.to_nat i)))|].
        rewrite nth_set_nth_other in HN by exact NE.
        intros E. apply (DW j Hj HN). rewrite set_nthN_set_nth, nth_set_nth_other by exact NE. exact E. } }
    split; [exact (presP_nl F NL _ m m2 PR2)|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINVk|]. split; [exact KFk|].
    intros a Ha HB HW. apply (WMk a Ha); [| exact HW]. change (ac_lb F') with (ac_lb F ++ NL).
    destruct HB as (b' & Hb & Rb). exists b'. split; [| exact Rb]. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; left; exact Hb| right; exact Hb].
  Qed.


  Lemma pend_kill_inf : forall o pv n nb F d i z st pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtP (librepPend o pv n nb) hpP P_INFLATE_END (zkillD_infP z st) pv' F i d.
  Proof.
    intros o pv n nb F d i z st pv' EP. unfold kill_stmtP.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM.
    destruct MK as (errv & V & REL & WF & BAND & CH & SCR & HP & LRP & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LRP as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO).
    set (dc := sd_blocks d bl0) in *.
    set (F' := ctx_nl F NL).
    assert (AOK' : pactx_ok F') by (apply ctx_nl_ok; exact AOK).
    assert (HPK : RHEAP s (ac_lb F' ++ LA ++ LBL0) m).
    { eapply RHEAP_perm; [exact HP|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
    assert (IO1 : ids_ok (nb ++ bl0) (d_alloc_n d)) by (rewrite <- EB; exact (di_ids _ DINV)).
    assert (IO0 : ids_ok bl0 (d_alloc_n d)).
    { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1. exact (NoDup_app_remove_l _ _ N1). }
    assert (DINVc : dinv dc) by (apply dinv_blocks; [exact DINV| exact IO0]).
    assert (WFc : vm_wf dc) by (destruct WF; constructor; assumption).
    assert (MKc : MemInvPKc (librepPat srep_def srep_inf trep tfp LA HA) hpP F' i pv' dc s m c LA LBL0).
    { exists errv. repeat (split; [first [exact V| exact REL| exact WFc| exact BAND| exact CH| exact SCR| exact HPK| exact (conj eq_refl LX)
                                         | exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                                         | exact MEMI| exact ST]|]). exact AUX. }
    (* the victim's blocks are not the grants *)
    assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (inf_blks st)).
    { apply Forall_forall. intros b' Hb Hn. pose proof (LibRepP.lux_perm LX) as PMX.
      assert (Hb' : In b' (obj_blks (h_p (nth (N.to_nat i) (d_h dc) h_empty)))) by (change (d_h dc) with (d_h d); rewrite <- nthN_nth, EP; exact Hb).
      destruct (proj1 (in_map_iff fst bl0 b') (slot_ids_in _ _ _ _ PMX Hb')) as (x & Ex & Hx).
      exact (FRS b' x Hn Hx Ex). }
    assert (ED : hclr i d = addnb nb (hclr i dc)).
    { rewrite <- hclr_addnb. f_equal. symmetry. apply addnb_sdb. exact EB. }
    rewrite ED.
    pose proof (AM_KILL_INFX F' dc i z st pv' EP LA HA) as KSt. unfold kill_stmtP in KSt.
    eapply implMD_mono.
    { eapply (implM_addnb nb psegs (zkillD_infP z st) (hclr i dc) s _ _ (zkillD_inf_addnb nb z st FA)).
      eapply (KSt s); first [exact AOK'| exact MKc| exact DINVc| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM]. }
    cbv beta. intros [[] dk] st2 ms2 (r0 & Er & PO). destruct r0 as [[] dk0]. unfold liftnb in Er. cbn [fst snd] in Er. injection Er as Edk. subst dk.
    unfold kill_postP in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
    pose proof MIc2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    destruct LR2 as [-> LX2].
    pose proof (kf_sub _ _ KF2) as DKB.
    pose proof (kf_eq _ _ KF2) as EDK.
    assert (DKT : d_t dk0 = d_t d) by (rewrite EDK; reflexivity).
    assert (DKH : d_h dk0 = set_nthN i (d_h d) h_empty) by (rewrite EDK; reflexivity).
    assert (DKT' : d_t (addnb nb dk0) = d_t d) by (rewrite <- DKT; destruct dk0; reflexivity).
    assert (DKH' : d_h (addnb nb dk0) = set_nthN i (d_h d) h_empty) by (rewrite <- DKH; destruct dk0; reflexivity).
    (* the victim's z_stream sits in a payload arena block; its word is not the pending one *)
    assert (HL16 : length (d_h d) = 16%nat) by exact (vw_h_len d WF).
    assert (HI : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hl|Hl]; [exact Hl|].
      exfalso. rewrite nthN_nth, nth_overflow in EP by lia. discriminate EP. }
    assert (HLC : length (pws c) = 16%nat).
    { unfold pws. rewrite length_map. pose proof REL as RR. unfold vm_rel in RR.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
      match goal with H : hs_rel _ _ _ |- _ => rewrite <- (hs_rel_length _ _ _ H) end.
      unfold hclr. cbn [d_h sd_h]. rewrite set_nthN_set_nth, length_set_nth. exact HL16. }
    assert (VIC : exists B0, In B0 (lib_arena LA) /\ pv' = blk_addr B0 + 16 /\ 16 + 112 <= blk_size B0).
    { pose proof (LibRepP.lux_slot_rep LX) as SLX. destruct (SLX (N.to_nat i) HI) as (_ & _ & R).
      change (d_h dc) with (d_h d) in R. rewrite <- nthN_nth, EP in R. destruct R as [(B0 & HB0 & EB0 & RB0) _].
      exists B0. split; [exact (LibRepP.pay_arena_sub _ _ HB0)|].
      rewrite set_nthN_set_nth, nth_set_nth_same in EB0 by lia.
      split; [exact EB0|]. cbv [SIZEOF_z_stream] in RB0. lia. }
    assert (NEP : pv' <> pv).
    { intros E. apply (DW (N.to_nat i) HI); [rewrite <- nthN_nth, EP; discriminate|].
      rewrite set_nthN_set_nth, nth_set_nth_same by lia. exact E. }
    (* the pending stream survived the destructor *)
    assert (SR2 : srep_of m2 (bmap (nb ++ bl0) (NL ++ LBL0)) HA pv o).
    { eapply srep_of_frame; [exact SR|]. intros a Ha. destruct Ha as [Ha|(b' & B & Hb & EBb & Ra)].
      - destruct IA as (Bp & HBp & EBp & RBp). destruct VIC as (B0 & HB0 & EB0 & RB0).
        unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha, RBp.
        apply PA2.
        + exists Bp. split; [apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp)| lia].
        + apply (strm_apart s (ac_lb F ++ LA ++ NL ++ LBL0) m Bp B0 pv pv' a HP); try lia.
          * apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp).
          * apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact HB0.
      - assert (Hn : In b' (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
        rewrite (bmap_app_in nb NL bl0 LBL0 b' LRn Hn) in EBb. pose proof (bmap_In _ _ _ _ EBb) as HBn.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact HBn))
          as (R1 & _ & _ & R4 & _).
        refine (proj1 (PR2 a ltac:(lia) _)). unfold pclient. cbn [ac_lb]. right. left. exists B. split; [apply in_or_app; right; exact HBn| exact Ra]. }
    assert (SR3 : srep_of m2 (bmap (nb ++ d_blocks dk0) (NL ++ LBL2)) HA pv o) by (eapply srep_of_remap; [exact LRn| exact PM| exact SR2]).
    assert (DINVk : dinv (addnb nb dk0)).
    { unfold addnb. apply dinv_blocks; [exact DINV2|]. pose proof (di_ids _ DINV2) as IOk.
      assert (DKN : d_alloc_n dk0 = d_alloc_n d) by (rewrite EDK; reflexivity). rewrite DKN in IOk |- *.
      apply (ids_ok_addnb nb (d_blocks dk0) bl0 (d_alloc_n d) IO1 IOk). intros b' x Hb Hx. exact (FRS b' x Hb (DKB x Hx)). }
    assert (KFk : kill_frame (addnb nb (hclr i dc)) (addnb nb dk0)) by (apply kill_frame_addnb; exact KF2).
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    assert (WFk : vm_wf (addnb nb dk0)) by (destruct WF2; constructor; assumption).
    { cbn [snd]. exists LA, (NL ++ LBL2), errv2.
      do 6 (split; [first [exact V2| exact REL2| exact WFk| exact BAND2| exact CH2| exact SCR2]|]).
      split.
      { eapply RHEAP_perm; [exact HP2|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
      split; [| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact UR2
                                          | exact MEMI2| exact ST2]|]); exact AUX2].
      { exists NL, LBL2, (d_blocks dk0), HA. split; [reflexivity|]. split; [exact LRn|]. split; [apply d_blocks_addnb|].
        split; [rewrite sdb_addnb_back; exact LX2|]. split; [exact LP|]. split; [exact PM|].
        split; [intros b' x Hb Hx; exact (FRS b' x Hb (DKB x Hx))|]. split; [exact IA|]. split; [exact PVR|].
        split; [exact SR3|]. split; [intros a Ha Ht; apply (TA a Ha); rewrite DKT' in Ht; exact Ht|].
        split; [| rewrite DKT'; exact ZO].
        intros j Hj HN. rewrite DKH', set_nthN_set_nth in HN.
        destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE]; [exfalso; exact (HN (hp_nth_set_nth_empty (d_h d) (N.to_nat i)))|].
        rewrite nth_set_nth_other in HN by exact NE.
        intros E. apply (DW j Hj HN). rewrite set_nthN_set_nth, nth_set_nth_other by exact NE. exact E. } }
    split; [exact (presP_nl F NL _ m m2 PR2)|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINVk|]. split; [exact KFk|].
    intros a Ha HB HW. apply (WMk a Ha); [| exact HW]. change (ac_lb F') with (ac_lb F ++ NL).
    destruct HB as (b' & Hb & Rb). exists b'. split; [| exact Rb]. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; left; exact Hb| right; exact Hb].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** NEW r2 (      's fixed statement): the pending view's laws, PendRep_r2.pend_laws at librepP / hpP *)
  (* ------------------------------------------------------------------- *)
  (** pl_clear: clearing a slot without a library payload keeps the pending view (lrx_clear on the grants-free table) *)
  Lemma librepPend_clear : forall o pv n nb m d ps LA LBL i, librepPend o pv n nb m d ps LA LBL ->
    lib_payload (h_p (nthN i (d_h d) h_empty)) = false -> librepPend o pv n nb m (hclr i d) (set_nthN i ps 0) LA LBL.
  Proof.
    intros o pv n nb m d ps LA LBL i (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO) NP.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LR|]. split; [exact EB|].
    split.
    { rewrite nthN_nth in NP.
      pose proof (lrx_clear srep_def srep_inf trep tfp m (sd_blocks d bl0) ps LA LBL0 HA (N.to_nat i) LX NP) as X.
      rewrite N2Nat.id in X. rewrite set_nthN_set_nth. exact X. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PVR|].
    split; [exact SR|]. split; [exact TA|]. split; [| exact ZO].
    intros j Hj HN.
    assert (E : d_h (hclr i d) = set_nth (N.to_nat i) (d_h d) h_empty) by (unfold hclr; rewrite <- set_nthN_set_nth; reflexivity).
    rewrite E in HN. rewrite set_nthN_set_nth.
    destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE].
    - exfalso. exact (HN (hp_nth_set_nth_empty (d_h d) (N.to_nat i))).
    - rewrite nth_set_nth_other in HN by exact NE. rewrite nth_set_nth_other by exact NE. exact (DW j Hj HN).
  Qed.

  (** pl_file: the pending stream filed in an empty slot is the ordinary representation (file_pend, then pend_shape) *)
  Lemma librepPend_file : forall kind o pv n nb m d ps LA LBL i,
    ((kind = K_DEF /\ exists z ds, o = ZO_def z ds) \/ (kind = K_INF /\ exists z st, o = ZO_inf z st)) ->
    librepPend o pv n nb m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
    LIB m (sd_h d (set_nthN i (d_h d) (hput_e_r2 kind o n))) (set_nthN i ps pv) LA LBL.
  Proof.
    intros kind o pv n nb m d ps LA LBL i KO (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO) Hi HE.
    exists HA.
    assert (EK : h_kind (hput_e kind o n) = kind_of (Some o)) by (cbn; destruct KO as [[-> (z' & ds' & ->)]|[-> (z' & s' & ->)]]; reflexivity).
    rewrite nthN_nth in HE.
    pose proof (file_pend m (sd_blocks d bl0) ps LA LBL0 HA (N.to_nat i) (hput_e kind o n) pv nb NL o LX ltac:(lia) HE LR FRS PM
                  eq_refl EK LP IA PVR SR TA ltac:(intros j Hj _ HN; exact (DW j Hj HN)) ZO) as X.
    rewrite (pend_shape nb d bl0 _ EB) in X. rewrite !set_nthN_set_nth. exact X.
  Qed.

  Theorem pend_laws_librepPend : forall kind o pv n nb, 0 < pv < 2^64 ->
    ((kind = K_DEF /\ exists z ds, o = ZO_def z ds) \/ (kind = K_INF /\ exists z st, o = ZO_inf z st)) ->
    pend_laws (librepP srep_def srep_inf trep tfp) hpP (librepPend o pv n nb) kind o pv n nb.
  Proof.
    intros kind o pv n nb PVR KO. constructor.
    - exact PVR.
    - intros m m' d ps LA LBL H AG AB. exact (librepPend_frame o pv n nb m m' d ps LA LBL H AG AB).
    - intros m d d' ps LA LBL H Eh Et Eb Ea. exact (librepPend_vm o pv n nb m d d' ps LA LBL H Eh Et Eb Ea).
    - intros m d ps LA LBL e (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR' & SR & TA & DW & ZO) He.
      exact (lr_kinds_ok srep_def srep_inf trep tfp m (sd_blocks d bl0) ps LA LBL0 e (ex_intro _ HA LX) He).
    - intros m d ps LA LBL i H NP. exact (librepPend_clear o pv n nb m d ps LA LBL i H NP).
    - intros F d i z ds pv' EP. exact (pend_kill_def o pv n nb F d i z ds pv' EP).
    - intros F d i z st pv' EP. exact (pend_kill_inf o pv n nb F d i z st pv' EP).
    - intros m d ps LA LBL i H Hi HE. exact (librepPend_file kind o pv n nb m d ps LA LBL i KO H Hi HE).
  Qed.
End HputL.
