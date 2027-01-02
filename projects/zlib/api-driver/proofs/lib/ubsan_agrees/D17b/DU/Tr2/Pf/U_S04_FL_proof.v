(*                          proof of target_run segment U_S04_FL (api r2          UBSAN, pin                     , lps         ):
   D17b/DU/Tr2/Seg/U_S04_FL.frag_FLx_stmtP, entry target_run+0x2d8 (P_DISPATCH), through the arm, exit target_run+0x29a4 (P_JOIN).
   Route: the 11-15 D17b/DP/Sp/P_fr_loop.v l.262 frag_FLx_proof, the same steps over the r2 UBSan frame (V @504, steps @584,
   frame 1312, op index in s5, s10 = 16 restored by the [li s10,16] at target_run+0x29a0).
   Section hypotheses (        R1,    ,       ):
     AMP          : arm_machP ...           11-15 P_fr_loop.v l.46 (Hypothesis AMP),    
     A00 .. A27   : U_A00_stmt .. U_A27_stmt 11-15 P_fr_loop.v l.260 (Hypothesis ARMS), as the 28 arm statements (   )
     minv_reframe_r2 : minv_reframe_r2_stmt   R3 site                                    (           , md5         ),
                                              from 11-15 P_fr_lib.v l.444
   Local (   , small pure lemmas, 11-15 names): wbelow (P_fr_lib.v l.35), wbelow_outside / disjoint_from_sub (l.45 / l.58),
   arena_chain_blocks_of (l.230), presP_of_munch (l.284), presP_trans (l.334), spriv_band (l.340), presP_mono (l.343),
   spriv_frame (l.362), spriv_presP (l.390), spriv_pscratch (l.430), over the r2 UBSan bands. The dispatch walk of this
   segment's own instructions (z28_cases / op_mod28_P / inc_steps / tr_D, 11-15 D17b/DP/Sp/P_tr_L.v l.82 / l.86 / l.95 / l.102)
   is the module D17b.DU.Tr2.Seg.U_S04_FL_walk (file U_S04_FL_walk.v, the small import set of SP1Walk). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_S04_FL.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A00 U_A01 U_A02 U_A03 U_A04 U_A05 U_A06 U_A07 U_A08 U_A09
  U_A10 U_A11 U_A12 U_A13 U_A14 U_A15 U_A16 U_A17 U_A18 U_A19 U_A20 U_A21 U_A22 U_A23 U_A24 U_A25 U_A26 U_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import minv_reframe_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_S04_FL_walk.   (* LAST: the segment's own walk *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** Local pure lemmas (RULING    ; 11-15 D17b/DP/Sp/P_fr_lib.v, over the r2 UBSan bands)              *)
(* ===================================================================== *)
(** 11-15 P_fr_lib.v l.35, verbatim (the published site minv_reframe_r2 writes its body out) *)
Definition wbelow (W : list (Z * Z)) (lo hi : Z) : Prop := Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W.

(** 11-15 P_fr_lib.v l.45 *)
Lemma wbelow_outside : forall W lo hi x, wbelow W lo hi -> (x < lo \/ hi <= x) -> outside W x.
Proof.
  intros W lo hi x HW Hx. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** 11-15 P_fr_lib.v l.58 *)
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  intros W A n A' n' D H1 H2. induction W as [|[l h] W IH]; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

(** ** Reduction whitelists for the D-state and the cell record (11-15 P_fr_lib.v, verbatim) *)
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

(** [vm_rel] for an updated pair (d', c') from [REL : vm_rel .. d c]: field by field (11-15 P_fr_lib.v) *)
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbn_in E1; dvcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

(** the r2 UBSan band sizes *)
Lemma U_const_cellsC_size : forall SPF, cells_size (const_cellsC SPF) = 16%nat. Proof. reflexivity. Qed.
Lemma U_const_cells_size : forall k af rep, cells_size (const_cells k af rep) = 48%nat. Proof. reflexivity. Qed.

Section Loc.
  Context {rc : runConstT}.

  (** 11-15 P_fr_lib.v l.230 *)
  Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
  Qed.

  (** 11-15 P_fr_lib.v l.284: [presP] for the spine's window from a footprint inside [lo, SPF + 1312) (r2 UBSan frame) *)
  Lemma presP_of_munch : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> munch W m m' -> wmono psegs m m' ->
    wbelow W (ac_lo F) (ac_sp F + 1312) ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winF, P_TR_FRAME, PRELRO_LO in *; [lia| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP in HC. lia.
  Qed.

  (** 11-15 P_fr_lib.v l.334 *)
  Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

  (** 11-15 P_fr_lib.v l.340: the band inside [spriv] is MemInvP's [PCONSTS_any] *)
  Lemma spriv_band : forall F s sv m, spriv F s sv m -> PCONSTS_any F m.
  Proof. intros F s sv m (_ & _ & _ & B & _). exists (ps_af s), (ps_rep s). exact B. Qed.

  (** 11-15 P_fr_lib.v l.343 *)
  Lemma presP_mono : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
    split; [exact H1|]. intros X. apply H2. apply HW. exact X.
  Qed.

  (** 11-15 P_fr_lib.v l.362: the spine-private cells ride across a footprint that avoids them (r2 UBSan: scratch [0,48),
      [64,96), [144,152), band C [48,64), band A [96,144), band B [152,264), line [264,504), locals [1152,1208),
      saves [1208,1312)) *)
  Lemma spriv_frame : forall F s sv m m' W,
    spriv F s sv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F) 504 -> disjoint_from W (ac_sp F + 1152) 160 ->
    spriv F s sv m'.
  Proof.
    intros F s sv m m' W ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & (S2 & S2a & S2b) & (line & S3) & (loc & S4) & S5) MU WM D1 D2.
    unfold spriv, PCONSTS. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in *.
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc2. eapply rw_cells_transport; [exact S1b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc3. eapply rw_cells_transport; [exact S1c| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - split; [| split].
      + eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. rewrite U_const_cellsC_size. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
      + eapply rw_cells_transport; [exact S2a| exact MU| exact WM|]. rewrite U_const_cells_size. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
      + eapply rw_cells_transport; [exact S2b| exact MU| exact WM|]. rewrite const_cellsB_size. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists line. eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists loc. eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| cbn; lia| cbn; lia].
    - eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| cbn; lia| cbn; lia].
  Qed.

  (** 11-15 P_fr_lib.v l.390: ... and across any [presP] with a window inside [winArmP] u below sp, given the junk bands
      afterwards ([pscratch]) *)
  Lemma spriv_presP : forall F (Wn : Z -> Prop) s sv m m',
    spriv F s sv m -> presP F Wn m m' -> pscratch F m' ->
    (forall a, Wn a -> winArmP F a \/ a < ac_sp F) ->
    0 <= ac_sp F -> ac_sp F + 1312 <= 2^64 ->
    spriv F s sv m'.
  Proof.
    intros F Wn s sv m m' (S1 & S1b & S1c & (S2 & S2a & S2b) & S3 & S4 & S5) PR (P1 & P1b & P1c & P2 & P3) HW SP0 SPB.
    assert (T : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 1312 ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs).
    { intros A cs [[Hwf HB] HW0] LoA HiA NW. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
        rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
        destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
      - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
        destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi. }
    unfold spriv, PCONSTS. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in *.
    split; [exact P1|]. split; [exact P1b|]. split; [exact P1c|].
    split; [| split; [exact P2| split; [exact P3|]]].
    - split; [| split].
      + apply (T _ _ S2); [lia| rewrite U_const_cellsC_size; cbn; lia| rewrite U_const_cellsC_size; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
      + apply (T _ _ S2a); [lia| rewrite U_const_cells_size; cbn; lia| rewrite U_const_cells_size; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
      + apply (T _ _ S2b); [lia| rewrite const_cellsB_size; cbn; lia| rewrite const_cellsB_size; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
    - apply (T _ _ S5); [lia| cbn; lia| cbn; intros a Ha Wa]. destruct (HW a Wa) as [X|X]; [| lia].
      unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
  Qed.

  (** 11-15 P_fr_lib.v l.430: the spine's private cells give the arm its scratch bands (r2 UBSan: the same five chunks) *)
  Lemma spriv_pscratch : forall F s sv m, spriv F s sv m -> pscratch F m.
  Proof. intros F s sv m (S1 & S1b & S1c & _ & S3 & S4 & _). exact (conj S1 (conj S1b (conj S1c (conj S3 S4)))). Qed.
End Loc.

(* ===================================================================== *)
(** ** frag_FL: steps++ and op (tr_D), the INLINED arm (premise, accounting included), [li s10,16]       *)
(* ===================================================================== *)
Section FL.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** 11-15 P_fr_loop.v l.46 (   ) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  (** 11-15 P_fr_loop.v l.260 ARMS, as the 28 arm statements (   ) *)
  Hypothesis A00 : U_A00_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A01 : U_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A02 : U_A02_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A03 : U_A03_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A04 : U_A04_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A05 : U_A05_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A06 : U_A06_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A07 : U_A07_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A08 : U_A08_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A09 : U_A09_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A10 : U_A10_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A11 : U_A11_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A12 : U_A12_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A13 : U_A13_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A14 : U_A14_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A15 : U_A15_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A16 : U_A16_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A17 : U_A17_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A18 : U_A18_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A19 : U_A19_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A20 : U_A20_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A21 : U_A21_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A22 : U_A22_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A23 : U_A23_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A24 : U_A24_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A25 : U_A25_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A26 : U_A26_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis A27 : U_A27_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  (** R3 site (                                  ), 11-15 P_fr_lib.v l.444 *)
  Hypothesis minv_reframe_r2 : minv_reframe_r2_stmt librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).

  (** the 11-15 [ARMS] out of the 28 arm statements *)
  Lemma ARMS : forall k, (k < 28)%N -> arm_stmtPxB zstepD zkill_def zkill_inf zser_def zser_inf librep hp k.
  Proof.
    intros k Hk. rewrite <- (N2Z.id k). assert (HZ : 0 <= Z.of_N k < 28) by lia.
    destruct (z28_cases _ HZ) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]];
      rewrite E.
    (* one sentence per residue, in the order of z28_cases (     a [first] over the 28 arms tries the wrong ones, 3.3 s) *)
    - exact A00. - exact A01. - exact A02. - exact A03. - exact A04. - exact A05. - exact A06.
    - exact A07. - exact A08. - exact A09. - exact A10. - exact A11. - exact A12. - exact A13.
    - exact A14. - exact A15. - exact A16. - exact A17. - exact A18. - exact A19. - exact A20.
    - exact A21. - exact A22. - exact A23. - exact A24. - exact A25. - exact A26. - exact A27.
  Qed.

  Lemma frag_FLx_proof : frag_FLx_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold frag_FLx_stmtP. intros F K d st m s sv raw x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR DC RB RNE SB NOK NLE NSK NB DINV ROOM FRM EKX BUD.
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16' & CE & ALO & AAB & AB47 & INB).
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in AAB, ALO.
    assert (S1 : AddrU.img_hi <= ac_sp F) by lia.
    assert (S2 : ac_sp F + 1312 <= 2^64) by lia.
    pose proof (vw_steps _ WF) as VS. pose proof (vw_budget _ WF) as VB. pose proof (vw_step_max _ WF) as VSM.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & Erest).
    unfold lregsP, wz in *.
    (* steps++ ; op ; the table jump, up to the arm's entry *)
    apply implM_prefix.
    eapply (tr_D _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) raw c m FR fc);
      [exact S1| exact S2| lia| exact V| rewrite E12; lia| rewrite E12; lia| exact MEMI|].
    intros k m1 y10 y11 y12 y13 KR EK V1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (SPR1 : spriv F s sv m1) by (eapply spriv_frame; [exact SPR| exact MU1| exact WM1| cbn; lia| cbn; lia]).
    assert (WB : wbelow [(ac_sp F + 584, ac_sp F + 592)] (ac_lo F) (ac_sp F + 1312)) by (unfold wbelow; repeat constructor; cbn; lia).
    assert (MINV1 : MINV F (sd_steps d (d_steps d + 1)) st m1).
    { assert (WBL : Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + 1152) [(ac_sp F + 584, ac_sp F + 592)])
        by (repeat constructor; cbn; lia).
      assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_steps d (d_steps d + 1)) (inc_steps c)) by (unfold inc_steps; vm_rel_from REL).
      assert (WF1 : vm_wf (sd_steps d (d_steps d + 1))) by (destruct WF; constructor; dvcbn; try assumption; try lia).
      assert (CEND : ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (unfold zlength in *; lia).
      exact (minv_reframe_r2 (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d (sd_steps d (d_steps d + 1)) st m m1
               [(ac_sp F + 584, ac_sp F + 592)] c (inc_steps c) LA LBL errv
               V REL WF CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX (spriv_band F s sv m1 SPR1) AOK IB3 CEND
               (arena_chain_blocks_of m (mv_arena c) d LA CH) MU1 WM1 WBL MI1 ST1 V1 REL1 WF1
               eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
    assert (PR1 : presP F (winF F) m m1) by exact (presP_of_munch F st (LA ++ LBL) m m1 _ HP CE MU1 WM1 WB).
    pose proof (spriv_pscratch F s sv m1 SPR1) as SC1.
    assert (EKX1 : ExitKitU.exit_kitU m1).
    { eapply (ExitKitU.exit_kitU_munch _ m m1 MU1 WM1); [| exact EKX].
      intros a Ha. pose proof (ExitKitU.exit_kit_cells_img a Ha) as (R & _). cbn. lia. }
    clear V REL CH SC HP LR ALLOCINJ SO PAY CFG ERR UP UR MEMI ST AUX V1 MU1 WM1 MI1 ST1 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 Erest VS VB VSM WF IB1 IB2 IB3.
    clear LA LBL errv.
    (* the model: modify, then the arm with its accounting *)
    apply implMD_modify_bind. cbv beta zeta.
    assert (EOP : Z.of_N (Z.to_N raw mod dtD_ops (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf))%N = raw mod 28).
    { cbn [dtD_ops zlib_targetDP zlib_targetD]. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
    assert (EK2 : (Z.to_N raw mod dtD_ops (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf))%N = Z.to_N k).
    { apply N2Z.inj. rewrite EOP, Z2N.id by lia. exact EK. }
    rewrite EK2.
    unfold plregs.
    eapply implM_post_evt.
    { eapply (ARMS (Z.to_N k) ltac:(lia) F (sd_steps d (d_steps d + 1)) st);
        [exact AOK| exact MINV1| exact SC1| exact DINV| exact ROOM| dvcbn; exact NOK| dvcbn; exact NLE| dvcbn; exact NSK| dvcbn; exact NB
        | reflexivity| reflexivity| rewrite Z2N.id by lia; reflexivity| exact FRM| exact EKX1| exact BUD]. }
    cbv beta. intros [rv d'] st' ms' [PO BPO]. unfold arm_postP in PO. destruct rv.
    destruct PO as (ra' & t0 & t1 & t2 & q8 & q9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & q18 & q21 & q26 & t3 & t4 & t5 & t6 & FR' & fc' & m2
                    & -> & FRM' & MI2 & SC2 & PR2 & FL).
    (* li s10,16 : back at the join *)
    unfold arm_regsP, wz, P_ARM_EXIT. pose proof MI2 as MI2'.
    destruct MI2' as (c2 & LA2 & LBL2 & errv2 & V2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & _).
    zstep. apply evt_done.
    exists ra', t0, t1, t2, q8, q9, a0, a1, a2, a3, a4, a5, a6, a7, q18, q21, t3, t4, t5, t6, FR', fc', m2.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI2|]. split.
    - eapply (spriv_presP F (winArmP F)); [exact SPR1| exact PR2| exact SC2| intros a Ha; left; exact Ha| lia| lia].
    - split; [| split].
      + eapply presP_trans; [exact PR1|]. eapply presP_mono; [| exact PR2].
        unfold winArmP, winF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF, P_TR_FRAME. intros a Ha. lia.
      + rewrite EK. rewrite Z2N.id in FL by lia. exact FL.
      + exact BPO.
  Qed.
End FL.
(* Print Assumptions frag_FLx_proof: in the check file Chk_U_S04_FL.v (one 2.6 s sentence, kept out of this file by    ). *)
