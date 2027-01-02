(*                          (api r2          UBSAN, pin                     , lps         ): SHARED library of the seven
   UBSan VM check rows U_V2..U_V6 (V_check_stmt 1..7 of D17b/DU/Tr2/Seg/U_V_stmts.v),              's assignment (      ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.U_Vchk_lib (tree path D17b/DU/Tr2/Pf/U_Vchk_lib.v).
   Contents, each with its 11-15 source (graded package        , plain-tactic sources in w2 D17b/DP/Sp):
   - chk_finish (P_fr_vop.v:115): from the check arms' midpoint [chk_mid] through "if ok then ret tt else chk_fail" to [vpost];
     the FAIL tail is              's published walk D17b/DU/Tr2/Pf/U_S06_VOP_wH.tr_Tfail (target_run+0x1f3c) (md5         ).
     Its two librep laws are explicit premises (LR_FRAME_law / LR_VM_law of sites/du/note_siteG_r2 = arm_machP's lr_frame /
     lr_vm,    ): pass (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP). The reframe is       's BUILT DU
     Tr2/Sp/PA_fr_lib.minv_reframe (     , md5         ;    ), so no minv_reframe_r2 site premise is needed.
   - rdW / rd_ok / u32_pre_next: the out-of-line dsl_u32 read state (             's draft).
   - tr_Rwg (P_tr_Vc.v:50 tr_Twg_ret): the want/got return target_run+0x26dc shared by the digest (sub 1) and alloc (sub 7)
     lines: "bne s1,s0 -> target_run+0x1f3c; j target_run+0x29a4".
   - the model's operand readers as pure functions (P_vop_lib.v:24-131: u8D .. u64D, dsl_u*_eval) against the r2 UBSan
     out-of-line dsl_u32 (D17b/DU/Sp/U_u32.u32_fun, built in w2), u64_fun = two u32_fun (dsl.h dsl_vop_u64 "lo | hi << 32").
   - minv_machine (P_fr_loop.v:51) and the small pure lemmas of P_fr_lib.v without a built DU r2 twin (   ), under their
     11-15 names (texts as             /             published them, r2 UBSan frame 1312).
   Symbol plus offset only. Every proof closed (Qed). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.                                     
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_V_stmts.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** helpers:       's BUILT D17b/DU/Tr2/Sp/PA_fr_lib (     , md5         ;    ,    ) gives wbelow, wbelow_outside,
    wbelow_disjoint, dvcbn, dvcbn_in, vm_rel_from, VAT_lengths, arena_head_range, arena_chain_blocks_of, hs_rel_wf, vm_rel_wf,
    zbyte_at_to_bytes, to_bytes_length, presP_trans, minv_reframe. Here only what it lacks (11-15 P_fr_lib.v / P_fr_loop.v,
    r2 UBSan frame 1312), under the 11-15 names. *)
(* ===================================================================== *)
(** 11-15 P_fr_lib.v:56 *)
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  intros W A n A' n' D H1 H2. induction W as [|[l h] W IH]; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

(** the six parts of [pactx_ok] the proofs read (by projection, so an appended conjunct does not matter) *)
Lemma pactx_parts {rc : runConstT} : forall F, pactx_ok F ->
  ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
  /\ In (ac_buf F) (ac_lb F).
Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

(** 11-15 P_fr_u0.v:46 *)
Lemma implMD_bind_eval {rc : runConstT} : forall {A B} (m0 : MDP A) (k : A -> MDP B) (d : DS) (a : A) (d' : DS) st Q ms,
  m0 d st = Monad.mret (a, d') st -> implM psegs (k a d') st Q ms -> implM psegs (bindD m0 k d) st Q ms.
Proof. intros A B m0 k d a d' st Q ms E H. unfold implM, bindD, Monad.mbind in *. rewrite E. cbn [Monad.mret ebind fst snd]. exact H. Qed.

Section FrLibU.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** 11-15 P_fr_lib.v:204: [presP] for the spine's window from a footprint inside [lo, SPF + 1312) (r2 UBSan frame) *)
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

  (** 11-15 P_fr_lib.v:235: the band inside [spriv] is MemInvP's [PCONSTS_any] *)
  Lemma spriv_band : forall F s sv m, spriv F s sv m -> PCONSTS_any F m.
  Proof. intros F s sv m (_ & _ & _ & B & _). exists (ps_af s), (ps_rep s). exact B. Qed.

  (** 11-15 P_fr_lib.v:253: the spine-private cells ride across a footprint that avoids them (r2 UBSan: scratch [0,48),
      [64,96), [144,152), bands C [48,64) / A [96,144) / B [152,264), line [264,504), locals [1152,1208), saves [1208,1312)) *)
  Lemma spriv_frame : forall F s sv m m' W,
    spriv F s sv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F) 504 -> disjoint_from W (ac_sp F + 1152) 160 ->
    spriv F s sv m'.
  Proof.
    intros F s sv m m' W ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3) & (loc & S4) & S5) MU WM D1 D2.
    unfold PCONSTS in S2. destruct S2 as (S2a & S2b & S2c).
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc2. eapply rw_cells_transport; [exact S1b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc3. eapply rw_cells_transport; [exact S1c| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - unfold PCONSTS. split; [| split].
      + eapply rw_cells_transport; [exact S2a| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_BANDC_OFF; cbn; lia| unfold P_BANDC_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact S2b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_BAND_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact S2c| exact MU| exact WM|]. rewrite const_cellsB_size.
        eapply disjoint_from_sub; [exact D1| unfold P_BANDB_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia].
    - exists line. eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_S_OFF; cbn; lia| unfold P_S_OFF; cbn; lia].
    - exists loc. eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_LOCALS_OFF; cbn; lia| unfold P_LOCALS_OFF; cbn; lia].
    - eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_SAVES_OFF; cbn; lia| unfold P_SAVES_OFF; cbn; lia].
  Qed.

  (** 11-15 P_fr_loop.v:51: everything a segment lemma wants, out of the opened invariant + the context (r2 UBSan: frame 1312,
      AddrU's image bound) *)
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
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.
End FrLibU.

(* ===================================================================== *)
(** ** the D-state after a note (11-15 P_fr_vop.v:97, :99, over the DU site's [vnote_d_r2]) *)
(* ===================================================================== *)
Lemma dconst_vnote_d : forall K b l (d : DS), dconst K d -> dconst K (vnote_d_r2 b l d).
Proof. intros K b l d H. unfold vnote_d_r2. cbv zeta. destruct (d_terse d); [| destruct (_ <? _)]; unfold dconst in *; dvcbn; exact H. Qed.
Lemma vnote_d_n_fail : forall b l (d : DS), d_n_fail (vnote_d_r2 b l d) = d_n_fail d.
Proof. intros b l d. unfold vnote_d_r2. cbv zeta. destruct (d_terse d); [| destruct (_ <? _)]; dvcbn; reflexivity. Qed.

(* ===================================================================== *)
(** ** the model's operand readers as pure functions (11-15 P_vop_lib.v:24-131), against the r2 UBSan dsl_u32 (U_u32.u32_fun) *)
(* ===================================================================== *)
Definition u8D (d : DS) : Z * DS := if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
Definition u16D (d : DS) : Z * DS := let '(a, d1) := u8D d in let '(b, d2) := u8D d1 in (a + 256 * b, d2).
Definition u32D (d : DS) : Z * DS := let '(a, d1) := u16D d in let '(b, d2) := u16D d1 in (a + 65536 * b, d2).
Definition u64D (d : DS) : Z * DS := let '(lo, d1) := u32D d in let '(hi, d2) := u32D d1 in (lo + 4294967296 * hi, d2).

(** pointwise, no functional extensionality (             's published text,         ) *)
Lemma bindD_eval : forall {A B} (m0 : MDP A) (f : A -> MDP B) d s (a : A) (d' : DS),
  m0 d s = Monad.mret (a, d') s -> bindD m0 f d s = f a d' s.
Proof. intros A B m0 f d s a d' E. unfold bindD, Monad.mbind. rewrite E. cbn [Monad.mret ebind fst snd]. reflexivity. Qed.

Lemma dsl_u8_eval : forall d s, @dsl_u8 PState bptr DslZlib.zt DslZlib.zobj d s = Monad.mret (u8D d) s.
Proof. intros d s. reflexivity. Qed.
Lemma dsl_u16_eval : forall d s, @dsl_u16 PState bptr DslZlib.zt DslZlib.zobj d s = Monad.mret (u16D d) s.
Proof.
  intros d s. unfold dsl_u16.
  rewrite (bindD_eval _ _ d s (fst (u8D d)) (snd (u8D d))) by (rewrite dsl_u8_eval; destruct (u8D d); reflexivity). cbv beta.
  rewrite (bindD_eval _ _ (snd (u8D d)) s (fst (u8D (snd (u8D d)))) (snd (u8D (snd (u8D d)))))
    by (rewrite dsl_u8_eval; destruct (u8D (snd (u8D d))); reflexivity). cbv beta.
  unfold ret, retD, u16D. destruct (u8D d) as [a d1]. cbn [fst snd]. destruct (u8D d1) as [b d2]. reflexivity.
Qed.
Lemma dsl_u32_eval : forall d s, @dsl_u32 PState bptr DslZlib.zt DslZlib.zobj d s = Monad.mret (u32D d) s.
Proof.
  intros d s. unfold dsl_u32.
  rewrite (bindD_eval _ _ d s (fst (u16D d)) (snd (u16D d))) by (rewrite dsl_u16_eval; destruct (u16D d); reflexivity). cbv beta.
  rewrite (bindD_eval _ _ (snd (u16D d)) s (fst (u16D (snd (u16D d)))) (snd (u16D (snd (u16D d)))))
    by (rewrite dsl_u16_eval; destruct (u16D (snd (u16D d))); reflexivity). cbv beta.
  unfold ret, retD, u32D. destruct (u16D d) as [a d1]. cbn [fst snd]. destruct (u16D d1) as [b d2]. reflexivity.
Qed.
Lemma dsl_u64_eval : forall d s, @dsl_u64 PState bptr DslZlib.zt DslZlib.zobj d s = Monad.mret (u64D d) s.
Proof.
  intros d s. unfold dsl_u64.
  rewrite (bindD_eval _ _ d s (fst (u32D d)) (snd (u32D d))) by (rewrite dsl_u32_eval; destruct (u32D d); reflexivity). cbv beta.
  rewrite (bindD_eval _ _ (snd (u32D d)) s (fst (u32D (snd (u32D d)))) (snd (u32D (snd (u32D d)))))
    by (rewrite dsl_u32_eval; destruct (u32D (snd (u32D d))); reflexivity). cbv beta.
  unfold ret, retD, u64D. destruct (u32D d) as [a d1]. cbn [fst snd]. destruct (u32D d1) as [b d2]. reflexivity.
Qed.

Lemma sd_pc_sd_pc : forall (d : DS) a b, sd_pc (sd_pc d a) b = sd_pc d b.
Proof. intros d a b. destruct d; reflexivity. Qed.
Lemma d_fe_sd_pc : forall (d : DS) a, d_fe (sd_pc d a) = d_fe d.  Proof. intros d a; destruct d; reflexivity. Qed.
Lemma d_prog_sd_pc : forall (d : DS) a, d_prog (sd_pc d a) = d_prog d.  Proof. intros d a; destruct d; reflexivity. Qed.
Lemma d_pc_sd_pc : forall (d : DS) a, d_pc (sd_pc d a) = a.  Proof. intros d a; destruct d; reflexivity. Qed.

(** P_vop_lib.v:86, over U_u32.obyte *)
Lemma u8D_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u8D d = (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u8D, obyte.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|GT].
  - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd]. f_equal. destruct d; reflexivity.
  - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd]. rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

Lemma obyte_pc : forall fe payload pc, 0 <= pc -> pc <= snd (obyte fe payload pc).
Proof. intros fe payload pc H. unfold obyte. destruct (pc <? fe); cbn; lia. Qed.

(** P_vop_lib.v:113 u32D_fun, against U_u32.u32_fun (four obytes) *)
Lemma u32D_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u32D d = (fst (u32_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u32_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u32D, u16D, u32_fun.
  set (pay := to_bytes (d_prog d)). set (fe := d_fe d).
  rewrite (u8D_fun d FB PC). pose proof (obyte_pc fe pay (d_pc d) PC) as P1. fold pay fe.
  destruct (obyte fe pay (d_pc d)) as [a pc1] eqn:E1. cbn [fst snd] in *.
  rewrite (u8D_fun (sd_pc d pc1)) by (rewrite ?d_prog_sd_pc, ?d_pc_sd_pc; first [exact FB| lia]).
  rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. fold pay fe.
  pose proof (obyte_pc fe pay pc1 ltac:(lia)) as P2.
  destruct (obyte fe pay pc1) as [b pc2] eqn:E2. cbn [fst snd] in *.
  rewrite (u8D_fun (sd_pc d pc2)) by (rewrite ?d_prog_sd_pc, ?d_pc_sd_pc; first [exact FB| lia]).
  rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. fold pay fe.
  pose proof (obyte_pc fe pay pc2 ltac:(lia)) as P3.
  destruct (obyte fe pay pc2) as [c pc3] eqn:E3. cbn [fst snd] in *.
  rewrite (u8D_fun (sd_pc d pc3)) by (rewrite ?d_prog_sd_pc, ?d_pc_sd_pc; first [exact FB| lia]).
  rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. fold pay fe.
  destruct (obyte fe pay pc3) as [e pc4] eqn:E4. cbn [fst snd]. f_equal. lia.
Qed.

(** dsl_vop_u64 = two dsl_u32 (dsl.h dsl_vop_u64, "lo | hi << 32"): the r2 UBSan closed form *)
Definition u64_fun (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(lo, p1) := u32_fun fe payload pc0 in let '(hi, p2) := u32_fun fe payload p1 in (lo + 4294967296 * hi, p2).

Lemma u64_bounds : forall fe payload pc0, pc0 <= fe ->
  0 <= fst (u64_fun fe payload pc0) < 2^64 /\ pc0 <= snd (u64_fun fe payload pc0) <= fe.
Proof.
  intros fe payload pc0 H0. unfold u64_fun.
  pose proof (u32_bounds fe payload pc0 H0) as [R1 P1]. destruct (u32_fun fe payload pc0) as [lo p1]; cbn [fst snd] in R1, P1.
  pose proof (u32_bounds fe payload p1 ltac:(lia)) as [R2 P2]. destruct (u32_fun fe payload p1) as [hi p2]; cbn [fst snd] in R2, P2.
  cbn [fst snd]. lia.
Qed.

Lemma u32_fun_pc : forall fe payload pc, 0 <= pc -> pc <= snd (u32_fun fe payload pc).
Proof.
  intros fe payload pc H. unfold u32_fun.
  pose proof (obyte_pc fe payload pc H) as P1. destruct (obyte fe payload pc) as [a pc1]. cbn in P1.
  pose proof (obyte_pc fe payload pc1 ltac:(lia)) as P2. destruct (obyte fe payload pc1) as [b pc2]. cbn in P2.
  pose proof (obyte_pc fe payload pc2 ltac:(lia)) as P3. destruct (obyte fe payload pc2) as [c pc3]. cbn in P3.
  pose proof (obyte_pc fe payload pc3 ltac:(lia)) as P4. destruct (obyte fe payload pc3) as [e pc4]. cbn in *. lia.
Qed.

(** P_vop_lib.v:131 u64D_fun *)
Lemma u64D_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u64D d = (fst (u64_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u64_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u64D, u64_fun.
  rewrite (u32D_fun d FB PC). pose proof (u32_fun_pc (d_fe d) (to_bytes (d_prog d)) (d_pc d) PC) as P1.
  destruct (u32_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [a pc1] eqn:E1. cbn [fst snd] in *.
  rewrite (u32D_fun (sd_pc d pc1)) by (rewrite ?d_prog_sd_pc, ?d_pc_sd_pc; first [exact FB| lia]).
  rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc.
  destruct (u32_fun (d_fe d) (to_bytes (d_prog d)) pc1) as [b pc2]. reflexivity.
Qed.

(** the read-state after a dsl_u32 (             's draft) *)
Lemma u32_pre_next : forall vA v payload, u8_pre vA v payload -> u8_pre vA (set_pc v (u32_pc v payload)) payload.
Proof.
  intros vA v payload (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  pose proof (u32_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ B]. unfold u32_pc.
  split; [apply u32_wf; assumption|]. cbn. repeat split; try assumption; lia.
Qed.

(** the footprint of out-of-line operand reads: V.pc and dsl_u32's 32-byte frame below sp (             's draft) *)
Definition rdW (SPF : Z) : list (Z * Z) := [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24); (SPF - 32, SPF)].
Lemma munch_rd2 : forall SPF m m1 m2, munch (rdW SPF) m m1 -> munch (rdW SPF) m1 m2 -> munch (rdW SPF) m m2.
Proof. intros SPF m m1 m2 H1 H2. eapply munch_trans; [exact H1| exact H2]. Qed.

(** the read-state bundle an arm carries between operand reads *)
Definition rd_ok (SPF lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) : Prop :=
  VAT psegs m (SPF + P_V_OFF) v /\ vmc_wf v /\ mem_inv psegs m /\ u8ro psegs m (mv_prog v) payload /\ u8_pre (SPF + P_V_OFF) v payload
  /\ stk psegs m lo SPF.

(* ===================================================================== *)
(** ** tr_Rwg, target_run+0x26dc: the want/got return of the digest and alloc lines (11-15 P_tr_Vc.v:50 tr_Twg_ret):
    "if (s1 != s0) goto fail (target_run+0x1f3c); goto join (target_run+0x29a4)" *)
(* ===================================================================== *)
Definition P_R_WG : Z := (addr! (AddrU.f_target_run + 0x26dc)).

Lemma tr_Rwg : forall (Q : machine_state -> Prop) (SPF c cl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 got) (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if want =? got then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 got) (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_R_WG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RW RG K. unfold plregs, P_JOIN, P_T_FAIL, P_R_WG in *.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(* ===================================================================== *)
(** ** chk_finish (11-15 P_fr_vop.v:115): "if ok then ret tt else chk_fail" from the midpoint to the common post *)
(* ===================================================================== *)
Section ChkFinish.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma chk_finish : forall (LRF : LR_FRAME_law librep) (LRV : LR_VM_law librep)
      F K s sv m0 (ok : bool) (d3 : DS) st3 ms3,
    spctx_ok F K -> dconst K d3 -> chk_mid librep hp F s sv m0 (ok, d3) st3 ms3 ->
    implM psegs ((if ok then ret tt else chk_fail) d3) st3 (vpost librep hp F s sv m0) ms3.
  Proof.
    intros LRF LRV F K s sv m0 ok d3 st3 ms3 SP DC3
      (y1 & t0 & t1 & t2 & y8 & y9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & y18 & y21 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & NF3).
    pose proof (proj1 SP) as AOK. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    cbn [fst snd] in MI3, NF3 |- *. destruct ok.
    - apply implMD_ret. apply evt_done.
      exists y1, t0, t1, t2, y8, y9, a0, a1, a2, a3, a4, a5, a6, a7, y18, y21, t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3| exact PR3].
    - unfold chk_fail, modify. apply implMD_modify.
      destruct MI3 as (c3 & LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SC3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof (minv_machine hp F K d3 st3 m3 c3 LA3 LBL3 SP DC3 V3 REL3 WF3 CH3 HP3) as (WFC3 & B0' & B1' & B2' & B3' & _).
      pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E19' & _).
      unfold lregsP.
      eapply (tr_Tfail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c3 m3 FR3 fc3); [lia| unfold P_TR_FRAME; lia| exact V3| exact WFC3| exact MEMI3| rewrite E19'; lia|].
      intros m4 V4 MU4 WM4 MI4. apply evt_done.
      assert (SPR4 : spriv F s sv m4) by (eapply spriv_frame; [exact SPR3| exact MU4| exact WM4| cbn; lia| cbn; lia]).
      exists y1, t0, t1, t2, y8, y9, (Z_to_bv 64 (mv_n_fail c3 + 1)), a1, a2, a3, a4, a5, a6, a7, y18, y21, t3, t4, t5, t6, FR3, fc3, m4.
      split; [reflexivity|]. split; [exact FRM3|].
      split.
      { eapply (minv_reframe librep hp LRF LRV F d3 _ st3 m3 m4 _ c3 (fail_vmc c3) LA3 LBL3 errv3);
          try first [exact V3| exact REL3| exact WF3| exact CH3| exact SC3| exact HP3| exact LR3| exact AEF3| exact SO3| exact PAY3| exact CFG3
                    | exact IB13| exact IB23| exact IB33| exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK| exact MU4| exact WM4| exact MI4
                    | exact V4| reflexivity].
        all: try solve [eapply spriv_band; exact SPR4].
        all: try solve [unfold zlength in *; lia].
        all: try solve [eapply arena_chain_blocks_of; exact CH3].
        all: try solve [unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia].
        all: try solve [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]].
        all: try solve [pose proof REL3 as RL; unfold vm_rel, fail_vmc in RL |- *; dvcbn_in RL; dvcbn;
          repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence].
        all: try solve [destruct WF3; constructor; dvcbn; try assumption; try lia]. }
      split; [exact SPR4|]. eapply presP_trans; [exact PR3|].
      eapply (presP_of_munch F st3 (LA3 ++ LBL3)); [exact HP3| lia| exact MU4| exact WM4| unfold wbelow; repeat constructor; cbn; lia].
  Qed.
End ChkFinish.
