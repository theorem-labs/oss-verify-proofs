(*                        (                   ,              ): THE dsl_cstr SITE on r2          UBSAN (pin                     ,
   lps         ), for r2 UBSan arm 8's name and comment stages. Module SegUS05J.U_A08_cstr.
                                           (      ; plain-tactic source w2) cstr_siteG, the same statement shape (its
   csite_common / cstrG_post / cstr_siteG_stmt under their 11-15 names, the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame,
   ArmStmtP}: P_V_OFF = 504) and the same proof steps:
   - the machine: SegUS05J.U_A08_cseg's four segments of the r2 UBSan dsl_cstr (csU_enter / csU_mid / csU_null / csU_copy;
     memcpy inside csU_copy, the built D17b/DU/F_memcpy);
   - dsl_take: the PROVED DU site du/dsl_take_spec_r2 (dsl_take_spec_r2_proof.dsl_take_spec_r2), the out word in cstr's own
     frame (sp - 40, zeroed by cstr), tied to the model by the built D17b/DU/Sp/A26_sim.take_sim;
   - the grant: the PROVED DU site du/zalloc_siteA_r2 (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof) at sp - 48;
   - the relation across the prologue and the take: the built r2 D17b/DU/Tr2/Sp/PA_minv transports (warm footprint);
   - u8_pre from the PROVED du/u8_pre_ofA_r2.
   SECTION HYPOTHESES (the laws of the representation, arm_machP field shapes lr_frame / lr_vm / lr_arena of Tr2/ArmStmtP,
   and zalloc_siteA_r2's two library premises): LR_FRAME, LR_VM, LR_ARENA, MALLOC : rmalloc_stmt, TW : towrite_stmt.
   11-15 had LR_FRAME, LR_VM, MALLOC (its zalloc_siteP took fewer premises than r2's zalloc_siteA_r2). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm USpPres U_u8 H_u16 H_take H_stage A26_sim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_a26 PA_model.   (* takeD_prstep / takeD_bytes ; prstep_mf / prstep_dinv *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 u8_pre_ofA_r2 dsl_take_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require dsl_take_spec_r2_proof zalloc_siteA_r2_proof u8_pre_ofA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_cseg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the cap the image's dsl_cstr holds as a literal ([li a1,128] at dsl_cstr+0x1c) *)
Definition CSTR_CAP : N := 128.
(** the stack dsl_cstr needs below the call sp: its 48-byte frame, then the deeper of dsl_take (48) and dsl_zalloc *)
Definition U_CSTR_STACK : Z := 48 + ZALLOC_STACK.

(* ===================================================================== *)
(** ** small facts (memory only; 11-15 A_cstrGO.v l.76-110,    )          *)
(* ===================================================================== *)
Lemma munch_catO : forall (W1 W2 : list (Z * Z)) (m1 m2 m3 : mem), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof.
  intros W1 W2 m1 m2 m3 H1 H2 x O.
  assert (OO : outside W1 (bv_unsigned x) /\ outside W2 (bv_unsigned x)).
  { clear H1 H2. induction W1 as [|[l h] W1 IH]; cbn [app outside] in O |- *; [split; [exact I| exact O]|].
    destruct O as [Oa Ob]. destruct (IH Ob) as [X Y]. split; [split; [exact Oa| exact X]| exact Y]. }
  destruct OO as [O1 O2]. rewrite (H2 x O2). exact (H1 x O1).
Qed.

Lemma cb_zero_snocO : forall (m : mem) A (n : nat), rw_cells psegs m A [CB (n + 1) (repeat (Z_to_bv 8 0) (n + 1))] ->
  rw_cells psegs m A [CB n (repeat (Z_to_bv 8 0) n)] /\ rw_cells psegs m (A + Z.of_nat n) [CB 1 [Z_to_bv 8 0]].
Proof.
  intros m A n H.
  assert (H' : rw_cells psegs m A ([CB n (repeat (Z_to_bv 8 0) n)] ++ [CB 1 [Z_to_bv 8 0]])).
  { eapply (InitMem.rw_cells_recast psegs); [exact H| | |].
    - cbn. split; [apply repeat_length| split; [reflexivity| exact I]].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. rewrite repeat_app. reflexivity.
    - cbn [app cells_size csize]. lia. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in H'. cbn [cells_size csize] in H'. rewrite Nat.add_0_r in H'. exact H'.
Qed.

Lemma cb_snocO : forall (m : mem) A (n : nat) (bs : list byte) (b : byte), length bs = n ->
  rw_cells psegs m A [CB n bs] -> rw_cells psegs m (A + Z.of_nat n) [CB 1 [b]] ->
  rw_cells psegs m A [CB (length (bs ++ [b])) (bs ++ [b])].
Proof.
  intros m A n bs b L H1 H2.
  assert (H' : rw_cells psegs m A ([CB n bs] ++ [CB 1 [b]])).
  { apply (proj2 (rw_cells_app psegs m A _ _)). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply (InitMem.rw_cells_recast psegs); [exact H'| | |].
  - cbn [cells_wf cell_wf]. split; [reflexivity| exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [app cells_size csize]. rewrite length_app. cbn [length]. lia.
Qed.

(** the D-state after a grant: the model's monotone frame and dinv (11-15 PA_zsite zgrant_mf / zgrant_dinv, at the r2 site's
    zgrant; as          's U_A08_grant.mf_zgrant8 / dinv_zgrant8) *)
Lemma zgrant_mfO : forall (d : DS) p t, d_pc d <= d_fe d -> ArmKitP.mf 0 d (zgrant d p t).
Proof.
  intros d p t PCF. unfold zgrant. constructor; cbn; try reflexivity; try lia.
  - exists []. reflexivity.
  - exists [(p, t)]. reflexivity.
Qed.

Lemma zgrant_dinvO : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> vm_wf (zgrant d p t) -> dinv (zgrant d p t).
Proof.
  intros d p t [WF LV AR H0 BY IDS] TR WF'. unfold zgrant in *.
  constructor; cbn; try assumption.
  - unfold arena_total in *. cbn [fold_right fst snd] in *. lia.
  - constructor; [cbn; lia| exact AR].
Qed.

(** the side goals of PA_minv's transport lemmas *)
Local Ltac fr_side WA HP SI CE MU WM := try first [exact WA| exact HP| exact SI| exact CE| exact MU| exact WM].
Local Ltac readdrG a' :=
  lazymatch goal with
  | |- rw_cells _ _ ?a _ => replace a with a' by first [ cbn [cells_size csize Nat.add]; clear; lia | cbn; clear; lia ]
  end.
Local Ltac readdrH H a' :=
  lazymatch type of H with
  | rw_cells _ _ ?a _ => replace a with a' in H by first [ cbn [cells_size csize Nat.add]; clear; lia | cbn; clear; lia ]
  end.
Local Ltac st4 := unfold RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST; cbn; lia.

Section ACstrGOU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** what every outcome leaves (11-15 A_cstrGO.v l.133): zalloc_siteA_r2.zsite_common with V's whole record as the window of
      its last clause *)
  Definition csite_common (F : actxP) (st st' : PState) (d : DS) (LA LBL : list block) (sp : Z) (m m' : mem) (errv' : word) : Prop :=
    mem_inv psegs m' /\ stk psegs m' (ac_lo F) sp /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' (ac_ab F) /\ ps_so st' = ps_so st
    /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st')
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ stdout_ptr_cells m' /\ prelro_cells0 m'
    /\ (forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs)
    /\ presP F (winVP F) m m'
    /\ rpres (ac_lb F ++ LA ++ LBL) sp (winVP F) m m'.

  (** the site's post (11-15 A_cstrGO.v l.145) *)
  Definition cstrG_post (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp : Z)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : option (list Z) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      let dt := snd (takeD CSTR_CAP d) in
      let ct := take_vmc c (to_bytes (d_prog d)) (Z.of_N CSTR_CAP) in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (errv' : word),
        ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR (ret_pc x1) fc None m' (seg_rom psegs)
        /\ csite_common F st st' dt LA LBL sp m m' errv'
        /\ vm_rel hp (ac_pay F) (ac_cfg F) dt ct /\ vm_wf dt /\ dkeep d dt /\ ArmKitP.mf 0 d dt /\ dinv dt
        /\ match r with
           | (None, d') => d' = dt /\ a0 = wz 0 /\ VAT psegs m' (ac_sp F + P_V_OFF) ct
                           /\ arena_chain psegs m' (mv_arena ct) (d_arena dt) LA /\ scratch_ok m' dt LA
                           /\ RHEAP st' (ac_lb F ++ LA ++ LBL) m' /\ librep m' dt (pws ct) LA LBL
           | (Some bs, d') => exists (p : bptr) (A : Z),
               d' = zgrant dt p (16 + zlength bs) /\ a0 = wz (A + 16) /\ rblock_range A (16 + zlength bs)
               /\ d_live dt + (16 + zlength bs) <= 4194304
               /\ VAT psegs m' (ac_sp F + P_V_OFF) (zgrow_c ct A (16 + zlength bs))
               /\ vm_rel hp (ac_pay F) (ac_cfg F) d' (zgrow_c ct A (16 + zlength bs)) /\ vm_wf d'
               /\ arena_chain psegs m' A (d_arena d') ((p, A, 16 + zlength bs) :: LA) /\ scratch_ok m' d' ((p, A, 16 + zlength bs) :: LA)
               /\ RHEAP st' (ac_lb F ++ ((p, A, 16 + zlength bs) :: LA) ++ LBL) m' /\ librep m' dt (pws ct) LA LBL
               /\ rw_cells psegs m' (A + 16) [CB (length bs) (map (fun v => Z_to_bv 8 v) bs)]
               /\ 1 <= zlength bs <= 129 /\ Forall (fun v => 0 <= v < 256) bs /\ In 0 bs
           end.

  (** THE STATEMENT (11-15 A_cstrGO.v l.173): dsl_cstr(V) at the call sp, the relation opened at [m] *)
  Definition cstr_siteG_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word) (sp : Z)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) sp -> ac_lo F + U_CSTR_STACK <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    dinv d -> frm0 fc ->
    implM psegs (DslPrimD.dsl_cstr raw_malloc DslZlib.Lz CSTR_CAP d) st
      (cstrG_post F d st c LA LBL m sp x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
      (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz U_CSTR) fc None m (seg_rom psegs)).

  (* ------------------------------------------------------------------- *)
  (** *** the proof                                                       *)
  (* ------------------------------------------------------------------- *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.

  Lemma implM_prefixC : forall {A} (c0 : Monad.M PState A) s Q ms,
    evt psegs (fun ms' => implM psegs c0 s Q ms') ms -> implM psegs c0 s Q ms.
  Proof using Type. intros A c0 s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

  Lemma cstr_siteG : cstr_siteG_stmt.
  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW.
    intros F d st m c LA LBL errv sp FR fc x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK V REL WF CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST LOC SPS SP16 DI FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, U_CSTR_STACK, ZALLOC_STACK, RMALLOC_STACK in *.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof PRE as (_ & _ & _ & _ & PL & PCFEc & FEPL & _ & _).
    pose proof (wf_pc c WFC) as Rpc. unfold zu64 in Rpc.
    assert (ZPL : zlength (d_prog d) = mv_prog_len c) by (rewrite <- PL, to_bytes_length; reflexivity).
    assert (PLEN : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, <- ZPL; exact PTOP).
    assert (PCFE : d_pc d <= d_fe d) by (pose proof PCFEc as X; rewrite E3, E5 in X; exact X).
    assert (CAPR : Z.of_N CSTR_CAP <= 65535) by (unfold CSTR_CAP; lia).
    unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    set (capz := Z.of_N CSTR_CAP) in *.
    assert (CAP0 : 0 <= capz) by (subst capz; unfold CSTR_CAP; lia).
    assert (CAPV : capz = 128) by reflexivity.
    (* ---- the model: dsl_cstr = dsl_take ;; dsl_dup _ 1 ; the take as one state function ---- *)
    unfold DslPrimD.dsl_cstr.
    eapply (implMD_run_bind (DslPrimD.dsl_take DslZlib.Lz CSTR_CAP) (takeD CSTR_CAP)); [intros st0; apply dsl_take_run|].
    pose proof (take_sim hp (ac_pay F) (ac_cfg F) CSTR_CAP d c REL WF CAPR) as (SB & SR & SW & SK).
    fold capz in SB, SR. fold P in SB, SR. unfold take_src in SB, SR. cbn [fst snd] in SB, SR.
    change (H_take.take_vmc c P capz) with (take_vmc c P capz) in SR.
    change (H_take.take_w c P capz) with (take_w c P capz) in SB.
    pose proof (PA_a26.takeD_prstep CSTR_CAP d) as PS.
    pose proof (PA_a26.takeD_bytes CSTR_CAP d (vw_prog _ WF)) as FBI.
    set (lit := fst (takeD CSTR_CAP d)) in *. set (dt := snd (takeD CSTR_CAP d)) in *.
    assert (MF : ArmKitP.mf 0 d dt) by (apply PA_model.prstep_mf; [exact PS| exact PCFE]).
    assert (DI' : dinv dt) by (eapply PA_model.prstep_dinv; [exact PS| exact PCFE| exact DI]).
    pose proof (dsl_take_spec_r2_proof.take_w_range c P capz CAP0 PCFEc) as (TW0 & TW1 & TW2).
    pose proof (u16_bounds (mv_frame_end c) P (mv_pc c) PCFEc) as [U16R PC1R].
    change (snd (u16_fun (mv_frame_end c) P (mv_pc c))) with (u16_pc c P) in PC1R.
    assert (LENn : zlength lit = take_w c P capz).
    { pose proof (f_equal (@length _) SB) as SL. rewrite to_bytes_length, length_firstn, length_skipn in SL.
      unfold zlength. cbv delta [DslBytes.byte] in SL |- *. clear - SL TW0 TW1 FEPL PL PC1R Rpc. lia. }
    pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (LR0 : 0 <= Z.of_nat (length lit) <= 128)
      by (unfold zlength in LENn; cbv delta [DslBytes.byte] in LENn |- *; clear - LENn TW0 TW2 CAPV; lia).
    cbv beta.
    (* ---- the machine: cstr's prologue (csU_enter) ---- *)
    apply implM_prefixC.
    eapply (csU_enter x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + 504) (ac_lo F));
      [ unfold zu64; clear - CE ALO AAB AB47 AL AH; lia | clear - LOC; lia | clear - AB47 SPS AAB; lia | exact ST | exact MEMI |].
    intros m1 j MU1 WM1 MI1 ST1 CF1. unfold cs_frameU in CF1.
    (* the frame's cells: the junk word, the out word, the four saves *)
    change [CB 8 j; C8 (Z_to_bv 64 0); C8 x18; C8 x9; C8 x8; C8 x1] with ([CB 8 j] ++ ([C8 (Z_to_bv 64 0)] ++ [C8 x18; C8 x9; C8 x8; C8 x1])) in CF1.
    apply (proj1 (rw_cells_app psegs m1 _ _ _)) in CF1. destruct CF1 as [CFa CF1].
    apply (proj1 (rw_cells_app psegs m1 _ _ _)) in CF1. destruct CF1 as [CFb CFc].
    readdrH CFb (sp + -40). readdrH CFc (sp + -32).
    assert (V1 : VAT psegs m1 (ac_sp F + 504) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|].
      rewrite VmCells.vcells_size. unfold VSIZE. cbn [disjoint_from]. clear - SPS. split; [right; lia| exact I]. }
    assert (PAY1 : bytes_at psegs m1 (ac_pay F) P).
    { eapply bytes_at_transport; [exact PAY| exact MU1|]. cbn [disjoint_from]. rewrite PL.
      clear - PLEN E1 CE LOC. split; [left; lia| exact I]. }
    (* ---- dsl_take(V, 128, &len) from cstr's frame: the proved DU site ---- *)
    eapply evt_cut.
    { eapply (dsl_take_spec_r2_proof.dsl_take_spec_r2 (sp + -48) (ac_sp F + 504) (sp + -40) c P capz (ac_lo F) (Z_to_bv 64 0) m1 FR fc);
        [ exact V1 | unfold u8ro; rewrite E1; exact PAY1 | exact MI1 | exact PRE | clear - CAP0 CAPR; lia
        | exact CFb | clear - SP16; Z.div_mod_to_equations; lia | left; clear - SPS; lia | right; clear; lia
        | right; clear - PLEN CE LOC; lia
        | exact ST1 | clear - LOC; lia | clear - SPS; lia | clear - PLEN CE LOC; lia ]. }
    cbv beta. intros ms' PO. unfold dsl_take_post in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2).
    (* a non-empty slice: inside the payload, the model's bytes *)
    assert (SLICE2 : 0 < take_w c P capz ->
              ac_pay F <= take_ptr c P /\ take_ptr c P + take_w c P capz <= ac_pay F + zlength (d_prog d)
              /\ bytes_at psegs m2 (take_ptr c P) (to_bytes lit)).
    { intros POS.
      assert (TWE0 : mv_frame_end c <= u16_pc c P -> take_w c P capz = 0)
        by (intros GE; unfold take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      destruct (Z_lt_ge_dec (u16_pc c P) (mv_frame_end c)) as [LT|GE];
        [| rewrite (TWE0 ltac:(clear - GE; lia)) in POS; clear - POS; lia].
      assert (TPE : take_ptr c P = mv_prog c + u16_pc c P)
        by (unfold take_ptr; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      rewrite TPE, E1.
      split; [clear - PC1R Rpc; lia|]. split; [rewrite ZPL; clear - TW1 FEPL; lia|].
      rewrite SB.
      unfold u8ro in PB2.
      pose proof (bytes_at_skipn m2 (mv_prog c) P (Z.to_nat (u16_pc c P)) PB2) as SK1.
      replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc c P)) (length P))) with (u16_pc c P) in SK1
        by (clear - PC1R Rpc FEPL PL; lia).
      rewrite E1 in SK1. apply bytes_at_firstn. exact SK1. }
    set (len := take_w c P capz) in *.
    (* cstr's frame after the take: the out word holds the length *)
    assert (CFa2 : rw_cells psegs m2 (sp + -48) [CB 8 j]).
    { eapply rw_cells_transport; [exact CFa| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
      clear - SPS. repeat split; try exact I; lia. }
    assert (CFc2 : rw_cells psegs m2 (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply rw_cells_transport; [exact CFc| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
      clear - SPS. repeat split; try exact I; lia. }
    assert (CF2 : cs_frameU x1 x8 x9 x18 sp m2 j (Z_to_bv 64 len)).
    { unfold cs_frameU.
      change [CB 8 j; C8 (Z_to_bv 64 len); C8 x18; C8 x9; C8 x8; C8 x1]
        with ([CB 8 j] ++ ([C8 (Z_to_bv 64 len)] ++ [C8 x18; C8 x9; C8 x8; C8 x1])).
      apply (proj2 (rw_cells_app psegs m2 _ _ _)). split; [exact CFa2|].
      apply (proj2 (rw_cells_app psegs m2 _ _ _)). split.
      - readdrG (sp + -40). exact OC2.
      - readdrG (sp + -32). exact CFc2. }
    (* ---- the relation's pieces at m2: PA_minv's transports over the two footprints (free stack below sp, V's cursor) ---- *)
    pose proof (munch_catO _ _ _ _ _ MU1 MU2) as MU12. cbn [app] in MU12.
    pose proof (wmono_trans psegs _ _ _ WM1 WM2) as WM12.
    assert (WA : warm [(sp - 48, sp); (ac_sp F + 504 + 16, ac_sp F + 504 + 24); (sp + -40, sp + -40 + 8); (sp + -48 - 48, sp + -48)]
                   (ac_lo F) (ac_sp F + 1152) []).
    { apply warm_cons_stk; [clear - LOC; lia| clear - SPS; lia|]. apply warm_cons_stk; [clear - ALO; lia| clear; lia|].
      apply warm_cons_stk; [clear - LOC; lia| clear - SPS; lia|]. apply warm_cons_stk; [clear - LOC; lia| clear - SPS; lia|]. apply warm_nil. }
    assert (SI : scr_ivs LA []) by (intros iv []).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (CH2 : arena_chain psegs m2 (mv_arena (take_vmc c P capz)) (d_arena dt) LA).
    { rewrite KA. change (mv_arena (take_vmc c P capz)) with (mv_arena c).
      eapply arena_chain_frame_arm; fr_side WA HP SI CE MU12 WM12; [intros b Hb; exact Hb| exact CH]. }
    assert (SCR2 : scratch_ok m2 dt LA).
    { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU12| exact WM12|].
      - intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
      - constructor; [left; cbn; clear - CE LOC; lia|]. constructor; [left; cbn; clear - CE ALO; lia|].
        constructor; [left; cbn; clear - CE LOC; lia|]. constructor; [left; cbn; clear - CE LOC; lia| constructor]. }
    assert (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2) by (eapply RHEAP_frame_arm; fr_side WA HP SI CE MU12 WM12).
    assert (LR2 : librep m2 dt (pws (take_vmc c P capz)) LA LBL).
    { change (pws (take_vmc c P capz)) with (pws c).
      apply (LR_VM m2 d dt (pws c) LA LBL); [| exact KH| exact KT| exact KB| exact KA].
      eapply librep_frame_arm; fr_side WA HP SI CE MU12 WM12; first [exact LR_FRAME| exact LR| (eapply arena_chain_blocks_of; exact CH)]. }
    assert (AEF2 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m2 dt).
    { assert (ALLOCINJ' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m2 d) by (eapply allocinj_cells_frame_arm; fr_side WA HP SI CE MU12 WM12; exact ALLOCINJ).
      unfold allocinj_cells in ALLOCINJ' |- *. rewrite KC, KS, KN. exact ALLOCINJ'. }
    assert (SO2 : stdout_file m2 (ps_so st)).
    { eapply RDriver_ctx.stdout_file_munch; [exact MU12| exact WM12| | exact SO]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha. cbn [outside].
      clear - Ha CE AL AH ALO LOC SPS. repeat split; try exact I; lia. }
    assert (PAY2 : bytes_at psegs m2 (ac_pay F) (to_bytes (d_prog dt))).
    { rewrite KP. eapply bytes_at_blk_frame_arm; fr_side WA HP SI CE MU12 WM12;
        first [exact INBL| exact BNT| exact PAY| (unfold zlength in *; rewrite ?to_bytes_length; clear - IB1 IB2 IB3; lia)]. }
    assert (CFG2 : bytes_at psegs m2 (ac_cfg F) (to_bytes (d_cfg dt))).
    { rewrite KC. eapply bytes_at_blk_frame_arm; fr_side WA HP SI CE MU12 WM12;
        first [exact INBL| exact BNT| exact CFG| (unfold zlength in *; rewrite ?to_bytes_length; clear - IB1 IB2 IB3; lia)]. }
    assert (ERR2 : rw_cells psegs m2 RERRNO [C4 errv]) by (eapply errno_frame_arm; fr_side WA HP SI CE MU12 WM12; exact ERR).
    assert (UP2 : stdout_ptr_cells m2) by (eapply stdout_ptr_cells_frame_arm; fr_side WA HP SI CE MU12 WM12; exact UP).
    assert (UR2 : prelro_cells0 m2) by (eapply prelro_cells0_frame_arm; fr_side WA HP SI CE MU12 WM12; exact UR).
    assert (AUX2 : rauxv_ok m2 (ac_ab F)) by (eapply rauxv_ok_frame_arm; fr_side WA HP SI CE MU12 WM12; [clear - AAB; lia| exact AUX]).
    (* what the caller sees of the two footprints *)
    assert (PR12 : presP F (winVP F) m m2).
    { intros a Ha HC. split; [| intros X; apply WM12; exact X]. apply MU12. rewrite wa_unsigned by (clear - Ha; lia).
      unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC. cbv beta in HC. cbn [outside].
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[HC NU]]].
      - clear - H1 H2 SPS. repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (B1 & _ & _ & B4 & _).
        clear - Hr B1 B4 CE ALO LOC SPS. repeat split; try exact I; lia.
      - clear - HC AL CE ALO LOC SPS. repeat split; try exact I; lia. }
    assert (RP12 : rpres (ac_lb F ++ LA ++ LBL) sp (winVP F) m m2).
    { intros a Ha RC NX. split; [| intros X; apply WM12; exact X]. apply MU12. rewrite wa_unsigned by (clear - Ha; lia).
      unfold winVP, P_V_OFF in NX. cbn [outside].
      destruct RC as [RC|[[RC NS]|(b & Hb & Hr)]].
      - clear - RC NX SPS. repeat split; try exact I; lia.
      - clear - RC AL CE ALO LOC SPS. repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (B1 & _ & _ & B4 & _).
        clear - Hr B1 B4 CE ALO LOC SPS. repeat split; try exact I; lia. }
    (* ---- len < 2^16 ; dsl_zalloc(V, len + 1) (csU_mid) ---- *)
    eapply (csU_mid x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + 504) (ac_lo F)
              ltac:(unfold zu64; clear - CE ALO AAB AB47 AL AH; lia) ltac:(clear - LOC; lia) ltac:(clear - AB47 SPS AAB; lia) _ m2 j len);
      [ clear - TW0 TW2 CAPR; lia | exact CF2 |].
    apply evt_done.
    (* the model: dsl_dup's guards are false (len <= 128), then dsl_zalloc (len + 1) *)
    unfold DslPrimD.dsl_dup. cbv beta zeta.
    lazymatch goal with |- implM _ ((if ?g then _ else _) _) _ _ _ => replace g with false end.
    2:{ symmetry. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite lengthN_length.
        apply orb_false_iff; split; [apply orb_false_iff; split|]; apply N.ltb_ge; clear - LR0; lia. }
    cbv iota.
    replace (lengthN lit + 1)%N with (Z.to_N (len + 1)).
    2:{ rewrite lengthN_length. unfold zlength in LENn. cbv delta [DslBytes.byte] in LENn |- *. clear - LENn TW0. lia. }
    eapply implMD_bind.
    { pose proof (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof librep hp LR_FRAME LR_VM LR_ARENA MALLOC TW) as ZS.
      unfold zalloc_siteA_r2_body in ZS.
      eapply (ZS F dt st m2 (take_vmc c P capz) LA LBL errv (sp + -48) (len + 1) FR fc);
        [ exact AOK | exact V2 | exact SR | exact SW | exact CH2 | exact SCR2 | exact HP2 | exact LR2 | exact AEF2 | exact SO2 | exact PAY2 | exact CFG2
        | exact IB1 | rewrite KC; exact IB2 | rewrite KP; exact IB3 | exact ERR2 | exact UP2 | exact UR2 | exact MI2 | exact AUX2 | exact ST2
        | unfold ZALLOC_STACK, RMALLOC_STACK; clear - LOC; lia | clear - SPS; lia | clear - SP16; Z.div_mod_to_equations; lia
        | clear - TW0 TW2 CAPV; lia | exact FRM ]. }
    intros ok d9 st9 ms9 PO. cbv beta. apply implMD_ret.
    unfold zallocA_post in PO.
    destruct PO as (u0 & u1 & u2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & u3 & u4 & u5 & u6 & m3 & errv3 & -> & ZC & CASE).
    unfold wz in *.
    pose proof ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & FRK & PR3 & RP3).
    (* cstr's frame, the caller's cells and the caller's view through the grant *)
    assert (CF3 : cs_frameU x1 x8 x9 x18 sp m3 j (Z_to_bv 64 len)).
    { unfold cs_frameU in CF2 |- *. apply (FRK _ _ CF2); [clear; lia| cbn [cells_size csize Nat.add]; unfold P_V_OFF; clear - SPS; lia]. }
    assert (FRK13 : forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + 504 -> rw_cells psegs m3 A0 cs).
    { intros A0 cs H L1 L2. apply FRK; [| clear - L1; lia| unfold P_V_OFF; exact L2].
      eapply rw_cells_transport; [exact H| exact MU12| exact WM12|]. cbn [disjoint_from]. clear - L1 L2 SPS. repeat split; try exact I; lia. }
    pose proof (presP_trans F (winVP F) m m2 m3 PR12 PR3) as PR13.
    assert (RP23 : rpres (ac_lb F ++ LA ++ LBL) sp (winVP F) m2 m3).
    { eapply rpres_weaken; [exact RP3| clear; lia| intros b Hb; exact Hb|].
      intros a Xa. unfold vwin_al, P_V_OFF in Xa. unfold winVP, P_V_OFF. clear - Xa. lia. }
    pose proof (rpres_trans _ _ _ _ _ _ RP12 RP23) as RP13.
    destruct ok.
    - (* ======== granted: the copy into the zeroed block (csU_copy) ======== *)
      destruct CASE as (p & A & Ed9 & Ea0 & BR & LOK & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BP3). subst d9 z0.
      pose proof BR as (RA1 & RA2 & RA3 & RA4 & RA5).
      (* every block of the entry lists lies apart from the fresh block *)
      assert (APB : forall b, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b + blk_size b <= A \/ A + (16 + (len + 1)) <= blk_addr b).
      { intros b Hb.
        assert (HbL : In b (ac_lb F ++ ((p, A, 16 + (len + 1)) :: LA) ++ LBL)).
        { apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|]. apply in_or_app; right.
          apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
        assert (NE : blk_id (p, A, 16 + (len + 1)) <> blk_id b).
        { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND. intros E.
          apply in_app_or in Hb. destruct Hb as [Hb|Hb].
          - symmetry in E.
            exact (nodup_map_split blk_id (ac_lb F) (((p, A, 16 + (len + 1)) :: LA) ++ LBL) b (p, A, 16 + (len + 1)) ND Hb
                     ltac:(apply in_or_app; left; left; reflexivity) E).
          - rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND.
            apply NoDup_cons_iff in ND. destruct ND as [NI _].
            apply NI. rewrite E. apply in_map. exact Hb. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3
                      ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
        cbn in DJ. clear - DJ. lia. }
      pose proof (APB (ac_buf F) INBL) as DJB.
      (* the zeroed payload: len bytes and the NUL *)
      replace (Z.to_nat (len + 1)) with (Z.to_nat len + 1)%nat in BP3 by (clear - TW0; lia).
      destruct (cb_zero_snocO _ _ _ BP3) as [Cq1 Cq2].
      eapply (csU_copy x1 x3 (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + 504) (ac_lo F)
                ltac:(unfold zu64; clear - CE ALO AAB AB47 AL AH; lia) ltac:(clear - LOC; lia) ltac:(clear - AB47 SPS AAB; lia)
                _ m3 j len (take_ptr c P) (A + 16) (to_bytes lit) (repeat (Z_to_bv 8 0) (Z.to_nat len)));
        [ exact ST3 | exact CF3 | exact MI3 | clear - RA1; lia | clear - RA4 AH TW0; lia | clear - TW0 TW2 CAPR; lia
        | rewrite to_bytes_length; unfold zlength in LENn; cbv delta [DslBytes.byte] in LENn |- *; clear - LENn; lia
        | exact Cq1 | | left; clear - RA4 CE TW0; lia | ].
      { (* the             take's bytes inside the payload, kept by the grant, apart from the new block *)
        intros LP. destruct (SLICE2 LP) as (P1 & P2 & P3).
        unfold zlength in *. cbv delta [DslBytes.byte] in *.
        split; [unfold zu64; clear - P1 P2 PPOS PTOP AH TW0; lia|]. split; [clear - P2 PTOP AH; lia|]. split.
        - eapply rpres_bytes_at; [exact RP3| exact P3| |].
          + right; right. exists (ac_buf F). split; [exact INBL|]. rewrite to_bytes_length.
            clear - P1 P2 IB1 IB2 IB3 LENn. lia.
          + intros a Ha. unfold vwin_al, P_V_OFF. rewrite to_bytes_length in Ha.
            clear - Ha P2 PTOP CE ALO LENn. lia.
        - clear - DJB P1 P2 IB1 IB2 IB3 TW0. lia. }
      intros m4 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 MU4 WM4 MI4 ST4 DST4.
      (* a write inside the fresh block's payload: what it leaves *)
      assert (T4 : forall A0 cs, rw_cells psegs m3 A0 cs ->
                 (A0 + Z.of_nat (cells_size cs) <= A + 16 \/ A + 16 + len <= A0) -> rw_cells psegs m4 A0 cs).
      { intros A0 cs H D. eapply rw_cells_transport; [exact H| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [exact D| exact I]. }
      assert (O4 : forall a, 0 <= a < 2^64 -> ~ (A + 16 <= a < A + 16 + len) -> m4 (wa a) = m3 (wa a)).
      { intros a Ha N. apply MU4. rewrite wa_unsigned by exact Ha. cbn [outside]. split; [exact N| exact I]. }
      assert (EL : map byte_of lit ++ repeatN 1 0 = lit ++ [0]) by (rewrite (DslPrimD.map_byte_of_id lit FBI); reflexivity).
      assert (ZB : zlength (lit ++ [0]) = len + 1)
        by (unfold zlength in *; cbv delta [DslBytes.byte] in *; rewrite length_app; cbn [length]; clear - LENn; lia).
      unfold cstrG_post. cbv beta zeta iota. rewrite EL.
      exists w5, w6, w7, (Z_to_bv 64 (A + 16)), w11, w12, w13, w14, w15, w16, w17, w28, w29, w30, w31, m4, errv3.
      rewrite !ZB.
      split; [reflexivity|].
      split.
      { (* the common part at m4 *)
        split; [exact MI4|]. split; [exact ST4|].
        split; [apply (T4 _ _ ERR3); st4|].
        split. { eapply rauxv_ok_frame; [exact AUX3| exact MU4| exact WM4|]. constructor; [| constructor]. cbn [fst snd]. unfold RAUXV_CELL. cbn. lia. }
        split; [exact SOE|].
        split. { destruct AEF3 as (Q1 & Q2 & Q3 & rest & LRr & Q4). unfold allocinj_cells.
                 split; [apply (T4 _ _ Q1); st4|]. split; [apply (T4 _ _ Q2); st4|]. split; [apply (T4 _ _ Q3); st4|].
                 exists rest. split; [exact LRr|]. apply (T4 _ _ Q4).
                 match type of Q4 with rw_cells _ _ _ ?cs => assert (SZ4 : Z.of_nat (cells_size cs) = 4096) by reflexivity end.
                 rewrite SZ4. st4. }
        split. { eapply RDriver_ctx.stdout_file_munch; [exact MU4| exact WM4| | exact SO3]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha.
                 cbn [outside]. split; [| exact I]. clear - Ha RA5 TW0. lia. }
        split. { eapply bytes_at_transport; [exact PAY3| exact MU4|]. cbn [disjoint_from]. rewrite to_bytes_length, KP. unfold zlength in IB1, IB2, IB3.
                 cbv delta [DslBytes.byte] in *. split; [| exact I]. clear - DJB IB1 IB2 IB3 TW0. lia. }
        split. { eapply bytes_at_transport; [exact CFG3| exact MU4|]. cbn [disjoint_from]. rewrite to_bytes_length, KC. unfold zlength in IB1, IB2, IB3.
                 cbv delta [DslBytes.byte] in *. split; [| exact I]. clear - DJB IB1 IB2 IB3 TW0. lia. }
        split. { destruct UP3 as [U1 U2]. split; [apply (T4 _ _ U1); st4| apply (T4 _ _ U2); st4]. }
        split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR3 a Ha). apply MU4. try unfold wz.
                 first [rewrite unsigned_lit by lia | rewrite wa_unsigned by lia]. cbn [outside]. split; [| exact I]. clear - Ha RA5 TW0. lia. }
        split. { intros A0 cs H L1 L2. unfold P_V_OFF in L2. apply (T4 _ _ (FRK13 A0 cs H L1 L2)). right. clear - L1 RA4 CE LOC. lia. }
        split. { eapply presP_trans; [exact PR13|].
                 intros a Ha HC. split; [| intros X; apply WM4; exact X]. apply (O4 a Ha).
                 unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC. cbv beta in HC.
                 destruct HC as [[H1 H2]|[(b & Hb & Hr)|[HC NU]]].
                 - clear - H1 RA4 CE ALO. lia.
                 - pose proof (APB b (in_or_app _ _ _ (or_introl Hb))) as D. clear - Hr D. lia.
                 - clear - HC RA5 TW0. lia. }
        eapply rpres_trans; [exact RP13|].
        intros a Ha RC NX. split; [| intros X; apply WM4; exact X]. apply (O4 a Ha).
        destruct RC as [RC|[[RC NS]|(b & Hb & Hr)]].
        - clear - RC RA4 CE LOC. lia.
        - clear - RC RA5 TW0. lia.
        - pose proof (APB b Hb) as D. clear - Hr D. lia. }
      split; [exact SR|]. split; [exact SW|]. split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
      exists p, A.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK|].
      split. { unfold VAT in V3 |- *. apply (T4 _ _ V3). rewrite VmCells.vcells_size. unfold VSIZE, P_V_OFF. right. clear - RA4 CE ALO. lia. }
      split; [exact REL3|]. split; [exact WF3|].
      split. { pose proof (zalloc_siteA_r2_proof.zgrant_fields dt p (16 + (len + 1))) as (EA1 & _). rewrite EA1 in CH3 |- *. cbn [arena_chain] in CH3 |- *.
               destruct CH3 as (C1 & C2 & C3 & AP & TR & next & HC & CH3').
               split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact AP|]. split; [exact TR|]. exists next. split.
               - apply (T4 _ _ HC). left. cbn [cells_size csize Nat.add]. clear. lia.
               - eapply zalloc_siteA_r2_proof.arena_chain_keep; [| exact CH3']. intros b0 A0 cs Hb Ba Bb H. apply (T4 _ _ H).
                 pose proof (APB b0 ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as D. clear - D Ba Bb TW0. lia. }
      split. { destruct SCR3 as (T1 & T2 & T3 & T5 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
               assert (INL : forall b0, In b0 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b0 (ac_lb F ++ LA ++ LBL)).
               { intros b0 Hb. apply in_or_app. right. apply in_or_app. left. destruct LA0 as [|x LA0']; cbn in ELA.
                 - injection ELA as E1' E2' E3' E4'. rewrite E4'. exact Hb.
                 - injection ELA as E1' E2'. rewrite E2'. apply in_or_app. right. right. exact Hb. }
               unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T5|].
               exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
               split; [apply (T4 _ _ SCC); st4|].
               assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply INL; right; right; left; reflexivity).
               assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply INL; right; left; reflexivity).
               assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply INL; left; reflexivity).
               split. { apply (T4 _ _ J1). change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
                        pose proof (APB (p1, A1, 8208) IN1) as D. cbn in D. clear - D TW0. lia. }
               split. { apply (T4 _ _ J2). change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
                        pose proof (APB (p2, A2, 16400) IN2) as D. cbn in D. clear - D TW0. lia. }
               apply (T4 _ _ J3). change (Z.of_nat (cells_size [CB 32768 j3])) with 32768.
               pose proof (APB (p3, A3, 32784) IN3) as D. cbn in D. clear - D TW0. lia. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4| exact WM4|]. constructor; [| constructor].
               right; right. exists (p, A, 16 + (len + 1)). split; [apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
               cbn [blk_addr blk_size fst snd]. clear - TW0. lia. }
      split. { apply (LR_FRAME m3 m4 dt (pws (take_vmc c P capz)) LA LBL LR3); [| eapply arena_chain_blocks_of; exact CH2].
               intros a Ha.
               assert (R : 0 <= a < 2^64 /\ ~ (A + 16 <= a < A + 16 + len)).
               { unfold PLIB_W_LO, PLIB_W_HI in Ha. destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
                 - assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 HbL) as (Q1 & _ & _ & Q4 & _). pose proof (APB b0 HbL) as D.
                   clear - Hr Q1 Q4 D AH. lia.
                 - apply In_lib_arena in Hb.
                   assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 HbL) as (Q1 & _ & _ & Q4 & _). pose proof (APB b0 HbL) as D.
                   clear - Hr Q1 Q4 D AH. lia.
                 - clear - Ha RA5 TW0. lia. }
               destruct R as [Ra Rn]. exact (O4 a Ra Rn). }
      split. { (* the string: the copied slice and the NUL the grant left *)
               assert (Cq2' : rw_cells psegs m4 (A + 16 + Z.of_nat (Z.to_nat len)) [CB 1 [Z_to_bv 8 0]]).
               { apply (T4 _ _ Cq2). right. clear - TW0. lia. }
               assert (LL : length (to_bytes lit) = Z.to_nat len)
                 by (rewrite to_bytes_length; unfold zlength in LENn; cbv delta [DslBytes.byte] in LENn |- *; clear - LENn; lia).
               pose proof (cb_snocO m4 (A + 16) (Z.to_nat len) (to_bytes lit) (Z_to_bv 8 0) LL DST4 Cq2') as CL.
               lazymatch goal with
               | |- rw_cells _ _ _ [CB ?n ?l] =>
                   replace l with (to_bytes lit ++ [Z_to_bv 8 0]) by (unfold to_bytes; rewrite map_app; reflexivity);
                   replace n with (length (to_bytes lit ++ [Z_to_bv 8 0])) by (rewrite !length_app, to_bytes_length; reflexivity)
               end.
               exact CL. }
      split; [clear - TW0 TW2 CAPV; lia|].
      split; [apply Forall_app; split; [exact FBI| constructor; [clear; lia| constructor]]|].
      apply in_or_app. right. left. reflexivity.
    - (* ======== refused: NULL (csU_null) ======== *)
      destruct CASE as (Ed9 & Ea0 & V3 & CH3 & SCR3 & HP3 & LR3). subst d9 z0.
      eapply (csU_null x1 x3 (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + 504) (ac_lo F));
        [ unfold zu64; clear - CE ALO AAB AB47 AL AH; lia | clear - LOC; lia | clear - AB47 SPS AAB; lia
        | exact ST3| exact CF3| exact MI3|].
      intros m' -> STs.
      unfold cstrG_post. cbv beta zeta iota.
      exists u0, u1, u2, (Z_to_bv 64 0), z1, z2, z3, z4, z5, z6, z7, u3, u4, u5, u6, m3, errv3.
      split; [reflexivity|].
      split.
      { split; [exact MI3|]. split; [exact STs|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact SOE|].
        split; [exact AEF3|]. split; [exact SO3|]. split; [exact PAY3|]. split; [exact CFG3|]. split; [exact UP3|]. split; [exact UR3|].
        split; [unfold P_V_OFF; exact FRK13|]. split; [exact PR13| exact RP13]. }
      split; [exact SR|]. split; [exact SW|]. split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact V3|]. split; [exact CH3|]. split; [exact SCR3|]. split; [exact HP3| exact LR3].
  Qed.
End ACstrGOU.
