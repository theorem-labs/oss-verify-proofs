(*               (              ,             ),             the r2 twin of the 11-15 ASan                      (       ,
   replay-free;                no address rows), re-pathed by           's              (19 From lines, 129 qualified
   names) to the r2 vocabulary (D17b/DUA/Tr2: ArmStmtA, AsanW, D6A, ShadowA ...) and the r2 kit paths D17b/DUA/Tr2/Sp
   (A_minvA, A_zallocA, ArmReadA, RelroLawsA). 11-15 names and statements kept; no proof line changed. The image enters
   only through the vocabulary's names (A_DSLC_LO / HI = d_fa_n / d_environ, PAEF_BLOCK / PAEF_EXT = d_tramp_armed /
   d_tramp_ext, d_sc_in .. d_sc_win, RERRNO_A, ...): in the r2 ASan image the scratch statics and the trampoline cells
   lie inside [d_fa_n, d_environ) as in 11-15, so the 11-15 lia steps carry over.
   One     proof-only line: the local tactic aci_cells clears the context down to its three interval facts before its
   lia (zkeep_minvA's last aci_cells call was 2.3 s u at load 210).
   Original header follows. *)
(* s5 (      ,                 ),             NOT THE ROW OWNER's EDITION; UNREAD. Over the mover's twin (kept
   beside as .source), ONE PREMISE of [zalloc_siteA] changed, forced by ArmStmtA r4 (            's ruling (A): the
   contract's conjunct is `ac_sp F - 32 <= al_top`, so `sp <= ac_sp F` no longer puts the call's sp below al_top):
   `sp <= ac_sp F - 32` where the twin had `sp <= ac_sp F`. Every call in the original runs at or below
   ac_s1 F = ac_sp F - 704. The proof is the twin's but for one line (the weaker `sp <= ac_sp F` that
   zkeep_minvA takes is asserted from the new premise; the twin's `try lia` closes the al_top bound from it).
   Nothing else differs. This text is in the spine's Require cone (shadow_pin_hbA, zkeep_minvA). *)
(*           (ASan family (c), r4             zalloc_siteA's outcome-independent keeps are the lemma zkeep_minvA, for
   any memory after a step that leaves the client view (A_ksiteA's keep reuses it after its copy); no statement changes;
   r3             over ArmStmtA r11 / A_minvA r6, zalloc_siteA takes actx_siteA (an arm calls
   it with dsl_step's own fake frame among ac_fk;               ) and MemInvAo's new last conjunct (penvA) is read
   through; the post keeps the allocator's client view (zpresA), from which a caller carries penvA;
   r2             over ArmStmtA r10 / A_minvA r5, zalloc_siteA's post also gives V's hull
   [vhull_okA RNG' m' (V_A F)] (MemInvAc's new last conjunct): the hull lies in target_run's fake frame, whose shadow the
   allocator keeps; r1           ): the call-site kits of the ASan arms for family (c)'s helpers, the twin of
   DU/Sp/A_sites's zalloc_siteA (hput_siteA follows in r2): an arm that calls a helper hands over its opened
   invariant (A_minvA.MemInvAo) and gets back what every outcome keeps, so it can close MemInvAc after the call.
   What differs from U:
   - the helper contracts are HZ1's dsl_zalloc_specA and HZ4's dsl_hput_segA, in the footprint form;
   - the heap is the allocator interface: what the call keeps is the interface's client view at the call's sp
     (A_zallocA.zpresA, from AMalloc_iface.aheap_pres), so every image cell the invariant names must be a client image
     range of the interface (Section hypotheses ACI_*: aci is abstract), and the globals' shadow law is taken over
     those ranges (GS_ACI);
   - a heap block's shadow is fixed by AI_block (ablock_shadow), so the library blocks' shadow rides through without
     being a client address. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
Local Notation wz z := (Z_to_bv 64 z).

Ltac dvcbnA :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t].
Ltac dvcbnA_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t] in H.

(* ===================================================================== *)
(** ** pure facts about the granted allocation (U's zgrow lemmas)        *)
(* ===================================================================== *)
(** V's cell record after a granted dsl_zalloc of total [t] at header address [A] *)
Definition zgrowA_c (c : vmc) (A t : Z) : vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_arena c A (mv_live c + t).

Lemma zgrowA_rel : forall hp PAY CFG (d : DS) c p A t,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (zgrantA d p t) (zgrowA_c c A t).
Proof.
  intros hp PAY CFG d c p A t REL. pose proof REL as RR. unfold vm_rel in RR |- *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA, zgrowA_c. dvcbnA_in RR. dvcbnA. vmcbn_in RR. vmcbn.
  repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption. lia.
Qed.

Lemma zgrowA_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrantA d p t).
Proof.
  intros d p t WF T0 TL. destruct WF; constructor;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA; dvcbnA; try assumption. lia.
Qed.

Lemma zgrantA_fields : forall (d : DS) p t,
  d_arena (zgrantA d p t) = (p, t) :: d_arena d /\ d_h (zgrantA d p t) = d_h d /\ d_t (zgrantA d p t) = d_t d
  /\ d_blocks (zgrantA d p t) = d_blocks d /\ d_prog (zgrantA d p t) = d_prog d /\ d_cfg (zgrantA d p t) = d_cfg d
  /\ d_live (zgrantA d p t) = d_live d + t.
Proof. intros d p t. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA. dvcbnA. repeat split; reflexivity. Qed.

Lemma zgrantA_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrantA d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA; dvcbnA; try assumption.
  - apply zgrowA_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

(* ===================================================================== *)
(** ** The sites                                                          *)
(* ===================================================================== *)
Section SitesA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (** mmap-port's __asan_memset in the footprint form, as in HZ1 *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the library representation's laws, in the client-wise forms the allocator can meet (note sitegaps-0403, G2): its
      frame keeps the bytes AND the writability of exactly its own addresses *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  (** a fresh arena block (dsl_zalloc: it joins the head of the chain and of LA) is invisible to it (U's lr_arena) *)
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  (** the image globals' shadow depends only on the shadow of the interface's client image ranges (G3) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  (** the image cells MemInvAc names are client image ranges of the interface (G5; ACI_FILE / ACI_BUF as A_minvA) *)
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (* ------------------------------------------------------------------ *)
  (** *** dsl_zalloc from an arm                                          *)
  (* ------------------------------------------------------------------ *)
  (** what every outcome keeps: the invariant's callee-independent pieces at the new memory, the arm's own frames
      above sp, the arm-level preservation, and the raw client view *)
  Definition zsite_commonA (F : actxA) (s s' : PStateA) (d : DS) (LA LBL : list ablk3) (sp : Z) (m m' : mem)
      (errv : word) : Prop :=
    mem_inv psegs m' /\ stk psegs m' (ac_lo F) (ac_sp F) /\ rw_cells psegs m' RERRNO_A [C4 errv]
    /\ rauxv_okA m' (ac_ab F) /\ psa_so s' = psa_so s /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d
    /\ stdout_file m' (psa_so s')
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ astdout_ptr_cells m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'
    /\ stk_shz0 psegs m' (ac_sp F) ARM_STACK_A /\ stk_shw psegs m' (ac_sp F) ARM_STACK_A
    /\ shz0 psegs m' (V_A F) A_V_SIZE /\ glob_shzA m'
    /\ (forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2^47 ->
          rw_cells psegs m' A0 cs)
    /\ presFA AI F (winVA F) m m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI (LBa F LA LBL) sp (V_A F) m m'.

  Definition zallocA_siteA_post (F : actxA) (d : DS) (s : PStateA) (c : vmc) (LA LBL : list ablk3) (m : mem)
      (sp n : Z) (errv : word) (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word)
      (fc : bv 32) (x1 : word)
      : bool * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m' (seg_rom psegs)
      /\ zsite_commonA F s s' d LA LBL sp m m' errv
      (* r2: V's hull (MemInvAc's last conjunct, ArmStmtA r10) *)
      /\ vhull_okA RNG' m' (V_A F)
      /\ match r with
         | (false, d') => d' = d /\ a0 = wz 0 /\ VAT psegs m' (V_A F) c
                          /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA /\ scratch_okA m' d LA
                          /\ AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' /\ librep m' d (pws c) LA LBL
         | (true, d') => exists (p : aptrA) (A : Z),
             d' = zgrantA d p (16 + n) /\ a0 = wz (A + 16)
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
             /\ VAT psegs m' (V_A F) (zgrowA_c c A (16 + n))
             /\ vm_rel hp (ac_pay F) (ac_cfg F) d' (zgrowA_c c A (16 + n)) /\ vm_wf d'
             /\ arena_chain psegs m' A (d_arena d') ((p, A, 16 + n) :: LA) /\ scratch_okA m' d' ((p, A, 16 + n) :: LA)
             /\ AHEAPa (ac_L F) RNG' (psa_m s') (LBa F ((p, A, 16 + n) :: LA) LBL) m'
             /\ librep m' d (pws c) LA LBL
             /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG' A (16 + n)
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (16 + n + 7))
         end.

  Lemma wr_at_keepA : forall m m' A n, Mem.wr_at psegs m A n ->
    (forall x, A <= x < A + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x) ->
    Mem.wr_at psegs m' A n.
  Proof.
    intros m m' A n (H0 & H1 & H) K. split; [exact H0|]. split; [exact H1|]. intros i Hi.
    apply (proj2 (K (A + i) ltac:(lia))). apply H. exact Hi.
  Qed.

  Lemma shad_shadow_of : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x = shadow_of x.
  Proof.
    intros x. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
      shadow_of, SHB. lia.
  Qed.

  (** the keeps across a call that leaves the allocator's client view at [sp] (A_zallocA.zpresA): per kind of address *)
  Section ZKeep.
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (s : PStateA)
              (LA LBL : list ablk3) (sp : Z) (m m' : mem).
    Hypothesis AOK : actx_siteA F.
    Hypothesis LO4 : ATOP + 4096 <= ac_lo F.
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m.
    Hypothesis SPL : ac_lo F <= sp.
    Hypothesis ZP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI (LBa F LA LBL) sp (V_A F) m m'.

    (** V's fake frame block, and V below ATOP *)
    Lemma zV_frame : exists cf, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL)
                           /\ ac_fr F <= V_A F /\ V_A F + A_V_SIZE <= ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf
                           /\ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf <= ATOP.
    Proof.
      pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INF & VSZ) & _).
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (_ & _ & BB).
      cbn in BB. exists cf. split; [exact IN|]. unfold V_A, A_V_OFF, A_V_SIZE in *. lia.
    Qed.

    Lemma zV_top : V_A F + A_V_SIZE <= ATOP.
    Proof. destruct zV_frame as (cf & _ & _ & H1 & H2). lia. Qed.

    (** the raw keeps (bytes and writability), per kind of address *)
    Lemma zraw_stack : forall x, sp <= x < 2^47 ->
      m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegs m (Mem.wa x) <> None -> wview psegs m' (Mem.wa x) <> None).
    Proof.
      intros x Hx. pose proof zV_top. pose proof (@ATOP_lo rc). apply ZP; [lia| left; lia|].
      unfold A_V_SIZE in *. lia.
    Qed.

    Lemma zraw_aci : forall iv x, In iv CI -> fst iv <= x < snd iv ->
      m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegs m (Mem.wa x) <> None -> wview psegs m' (Mem.wa x) <> None).
    Proof.
      intros iv x IN Hx. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply ZP; [lia| right; left; exists iv; split; [exact IN| lia]|]. lia.
    Qed.

    Lemma zvex_blk : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
      0 <= x < 2^64 /\ ~ (V_A F + 176 <= x < V_A F + 192).
    Proof.
      intros [[p A] k] x Hb Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
      destruct zV_frame as (cf & INF & F1 & F2 & F3). pose proof (@ATOP_hi rc).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INF
                    ltac:(discriminate)) as DJ. cbn in DJ.
      unfold V_A, A_V_OFF, A_V_SIZE in *. split; lia.
    Qed.

    Lemma zraw_blk : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
      m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegs m (Mem.wa x) <> None -> wview psegs m' (Mem.wa x) <> None).
    Proof.
      intros b x Hb Hx. destruct (zvex_blk b x Hb Hx) as [Hr NV]. apply ZP; [exact Hr| | exact NV].
      right; right; left. exists (to_ablock b). split; [apply in_or_app; left; apply in_map; exact Hb|].
      destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hx. cbn in Hx |- *. lia.
    Qed.

    Lemma zkeep_of : forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
      ~ (V_A F + 176 <= a < V_A F + 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' a.
    Proof.
      intros a Ha HC NV. destruct (ZP a Ha HC NV) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption.
    Qed.

    Lemma zkeep_stack : forall x, sp <= x < 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x.
    Proof.
      intros x Hx. pose proof zV_top. pose proof (@ATOP_lo rc). apply zkeep_of; [lia| left; lia|].
      unfold A_V_SIZE in *. lia.
    Qed.

    Lemma zkeep_aci : forall iv x, In iv CI -> fst iv <= x < snd iv ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x.
    Proof.
      intros iv x IN Hx. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply zkeep_of; [lia| right; left; exists iv; split; [exact IN| lia]|]. lia.
    Qed.

    Lemma zkeep_blk : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x.
    Proof.
      intros [[p A] k] x Hb Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
      destruct zV_frame as (cf & INF & F1 & F2 & F3).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INF
                    ltac:(discriminate)) as DJ. cbn in DJ.
      apply zkeep_of; [lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia.
    Qed.

    Lemma zkeep_sh : forall a', ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a'
                                \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' (shadow_of a').
    Proof.
      intros a' Ha'. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VR & VIM & _).
      pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
      assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [X|[(iv & Hin & Hr)|(cl & A' & k' & Hin & Hr)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (HB0 & _ & HB).
          cbn in HB0, HB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB0. lia. }
      apply zkeep_of.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a'. split; [exact Ha'| symmetry; apply shad_shadow_of].
      - unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, A_V_SIZE, VSIZE in *. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    Qed.
  End ZKeep.

  (** a byte cell of size [k] (symbolic: a large nat literal is never reduced) rides through a per-byte keep *)
  Lemma cb_keepA : forall m m' A (k : nat) bs, rw_cells psegs m A [CB k bs] ->
    (forall x, A <= x < A + Z.of_nat k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x) ->
    rw_cells psegs m' A [CB k bs].
  Proof.
    intros m m' A k bs RC K. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
    intros x Hx. apply K. cbn [cells_size csize] in Hx. rewrite Nat.add_0_r in Hx. exact Hx.
  Qed.

  (** the arena chain rides through anything that keeps the blocks of [LA] (U's arena_chain_keep) *)
  Lemma arena_chain_keepA : forall m m' head ar LA,
    (forall b A cs, In b LA -> ab3_addr b <= A -> A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
       rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
    arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
  Proof.
    intros m m' head ar. revert head.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - apply (K (b, A, t) A); [left; reflexivity| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| exact RC].
    - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
  Qed.

  (** a heap block's shadow is fixed by AI_block (ablock_shadow) in every heap that holds the block, and its shadow
      window is writable there: the same bytes before and after a call that keeps the block *)
  Lemma shadow_pin_hbA : forall L RNG st LB m L' RNG' st' LB' m' p A n a',
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    AHEAPa L' RNG' st' LB' m' -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n) LB' ->
    A <= a' < A + n ->
    m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a')) /\ wview psegs m' (Mem.wa (shadow_of a')) <> None.
  Proof.
    intros L RNG st LB m L' RNG' st' LB' m' p A n a' HP IN HP' IN' Hr.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN)
      as (NB & (ABK & N0 & ATP & A16) & _ & _ & ASH & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (BB0 & _ & _).
    cbn in BB0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BB0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP' IN')
      as (_ & _ & _ & _ & ASH' & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & _ & RWR)).
    assert (EG : shadow_of a' = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + (a' - A) / 8).
    { rewrite <- shad_shadow_of. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (G0 : 0 <= (a' - A) / 8) by (apply Z.div_pos; lia).
    assert (G1 : 8 * ((a' - A) / 8) < n) by (pose proof (Z.mul_div_le (a' - A) 8 ltac:(lia)); lia).
    split.
    - rewrite EG, (ASH _ G0 G1), (ASH' _ G0 G1). reflexivity.
    - destruct RWR as (W0 & W1 & W).
      replace (shadow_of a') with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad RLO
                                   + (shadow_of a' - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad RLO)) by ring.
      apply W. rewrite <- shad_shadow_of.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  (** the library representation across a call that leaves the client view at [sp]: its blocks and dsl.c's statics are
      client addresses; its blocks' shadow is not, but AI_block fixes it (ablock_shadow) before and after, and keeps it
      writable after *)
  Lemma librep_keepA : forall F RNG s LA LBL sp m m' RNG' st' LB' d ps,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI (LBa F LA LBL) sp (V_A F) m m' ->
    AHEAPa (ac_L F) RNG' st' LB' m' -> incl (LBa F LA LBL) LB' ->
    librep m d ps LA LBL -> arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Proof.
    intros F RNG s LA LBL sp m m' RNG' st' LB' d ps AOK HP SPL ZP HP' INC LR ABO.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    apply (LR_FRAMEc m m' d ps LA LBL LR); [| exact ABO].
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VR & VIM & _).
    intros a Ha HA.
    destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
    - eapply zraw_blk; try eassumption. apply in_or_app; right; apply in_or_app; right; exact Hb.
    - eapply zraw_blk; try eassumption. apply in_or_app; right; apply in_or_app; left.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb.
    - pose proof ACI_DSLC as (iv & IN & L & H). eapply zraw_aci; try eassumption. lia.
    - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
      { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr.
        - apply in_or_app; right; apply in_or_app; right; exact Hb.
        - apply in_or_app; right; apply in_or_app; left.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
      destruct HB as ([[p A] k] & Hb & Hr). unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      destruct (shadow_pin_hbA _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' (INC _ IN) Hr) as [E W].
      split; [exact E| intros _; exact W].
  Qed.

  (** the scratch blocks stay the tail when a fresh block heads the arena *)
  Lemma scratch_okA_grow : forall m (d d' : DS) LA b, scratch_okA m d LA -> d_t d' = d_t d -> scratch_okA m d' (b :: LA).
  Proof.
    intros m d d' LA b (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & REST) ET.
    unfold scratch_okA. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
    exists (b :: LA0), p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [rewrite ELA; reflexivity| exact REST].
  Qed.

  #[local] Ltac aci_cells ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;
    clear - L H Hx;   (*     (             ): the interval goal needs only these; 2.3 -> fast *)
    unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *; lia.

  (** r4: what the opened invariant keeps across any step that leaves the allocator's client view at [sp] (zpresA),
      at any memory [m'] after it: the outcome-independent pieces, V's hull, LA's chain, the scratch blocks and the
      library at the old D-state (zalloc_siteA's both outcomes; A_ksiteA's keep, whose copy into the granted block
      leaves the old client view too) *)
  Lemma zkeep_minvA : forall F RNG RNG' (d : DS) s s' m m' c LA LBL errv (sp : Z) LB',
    actx_siteA F -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    ac_lo F <= sp -> sp <= ac_sp F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) sp -> psa_so s' = psa_so s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' -> shz0 psegs m' (V_A F) VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI (LBa F LA LBL) sp (V_A F) m m' ->
    AHEAPa (ac_L F) RNG' (psa_m s') LB' m' -> incl (LBa F LA LBL) LB' ->
    zsite_commonA F s s' d LA LBL sp m m' errv /\ vhull_okA RNG' m' (V_A F)
    /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA /\ scratch_okA m' d LA /\ librep m' d (pws c) LA LBL.
  Proof.
    intros F RNG RNG' d s s' m m' c LA LBL errv sp LB' AOK MI0 SPL SPS FPLE MI' ST' SOE RT' SZV' ZP HP' INC.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    pose proof MI0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                       & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the keeps, per kind of address *)
    assert (VT : V_A F + A_V_SIZE <= ATOP) by (eapply zV_top; eassumption).
    assert (KS : forall x, sp <= x < 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x)
      by (intros; eapply zkeep_stack; eassumption).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x)
      by (intros; eapply zkeep_aci; eassumption).
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x)
      by (intros; eapply zkeep_blk; eassumption).
    assert (KH : forall a', ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a'
                            \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' (shadow_of a'))
      by (intros; eapply zkeep_sh; eassumption).
    (* the stack's shadow below ac_sp: granule i of the window is the shadow of an address in [ATOP, 2^47) *)
    set (LW := ac_sp F - ARM_STACK_A) in *.
    assert (LW8 : LW mod 8 = 0) by (unfold LW, ARM_STACK_A; lia).
    assert (LWA : ATOP <= LW) by (unfold LW, ARM_STACK_A in *; lia).
    assert (NW : Z.of_nat (nshz LW ARM_STACK_A) = ARM_STACK_A / 8).
    { rewrite nshz_val by (unfold LW, ARM_STACK_A in *; lia). unfold ARM_STACK_A. Z.div_mod_to_equations. lia. }
    assert (KW : forall i, 0 <= i < Z.of_nat (nshz LW ARM_STACK_A) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' (shadow_of LW + i)).
    { intros i Hi. rewrite NW in Hi.
      replace (shadow_of LW + i) with (shadow_of (LW + 8 * i))
        by (unfold shadow_of; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.shr3_add by lia; ring).
      apply KH. left. unfold LW, ARM_STACK_A in *. lia. }
    assert (COMMON : zsite_commonA F s s' d LA LBL sp m m' errv).
    { unfold zsite_commonA.
      split; [exact MI'|].
      split.
      { pose proof STK as (S0 & S1 & SS). pose proof ST' as (_ & _ & SS'). split; [exact S0|]. split; [exact S1|].
        intros a Ha. destruct (Z.lt_ge_cases a sp) as [Hl|Hg]; [apply SS'; lia|].
        destruct (KS a ltac:(lia)) as [RD WV]. destruct (SS a Ha) as [W1 (b0 & R1)].
        split; [apply WV; exact W1| exists b0; rewrite RD; exact R1]. }
      split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|]. aci_cells ACI_ERRNO KI. }
      split.
      { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auxvs, auxr, rnd. split; [| split; [| split]].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
          pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia.
        - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [exact SOE|].
      split.
      { destruct AEF as (A1 & A2 & A3 & rest & LRr & A4).
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A1| aci_cells ACI_DSLC KI]|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A2| aci_cells ACI_DSLC KI]|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A3| aci_cells ACI_DSLC KI]|].
        exists rest. split; [exact LRr|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A4| aci_cells ACI_DSLC KI]. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes.
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
        { pose proof ACI_FILE as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
        split; [exact F2|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
        { pose proof ACI_BUF as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
        split; [exact F4|]. split; [exact F5| exact F6]. }
      assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                   A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegs m' A0 bs).
      { intros A0 bs H B1 B2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact H|].
        intros i Hi. apply (proj1 (KB (ac_buf F) (A0 + Z.of_nat i) (in_or_app _ _ _ (or_introl INB)) ltac:(lia))). }
      split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
      split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
      split.
      { destruct SPC as [P1 P2]. split.
        - apply ACI_GOTSTD. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP').   (* H35: the RELRO cells at any heap state *)
        - apply ACI_STDC. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP'). }
      split; [exact RT'|].
      split.
      { unfold stk_shz0, shz0, u8ro in *. fold LW in SZS0 |- *.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZS0|]. intros i Hi.
        rewrite repeat_length in Hi. apply (proj1 (KW (Z.of_nat i) ltac:(lia))). }
      split.
      { unfold stk_shw, shw in *. fold LW in SW0 |- *. eapply wr_at_keepA; [exact SW0|]. intros x Hx.
        replace x with (shadow_of LW + (x - shadow_of LW)) by ring. apply KW. lia. }
      split; [unfold A_V_SIZE; exact SZV'|].
      split.
      { apply (GS_ACI m m' GS). intros a Ha.
        assert (A47 : 0 <= a < 2 ^ 47).
        { destruct Ha as (iv & Hin & Hr).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. lia. }
        apply ZP.
        - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        - right; right; right. exists a. split; [right; left; exact Ha| symmetry; apply shad_shadow_of].
        - unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, A_V_SIZE, VSIZE in *. rewrite Z.shiftr_div_pow2 by lia.
          change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      split.
      { intros A0 cs RC H1 H2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
        intros x Hx. apply KS. lia. }
      split.
      { intros a Ha HC. unfold aclientA in HC.
        destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
        - eapply zraw_stack; try eassumption. lia.
        - eapply zraw_blk; try eassumption. apply in_or_app; left; exact Hb.
        - apply ZP; [exact Ha| right; right; left; exists bq; split; [apply in_or_app; right; exact Hb| exact Hr]|].
          intros X. apply NWa. unfold winVA, A_V_SIZE. lia.
        - destruct Hi as (iv & Hiv & Hr). eapply zraw_aci; try eassumption.
        - assert (A47 : 0 <= a' < 2 ^ 47).
          { destruct Ha' as [X|(bq & Hb & Hr)]; [lia|].
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                          (in_or_app _ _ _ (or_intror Hb))) as (HB0 & _ & HB).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB0. lia. }
          assert (RG : 0 <= shadow_of a' < 2 ^ 64)
            by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
          assert (NVa : ~ (V_A F + 176 <= shadow_of a' < V_A F + 192)).
          { unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, A_V_SIZE, VSIZE in *. rewrite Z.shiftr_div_pow2 by lia.
            change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
          destruct Ha' as [X|(bq & Hb & Hr)].
          + apply ZP; [exact RG| | exact NVa]. right; right; right. exists a'.
            split; [left; lia| symmetry; apply shad_shadow_of].
          + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
            * (* a heap block among the callers' frames: its shadow is pinned by AI_block before and after *)
              destruct (shadow_pin_hbA _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (in_or_app _ _ _ (or_intror Hb)) HP'
                          (INC _ (in_or_app _ _ _ (or_intror Hb))) Hr) as [E W].
              split; [exact E| intros _; exact W].
            * apply ZP; [exact RG| | exact NVa]. right; right; right. exists a'.
              split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
              symmetry; apply shad_shadow_of. }
      exact ZP. }
    (* r2: V's hull rides through: it lies in target_run's fake frame, a live fake block, whose shadow is kept *)
    assert (VH' : vhull_okA RNG' m' (V_A F)).
    { destruct VH as (VHW & VHR).
      split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact FPLE| exact VHR]].
      destruct VFK as (cf & INF & VSZ).
      assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
        by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
      assert (FR0 : 0 <= ac_fr F).
      { pose proof (FKA _ INF) as FK. clear - FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
        lia. }
      pose proof (vhullA_in_frame (ac_fr F) _ FR32 FR0 FS) as (HL1 & HL64 & HH64 & HLH & HH1).
      fold (V_A F) in HL1, HL64, HH64, HLH, HH1.
      set (HL := vhullA_lo (V_A F)) in *. set (HH := vhullA_hi (V_A F)) in *.
      unfold shw in *. eapply wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte HL HH x ltac:(lia) HL64 HH64 HLH Hx) as (RA & EX). rewrite <- EX.
      apply KH. right; right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf).
      split; [apply in_or_app; right; exact INF| lia]. }
    split; [exact COMMON|]. split; [exact VH'|].
    (* LA's chain and the scratch globals / payloads ride through *)
    split.
    { eapply arena_chain_keepA; [| exact CH]. intros bq A0 cs Hb B1 B2 RC.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (KB bq x); [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & S1 & S2 & S3 & S4 & J1 & J2 & J3).
    assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                  In b (ac_lb F ++ LA ++ LBL)).
    { intros bq Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right; exact Hb. }
    assert (KG : forall A0 cs, rw_cells psegs m A0 cs -> A_DSLC_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI ->
                 rw_cells psegs m' A0 cs).
    { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
      pose proof ACI_DSLC as (iv & IN & IL & IH). intros x Hx. apply (KI iv x IN). lia. }
    assert (SG : rw_cells psegs m' AddrA.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegs m' AddrA.d_sc_out [C8 (wz (A2 + 16))]
                 /\ rw_cells psegs m' AddrA.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegs m' AddrA.d_sc_win [C8 (wz (A4 + 16))]).
    { unfold A_DSLC_LO, A_DSLC_HI in KG.
      split; [apply KG; [exact S1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact S3| cbn; lia| cbn; lia]| apply KG; [exact S4| cbn; lia| cbn; lia]]. }
    (* the payloads' sizes are large nat literals: never reduced, only their Z values (vm_compute, cheap for the kernel) *)
    assert (E1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
    assert (E2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
    assert (E3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
    assert (SJ : rw_cells psegs m' (A1 + 16) [CB 8192 j1] /\ rw_cells psegs m' (A2 + 16) [CB 16384 j2]
                 /\ rw_cells psegs m' (A3 + 16) [CB 32768 j3]).
    { split; [| split].
      - apply (cb_keepA m m'); [exact J1|]. intros x Hx. rewrite E1 in Hx.
        apply (KB (p1, A1, 8208) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
      - apply (cb_keepA m m'); [exact J2|]. intros x Hx. rewrite E2 in Hx.
        apply (KB (p2, A2, 16400) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
      - apply (cb_keepA m m'); [exact J3|]. intros x Hx. rewrite E3 in Hx.
        apply (KB (p3, A3, 32784) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
    destruct SG as (S1' & S2' & S3' & S4'). destruct SJ as (J1' & J2' & J3').
    assert (ABO : arena_blocks_ofA d LA)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.arena_chain_blocks_ofA; exact CH).
    split.
    { unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      repeat (split; [assumption|]). exact J3'. }
    eapply (librep_keepA F RNG s LA LBL sp m m'); eassumption.
  Qed.

  Lemma zalloc_siteA : forall F RNG (d : DS) s m c LA LBL errv (sp n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    stk psegs m (ac_lo F) sp -> ac_lo F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A <= sp ->
    sp <= ac_sp F - 32 -> sp mod 16 = 0 ->   (* s5, with ArmStmtA r4: `- 32` *)
    stk_shz0 psegs m sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A ->
    0 <= n <= 65536 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG
      (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG'
         /\ zallocA_siteA_post F d s c LA LBL m sp n errv x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1
              r s' RNG' ms')
      (MS (mkR x1 (wz sp) x3 (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.A_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AOK FP MI0 RSV ST LOZ SPS SP16 SZS NR.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    pose proof MI0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                       & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the cell record is well formed (ArmReadA.rd_pre_ofA's argument) *)
    assert (AR : 0 <= mv_arena c < 2^64).
    { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap b') A0 sz)
                       (LBa F ((b', A0, sz) :: LA') LBL)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.VAT_lengthsA librep glob_shzA _ _ _ V) as (SL & _).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_live _ WF) as RL.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    (* the input buffer's block bounds the payload and the config *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (WFC : vmc_wf c).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try (unfold Prelim.zlength in *; lia); try exact AR; exact SL. }
    (* V in target_run's fake frame, a live block of the list *)
    assert (VINF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.v_in_fake (LBa F LA LBL) (V_A F)).
    { destruct VFK as (cf & INF & VSZ). exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf).
      split; [apply in_or_app; right; exact INF|]. unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.dsl_zalloc_specA AI MSETF RESV RNG (ac_L F) sp (V_A F) n
                (ac_lo F) c d s (LBa F LA LBL) m FR fc); try eassumption; try lia.
      all: try (unfold V_A, A_V_OFF in *; lia).
      all: try (unfold A_V_SIZE, VSIZE in *; assumption).
      all: try (eapply rng_sub; [exact FSTK| lia| lia]). }
    cbv beta. intros [b d'] s' RNG' ms' [FPLE PO]. split; [exact FPLE|].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & SOE
                    & RT' & SZV' & ZP & CASE).
    assert (SPL : ac_lo F <= sp)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOZ; lia).
    (* the heap at the end holds every block of the start (both outcomes) *)
    assert (HPM : exists LB', AHEAPa (ac_L F) RNG' (psa_m s') LB' m' /\ incl (LBa F LA LBL) LB').
    { destruct b.
      - destruct CASE as (p & A & _ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; right; exact Hx].
      - destruct CASE as (_ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; exact Hx]. }
    destruct HPM as (LB' & HP' & INC).
    (* r4: the outcome-independent keeps *)
    assert (SPS0 : sp <= ac_sp F) by lia.   (* s5: zkeep_minvA's own premise is unchanged *)
    destruct (zkeep_minvA F RNG RNG' d s s' m m' c LA LBL errv sp LB' AOK MI0 SPL SPS0 FPLE MI' ST' SOE RT' SZV' ZP HP' INC)
      as (COMMON & VH' & CH' & SCR' & LR').
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
    split; [reflexivity|]. split; [exact COMMON|]. split; [exact VH'|].
    destruct b.
    - (* granted *)
      destruct CASE as (p & A & Ed & Ea0 & BR & LOK & HEAP' & BLK & V' & FA & FAS). subst d'.
      pose proof BR as (BA1 & BA2 & BA3 & BA4).
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' A
                      [C8 (wz (mv_arena c)); C8 (wz (16 + n))]
                      [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in BLK.
      destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BA1.
      pose proof (zgrantA_fields d p (16 + n)) as (EA & EH & ET & EB & EP & EC & EL).
      exists p, A. split; [reflexivity|]. split; [exact Ea0|]. split; [exact BR|]. split; [rewrite <- ELIVE; exact LOK|].
      split; [exact V'|].
      split; [apply zgrowA_rel; exact REL|].
      split; [apply zgrowA_wf; [exact WF| lia| rewrite <- ELIVE; exact LOK]|].
      split.
      { rewrite EA. cbn [arena_chain]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact BH| exact CH']. }
      split; [apply (scratch_okA_grow m' d); [exact SCR'| exact ET]|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HEAP'].
        unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc. apply Permutation_middle. }
      split; [exact LR'|].
      split; [exact BP|]. split; [exact FA| exact FAS].
    - (* refused *)
      destruct CASE as (WHY & Ed & Ea0 & Es & HEAP' & V'). subst d' s'.
      split; [reflexivity|]. split; [exact Ea0|]. split; [exact V'|]. split; [exact CH'|].
      split; [exact SCR'|]. split; [exact HEAP'| exact LR'].
  Qed.

End SitesA.
