(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Image Arr Mem Frame Tac Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA ShadowA LayoutA SASpFrame ArmStmtSA StackA StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ASpKitSA ASpPresSA ShzArithA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA MinvcSysSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Local Notation T := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Local Notation H := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
Local Notation E := RERRNO_A.
Definition close34_writes h := [(h-16,h); (T,H); (E,E+4)].
Local Ltac numeric := vm_compute; first [reflexivity | discriminate].
Local Lemma static_limits34 : H <= ABase.AIMG_HI /\ E+4 <= ABase.AIMG_HI /\ ABase.AIMG_HI <= SHB.
Proof. repeat split; numeric. Qed.
Local Lemma shadow_bounds34 a : 0 <= a <= 2^47 -> SHB <= shadow_of a <= HIGHMEM_LO.
Proof. intros. rewrite shadow_of_div. pose proof (div8_bounds a). unfold HIGHMEM_LO, SHB; lia. Qed.
Local Lemma geometry34 {rc : runConstT} F : actx_siteA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
 HIGHMEM_LO <= ac_lo F /\ ac_lo F + 4096 <= ac_s1 F-16 /\ ac_s1 F < ac_sp F /\ ac_sp F <= 2^47 /\ ATOP <= ac_lo F.
Proof. intros (_ & L & R & S & A & _) EQ. pose proof (@ATOP_lo rc). unfold ARM_STACK_A, SA_DS_FRAME, HIGHMEM_LO in *; lia. Qed.
Local Lemma heap34 {rc : runConstT} h l u : ATOP <= h-16 -> ABase.ablk l u ->
 disjoint_from (close34_writes h) l (u-l).
Proof. intros B K. pose proof (ABase.ablk_lin _ _ K). pose proof static_limits34. cbn [close34_writes disjoint_from]; intuition lia. Qed.
Local Lemma upper34 h a n : HIGHMEM_LO <= h -> h <= a -> disjoint_from (close34_writes h) a n.
Proof. intros. pose proof static_limits34. assert (SHB <= HIGHMEM_LO) by numeric. cbn [close34_writes disjoint_from]; intuition lia. Qed.
Local Lemma shadow34 h a n : HIGHMEM_LO <= h-16 -> SHB <= a -> a+n <= HIGHMEM_LO -> disjoint_from (close34_writes h) a n.
Proof. intros. pose proof static_limits34. cbn [close34_writes disjoint_from]; intuition lia. Qed.
Local Lemma static34 h a n : HIGHMEM_LO <= h-16 -> a+n <= HIGHMEM_LO -> (a+n <= T \/ H <= a) -> (a+n <= E \/ E+4 <= a) -> disjoint_from (close34_writes h) a n.
Proof. cbn [close34_writes disjoint_from]; intuition lia. Qed.
Local Ltac const34 := eapply static34; [lia|numeric|first [left; numeric|right; numeric]|first [left; numeric|right; numeric]].
Local Notation blocks bs a := (exists b, In b bs /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
Local Notation libs LA LBL a := (blocks LBL a \/ blocks (lib_arenaA LA) a \/ (LibRepA.statics_rngA a \/ LibRepA.ihdr_rangeA a) \/ (exists p, (blocks LBL p \/ blocks (lib_arenaA LA) p) /\ a = shadow_of p)).
Section Environment.
Context {rc : runConstT}.
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Variable librep : mem -> DS -> list Z -> list (ptr * Z * Z) -> list (ptr * Z * Z) -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.
Local Lemma byte34 h b : HIGHMEM_LO < h-16 -> ATOP <= h-16 -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b) -> forall a, ABase.ab_addr b <= a < ABase.ab_addr b + ABase.ab_size b -> outside (close34_writes h) a /\ outside (close34_writes h) (shadow_of a).
Proof. intros B L K a R. pose proof (ABase.ablk_lin _ _ K). split.
 - eapply disjoint_outside; [exact (heap34 _ _ _ L K)|lia].
 - pose proof (shadow_bounds34 a ltac:(lia)). pose proof static_limits34. cbn [close34_writes outside]. unfold SHB, ABase.AIMG_HI in *; intuition lia.
Qed.
Lemma close34_frames F FB RNG d s m c LA LBL errv lo mid sv m' :
 actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> ABase.ablk FB (FB+AFake_iface.fk_fsize SA_DS_FKC) ->
 MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv -> length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
 munch (close34_writes (ac_s1 F)) m m' -> wmono psegsAS m m' ->
 dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' /\ LibRepA.keepsA m m' (fun a => libs LA LBL a).
Proof.
 intros OK BASE FK MO N DF DK M WM. pose proof (actx_site_pushA F FB OK FK) as SITE.
 pose proof (geometry34 F (actx_okA_site F OK) BASE) as G. set (h := ac_s1 F) in *.
 pose proof (ABase.ablk_lin _ _ FK) as FR. change (AFake_iface.fk_fsize SA_DS_FKC) with 1024 in FR, FK.
 pose proof MO as (_ & _ & _ & _ & _ & HP & _).
 assert (BL : forall b, In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) -> forall a, ab3_addr b <= a < ab3_addr b+ab3_size b -> outside (close34_writes h) a /\ outside (close34_writes h) (shadow_of a)).
 { intros b I. exact (byte34 h (to_ablock b) ltac:(lia) ltac:(lia) (proj1 (blkA_range AI _ _ _ _ _ _ _ _ HP I))). }
 assert (FKB : forall b, In b (ac_fk (arm_ctxA F FB)) -> forall a, ABase.ab_addr b <= a < ABase.ab_addr b+ABase.ab_size b -> outside (close34_writes h) a /\ outside (close34_writes h) (shadow_of a)).
 { destruct SITE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K & _). intros b I. apply byte34; [lia|lia|auto]. }
 split; [eapply dframeA_keepSA; [exact N|exact DF|exact M|exact WM|apply upper34; fold h; lia]|]. split.
 - eapply dfkA_keepSA; [exact DK|exact M|exact WM| |].
   + replace 864 with ((FB+864)-FB) by lia. apply heap34; [lia|eapply ABase.ablk_sub; [exact FK|lia|lia]].
   + pose proof (shadow_bounds34 FB ltac:(lia)). pose proof (shadow_bounds34 (FB+1024) ltac:(lia)). apply shadow34; [lia|lia|]. rewrite !shadow_of_div in *. pose proof (div8_bounds FB). pose proof (div8_bounds (FB+1024)). lia.
 - split.
   + intros a Ha C. split; [apply M; rewrite wa_unsigned by lia|exact (WM _)].
     destruct C as [[R _]|[(b & I & R)|[(b & I & R & _)|[((iv & I & R) & X)|(p & [R|(b & I & R)] & _ & ->)]]]].
     * change (ac_sp F <= a < 2^47) in R. eapply disjoint_outside; [apply (upper34 h a 1); lia|lia].
     * assert (J : In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)) by (apply in_or_app; left; exact I). exact (proj1 (BL b J a R)).
     * exact (proj1 (FKB b I a R)).
     * pose proof (AMalloc_iface.AI_aci_img AI iv I). pose proof static_limits34. pose proof (@ATOP_lo rc). cbn [close34_writes outside]. unfold alib_w in X. unfold A_DSLC_LO, A_DSLC_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, HIGHMEM_LO, ABase.AIMG_HI in *; intuition lia.
     * change (ac_sp F <= p < 2^47) in R. pose proof (@ATOP_lo rc). pose proof (shadow_bounds34 p ltac:(unfold HIGHMEM_LO in *; lia)). pose proof static_limits34. cbn [close34_writes outside]. unfold SHB, ABase.AIMG_HI in *; intuition lia.
     * exact (proj2 (FKB b I p R)).
   + assert (B : forall p, blocks LBL p \/ blocks (lib_arenaA LA) p -> outside (close34_writes h) p /\ outside (close34_writes h) (shadow_of p)).
     { intros p [(b & I & R)|(b & I & R)]; apply (BL b); try exact R; apply in_or_app; right; apply in_or_app; [right; assumption|left; apply In_lib_arenaA; assumption]. }
     intros a Ha P. split; [apply M; rewrite wa_unsigned by lia|exact (WM _)].
     destruct P as [P|[P|[P|(p & P & ->)]]]; [exact (proj1 (B a (or_introl P)))|exact (proj1 (B a (or_intror P)))| |exact (proj2 (B p P))].
     cbn [close34_writes outside]. unfold LibRepA.statics_rngA, LibRepA.ihdr_rangeA in P. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO_A, HIGHMEM_LO in *; intuition lia.
Qed.
Hypothesis MINVC_SYS_G34 : MinvcSysSA.minvc_sysGA_stmt librep hp AI.
Definition close34_tsys_law : Prop := forall (m m' : mem) (d d' : DS) (ps : list Z) LA LBL sy e,
 librep m d ps LA LBL -> d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> d_t d' = zt_set_errno (zt_set_sys (d_t d) sy) e -> LibRepA.keepsA m m' (fun a => libs LA LBL a) -> -2^31 <= e < 2^31 -> librep m' d' ps LA LBL.
Hypothesis LR_TSYS34 : close34_tsys_law.
Lemma close34_minvc F RNG d s m c LA LBL errv m' sy e :
 actx_siteA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
 munch (close34_writes (ac_s1 F)) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_s1 F) ->
 TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent m' sy -> rw_cells psegsAS m' E [C4 (wa e)] -> -2^31 <= e < 2^31 -> LibRepA.keepsA m m' (fun a => libs LA LBL a) ->
 MemInvAc librep hp AI F RNG (sd_t d (zt_set_errno (zt_set_sys (d_t d) sy) e)) s m' c.
Proof.
 intros SITE EQ MO M WM MI ST1 SYS ER EB KEEP. pose proof (geometry34 F SITE EQ) as G.
 pose proof MO as (V & REL & WF & _ & SCR & HP & LR & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SH & _ & _ & _ & _ & _ & _ & _ & SB & _).
 pose proof SITE as (AL & LOW & ROOM & _ & _ & _ & _ & _ & _ & FKA & (cf & CF & FIT) & _ & _ & RV & VI & _).
 set (h := ac_s1 F) in *. set (t := ac_sp F) in *.
 assert (BL : forall b, In b LA -> disjoint_from (close34_writes h) (ab3_addr b) (ab3_size b)).
 { intros b I. assert (J : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; auto). pose proof (blkA_range AI _ _ _ F LA LBL m b HP J) as (K & _). replace (ab3_size b) with ((ab3_addr b + ab3_size b)-ab3_addr b) by lia. apply heap34; [lia|exact K]. }
 assert (ST' : stk psegsAS m' (ac_lo F) t).
 { assert (CUT : ac_lo F <= h <= t) by lia.
   destruct (stk_split psegsAS m (ac_lo F) h t ST CUT) as [_ ABOVE].
   eapply stk_merge with (mid:=h); [exact ST1| |exact CUT].
   eapply stk_munchA; [exact ABOVE|exact M|exact WM|apply upper34; lia]. }
 assert (SH' : stk_shz0 psegsAS m' t ARM_STACK_A).
 { unfold stk_shz0 in *. eapply shz0_munchA; [exact SH|exact M|]. apply shadow34; [lia| |].
   - pose proof (@ATOP_lo rc). apply (proj1 (shadow_bounds34 (t-ARM_STACK_A) ltac:(fold t in ROOM; unfold ARM_STACK_A, HIGHMEM_LO in *; lia))).
   - rewrite nshz_val by (pose proof (@ATOP_lo rc); unfold ARM_STACK_A, SA_DS_FRAME, HIGHMEM_LO in *; lia). rewrite shadow_of_div. pose proof (div8_bounds (t-ARM_STACK_A)). pose proof (div8_bounds (t-ARM_STACK_A+ARM_STACK_A-1)). unfold HIGHMEM_LO, SHB; lia. }
 assert (V' : VAT psegsAS m' (V_A F) c).
 { eapply rw_cells_munchD; [exact V|exact M|]. rewrite vcells_size. change VSIZE with SA_V_SIZE. pose proof (FKA _ CF) as BK. cbn [ABase.ab_addr ABase.ab_size] in BK. replace SA_V_SIZE with ((V_A F+SA_V_SIZE)-V_A F) by lia. apply heap34; [lia|]. eapply ABase.ablk_sub; [exact BK|unfold V_A, SA_V_OFF; lia|unfold V_A; lia]. }
 assert (SC : scratch_okA m' d LA) by (eapply scratch_okA_munchD; [exact SCR|reflexivity|exact M|const34|const34|const34|const34|exact BL]).
 assert (SO' : stdout_file m' (psa_so s)) by (eapply stdout_file_munchA; [exact SO|exact M|const34|const34]).
 assert (SB' : sbufs_cellsA m') by (eapply sbufs_cellsA_munch; [exact SB|exact M|const34|const34|const34|const34]).
 eapply (MINVC_SYS_G34 false F 0 RNG d _ s m m' [(h-16,h)] [] c c LA LBL errv sy e);
 [exact MO|exact SITE|discriminate|exact M|exact WM|apply warmA_cons_stk; [lia|fold t; lia|apply warmA_nil]|intros iv I; contradiction|exact MI|exact ST'|exact SO'|exact SH'|exact SC|exact V'|exact REL|destruct WF; constructor; assumption|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact SYS|exact ER|exact SB'|].
 eapply (LR_TSYS34 _ _ _ _ _ _ _ sy e); [exact LR|reflexivity|reflexivity|reflexivity|reflexivity|exact KEEP|exact EB].
Qed.
End Environment.
