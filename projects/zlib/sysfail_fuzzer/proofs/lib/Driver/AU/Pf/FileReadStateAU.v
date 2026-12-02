(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Mem Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmt2SAU TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA StdioFilesA LayoutA ShadowA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU ASpPresSAU A_zallocA LibRepA ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileReadMemoryAU FileReadCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation D := TrampSysStmt2SAU.FGET_DEPTH_A.
Local Notation P := AddrAUS.d_sc_file.
Local Notation cap := (Z.of_N FILE_GET_MAX).
Local Notation tab := (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
Local Notation send := (TrampSysStmt.SYS_END AddrAUS.d_fabsent).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation blk := (AsanCtrl.aptr * Z * Z)%type.
Local Notation blockbyte bs a := (exists b, In b bs /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
Definition get_writes30SA h n := [(h-D,h); (tab,send); (shadow_of (h-D),shadow_of h); (P,P+n)].
Local Definition room30 {rc : runConstT} h := ATOP + 1024 <= h-D /\ h + SAU_DS_FRAME <= 2^47.


Lemma get_writes_post30SA {rc : runConstT} F n m m' :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
  let sp := wa (ac_s1 F) in
  munch ([(bv_unsigned sp-D,bv_unsigned sp); (tab,send); TrampSysStmt2SAU.stk_shadow_ivlA sp D] ++ [(P,P+n)]) m m' ->
  munch (get_writes30SA (ac_s1 F) n) m m'.
Proof.
  intros (A & L & R & S & H & _) E. cbv zeta. unfold SAU_DS_FRAME, ARM_STACK_A in *. pose proof (@ATOP_lo rc).
  unfold TrampSysStmt2SAU.stk_shadow_ivlA. rewrite wa_unsigned by lia. cbn [app].
  unfold get_writes30SA. rewrite nshz_val by (change D with 4144; lia).
  assert (SH : shadow_of (ac_s1 F - D) + ((ac_s1 F-D+D-1)/8 - (ac_s1 F-D)/8 + 1) = shadow_of (ac_s1 F)).
  { rewrite !shadow_of_div. clear - A E. change D with 4144. Z.div_mod_to_equations; lia. }
  rewrite SH. trivial.
Qed.

Local Ltac zones h :=
  pose proof (@ATOP_lo _); pose proof (@ATOP_hi _);
  pose proof (div8_bounds (h-D)); pose proof (div8_bounds h);
  unfold room30, SAU_DS_FRAME, SHB, ABase.ablk, ABase.KLS, ABase.AIMG_HI,
    TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; change D with 4144 in *.
Local Ltac footprint := cbn [get_writes30SA disjoint_from outside]; rewrite ?shadow_of_div.
Local Ltac parts := repeat split; try exact I; lia.

Local Lemma image_apart30 {rc : runConstT} h n a k : room30 h ->
  a+k <= AddrAUS.img_hi -> (a+k <= tab \/ send <= a) -> (a+k <= P \/ P+n <= a) ->
  disjoint_from (get_writes30SA h n) a k.
Proof. intros R I T B. footprint. zones h. parts. Qed.
Local Lemma heap_apart30 {rc : runConstT} h n a k : room30 h -> n <= cap ->
  ABase.ablk a (a+k) -> 0 <= k -> disjoint_from (get_writes30SA h n) a k.
Proof.
  intros (L & U) N K Z. pose proof (ABase.ablk_lin _ _ K) as (I & _ & T & _).
  pose proof (ABase.ablk_disj_band _ _ K) as Band.
  assert (S : forall x, 0 <= x < 2^47 -> ABase.KLS <= shadow_of x < (addr! Shadow.KHIGH)).
  { intros x X. pose proof (ABase.shad_in_band x X) as E. rewrite Shadow.shad_div in E.
    change (ABase.KLS + 4096 <= SHB + x/8 < (addr! Shadow.KHIGH)) in E. rewrite shadow_of_div. lia. }
  pose proof (@ATOP_lo rc). change D with 4144 in *. unfold SAU_DS_FRAME in U.
  pose proof (S (h-4144) ltac:(lia)). pose proof (S h ltac:(lia)).
  assert (SI : send <= ABase.AIMG_HI) by (vm_compute; first [reflexivity|discriminate]).
  assert (FI : P + cap <= ABase.AIMG_HI) by (vm_compute; first [reflexivity|discriminate]).
  cbn [get_writes30SA disjoint_from]. change D with 4144. repeat split; try exact I; lia.
Qed.
Local Lemma shadow_zone30 {rc : runConstT} x : 0 <= x < 2^47 ->
  send <= shadow_of x /\ P+cap <= shadow_of x /\ shadow_of x < ATOP.
Proof.
  intros X. pose proof (ABase.shad_in_band x X) as B. rewrite Shadow.shad_div in B.
  change (ABase.KLS+4096 <= SHB+x/8 < (addr! Shadow.KHIGH)) in B.
  assert (TS : send <= ABase.KLS+4096) by (vm_compute; discriminate).
  assert (FS : P+cap <= ABase.KLS+4096) by (vm_compute; discriminate).
  assert (HS : (addr! Shadow.KHIGH) <= ATOP_MIN) by (vm_compute; first [reflexivity|discriminate]).
  pose proof (@ATOP_range rc). rewrite shadow_of_div. lia.
Qed.
Local Lemma heap_byte30 {rc : runConstT} h n lo hi a : room30 h -> n <= cap ->
  ABase.ablk lo hi -> lo <= a < hi -> outside (get_writes30SA h n) a /\ outside (get_writes30SA h n) (shadow_of a).
Proof.
  intros R N K H. split.
  - eapply (disjoint_outside _ a 1 a); [|lia].
    apply heap_apart30; [exact R|exact N|eapply ABase.ablk_sub; [exact K|lia|lia]|lia].
  - pose proof (ABase.ablk_lin _ _ K) as (_ & L & T & U).
    pose proof (shadow_zone30 a ltac:(lia)) as Z.
    destruct R as [Low High]. change D with 4144 in *.
    assert (LT : shadow_of a < shadow_of (h-4144)).
    { rewrite !shadow_of_div. pose proof (div8_bounds a). pose proof (div8_bounds (h-4144)). lia. }
    cbn [get_writes30SA outside]. change D with 4144. repeat split; try exact I; lia.
Qed.
Local Lemma above_byte30 {rc : runConstT} h n a : room30 h -> n <= cap ->
  h + SAU_DS_FRAME <= a < 2^47 -> outside (get_writes30SA h n) a /\ outside (get_writes30SA h n) (shadow_of a).
Proof.
  intros (L & U) N A. change D with 4144 in L. unfold SAU_DS_FRAME in U, A. pose proof (@ATOP_lo rc).
  pose proof (shadow_zone30 h ltac:(lia)). pose proof (shadow_zone30 a ltac:(lia)).
  assert (SH : shadow_of h <= shadow_of a) by (rewrite !shadow_of_div; pose proof (div8_bounds h); pose proof (div8_bounds a); lia).
  cbn [get_writes30SA outside]. change D with 4144. repeat split; try exact I; lia.
Qed.
Local Lemma real_apart30 {rc : runConstT} h n : room30 h -> n <= cap -> disjoint_from (get_writes30SA h n) h 224.
Proof.
  intros (L & U) N. change D with 4144 in L. unfold SAU_DS_FRAME in U. pose proof (@ATOP_lo rc).
  pose proof (shadow_zone30 h ltac:(lia)).
  cbn [get_writes30SA disjoint_from]. change D with 4144. repeat split; try exact I; lia.
Qed.
Local Lemma fake_shadow30 {rc : runConstT} h n f : room30 h -> n <= cap ->
  ABase.ablk f (f+1024) -> disjoint_from (get_writes30SA h n) (shadow_of f) 108.
Proof.
  intros (L & U) N K. change D with 4144 in L.
  pose proof (ABase.ablk_lin _ _ K) as (_ & F & T & E).
  pose proof (shadow_zone30 f ltac:(lia)).
  assert (S : shadow_of f + 108 <= shadow_of (h-4144)).
  { rewrite !shadow_of_div. pose proof (div8_bounds f). pose proof (div8_bounds (h-4144)). lia. }
  cbn [get_writes30SA disjoint_from]. change D with 4144. repeat split; try exact I; lia.
Qed.


Local Lemma full_shadow30 {rc : runConstT} h t n m m' :
  room30 h -> t = h + SAU_DS_FRAME -> t mod 32 = 0 -> n <= cap ->
  stk_shz0 psegsAUS m t ARM_STACK_A -> munch (get_writes30SA h n) m m' ->
  stk_shz0 psegsAUS m' h D -> stk_shz0 psegsAUS m' t ARM_STACK_A.
Proof.
  intros R E A N Old MU Middle. unfold stk_shz0 in *.
  change D with 4144 in *. unfold SAU_DS_FRAME in E. pose proof (@ATOP_lo rc) as AL.
  pose proof R as (Low & High). change D with 4144 in Low. unfold SAU_DS_FRAME in High.
  assert (Under : 0 <= t - ARM_STACK_A) by (unfold ARM_STACK_A; lia).
  assert (Pos : 0 < ARM_STACK_A - 4368) by (vm_compute; reflexivity).
  assert (LZ := shadow_zone30 (t-ARM_STACK_A) ltac:(unfold ARM_STACK_A in *; lia)).
  assert (MZ := shadow_zone30 (h-4144) ltac:(lia)).
  assert (RZ := shadow_zone30 h ltac:(lia)).
  assert (TZ := shadow_zone30 (t-1) ltac:(lia)).
  assert (Left : shz0 psegsAUS m' (t-ARM_STACK_A) (ARM_STACK_A-4368)).
  { eapply ASpPresSAU.shz0_munchA; [eapply ShadowKitA.shz0_sub; [| | | | | exact Old]; lia|exact MU|].
    assert (END : shadow_of (t-ARM_STACK_A) + Z.of_nat (nshz (t-ARM_STACK_A) (ARM_STACK_A-4368)) = shadow_of (h-4144)).
    { rewrite nshz_val by (clear - Under Pos; lia). rewrite !shadow_of_div.
      clear - E A. unfold ARM_STACK_A. Z.div_mod_to_equations; lia. }
    cbn [get_writes30SA disjoint_from]. change D with 4144. repeat split; try exact I; lia. }
  assert (Right : shz0 psegsAUS m' h 224).
  { eapply ASpPresSAU.shz0_munchA; [eapply ShadowKitA.shz0_sub; [| | | | | exact Old]; lia|exact MU|].
    assert (END : shadow_of h + Z.of_nat (nshz h 224) = shadow_of (t-1)+1).
    { rewrite nshz_val by lia. rewrite !shadow_of_div. replace (h+224-1) with (t-1) by lia. ring. }
    cbn [get_writes30SA disjoint_from]. change D with 4144. repeat split; try exact I; lia. }
  assert (Joined : shz0 psegsAUS m' (t-ARM_STACK_A) ((ARM_STACK_A-4368)+4144)).
  { apply ShadowKitA.shz0_app; try lia.
    all: first [exact Left | replace (t-ARM_STACK_A+(ARM_STACK_A-4368)) with (h-4144) by lia; exact Middle
               | unfold ARM_STACK_A; Z.div_mod_to_equations; lia]. }
  replace ARM_STACK_A with (((ARM_STACK_A-4368)+4144)+224) at 2 by lia.
  apply ShadowKitA.shz0_app; try lia.
  all: first [exact Joined | replace (t-ARM_STACK_A+(ARM_STACK_A-4368+4144)) with h by lia; exact Right
             | unfold ARM_STACK_A; Z.div_mod_to_equations; lia].
Qed.

Local Ltac numsize := lazymatch goal with |- disjoint_from _ _ ?k =>
  let k' := eval vm_compute in k in change k with k' end.

Lemma get_sbufs30SA {rc : runConstT} h n m m' head : room30 h -> 0 <= n <= cap ->
  sbufs_cellsA m -> munch (get_writes30SA h n) m m' -> wmono psegsAUS m m' ->
  rw_cells psegsAUS m' P [CB (Z.to_nat n) head] -> sbufs_cellsA m'.
Proof.
  intros R N ((io & IO) & (fb & File) & (astr & Astr) & (sw & SW)) MU WM Prefix. change (0<=n<=16384) in N.
  unfold sbufs_cellsA. split; [|split; [|split]].
  1,3,4: eexists; eapply rw_cells_transport; [first [exact IO|exact Astr|exact SW]|exact MU|exact WM|];
    numsize; eapply image_apart30; [exact R| | |]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.
  lazymatch type of File with rw_cells _ _ _ [CB ?k _] =>
    assert (Bound : (Z.to_nat n <= k)%nat) by
      (apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; eapply Z.le_trans; [exact (proj2 N)|vm_compute; first [reflexivity|discriminate]]);
    destruct (FileReadCellsAU.split_file30SA m k fb (Z.to_nat n) Bound File) as (old & tail & _ & Tail);
    eapply (FileReadCellsAU.merge_file30SA m' k (Z.to_nat n) head tail Bound Prefix);
    eapply rw_cells_transport; [exact Tail|exact MU|exact WM|];
    cbn [cells_size csize]; rewrite Nat.add_0_r, Nat2Z.inj_sub by exact Bound;
    rewrite !Z2Nat.id by lia;
    let z := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with z end.
  eapply image_apart30; [exact R| | |]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.
Qed.

Section Close.
Context {rc : runConstT}.
Variable librep : mem -> DS -> list Z -> list blk -> list blk -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.
Hypothesis MINVC_FILE30G : FileReadMemoryAU.statement librep hp AI.
Hypothesis LR_TSYS : forall (m m' : mem) (d d' : DS) (ps : list Z) (LA LBL : list blk) (sy : SysState.sysS) (e : Z),
  librep m d ps LA LBL -> d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
  d_t d' = zt_set_errno (zt_set_sys (d_t d) sy) e ->
  LibRepA.keepsA m m' (fun a => blockbyte LBL a \/ blockbyte (lib_arenaA LA) a \/
    (LibRepA.statics_rngA a \/ LibRepA.ihdr_rangeA a) \/
    (exists p, (blockbyte LBL p \/ blockbyte (lib_arenaA LA) p) /\ a = shadow_of p)) ->
  -2^31 <= e < 2^31 -> librep m' d' ps LA LBL.

Lemma file_get_close30SA F FB RNG (d : DS) st c m m' lo mid sv n head :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB + AFake_iface.fk_fsize SAU_DS_FKC) ->
  fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d st m c ->
  length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
  n = SysState.zmin (SysState.sysm_file_size (zt_sys (d_t d))) cap -> 0 <= n <= cap ->
  -2^31 <= zt_errno (d_t d) < 2^31 -> munch (get_writes30SA (ac_s1 F) n) m m' ->
  wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk_shz0 psegsAUS m' (ac_s1 F) D ->
  TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d)) -> rw_cells psegsAUS m' P [CB (Z.to_nat n) head] ->
  MemInvAc librep hp AI (arm_ctxA F FB) RNG d st m' c /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
Proof.
  intros OK SP BK FP MC LS DF FK EN N ER MU WM MI Middle Sys Prefix. change (0<=n<=16384) in N.
  pose proof (actx_site_pushA F FB OK BK) as Site. pose proof Site as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cl & INF & FS) & _).
  pose proof OK as (A32 & Low & Depth & AB & High & _). pose proof (@ATOP_lo rc) as AL.
  assert (R : room30 (ac_s1 F)) by (unfold room30, ARM_STACK_A, SAU_DS_FRAME in *; change D with 4144; lia).
  apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  pose proof MO as (V & Rel & WF & _ & Scratch & HP & LR & _ & SO & _ & _ & _ & _ & _ & Err & _ & _ & Stack & _ & _ & Shadow & _ & _ & _ & _ & _ & ErrV & _ & SB & _).
  set (G := arm_ctxA F FB) in *. set (h := ac_s1 F) in *.
  assert (Blk : forall b, In b (ac_lb G ++ LA ++ LBL) -> ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b) /\ 1 <= ab3_size b).
  { intros b I. destruct (blkA_range AI _ _ _ G LA LBL m b HP I) as (K & L & _). auto. }
  assert (BlkOut : forall a, blockbyte LBL a \/ blockbyte (lib_arenaA LA) a ->
       outside (get_writes30SA h n) a /\ outside (get_writes30SA h n) (shadow_of a)).
  { intros a [(b & InB & At)|(b & InB & At)]; apply (heap_byte30 h n (ab3_addr b) (ab3_addr b+ab3_size b) a R (proj2 N)); try exact At;
      refine (proj1 (Blk b _)); apply in_or_app; right; apply in_or_app; [right; exact InB|left; apply In_lib_arenaA; exact InB]. }
  assert (Et : d_t d = zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d))) (zt_errno (d_t d))) by (destruct (d_t d); reflexivity).
  assert (LR' : librep m' d (pws c) LA LBL).
  { apply (LR_TSYS m m' d d (pws c) LA LBL (zt_sys (d_t d)) (zt_errno (d_t d)) LR eq_refl eq_refl eq_refl Et); [|exact ER].
    intros a Ha [B|[B|[Z|(p & Bs & ->)]]]; split; try exact (WM _); apply MU; rewrite wa_unsigned by lia.
    - exact (proj1 (BlkOut _ (or_introl B))).
    - exact (proj1 (BlkOut _ (or_intror B))).
    - eapply (disjoint_outside _ a 1 a); [|lia].
      eapply image_apart30; [exact R| | |]; unfold LibRepA.statics_rngA, LibRepA.ihdr_rangeA in Z;
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; clear - Z N; lia.
    - exact (proj2 (BlkOut _ Bs)). }
  assert (V' : VAT psegsAUS m' (V_A G) c).
  { unfold VAT in *. eapply rw_cells_transport; [exact V|exact MU|exact WM|]. rewrite vcells_size.
    apply heap_apart30; [exact R|exact (proj2 N)| |unfold VSIZE; lia].
    pose proof (FKA _ INF) as K. change (ABase.ablk (ac_fr G) (ac_fr G+AFake_iface.fk_fsize cl)) in K.
    eapply ABase.ablk_sub; [exact K| |]; unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *; lia. }
  assert (Scr' : scratch_okA m' d LA).
  { eapply ASpKitSAU.scratch_okA_munchD; [exact Scratch|reflexivity|exact MU| | | | |].
    1-4: eapply image_apart30; [exact R| | |]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO_A; clear - N; lia.
    intros b I. assert (Ib : In b (ac_lb G ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact I).
    destruct (Blk b Ib) as (K & Pos). apply heap_apart30; [exact R|exact (proj2 N)|exact K|lia]. }
  assert (SO' : stdout_file m' (psa_so st)).
  { eapply ASpPresSAU.stdout_file_munchA; [exact SO|exact MU| |]. all: let addr := eval vm_compute in RSTDOUT_BUF in try change RSTDOUT_BUF with addr. all: eapply image_apart30; [exact R| | |];
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO_A; clear - N; lia. }
  assert (Err' : rw_cells psegsAUS m' RERRNO_A [C4 (Z_to_bv 64 (zt_errno (d_t d)))]).
  { rewrite <- ErrV. eapply rw_cells_transport; [exact Err|exact MU|exact WM|]. numsize.
    eapply image_apart30; [exact R| | |]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO_A; clear - N; lia. }
  split.
  - eapply (MINVC_FILE30G false G FB RNG d d st m m'
      [(h-D,h);(shadow_of (h-D),shadow_of h)] [] c c LA LBL errv (zt_sys (d_t d)) (zt_errno (d_t d)) MO Site ltac:(discriminate)).
    all: first [exact WM | exact MI | exact SO' | exact Scr' | exact V' | exact Rel | exact WF | exact Et |
      exact Sys | exact Err' | exact LR' | reflexivity | exact (get_sbufs30SA h n m m' head R N SB MU WM Prefix) |
      solve [intros iv []] | idtac].
    + cbv zeta. intros x O. apply MU. cbn [outside app get_writes30SA FileReadMemoryAU.windows] in O |- *. change (0<=n<=16384) in N;intuition lia.
    + apply warmA_cons_stk; [change (ac_lo F + 4096 <= h-D); unfold ARM_STACK_A, SAU_DS_FRAME in *; change D with 4144; lia|change (h <= ac_sp F); unfold SAU_DS_FRAME in SP; lia|].
      apply warmA_cons_stksh; [| |apply warmA_nil]; try change (ac_lo G) with (ac_lo F); try change (ac_sp G) with (ac_sp F);
        rewrite !shadow_of_div; change D with 4144 in *; unfold ARM_STACK_A, SAU_DS_FRAME in *; Z.div_mod_to_equations; lia.
    + eapply A_dkitF.stk_wmonoA; [exact Stack|change (AddrAUS.img_hi <= ac_lo F); lia|exact WM].
    + exact (full_shadow30 h (ac_sp F) n m m' R SP A32 (proj2 N) Shadow MU Middle).
  - split; [exact (dframeA_keepSA F FB lo mid sv m m' _ LS DF MU WM (real_apart30 _ _ R (proj2 N)))|].
    change (ABase.ablk FB (FB+1024)) in BK. split.
    + eapply dfkA_keepSA; [exact FK|exact MU|exact WM| |exact (fake_shadow30 h n FB R (proj2 N) BK)].
      apply heap_apart30; [exact R|exact (proj2 N)|eapply ABase.ablk_sub; [exact BK|lia|lia]|lia].
    + intros a Ha C. split; [apply MU; rewrite wa_unsigned by lia|exact (WM _)].
      destruct C as [[H _]|[(b & I & H)|[(b & I & H & _)|[((iv & I & Hr) & NW)|(p & [H|(b & I & H)] & _ & ->)]]]].
      * change (ac_sp F <= a < 2^47) in H. rewrite SP in H. exact (proj1 (above_byte30 h n a R (proj2 N) H)).
      * assert (Ib : In b (ac_lb G ++ LA ++ LBL)) by (apply in_or_app; left; exact I).
        exact (proj1 (heap_byte30 _ _ _ _ _ R (proj2 N) (proj1 (Blk b Ib)) H)).
      * exact (proj1 (heap_byte30 _ _ _ _ _ R (proj2 N) (FKA b I) H)).
      * pose proof (AMalloc_iface.AI_aci_img AI iv I) as IB.
        assert (No : ~ (A_DSLC_LO <= a < A_DSLC_HI)) by (intro Hit; apply NW; left; exact Hit).
        eapply (disjoint_outside _ a 1 a); [|lia]. eapply image_apart30; [exact R| | |];
          unfold ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; clear - Hr IB No N; lia.
      * change (ac_sp F <= p < 2^47) in H. rewrite SP in H. exact (proj2 (above_byte30 h n p R (proj2 N) H)).
      * exact (proj2 (heap_byte30 _ _ _ _ _ R (proj2 N) (FKA b I) H)).
Qed.
End Close.
