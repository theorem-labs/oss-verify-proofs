(*                      (                        ;                   ; api r2         , lps         ): the AU KIT
   D17b/DUAU/Tr2/Sp/A_refileIP.v = the RELABEL (                                      ,                's relabel rule) of
              's placed ASan r2                              (md5         ; 0 replay lines): refile_infPA, the (P) proof of
   my placed AU relabel                                                (        ). One home (   ): the relabel only.
   By hand, after the tool's REVIEW lines: ACI_BUFH / ACI_RSEG spelled as the placed AU A_refileIG / A_pendGA (the
   d_stdin__buf bound by addr!, the AU canonical page range [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000)); the ASan
   header's image literal dropped (symbol plus offset only); LibRepZiA stays the placed image-free
   D17b/DUA/Tr2/Sp/LibRepZiA (its one home;                   ).
   LibRepZiA CHECK: its whole Require closure (67 modules,                      ) has no ASan image path (no AddrA /
   DAImg / DUA.Tr2 vocabulary) but its own location; so this D17b.DUA Require is not an r39 leak. Its AU import closure, relabelled with it under the same claim:
   D17b/DUAU/Tr2/ZtSyncPfA, D17b/DUAU/Tr2/Sp/A_pendGOA, D17b/DUAU/Tr2/Sp/LuSyncA. Everything else: the ASan text, paths
   relabelled.
   The ASan header follows. *)
(*                        (             ,                  ,        and       ; api r2         , ASan pin         ,
   lps         ): D17b/DUA/Tr2/Sp/A_refileIP.v =           's relabel_a1 + repath_a1 of the 11-15        
   D17b/DUA/Sp/A_refileIP.v (0 replay lines), with the two Section-hypothesis hand rows spelled as              's published
   A_refileOA (        ) and A_pendGA: ACI_BUFH's bound = d_stdin__buf + 0x20 (relabel UNMAPPED, three r2 symbols named
   buf) and ACI_RSEG's page bound (relabel_a1 had written Allocator::ReInitialize + 0x170, the wrong object); and, by
             's ONE-HOME        (         ), the one LibRepU lemma it uses, zi_ib_update_keys_in, comes from
   D17b/DUA/Tr2/Sp/LibRepZiA (fe4219f5; no LibRepU import). Same names and statements otherwise. *)
(* reloc14 40f45d109ad4922d9f949a4c6376a460 *)
(*         (ASan refile_inf (P), the proof of        's A_refileIPS.refile_infPA_stmt r1; r0           ,          ):
   RE-FILING A K_INF SLOT after inflate() (arm 20 [inf_push]), at the concrete tables (DUA/ZtRepA).        's
   A_refileIG (G) is the template, piece for piece; what (P) adds:
   - [refile_agreeIPA]: refile_agreeIGA with inflate's write set A_infwStmt.infXA, which also holds the output run
     (sc_out's payload, a scratch block) and the header record's ranges. The kept set leaves out the record's new
     ranges; the record's ranges are in the tables' footprint and in payload-arena blocks past their headers;
   - the library update is LuSyncA.lu_replace_hdA: the slot re-filed over the grant AND the record written back by the
     model's hd_put_sync (ZtSyncA.TREP_HEAD_PUT_SYNC_A, proved in ZtSyncPfA). Its premises come from the slot's
     ztinv facts (the header has a view and fits its caps) and the call's post: the record at m' ([head_repA_of_hrepA]:
     A_infwStmt.hrepA plus the old record's arena placement) and ZtSyncA.bufs_keptA;
   - the invariant after the call closes with A_pendGOA.minvc_close_call_outA (the output run in X; r1's two lines);
   - presFA by A_refileIG.presFA_refileIGA, X = inflate's write set less the hook's counters, all in blocks of LA ++ LBL. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require LibRepZiA.   (* image-free (no ASan path); its one home,     *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS A_hsiteA A_sitesA LibRepAP A_refileS A_refileIS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGLA ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZtRepLawsA ZtLawsA ZtLawsPfA ZtSyncA ZtSyncPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileIG A_pendGOA LuSyncA A_refileIPS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** the record after the call at the representation's form: A_infwStmt.hrepA (the cells at HA's addresses) plus the
    old record's arena placement (a kept buffer has the old length; a cleared one is absent) *)
Lemma head_repA_of_hrepA : forall (m m' : mem) LA HA id (g g' : gz_header), ZtRepA.head_repA m LA HA (id, g) ->
  ZtSyncA.bufs_keptA g g' -> A_infwStmt.hrepA m' HA id g' -> ZtRepA.head_repA m' LA HA (id, g').
Proof.
  intros m m' LA HA id g g' (Hid & (s & Hs & IA & _) & OE & ON & OC) (KE & KN & KC & _) (_ & (s' & Hs' & GC') & OE' & ON' & OC').
  rewrite Hs in Hs'. injection Hs' as <-.
  assert (OB : forall key (o o' : option (list Z)), ZtSyncA.buf_keptA o o' -> ZtRepA.obuf_cellsA m LA HA key o ->
                 A_infwStmt.obuf_cells0A m' HA key o' -> ZtRepA.obuf_cellsA m' LA HA key o').
  { intros key o [l'|] K O0 O1; [| exact I].
    destruct K as (l & -> & EL). destruct O0 as (p & Hp & IAp & _). destruct O1 as (p' & Hp' & R1).
    rewrite Hp in Hp'. injection Hp' as <-. exists p. split; [exact Hp|]. split; [rewrite EL; exact IAp| exact R1]. }
  unfold ZtRepA.head_repA.
  split; [exact Hid|]. split; [exists s; split; [exact Hs| split; [exact IA| exact GC']]|].
  split; [exact (OB _ _ _ KE OE OE')|]. split; [exact (OB _ _ _ KN ON ON')| exact (OB _ _ _ KC OC OC')].
Qed.

(** a header range lies in a payload-arena block past its 16-byte header (ZtRepLawsA.head_rangeA_arena, sharper) *)
Lemma head_rangeA_pay16 : forall m LA HA e r x, ZtRepA.head_repA m LA HA e -> In r (ZtRepA.head_rangesA HA e) ->
  fst r <= x < fst r + snd r ->
  exists b, In b (A_hsiteS.pay_arenaA LA) /\ ab3_addr b + 16 <= x < ab3_addr b + ab3_size b.
Proof.
  assert (IAB : forall LA p n x, in_lib_arenaA LA p n -> p <= x < p + n ->
                exists b, In b (A_hsiteS.pay_arenaA LA) /\ ab3_addr b + 16 <= x < ab3_addr b + ab3_size b).
  { intros LA p n x (blk & Hb & Ep & Hn) Hx. exists blk. split; [exact Hb| lia]. }
  assert (OBA : forall m LA HA key o r x, ZtRepA.obuf_cellsA m LA HA key o -> In r (ZtRepA.obuf_rangeA HA key o) ->
                fst r <= x < fst r + snd r ->
                exists b, In b (A_hsiteS.pay_arenaA LA) /\ ab3_addr b + 16 <= x < ab3_addr b + ab3_size b).
  { intros m LA HA key [l|] r x H Hr Hx; [| destruct Hr].
    destruct H as (p & Hp & IA & _). unfold ZtRepA.obuf_rangeA in Hr. rewrite Hp in Hr. destruct Hr as [<-|[]].
    exact (IAB LA p _ x IA Hx). }
  intros m LA HA [id g] r x (Hid & (s & Hs & IA & GC) & OE & ON & OC) Hr Hx.
  unfold ZtRepA.head_rangesA in Hr. rewrite Hs in Hr.
  apply in_app_or in Hr. destruct Hr as [[<-|[]]|Hr].
  - exact (IAB LA s _ x IA Hx).
  - apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (OBA m LA HA _ _ r x OE Hr Hx)|].
    apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (OBA m LA HA _ _ r x ON Hr Hx)|].
    exact (OBA m LA HA _ _ r x OC Hr Hx).
Qed.

(* the proof's context holds many implications on [is_head st <> 0] and [hpp <> 0]; lia would split on all of them,
   so they are kept behind hidP (exact and application see through it), as in A_ientP *)
Definition hidP (P : Prop) : Prop := P.
Ltac hide_propP := repeat match goal with
  | H : ?A \/ ?B |- _ => change (hidP (A \/ B)) in H
  | H : ?A <-> ?B |- _ => change (hidP (A <-> B)) in H
  | H : ?A -> ?B |- _ => change (hidP (A -> B)) in H
  end.

(** the table's tick of the D-state does not enter dinv *)
Lemma dinv_sd_tA : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L Ar H0 BY ID]. constructor; cbn; try assumption. destruct W. constructor; cbn; assumption. Qed.

(** the D-state facts the proof needs, each in a small context (a [destruct d] in the theorem's context reverts every
    hypothesis that names d, and the kernel re-checks all of them) *)
Lemma hput_commA : forall (d d' : DS) id g slot z' st' hn nb,
  d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ->
  A_refileIS.refile_iA (A_refileIPS.hput_syncA d' id g) slot z' st' hn
  = sd_alloc_n (sd_blocks (A_refileIS.refile_iA (sd_t d (LuSyncA.hput_tA (d_t d) id g)) slot z' st' hn) (nb ++ d_blocks d))
      (d_alloc_n d').
Proof.
  intros d d' id g slot z' st' hn nb ED.
  unfold A_refileIS.refile_iA, A_refileIPS.hput_syncA, LuSyncA.hput_tA, ZtSyncA.put_syncA. rewrite ED.
  destruct (id =? 0); destruct d; reflexivity.
Qed.
Lemma hput_lrxA : forall (d : DS) T slot z' st' hn B n,
  let e := {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn |} in
  let D1 := sd_alloc_n (sd_blocks (A_refileIS.refile_iA (sd_t d T) slot z' st' hn) B) n in
  let D2 := sd_blocks (sd_h (sd_t d T) (set_nth (N.to_nat slot) (d_h d) e)) B in
  d_h D1 = d_h D2 /\ d_t D1 = d_t D2 /\ d_blocks D1 = d_blocks D2.
Proof.
  intros d T slot z' st' hn B n e D1 D2. unfold D1, D2, e, A_refileIS.refile_iA. rewrite ?set_nthN_set_nth.
  destruct d; repeat split; reflexivity.
Qed.
Lemma refile_hput_fieldsA : forall (d' : DS) id g slot z' st' hn,
  let D := A_refileIS.refile_iA (A_refileIPS.hput_syncA d' id g) slot z' st' hn in
  d_sched32 D = d_sched32 d' /\ d_alloc_n D = d_alloc_n d' /\ d_cfg D = d_cfg d' /\ d_arena D = d_arena d'
  /\ d_prog D = d_prog d' /\ d_t D = LuSyncA.hput_tA (d_t d') id g.
Proof.
  intros d' id g slot z' st' hn D. unfold D, A_refileIS.refile_iA, A_refileIPS.hput_syncA, LuSyncA.hput_tA, ZtSyncA.put_syncA.
  destruct (id =? 0); destruct d'; repeat split; reflexivity.
Qed.
Lemma hput_flagsA : forall t id g,
  zt_in_ok (LuSyncA.hput_tA t id g) = zt_in_ok t /\ zt_out_ok (LuSyncA.hput_tA t id g) = zt_out_ok t
  /\ zt_dict_ok (LuSyncA.hput_tA t id g) = zt_dict_ok t /\ zt_win_ok (LuSyncA.hput_tA t id g) = zt_win_ok t.
Proof. intros t id g. unfold LuSyncA.hput_tA, ZtSyncA.put_syncA. destruct (id =? 0); repeat split; reflexivity. Qed.
Lemma aef_cells_extA : forall P Q (m : mem) (D1 D2 : DS), d_sched32 D1 = d_sched32 D2 -> d_alloc_n D1 = d_alloc_n D2 ->
  d_cfg D1 = d_cfg D2 -> aef_cells psegs P Q m D2 -> aef_cells psegs P Q m D1.
Proof. intros P Q m D1 D2 E1 E2 E3 H. unfold aef_cells in *. rewrite E1, E2, E3. exact H. Qed.
(** the grants' D-state keeps the fields a library call keeps *)
Lemma grant_fieldsA : forall (d d' : DS) nb, d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ->
  d_arena d' = d_arena d /\ d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_t d' = d_t d.
Proof. intros d d' nb ED. rewrite ED. repeat split; reflexivity. Qed.

Section RefileIP.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBR := (librepA srep_defA srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Variable hp : option zobj -> Z -> Prop.
  Variable glob_shzA : mem -> Prop.
  (** the representations' own laws, at the concrete tables (LibRepInstA.rep_lawsA_inst) *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA ZtRepA.trepA ZtRepA.tfpA.
  (** A_refileIG's site laws, as there *)
  Hypothesis HPI : forall z st z' st' pv, hp (Some (ZO_inf z st)) pv -> hp (Some (ZO_inf z' st')) pv.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  (** dsl.c's ihdr (image data) is no library-arena byte (heap) *)
  Lemma ihdr_apart_of_heapA : forall L RNG st F LA LBL (m : mem), AHEAPa L RNG st (LBa F LA LBL) m -> ZtLawsA.ihdr_apartA LA.
  Proof.
    intros L RNG st F LA LBL m HP a (b & Hb & Hr) HI.
    pose proof (blkA_range AI _ _ _ F LA LBL m b HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb)) as (BK & _ & _).
    pose proof (LibRepAP.ihdr_rangeA_dslc a HI) as R.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *. lia.
  Qed.

  (** what inflate leaves of the library: refile_agreeIGA with inflate's write set; the record's new ranges are left out
      of the kept set (they hold the record inflate wrote) *)
  Lemma refile_agreeIPA : forall F RNG s LA LBL sp m m' (d : DS) ps HA L' RNG' st' LB' (i : nat) pv z st hd' outp ocap hpp,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
       ~ A_infwStmt.infXA (bmapA (d_blocks d) LBL) HA pv st outp ocap hpp hd' a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' LB' m' -> incl (LBa F LA LBL) LB' ->
    LIBX m d ps LA LBL HA -> List.NoDup (map fst (d_blocks d)) ->
    (i < 16)%nat -> h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st) -> nth i ps 0 = pv ->
    (* the output run lies in a scratch block; the record's ranges in the footprint and in payload-arena blocks *)
    (forall a, outp <= a < outp + ocap -> exists bo, In bo (scr_tailA LA) /\ ab3_addr bo <= a < ab3_addr bo + ab3_size bo) ->
    (hpp <> 0 -> forall a, A_infwStmt.hfpA HA (is_head st) hd' a ->
       ZtRepA.tfpA (d_t d) LA HA a
       /\ exists b, In b (A_hsiteS.pay_arenaA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b) ->
    (is_head st = 0 -> hpp = 0) ->
    keepsA m m' (fun a => statics_rngA a
                          \/ (ZtRepA.tfpA (d_t d) LA HA a
                              /\ (is_head st <> 0 -> forall r, In r (ZtRepA.head_rangesA HA (is_head st, hd')) ->
                                                    ~ (fst r <= a < fst r + snd r)))
                          \/ (exists j, (j < 16)%nat /\ j <> i
                                        /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)).
  Proof.
    intros F RNG s LA LBL sp m m' d ps HA L' RNG' st' LB' i pv z st hd' outp ocap hpp AOK HP SPL ZP HP' INC LX NDB HI EI EPV
           OUTB HFP HPZ.
    hide_propP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.yok_hookA as YOK.
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL)).
    { intros b Hb. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    assert (BB : forall b, In b (LA ++ LBL) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ 0 <= ab3_size b
                 /\ ab3_addr b + ab3_size b <= ATOP).
    { intros [[p A] n] Hb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb))
        as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    assert (DJ : forall b1 b2, In b1 (LA ++ LBL) -> In b2 (LA ++ LBL) -> b1 <> b2 ->
                 ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1).
    { intros [[p1 A1] n1] [[p2 A2] n2] H1 H2 NE.
      assert (NE' : to_ablock (p1, A1, n1) <> to_ablock (p2, A2, n2))
        by (intros E; apply NE; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.to_ablock_injA; exact E).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (INB _ H1) (INB _ H2) NE') as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    assert (YNB : forall a b, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a b Hb Ha Ya. destruct (YOK a Ya) as (Y1 & _). pose proof (BB b Hb) as (B0 & _). lia. }
    assert (YNS : forall a, statics_rngA a \/ ihdr_rangeA a -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a [Ha|Ha] Ya; destruct (YOK a Ya) as (_ & Y2 & Y3 & _); contradiction. }
    assert (NDL : List.NoDup (map to_ablock LA ++ map to_ablock LBL)).
    { unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA _ _ ND). }
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL -> b1 <> b2).
    { intros b1 b2 H1 H2 ->. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA;
        [exact NDL| apply in_map; exact H1| apply in_map; exact H2]. }
    assert (NDLBL : List.NoDup LBL)
      by (apply (NoDup_map_inv to_ablock); exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA _ _ NDL)).
    assert (NDS : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PERM| exact NDB]).
    assert (LBI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' (LA ++ LBL))
      by (intros b blk' E; apply in_or_app; right; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E).
    assert (PAI : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.pay_arena_InA; exact Hb).
    assert (PAL : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b LA)
      by (intros b Hb; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.pay_arena_InA; exact Hb).
    assert (LBLI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' LBL)
      by (intros b blk' E; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E).
    (* slot i: its z_stream in a payload block of LA *)
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. destruct SRi as (_ & _ & SRi). rewrite EI in SRi.
    destruct SRi as ((bi & Hbi & Epi & Hni) & _). rewrite EPV in Epi.
    pose proof (BB bi (PAI bi Hbi)) as (BI0 & BIs & BI1).
    assert (OCCi : h_p (nth i (d_h d) h_empty) <> None) by (rewrite EI; discriminate).
    (* inflate's write set: the stream's footprint, the output run, the record's ranges, the hook's counters *)
    assert (XSPL : forall a, A_infwStmt.infXA (bmapA (d_blocks d) LBL) HA pv st outp ocap hpp hd' a ->
              A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a \/ (outp <= a < outp + ocap)
              \/ (hpp <> 0 /\ A_infwStmt.hfpA HA (is_head st) hd' a)
              \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a [H|[H|[H|[H|H]]]];
        [left; left; exact H| left; right; exact H| right; left; exact H| right; right; left; exact H
        | right; right; right; exact H]. }
    (* the output run: in a scratch block, apart from the library arena's blocks and LBL's *)
    assert (OSC : forall a b, outp <= a < outp + ocap -> In b (lib_arenaA LA) \/ In b LBL ->
                  ab3_addr b <= a < ab3_addr b + ab3_size b -> False).
    { intros a b Ha Hb Hr. destruct (OUTB a Ha) as (bo & Hbo & Hro).
      assert (NE : bo <> b).
      { intros ->. destruct Hb as [Hb|Hb].
        - apply (scr_neqA AI _ _ _ F LA LBL m b (to_ablock b) HP Hbo); [| reflexivity].
          apply in_or_app; left. apply in_map. apply in_or_app; right; apply in_or_app; left; exact Hb.
        - exact (LALBL b b (In_scr_tailA _ _ Hbo) Hb eq_refl). }
      assert (HbA : In b (LA ++ LBL)) by (destruct Hb as [Hb|Hb]; apply in_or_app; [left; apply In_lib_arenaA; exact Hb| right; exact Hb]).
      destruct (DJ bo b (in_or_app _ _ _ (or_introl (In_scr_tailA _ _ Hbo))) HbA NE) as [D|D]; lia. }
    assert (OHI : forall a, outp <= a < outp + ocap -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= a).
    { intros a Ha. destruct (OUTB a Ha) as (bo & Hbo & Hro).
      pose proof (BB bo (in_or_app _ _ _ (or_introl (In_scr_tailA _ _ Hbo)))) as (B0 & _ & _). lia. }
    assert (FHI : forall a, hpp <> 0 -> A_infwStmt.hfpA HA (is_head st) hd' a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= a).
    { intros a HN Hf. destruct (proj2 (HFP HN a Hf)) as (bh & Hbh & Hrh).
      pose proof (BB bh (PAI bh Hbh)) as (B0 & _ & _). lia. }
    (* where the slot's footprint X lies *)
    assert (XW : forall a, A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
                 (ab3_addr bi <= a < ab3_addr bi + ab3_size bi)
                 \/ exists b' blk', In b' (inf_blksA st) /\ bmapA (d_blocks d) LBL b' = Some blk' /\ In blk' LBL
                                    /\ ab3_addr blk' <= a < ab3_addr blk' + ab3_size blk').
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - left. unfold fp_strmA in Hs. lia.
      - right. exists b', blk'. split; [exact Hb'|]. split; [exact E'|]. split; [exact (LBLI _ _ E')| exact Hr']. }
    assert (NXA : forall b a, In b LA -> b <> bi -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  ~ A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a).
    { intros b a Hb NE Ha Xa. destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL & Hr)].
      - destruct (DJ b bi (in_or_app _ _ _ (or_introl Hb)) (PAI bi Hbi) NE) as [D|D]; lia.
      - destruct (DJ b blk' (in_or_app _ _ _ (or_introl Hb)) (in_or_app _ _ _ (or_intror IL)) (LALBL b blk' Hb IL)) as [D|D];
          lia. }
    (* the statics and ihdr: client image, below the heap *)
    assert (KST : forall a, 0 <= a < 2^64 -> statics_rngA a \/ ihdr_rangeA a ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha0 Ha. pose proof ACI_DSLC as (iv & IN & IL & IH). unfold A_DSLC_LO, A_DSLC_HI in IL, IH.
      assert (R : AddrAU.d_dsl_alloc_armed <= a < (AddrAU.d_sc_win + 0x8)) by (unfold statics_rngA, ihdr_rangeA in Ha; lia).
      apply ZP; [exact Ha0| right; left; exists iv; split; [exact IN| lia]|].
      intros XA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BI0, OHI, FHI.
      destruct (XSPL a XA) as [Xa|[Oa|[(HN & Hf)|Ya]]].
      - destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL' & Hr)]; [lia|].
        pose proof (BB blk' (in_or_app _ _ _ (or_intror IL'))) as (B0 & _ & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia.
      - pose proof (OHI a Oa). lia.
      - pose proof (FHI a HN Hf). lia.
      - exact (YNS a Ha Ya). }
    (* a block's shadow: pinned by the heap before and after *)
    assert (KBS : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP
                  (INB _ Hb) HP' (INC _ (INB _ Hb)) Ha) as [E W].
      split; [exact E| intros _; exact W]. }
    (* a client block of the list *)
    assert (CLB : forall b a, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a).
    { intros [[p A] n] a Hb Ha. right; right; left. exists (to_ablock (p, A, n)). split; [exact (INB _ Hb)|].
      unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha. cbn. lia. }
    (* a payload-arena block other than bi, or an LBL block outside the slot's: none of the record's ranges there
       unless in the footprint (the apartness facts below take it from there) *)
    intros a Ha0 [HST|[(HT & HO)|(j & Hj & NEj & HS)]].
    - exact (KST a Ha0 (or_introl HST)).
    - destruct (ZtRepLawsA.trepA_fp m (d_t d) LA HA a TR HT) as [Hi|(b & Hb & Hr)]; [exact (KST a Ha0 (or_intror Hi))|].
      assert (HbL : In b LA) by (apply In_lib_arenaA; exact Hb).
      apply ZP; [exact Ha0| exact (CLB b a (in_or_app _ _ _ (or_introl HbL)) Hr)|].
      intros XA. destruct (XSPL a XA) as [Xa|[Oa|[(HN & Hf)|Ya]]].
      + destruct (XW a Xa) as [_|(b' & blk' & Hb' & E' & IL & Hr')].
        * destruct Xa as [Hs|(b' & blk' & Hb' & E' & Hr')].
          -- apply (SAP i a HI); [rewrite EI; reflexivity| rewrite EPV; exact Hs| exact HT].
          -- destruct (DJ b blk' (in_or_app _ _ _ (or_introl HbL)) (LBI _ _ E') (LALBL b blk' HbL (LBLI _ _ E'))) as [D|D];
               lia.
        * destruct (DJ b blk' (in_or_app _ _ _ (or_introl HbL)) (in_or_app _ _ _ (or_intror IL)) (LALBL b blk' HbL IL))
            as [D|D]; lia.
      + exact (OSC a b Oa (or_introl Hb) Hr).
      + destruct Hf as (r & Hr' & Hx). assert (NZ : is_head st <> 0) by (intros E; exact (HN (HPZ E))).
        exact (HO NZ r Hr' Hx).
      + exact (YNB a b (in_or_app _ _ _ (or_introl HbL)) Hr Ya).
    - (* another slot's footprint *)
      assert (OCCj : h_p (nth j (d_h d) h_empty) <> None).
      { intros E. unfold slot_fpA in HS. rewrite E in HS. exact HS. }
      pose proof (SWA i j HI Hj (not_eq_sym NEj) OCCi OCCj) as NPV. rewrite EPV in NPV.
      pose proof (SLOTS j Hj) as SRj. unfold slot_repA in SRj. destruct SRj as (_ & _ & SRj). unfold slot_fpA in HS.
      assert (PBJ : forall bj, In bj (A_hsiteS.pay_arenaA LA) -> nth j ps 0 = ab3_addr bj + 16 -> bj <> bi).
      { intros bj Hbj Ej ->. apply NPV. rewrite Ej, Epi. reflexivity. }
      assert (SBJ : forall bj blkj a1, In bj (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                    bmapA (d_blocks d) LBL bj = Some blkj -> ab3_addr blkj <= a1 < ab3_addr blkj + ab3_size blkj ->
                    ~ A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a1).
      { intros bj blkj a1 Hbj Ej Ha Xa. pose proof (LBLI _ _ Ej) as ILj.
        destruct (XW a1 Xa) as [Hr|(b' & blk' & Hb' & E' & IL & Hr')].
        - destruct (DJ bi blkj (PAI bi Hbi) (in_or_app _ _ _ (or_intror ILj)) (LALBL bi blkj (PAL bi Hbi) ILj)) as [D|D];
            lia.
        - destruct (ablk3_eq_dec blk' blkj) as [->|NE].
          + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.bmapA_injA _ _ _ _ _ NDLBL E' Ej) as ->.
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.slots_disjointA (d_h d) i j bj NDS (not_eq_sym NEj)
                     ltac:(rewrite HL16; exact HI) ltac:(rewrite HL16; exact Hj)); [rewrite EI; exact Hb'| exact Hbj].
          + destruct (DJ blk' blkj (in_or_app _ _ _ (or_intror IL)) (in_or_app _ _ _ (or_intror ILj)) NE) as [D|D]; lia. }
      (* an LBL block holds none of the record's ranges (those lie in payload-arena blocks) *)
      assert (SBF : forall blkj a1, In blkj LBL -> ab3_addr blkj <= a1 < ab3_addr blkj + ab3_size blkj ->
                    hpp <> 0 -> ~ A_infwStmt.hfpA HA (is_head st) hd' a1).
      { intros blkj a1 ILj Ha HN Hf. destruct (proj2 (HFP HN a1 Hf)) as (bh & Hbh & Hrh).
        destruct (DJ bh blkj (PAI bh Hbh) (in_or_app _ _ _ (or_intror ILj)) (LALBL bh blkj (PAL bh Hbh) ILj)) as [D|D];
          lia. }
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|zj dsj|zj stj]|] eqn:EJ; try contradiction.
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
        intros XA. destruct (XSPL a XA) as [Xa|[Oa|[(HN & Hf)|Ya]]].
        * exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia) Xa).
        * exact (OSC a bj Oa (or_introl (LibRepAP.pay_arenaA_sub _ _ Hbj)) ltac:(lia)).
        * exact (BTA j a bs Hj (or_introl EJ) HS (proj1 (HFP HN a Hf))).
        * exact (YNB a bj (PAI bj Hbj) ltac:(lia) Ya).
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
        intros XA. destruct (XSPL a XA) as [Xa|[Oa|[(HN & Hf)|Ya]]].
        * exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia) Xa).
        * exact (OSC a bj Oa (or_introl (LibRepAP.pay_arenaA_sub _ _ Hbj)) ltac:(lia)).
        * exact (BTA j a bs Hj (or_intror EJ) HS (proj1 (HFP HN a Hf))).
        * exact (YNB a bj (PAI bj Hbj) ltac:(lia) Ya).
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
          intros XA. destruct (XSPL a XA) as [Xa|[Oa|[(HN & Hf)|Ya]]].
          -- exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia) Xa).
          -- exact (OSC a bj Oa (or_introl (LibRepAP.pay_arenaA_sub _ _ Hbj)) ltac:(lia)).
          -- exact (SAP j a Hj ltac:(rewrite EJ; reflexivity) ltac:(unfold fp_strmA; lia) (proj1 (HFP HN a Hf))).
          -- exact (YNB a bj (PAI bj Hbj) ltac:(lia) Ya).
        * apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')|].
          intros XA. destruct (XSPL a XA) as [Xa|[Oa|[(HN & Hf)|Ya]]].
          -- exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr' Xa).
          -- exact (OSC a blk' Oa (or_intror (LBLI _ _ E')) Hr').
          -- exact (SBF blk' a (LBLI _ _ E') Hr' HN Hf).
          -- exact (YNB a blk' (LBI _ _ E') Hr' Ya).
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') Hr').
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
          intros XA. destruct (XSPL a XA) as [Xa|[Oa|[(HN & Hf)|Ya]]].
          -- exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia) Xa).
          -- exact (OSC a bj Oa (or_introl (LibRepAP.pay_arenaA_sub _ _ Hbj)) ltac:(lia)).
          -- exact (SAP j a Hj ltac:(rewrite EJ; reflexivity) ltac:(unfold fp_strmA; lia) (proj1 (HFP HN a Hf))).
          -- exact (YNB a bj (PAI bj Hbj) ltac:(lia) Ya).
        * apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')|].
          intros XA. destruct (XSPL a XA) as [Xa|[Oa|[(HN & Hf)|Ya]]].
          -- exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr' Xa).
          -- exact (OSC a blk' Oa (or_intror (LBLI _ _ E')) Hr').
          -- exact (SBF blk' a (LBLI _ _ E') Hr' HN Hf).
          -- exact (YNB a blk' (LBI _ _ E') Hr' Ya).
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') Hr').
  Qed.

  (** (P):        's A_refileIPS r1 statement, at the concrete tables *)
  Theorem refile_infPA : A_refileIPS.refile_infPA_stmt srep_defA srep_infA ZtRepA.trepA ZtRepA.tfpA hp AI glob_shzA.
  Proof.
    unfold A_refileIPS.refile_infPA_stmt.
    intros F RNG RNG' d d' s s' m m' c LA LBL NL errv HA slot z z' st st' hd hd' hn pv sp outp ocap hpp nb
           AOK MO LX DI SLT NTH PWS OUTP OUTR OC HAT EHD SPL SPS FPLE ZP ED' ALN ROOM FRESH NDnb LREL OUTW
           HP' SOE AEF' MI' RT' ST' SR' PERM' ECAR EHS HDR.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (i := N.to_nat slot).
    assert (HI : (i < 16)%nat) by (unfold i; lia).
    assert (NTHi : nth i (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |})
      by (unfold i; rewrite <- nthN_nth; exact NTH).
    assert (PWi : nth i (pws c) 0 = pv) by (unfold i; rewrite <- nthN_nth; exact PWS).
    assert (EI : h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st)) by (rewrite NTHi; reflexivity).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. rewrite NTHi in SRi. cbn [h_kind h_p h_n kind_ofA] in SRi.
    destruct SRi as (_ & HPV & ILA & _).
    (* ---- the slot's header: a view (HEAD_ROLES), fitting its caps (INF_HEAD_FIT), represented in the table ---- *)
    assert (INd : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite HL16; exact HI).
    pose proof ZTI as (_ & IBK & _ & _ & _ & IFT & _ & (_ & RI) & _).
    assert (HV : is_head st <> 0 -> In (is_head st) (map fst (zt_ibufs (d_t d)))).
    { intros NZ. destruct (RI _ z st INd EI) as [E|E]; [exfalso; exact (NZ E)| exact E]. }
    assert (HIN : is_head st <> 0 -> In (is_head st) (map fst (zt_heads (d_t d))))
      by (intros NZ; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.zi_view_headA _ IBK _ (HV NZ))).
    assert (FIT : is_head st <> 0 -> ZiHdKept.hfit hd) by (intros NZ; rewrite EHD; exact (IFT _ z st INd EI NZ)).
    assert (INH : is_head st <> 0 -> In (is_head st, hd) (zt_heads (d_t d))).
    { intros NZ. destruct (ZtLawsPfA.hd_splitA (zt_heads (d_t d)) (is_head st) hd (HIN NZ)) as (pre & g0 & post & EH & _ & EL & _).
      rewrite EHD, EL, EH. apply in_or_app; right; left; reflexivity. }
    assert (HR0 : is_head st <> 0 -> ZtRepA.head_repA m LA HA (is_head st, hd)).
    { intros NZ. pose proof TR as (_ & _ & HRs & _). exact (proj1 (Forall_forall _ _) HRs _ (INH NZ)). }
    assert (HPZ : is_head st = 0 -> hpp = 0).
    { intros E. unfold A_infwStmt.head_atA in HAT. rewrite E in HAT. exact HAT. }
    assert (HPN : is_head st <> 0 -> hpp <> 0).
    { intros NZ. destruct (HR0 NZ) as (_ & (s0 & Hs0 & _ & (Spos & _)) & _).
      assert (HAT' : HA (is_head st) = Some hpp).
      { unfold A_infwStmt.head_atA in HAT. rewrite (proj2 (Z.eqb_neq _ _) NZ) in HAT. exact HAT. }
      rewrite Hs0 in HAT'. injection HAT' as E. lia. }
    assert (HD : is_head st <> 0 -> In (is_head st) (map fst (zt_ibufs (d_t d))) /\ ZiHdKept.hfit hd'
                 /\ ZtSyncA.bufs_keptA (hd_lookup (zt_heads (d_t d)) (is_head st)) hd'
                 /\ ZtRepA.head_repA m' LA HA (is_head st, hd')).
    { intros NZ. destruct (HDR (HPN NZ)) as (HRP & BK).
      split; [exact (HV NZ)|]. split; [exact (LuSyncA.hfit_bufs_keptA hd hd' (FIT NZ) BK)|].
      split; [rewrite <- EHD; exact BK|]. exact (head_repA_of_hrepA m m' LA HA (is_head st) hd hd' (HR0 NZ) BK HRP). }
    (* the record's new ranges: inside its old ones, so in the footprint, in payload-arena blocks past their headers *)
    assert (HFP : hpp <> 0 -> forall a, A_infwStmt.hfpA HA (is_head st) hd' a ->
                  ZtRepA.tfpA (d_t d) LA HA a
                  /\ exists b, In b (A_hsiteS.pay_arenaA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b).
    { intros HN a (r & Hr & Hx).
      assert (NZ : is_head st <> 0) by (intros E; exact (HN (HPZ E))).
      destruct (HDR HN) as (_ & BK).
      assert (Hr0 : In r (ZtRepA.head_rangesA HA (is_head st, hd)))
        by exact (ZtLawsPfA.sublA_incl _ _ r (ZtSyncPfA.head_ranges_keptSA HA (is_head st) hd hd' BK) Hr).
      split.
      - apply (ZtRepLawsA.tfpA_of_range (d_t d) LA HA r a); [| exact Hx].
        exact (ZtRepLawsA.head_rangeA_in (d_t d) LA HA _ r (INH NZ) Hr0).
      - exact (head_rangeA_pay16 m LA HA _ r a (HR0 NZ) Hr0 Hx). }
    hide_propP.
    (* ---- the output run: sc_out's payload ---- *)
    pose proof SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _ & SC2 & _).
    assert (TL3 : scr_tailA LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)])
      by (rewrite ELA; apply A_pendGLA.scr3_tailA).
    assert (INO : In (p2, A2, 16400) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact INO)) as (BKO & _ & BOT).
    unfold ab3_addr, ab3_size in BOT. cbn [fst snd] in BOT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ab3_addr, ab3_size in BKO. cbn [fst snd] in BKO.
    assert (EO : outp = A2 + 16).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_C8_eqHA m _ _ _ OUTP SC2) as E.
      apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E.
      change (bv_modulus 64) with (2 ^ 64) in E. rewrite !Z.mod_small in E by lia. exact E. }
    assert (OUTB : forall a, outp <= a < outp + ocap ->
                   exists bo, In bo (scr_tailA LA) /\ ab3_addr bo <= a < ab3_addr bo + ab3_size bo).
    { intros a Ha. exists (p2, A2, 16400). split; [exact INO| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
    (* ---- what the call keeps of the library ---- *)
    assert (INC : incl (LBa F LA LBL) (LBa F LA (NL ++ LBL))).
    { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [| apply in_or_app; right; exact Hb].
      apply in_or_app; left. apply in_map_iff in Hb. destruct Hb as (x & <- & Hx). apply in_map.
      apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [apply in_or_app; left; exact Hx|].
      apply in_or_app; right. apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [apply in_or_app; left; exact Hx|].
      apply in_or_app; right. apply in_or_app; right. exact Hx. }
    pose proof (refile_agreeIPA F RNG s LA LBL sp m m' d (pws c) HA (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) i pv
                  z st hd' outp ocap hpp AOK HP SPL ZP HP' INC LX NDB HI EI PWi OUTB HFP HPZ) as AG.
    (* ---- the library at the new entry, the record written back, over the grown table ---- *)
    set (eN := {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn |}).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (di_ids _ DI) as (Fa & _). rewrite Forall_forall in Fa.
      pose proof (Fa x Hx) as Fx. pose proof (FRESH b Hb) as Fb. subst b. lia. }
    pose proof (ihdr_apart_of_heapA _ _ _ F LA LBL m HP) as IAP.
    assert (LX' : LIBX m' (sd_blocks (sd_h (sd_t d (LuSyncA.hput_tA (d_t d) (is_head st) hd')) (set_nth i (d_h d) eN))
                                     (nb ++ d_blocks d)) (set_nth i (pws c) pv) LA (NL ++ LBL) HA).
    { apply (LuSyncA.lu_replace_hdA srep_defA srep_infA REPL m m' d (pws c) LA LBL HA i eN pv nb NL (is_head st) hd'
               LX HI IAP HD LREL FRS).
      - rewrite EI. unfold eN. cbn [h_p obj_blksA]. exact PERM'.
      - exact AG.
      - unfold slot_repA, eN. cbn [h_kind h_p h_n kind_ofA]. split; [reflexivity|].
        split; [rewrite <- PWi; exact HPV|]. split; [rewrite <- PWi; exact ILA| exact SR'].
      - intros _ a FS TF. apply (SAP i a HI); [rewrite EI; reflexivity| rewrite PWi; exact FS| exact TF].
      - intros _ j Hj NE Oj. rewrite <- PWi. apply (SWA j i Hj HI NE Oj). rewrite EI. discriminate.
      - unfold zt_slot_okA, eN. cbn [h_p]. split; [| exact ECAR]. rewrite EHS.
        destruct (Z.eq_dec (is_head st) 0) as [E0|NZ]; [left; exact E0| right].
        unfold LuSyncA.hput_tA. rewrite (proj2 (Z.eqb_neq _ _) NZ).
        unfold ZtSyncA.put_syncA. cbn [zt_set_ibufs zt_set_heads zt_ibufs zt_heads].
        split; [apply LibRepZiA.zi_ib_update_keys_in; exact (HV NZ)|].
        rewrite ZtLawsPfA.hd_lookup_update_sameA. exact (proj1 (proj2 (HD NZ))).
      - unfold bytes_tfp_newA, eN. cbn [h_p]. exact I. }
    assert (EPS : set_nth i (pws c) pv = pws c).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA. rewrite <- PWi.
      apply nth_error_nth'. rewrite PL16. exact HI. }
    rewrite EPS in LX'.
    set (dV := A_refileIS.refile_iA (A_refileIPS.hput_syncA d' (is_head st) hd') slot z' st' hn).
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      pose proof (HW _ INd) as X. rewrite NTHi in X. unfold h_wf in X. cbn in X. tauto. }
    set (dS := A_refileIS.refile_iA (sd_t d (LuSyncA.hput_tA (d_t d) (is_head st) hd')) slot z' st' hn).
    assert (ECOMM : dV = sd_alloc_n (sd_blocks dS (nb ++ d_blocks d)) (d_alloc_n d'))
      by exact (hput_commA d d' (is_head st) hd' slot z' st' hn nb ED').
    assert (LXV : LIBX m' dV (pws c) LA (NL ++ LBL) HA).
    { rewrite ECOMM.
      destruct (hput_lrxA d (LuSyncA.hput_tA (d_t d) (is_head st) hd') slot z' st' hn (nb ++ d_blocks d) (d_alloc_n d'))
        as (L1 & L2 & L3).
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA ZtRepA.trepA ZtRepA.tfpA
               _ _ _ _ _ _ _ LX' L1 L2 L3). }
    assert (DIVS : dinv dS).
    { unfold dS, A_refileIS.refile_iA.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv;
        [exact (dinv_sd_tA d _ DI)| reflexivity| unfold K_INF; lia| exact HNR]. }
    assert (RELS : vm_rel hp (ac_pay F) (ac_cfg F) dS c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18
                         & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold dS, A_refileIS.refile_iA. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. fold i.
      assert (LC : length (mv_h c) = 16%nat) by (rewrite <- (hs_rel_length _ _ _ HSR); exact (vw_h_len _ WF)).
      assert (HR0' : h_rel hp (nth i (d_h d) h_empty) (nth i (mv_h c) hzero)) by (apply hs_rel_nth; [exact HSR| lia]).
      destruct (nth i (mv_h c) hzero) as [[k p] n] eqn:EC.
      rewrite NTHi in HR0'. cbn in HR0'. destruct HR0' as (Ek & Hp & Pr & En).
      rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA (mv_h c) i (k, p, n))
        by (rewrite <- EC; apply nth_error_nth'; lia).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.hs_rel_putA; [exact HSR| lia|].
      cbn. split; [exact Ek|]. split; [exact (HPI _ _ _ _ _ Hp)|]. split; [lia| exact En]. }
    assert (DIV : dinv dV).
    { pose proof (vw_alloc_n _ WF) as AN. rewrite ECOMM. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.dinv_allocGA;
        [exact DIVS| lia|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.ids_ok_growGA; [exact (di_ids _ DI)| exact FRESH| exact NDnb| lia]. }
    assert (RELV : vm_rel hp (ac_pay F) (ac_cfg F) dV c)
      by (rewrite ECOMM; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.vm_rel_sd_allocGA;
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.vm_rel_sd_blocksGA; exact RELS).
    (* ---- where the call's write set lies ---- *)
    destruct ILA as (bi & Hbi & Epi & Hni). rewrite PWi in Epi.
    set (X := A_infwStmt.infXA (bmapA (d_blocks d) LBL) HA pv st outp ocap hpp hd').
    assert (XOK : A_pendGOA.call_X_okOA LA LBL outp ocap X).
    { intros a XA. unfold X, A_infwStmt.infXA in XA.
      destruct XA as [Hs|[(b' & blk' & Hb' & E' & Hr')|[Ho|[(HN & Hf)|Hh]]]].
      - right; left. exists bi. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - right; right; right. exists blk'. split; [| exact Hr'].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'.
      - left. exact Ho.
      - right; left. destruct (proj2 (HFP HN a Hf)) as (bh & Hbh & Hrh). exists bh.
        split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact Hbh| exact Hrh].
      - right; right; left; exact Hh. }
    (* the write set less the hook's counters, in blocks of LA ++ LBL (for presFA) *)
    set (X0 := fun a => A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a \/ (outp <= a < outp + ocap)
                        \/ (hpp <> 0 /\ A_infwStmt.hfpA HA (is_head st) hd' a)).
    assert (ZP0 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
              ~ (X0 a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
              m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha0 HC NX. apply ZP; [exact Ha0| exact HC|]. intros XA. apply NX. unfold X0.
      destruct XA as [H|[H|[H|[H|H]]]];
        [left; left; left; exact H| left; left; right; exact H| left; right; left; exact H| left; right; right; exact H
        | right; exact H]. }
    assert (XIN : forall a, X0 a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { intros a XA. unfold X0 in XA. destruct XA as [[Hs|(b' & blk' & Hb' & E' & Hr')]|[Ho|(HN & Hf)]].
      - exists bi. split; [apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.pay_arena_InA; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - exists blk'. split; [| exact Hr']. apply in_or_app; right.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'.
      - destruct (OUTB a Ho) as (bo & Hbo & Hro). exists bo. split; [apply in_or_app; left; apply In_scr_tailA; exact Hbo| exact Hro].
      - destruct (proj2 (HFP HN a Hf)) as (bh & Hbh & Hrh). exists bh.
        split; [apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.pay_arena_InA; exact Hbh| lia]. }
    (* ---- the opened invariant after the call (A_pendGOA.minvc_close_call_outA: the list grows by NL) ---- *)
    destruct (refile_hput_fieldsA d' (is_head st) hd' slot z' st' hn) as (FS1 & FS2 & FS3 & FS4 & FS5 & FS6).
    destruct (grant_fieldsA d d' nb ED') as (GF1 & GF2 & GF3 & GF4).
    destruct (hput_flagsA (d_t d') (is_head st) hd') as (GL1 & GL2 & GL3 & GL4).
    assert (MOV : MemInvAo LIBR hp AI glob_shzA F RNG' dV s' m' c LA (NL ++ LBL) errv).
    { eapply (A_pendGOA.minvc_close_call_outA_fpk LIBR hp AI glob_shzA GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG LIBR F RNG RNG' d dV s s' m m' c LA LBL NL errv sp X outp ocap).
      - exact AOK.
      - exact MO.
      - exact SPL.
      - exact SPS.
      - exact FPLE.
      - exact ZP.
      - exact XOK.
      - exact OUTP.
      - exact OUTR.
      - exact OC.
      - exact OUTW.
      - exact HP'.
      - exact SOE.
      - exact (aef_cells_extA _ _ _ dV d' FS1 FS2 FS3 AEF').
      - exact MI'.
      - exact RT'.
      - exact ST'.
      - exact RELV.
      - exact (di_wf _ DIV).
      - exact (eq_trans FS4 GF1).
      - exact (eq_trans (f_equal zt_in_ok FS6) (eq_trans GL1 (f_equal zt_in_ok GF4))).
      - exact (eq_trans (f_equal zt_out_ok FS6) (eq_trans GL2 (f_equal zt_out_ok GF4))).
      - exact (eq_trans (f_equal zt_dict_ok FS6) (eq_trans GL3 (f_equal zt_dict_ok GF4))).
      - exact (eq_trans (f_equal zt_win_ok FS6) (eq_trans GL4 (f_equal zt_win_ok GF4))).
      - exact (eq_trans FS5 GF2).
      - exact (eq_trans FS3 GF3).
      - exists HA. exact LXV. }
    split; [exact MOV|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.presFA_refileIGA AI F RNG s LA LBL (NL ++ LBL) sp m m'
                     (ac_L F) RNG' (psa_m s') X0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.yok_hookA AOK HP SPL SPS ZP0 HP' XIN)|].
    split; [exact DIV| exact LXV].
  Qed.
End RefileIP.
