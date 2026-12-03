(*                      (api r2         , ASan pin         , lps         ; claim            ,                  ):
   the want_def site instance of the r2 ASan image, from         D17b/DUA/Sp (       /        ), relabelled by
             's               +              (my                    ). r2's want_def has the 11-15 layout (every call,
   return address and join at the same offset;           dis/asan_want_def.dis). Changes: imports re-pointed to their
   r2 homes; the relabel's misses named as every r2 ASan text names them. The         header follows. *)
(*        (                ),            (G2 ORIG_S, the want_def site's proof over the contract set, r5): EDITION s7-r2 over           the intros of want_def_siteA gain ONE name (OSL: the statement's out-slot premise sp + |flo| + 8 <= ac_sp F - 32, new in the set's A_wdsiteS), and the one call of HPUTL gains ONE bullet (the set's A_hputLS premise sp <= ac_sp F - 32, here from OSL), and the two footprint goals of the out slot (rng RNGH hn 8 and its shadow byte) read OSL too (the set's actx_siteA holds ac_sp F - 32 <= al_top since r4): nothing else. UNREAD. Nothing is called proved. *)
(* reloc14 678e8c1ab93f95caa65678b0aee20e94 *)
(*         (           the want_def site, WD_TAIL;           ): the proof of A_wdsiteS.want_def_siteA_stmt (r2) at
   the library representation LibRepA.librepA, the instance the arms run at. It replays pc-inflate's A_wisiteA
   (want_inf's, its twin) line for line where the two functions agree. want_def's walk is A_wdsegA, packaged at the
   stack level in A_wdwalkA. Its calls:
   - dsl_hget: A_hgetA.dsl_hget_specA (machine), against the model's hget by ArmKitM1A.hget_sim;
   - dsl_zalloc(V, 112): A_sitesA.zalloc_siteA;
   - deflateInit2_: A_d2wStmt.deflateInit2_stmtA r1 (Section hypothesis D2W, the form (i) whole call), the invariant
     re-closed at the call by        's A_pendGA.minvc_close_callA_fpk and after it by A_pendCloseA (plain_closeA on a
     failed create, pend_closeA on a good one);
   - dsl_note: A_nsiteS.note_siteA_stmt (NOTE_L,       's) at librepA on a failed create, and the OPENED
     A_nsiteSo.note_siteAo_stmt (NOTE_PO) at A_hputLS.librepPendA on a good one, so that dsl_hput runs at the arena list
     the callers' writability is stated over;
   - dsl_hput of the new stream: A_hputLS.hput_siteLA_stmt (HPUTL, pc-inflate's), the pending representation
     introduced by A_hputLS.PEND_INTRO_A; then the store of n to *hn (wd_put0A / wd_putNA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Strings.String.
Import (notations) Stdlib.Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_hsiteA A_hgetA A_ksiteA ArmKitM1A A_nsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A_wdsegA A_wdwalkA A_hputLS A_pendGA LibRepAP A_pendCloseA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKit25A ArmKitM2A ArmFrameA A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require U_zlinesD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require P_fr_note.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*           speed (    ): lia without the context's top-level disjunctions (the separations and the block / window
   alternatives the theorem keeps), so it does not split cases it does not need; the goal is unchanged *)
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
(* the trimmed attempt alone (for dispatch lists, where a failure must be cheap) *)
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
(* the same, keeping the one disjunction [K] the goal needs *)
Local Ltac lia_nd10 K := repeat match goal with H : _ \/ _ |- _ => tryif constr_eq H K then fail else clear H end; lia.
Local Ltac lia_nd1 K := first [ lia_nd10 K | lia ].
(* keeping the two disjunctions [K1] [K2] (a block's two separations), plain lia second *)
Local Ltac lia_nd20 K1 K2 := repeat match goal with H : _ \/ _ |- _ =>
  tryif first [ constr_eq H K1 | constr_eq H K2 ] then fail else clear H end; lia.
Local Ltac lia_nd2 K1 K2 := first [ lia_nd20 K1 K2 | lia ].
(* a cell list's size by vm_compute before cbn (cbn counts it in unary); the old route second *)
Local Ltac szlia :=
  first [ (lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
             let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end;
           cbn; lia)
        | (cbn; lia) ].

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(** an order fact between literals, without lia's scan of a large context *)
Ltac zcst := first [ apply Z.leb_le; reflexivity | apply Z.ltb_lt; reflexivity | split; zcst ].

(** a shadow fact of application memory rides through a write to the stack (above the shadow band) *)
Lemma wd_u8ro_shadow_keep : forall m m' lo hi P (bs : list byte),
  u8ro psegs m (shadow_of P) bs -> munch [(lo, hi)] m m' -> 0 <= P < 2 ^ 47 -> Z.of_nat (length bs) <= 2 ^ 45 ->
  140735332483072 <= lo -> u8ro psegs m' (shadow_of P) bs.   (*           (audit): ATOP's floor (ATOP_lo's bound), in decimal *)
Proof.
  intros m m' lo hi P bs H MU HP HL HLO. eapply u8ro_transport; [exact H| exact MU|]. cbn [disjoint_from]. split; [| exact I].
  left. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** one dsl_u8 read moves only the program counter: mfA 1 *)
Lemma wd_mfA_u8 : forall (d : DS), d_pc d <= d_fe d -> mfA 1 d (snd (u8DA d)).
Proof.
  intros d H. unfold u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a range ending on a granule boundary that the runtime accepts has a zero shadow *)
Lemma wd_shz_al_shz0 : forall m P len, 0 <= P -> 0 < len -> (P + len) mod 8 = 0 -> shz psegs m P len -> shz0 psegs m P len.
Proof.
  intros m P len H0 H1 H8 (r & LAST & U). unfold shz0.
  destruct LAST as [-> | (R1 & R2)]; [| exfalso; Z.div_mod_to_equations; lia].
  unfold shz_bytes in U. pose proof (nshz_pos P len H0 H1) as NP.
  replace (nshz P len) with (Nat.pred (nshz P len) + 1)%nat by lia.
  rewrite repeat_app. exact U.
Qed.

(** the number of shadow bytes of a range in application memory is small *)
Lemma wd_nshz_small : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 -> Z.of_nat (nshz P len) <= 2 ^ 45.
Proof.
  intros P len H0 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** a shadow fact rides through a write outside the shadow band (below it, or above its end) *)
Lemma wd_u8ro_shadow_keep2 : forall m m' lo hi P (bs : list byte),
  u8ro psegs m (shadow_of P) bs -> munch [(lo, hi)] m m' -> 0 <= P ->
  shadow_of P + Z.of_nat (length bs) <= SHB + 2 ^ 44 ->
  hi <= SHB \/ SHB + 2 ^ 44 <= lo -> u8ro psegs m' (shadow_of P) bs.
Proof.
  intros m m' lo hi P bs H MU HP HL HLO. eapply u8ro_transport; [exact H| exact MU|]. cbn [disjoint_from]. split; [| exact I].
  assert (SL : SHB <= shadow_of P)
    by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  lia.
Qed.

(** the shadow of an application range ends inside the shadow band *)
Lemma wd_shadow_end_band : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  shadow_of P + Z.of_nat (nshz P len) <= SHB + 2 ^ 44.
Proof.
  intros P len H0 H1 H2. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the create path's D-state bookkeeping after the call (pc-inflate's A_wisiteA helpers, renamed): the grant, the
    call's ticks, a tick and a print joined, dsl_hput's step *)
Lemma wd_mfA_zgrant : forall (d : DS) p t, d_pc d <= d_fe d ->
  mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma wd_mfA_alloc : forall j (d : DS) bl k, 0 <= j -> d_pc d <= d_fe d -> d_alloc_n d <= k <= d_alloc_n d + j ->
  mfA j d (sd_alloc_n (sd_blocks d bl) k).
Proof. intros j d bl k J H Hk. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Lemma wd_mfA_transW : forall k1 k2 (d d' d'' : DS), mfA k1 d d' -> mfA k2 d' d'' -> 0 <= k1 -> 0 <= k2 ->
  mfA (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' MA MB H1 H2.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

Lemma wd_mfA_join : forall k (d d' d'' : DS), mfA k d d' -> mfA k d' d'' -> d_alloc_n d'' = d_alloc_n d' ->
  d_out_bytes d' = d_out_bytes d -> mfA k d d''.
Proof.
  intros k d d' d'' MA MB EA EO.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

Lemma wd_mfA_of_mf : forall k (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf k d d' -> mfA k d d'.
Proof. intros k d d' M. destruct M. constructor; assumption. Qed.

Lemma wd_vm_wf_alloc : forall (d : DS) bl k, vm_wf d -> 0 <= k < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) k).
Proof. intros d bl k W Hk. destruct W. constructor; cbn; assumption. Qed.

Lemma wd_dinv_alloc : forall (d : DS) bl k, dinv d -> 0 <= k < 2^31 -> ids_ok bl k -> dinv (sd_alloc_n (sd_blocks d bl) k).
Proof.
  intros d bl k [W L Ar H0 BY ID] Hk IDS. constructor; cbn; try assumption. apply wd_vm_wf_alloc; assumption.
Qed.

Lemma wd_NoDup_app_disj : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|].
  inversion N1 as [|? ? NI N1']; subst. constructor.
  - intros Hin. apply in_app_or in Hin as [H|H]; [exact (NI H)| exact (D a (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros x Hx; apply D; right; exact Hx].
Qed.

(** the grants' ids join the table's: fresh, distinct, below the new tick count *)
Lemma wd_ids_ok_grow : forall (nb bl : list (N * (aptrA * Z))) n k, ids_ok bl n ->
  (forall b, In b (map fst nb) -> n <= Z.of_N b < k) -> List.NoDup (map fst nb) -> n <= k -> ids_ok (nb ++ bl) k.
Proof.
  intros nb bl n k [FB DB] NBI NBD Hk. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (NBI (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FB]. cbn. intros x Hx. lia.
  - rewrite map_app. apply wd_NoDup_app_disj; [exact NBD| exact DB|].
    intros x Hx Hy. pose proof (NBI x Hx) as H1. apply in_map_iff in Hy as (y & <- & Hy).
    rewrite Forall_forall in FB. pose proof (FB y Hy). lia.
Qed.

Lemma wd_mod64_mod32 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** dsl_hput's D-state step: its slot read, the victim's destructor (blocks only) and the new table *)
Lemma wd_mfA_hput : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8DA dA))) dk -> d_pc dA <= d_fe dA ->
  mfA 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  assert (M : mfA 0 dA (snd (u8DA dA))).
  { unfold u8DA. destruct (Z.leb_spec (d_fe dA) (d_pc dA)); cbn; constructor; cbn; try reflexivity; try lia;
      exists []; reflexivity. }
  replace 0 with (0 + 0) by reflexivity. eapply wd_mfA_transW; [exact M| | lia| lia].
  destruct M. rewrite E. unfold hclr. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a store window above [B] misses every range below it *)
Lemma wd_disjoint_from_above : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B ->
  disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

(**          's cells ride through stores above the image *)
Lemma wd_aef_cells_munch : forall W m m' (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegs m m' -> Forall (fun iv : Z * Z => AddrA.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (E1 & E2 & E3 & rest & RL & E4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rw_cells_transport; [exact E1| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E3| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact E4| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)].
  (*           speed: the long cell list's size by vm_compute, not by cbn's unary nat (the old route kept second) *)
  first [ (lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
             let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end;
           lia)
        | (cbn [cells_size csize Nat.add]; lia) ].
Qed.

(** want_def's note line (DU/Sp/A_wdtail.wd_line), its length and its bytes *)
Definition wd_lineW (lv wb ml st rc : Z) : list Z :=
  DslBytes.s "want_def lvl=" ++ DslBytes.sdecZ lv ++ DslBytes.s " wb=" ++ DslBytes.sdecZ wb
  ++ DslBytes.s " ml=" ++ DslBytes.sdecZ ml ++ DslBytes.s " st=" ++ DslBytes.sdecZ st
  ++ DslBytes.s " rc=" ++ DslBytes.sdecZ rc ++ nl.
Lemma wd_line_lenW : forall lv wb ml st rc, 1 <= zlength (wd_lineW lv wb ml st rc) <= 239.
Proof.
  intros a b c e f. unfold wd_lineW, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length a) as L1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length b) as L2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length c) as L3.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length e) as L4.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length f) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (DslBytes.sdecZ a). generalize dependent (DslBytes.sdecZ b).
  generalize dependent (DslBytes.sdecZ c). generalize dependent (DslBytes.sdecZ e).
  generalize dependent (DslBytes.sdecZ f). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma wd_line_bytesW : forall lv wb ml st rc, Forall (fun ch => 0 <= ch < 256) (wd_lineW lv wb ml st rc).
Proof.
  intros a b c e f. unfold wd_lineW, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Section WdsiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIBP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.librepPendA srep_defA srep_infA trepA tfpA).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** the runtime contract dsl_zalloc's zeroing runs *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the library's laws at librepA (LibRepInstA proves them for the concrete representations) *)
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** the representations' own laws (LibRepInstA.rep_lawsA_inst): the library before the new stream's grant is kept
      at one header map (LibRepAP's lrx_* laws), which PEND_INTRO_A needs (pc-inflate's A_wisiteA REPL) *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  (** the image ranges and globals' shadow (A_ksiteA's) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the calls' contracts *)
  Hypothesis D2W : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.deflateInit2_stmtA AI RESV.
  (** the library's deflate streams are ZdRepA's (A_d2wStmt's post names it; the arms' instance sets srep_defA to it,
      so an arm discharges this by the identity) *)
  Hypothesis SREP_D : forall m L HA pv z ds,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds -> srep_defA m L HA pv z ds.
  Hypothesis NOTE_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (** the note before dsl_hput: OPENED (      's A_nsiteSo, FIT       ), so dsl_hput runs at the arena list the
      callers' writability is stated over *)
  Hypothesis NOTE_PO : forall o pv n nb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteSo.note_siteAo_stmt (LIBP o pv n nb) hp AI glob_shzA.
  Hypothesis HPUTL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA
                       hp AI glob_shzA ZKD ZKI.
  Hypothesis PINTRO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Hypothesis PFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.PEND_FRAME_A srep_defA srep_infA trepA tfpA.
  Hypothesis PVM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.PEND_VM_A srep_defA srep_infA trepA tfpA.
  (** the zalloc hook's image cells are client ranges (A_hookStmt's premise; pc-inflate's A_wisiteA HOOK_CI) *)
  Hypothesis HOOK_CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the version string "1.3.1" deflateInit2_ checks: its first byte and its shadow byte (                  from the
      asan_globals rows through GlobShzA.glob_okA; pc-inflate's A_wisiteA VERS) *)
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** A_minvA.minvc_close_armA with the opened invariant's witnesses kept (as A_ksiteA.minvo_frameK), for a step that
      also moved V's cells and the D-state's read fields *)
  Lemma minvo_closeWD : forall F RNG (d d' : DS) s m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAo LIB hp AI glob_shzA F RNG d' s m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s m m' W S c c' LA LBL errv MO AOK MU WM WA SI MI' ST' SO' SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    pose proof (ll_frameA _ _ LAWS) as LR_FRAME. pose proof (ll_vmA _ _ LAWS) as LR_VM.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.arena_chain_frame_armA; try eassumption.
             intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.librep_frame_armA; try eassumption.
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d)
               by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.errno_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.rauxv_ok_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.shz0_V_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.glob_shz_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.vhull_okA_mono;
            [exact VH| exact WM| fprf]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** the opened invariant at another representation of the library, the rest kept *)
  Lemma wd_minvo_swap : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG d s m c LA LBL errv,
    MemInvAo L1 hp AI glob_shzA F RNG d s m c LA LBL errv -> L2 m d (pws c) LA LBL ->
    MemInvAo L2 hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros L1 L2 F RNG d s m c LA LBL errv (V & REL & WF & CH & SCR & HP & LR & REST) L2'.
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj L2' REST))))))).
  Qed.

  (** a block of the list around a new block is apart from it *)
  Lemma wd_blk_apart_in2 : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
    AHEAPa L RNG st (map to_ablock (lb ++ nb :: rest) ++ fk) m -> In b (lb ++ rest) ->
    ab3_addr b + ab3_size b <= ab3_addr nb \/ ab3_addr nb + ab3_size nb <= ab3_addr b.
  Proof.
    intros L RNG st m lb rest fk b nb HA Hb.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    rewrite map_app in ND. cbn [map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NI.
    assert (NE : to_ablock b <> to_ablock nb).
    { intros E. apply NI. apply in_app_or in Hb as [Hb|Hb].
      - apply in_or_app. left. rewrite <- E. apply in_map. exact Hb.
      - apply in_or_app. right. apply in_or_app. left. rewrite <- E. apply in_map. exact Hb. }
    assert (I1 : In (to_ablock b) (map to_ablock (lb ++ nb :: rest) ++ fk)).
    { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
        [left; exact Hb| right; right; exact Hb]. }
    assert (I2 : In (to_ablock nb) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE) as [D|D];
      destruct b as [[pb Ab] kb]; destruct nb as [[pn An] kn]; cbn in D; unfold ab3_addr, ab3_size; cbn [fst snd]; lia.
  Qed.

  (** the library at one header map through a store that misses its blocks, dsl.c's statics and their shadow *)
  Lemma wd_libx_munch : forall W m m' (d : DS) ps LA LBL HA,
    librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA -> munch W m m' -> wmono psegs m m' ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) -> outside W a) ->
    librepAx srep_defA srep_infA trepA tfpA m' d ps LA LBL HA.
  Proof.
    intros W m m' d ps LA LBL HA LX MU WM OUT.
    destruct REPL as (SDF & SIF & _ & _ & TRF & TFP & _).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_frame_genA
      with (Sx := fun a => A_DSLC_LO <= a < A_DSLC_HI) (m := m).
    all: first [ exact SDF | exact SIF | exact TRF | exact TFP | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.statics_rngA_dslc
               | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.ihdr_rangeA_dslc | exact LX | idtac ].
    intros a Ha HP. split; [apply MU; rewrite wa_unsigned by lia; exact (OUT a Ha HP)| apply WM].
  Qed.

  (** a block of the callers' list is apart from a block placed after it in the heap's list (NoDup) *)
  Lemma wd_blk_apart_new : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
    AHEAPa L RNG st (map to_ablock (lb ++ nb :: rest) ++ fk) m -> In b lb ->
    ab3_addr b + ab3_size b <= ab3_addr nb \/ ab3_addr nb + ab3_size nb <= ab3_addr b.
  Proof.
    intros L RNG st m lb rest fk b nb HA Hb.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    rewrite map_app in ND. cbn [map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NI.
    assert (NE : to_ablock b <> to_ablock nb).
    { intros E. apply NI. apply in_or_app. left. rewrite <- E. apply in_map. exact Hb. }
    assert (I1 : In (to_ablock b) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
    assert (I2 : In (to_ablock nb) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE) as [D|D];
      destruct b as [[pb Ab] kb]; destruct nb as [[pn An] kn]; cbn in D; unfold ab3_addr, ab3_size; cbn [fst snd]; lia.
  Qed.

  (** a munch above the image is apart from every range inside it *)
  Lemma wd_dj_img : forall (W : list (Z * Z)) A n, Forall (fun iv => AddrA.img_hi <= fst iv) W -> A + n <= AddrA.img_hi ->
    disjoint_from W A n.
  Proof.
    induction W as [|[l h] W IH]; intros A n FW H; cbn [disjoint_from]; [exact I|].
    inversion FW as [|? ? H1 H2]; subst. cbn in H1. split; [left; lia| apply IH; assumption].
  Qed.

  (** the runtime's image cells ride through writes above the image *)
  Lemma wd_rt_cells_keep : forall m m' W, munch W m m' -> wmono psegs m m' -> Forall (fun iv => AddrA.img_hi <= fst iv) W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'.
  Proof.
    intros m m' W MU WM FW.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT,
      shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
    intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
    refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
    all: first [ eapply rw_cells_transport; [eassumption| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]]
               | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.cell_munchA;
                   [exact MU| apply wd_dj_img; [exact FW| cbn; lia]| lia| cbn; lia| eassumption] ].
  Qed.

  (**          's statics ride through writes above the image *)
  Lemma wd_aef_keep : forall m m' W (dd : DS), munch W m m' -> wmono psegs m m' -> Forall (fun iv => AddrA.img_hi <= fst iv) W ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m dd -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' dd.
  Proof.
    intros m m' W dd MU WM FW (A1 & A2 & A3 & (rest & LR0 & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]].
    - exists rest. split; [exact LR0|].
      eapply rw_cells_transport; [exact A4| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]].
  Qed.

  (** the globals' shadow rides through writes outside the shadow of the image *)
  Lemma wd_glob_keep : forall m m' W, munch W m m' -> wmono psegs m m' ->
    Forall (fun iv => snd iv <= SHB \/ SHB + 2 ^ 44 <= fst iv) W -> glob_shzA m -> glob_shzA m'.
  Proof.
    intros m m' W MU WM FW G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
    assert (Ha : 0 <= a < AddrA.img_hi) by lia.
    assert (SB : SHB <= shadow_of a < SHB + 2 ^ 44).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split; [| intros X; apply WM; exact X]. apply MU.
    rewrite Mem.wa_unsigned by (unfold SHB in SB; lia).
    clear - FW SB. induction W as [|[l h] W IH]; cbn [outside]; [exact I|].
    inversion FW as [|? ? H1 H2]; subst. cbn in H1. split; [lia| apply IH; exact H2].
  Qed.

  (** an application range's zero shadow rides through writes outside the shadow band *)
  Lemma wd_shz0_keep : forall m m' W P n, munch W m m' ->
    Forall (fun iv => snd iv <= SHB \/ SHB + 2 ^ 44 <= fst iv) W -> 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
    shz0 psegs m P n -> shz0 psegs m' P n.
  Proof.
    intros m m' W P n MU FW H0 H1 H2 S. unfold shz0 in *. eapply u8ro_transport; [exact S| exact MU|].
    rewrite repeat_length.
    assert (SL : SHB <= shadow_of P)
      by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (wd_shadow_end_band P n H0 H1 H2) as SE.
    clear - FW SL SE. induction W as [|[l h] W IH]; cbn [disjoint_from]; [exact I|].
    inversion FW as [|? ? H1 H2]; subst. cbn in H1. split; [lia| apply IH; exact H2].
  Qed.

  (** mfA is monotone in its bound *)
  Lemma wd_mfA_mono : forall k k' (d d' : DS), mfA k d d' -> 0 <= k <= k' -> mfA k' d d'.
  Proof. intros k k' d d' [] K. constructor; first [assumption | lia]. Qed.

  (** mfA composes, the bounds adding *)
  Lemma wd_mfA_trans : forall k1 k2 (d1 d2 d3 : DS), mfA k1 d1 d2 -> mfA k2 d2 d3 -> mfA (k1 + k2) d1 d3.
  Proof.
    intros k1 k2 d1 d2 d3
      [p1 c1 o1 f1 r1 t1 sm1 bu1 st1 ok1 le1 sk1 sw1 lr1 ch1 nf1 fl1 ab1 sc1 an1 pc1 ob1 ow1 (n1 & E1) (a1 & G1) ac1]
      [p2 c2 o2 f2 r2 t2 sm2 bu2 st2 ok2 le2 sk2 sw2 lr2 ch2 nf2 fl2 ab2 sc2 an2 pc2 ob2 ow2 (n2 & E2) (a2 & G2) ac2].
    constructor; try congruence; try lia.
    - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
    - exists (a2 ++ a1). rewrite G2, G1, app_assoc. reflexivity.
  Qed.

  (** one dsl_u8 read moves only the program counter: mfA 0 *)
  Lemma wd_mfA_u8_0 : forall (d : DS), d_pc d <= d_fe d -> mfA 0 d (snd (u8DA d)).
  Proof.
    intros d H. unfold u8DA.
    destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
  Qed.

  (** the five choices of the create path against the walk's values (U's A_wantdef.choices5_sim) *)
  Lemma wd_choices5A : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d -> dinv d ->
    vm_rel hp PAY CFG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))))))) (A_wdwalkA.wdA_v5 c)
    /\ vm_wf (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ dinv (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ mfA 0 d (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA d (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ -1 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)) = A_wdwalkA.wdA_lv c (to_bytes (d_prog d))
    /\ ZArmsGen.wb_of (if ((8 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))) =? 8)
                            && negb (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))) =? 0)%N)%bool
                       then 9 else 8 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))
                      (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))) = A_wdwalkA.wdA_wb c (to_bytes (d_prog d))
    /\ 1 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))))) = A_wdwalkA.wdA_ml c (to_bytes (d_prog d))
    /\ Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))))))) = A_wdwalkA.wdA_st c (to_bytes (d_prog d)).
  Proof.
    intros PAY CFG d c REL WF DI.
    set (P := to_bytes (d_prog d)).
    assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> dinv dd -> d_prog dd = d_prog d ->
              (n =? 0)%N = false ->
              fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd) = (Z.to_N (u8_val cc P) mod n)%N
              /\ vm_rel hp PAY CFG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd)) (A_wdwalkA.vnx cc) /\ vm_wf (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd))
              /\ dinv (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd)) /\ mfA 0 dd (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA dd (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd))
              /\ d_prog (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd)) = d_prog d).
    { intros n dd cc R W D EP Hn. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.u8_simA hp PAY CFG dd cc R W) as (A & R1 & W1 & K1).
      pose proof (vw_cur _ W) as (_ & PCFE & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dinv_u8DA dd D) as D1. pose proof (wd_mfA_u8_0 dd PCFE) as M1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA. destruct (u8DA dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
      split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact D1|]. split; [exact M1|].
      split; [exact K1|]. destruct K1 as [X _]. congruence. }
    destruct (STEP 11%N d c REL WF DI eq_refl eq_refl) as (F1 & R1 & W1 & D1 & M1 & K1 & E1).
    destruct (STEP 8%N _ _ R1 W1 D1 E1 eq_refl) as (F2 & R2 & W2 & D2 & M2 & K2 & E2).
    destruct (STEP 3%N _ _ R2 W2 D2 E2 eq_refl) as (F3 & R3 & W3 & D3 & M3 & K3 & E3).
    destruct (STEP 9%N _ _ R3 W3 D3 E3 eq_refl) as (F4 & R4 & W4 & D4 & M4 & K4 & E4).
    destruct (STEP 5%N _ _ R4 W4 D4 E4 eq_refl) as (F5 & R5 & W5 & D5 & M5 & K5 & E5).
    rewrite F1, F2, F3, F4, F5.
    pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (A_wdwalkA.vnx c) P) as B2.
    pose proof (u8_val_range (A_wdwalkA.vnx (A_wdwalkA.vnx c)) P) as B3.
    pose proof (u8_val_range (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c))) P) as B4.
    pose proof (u8_val_range (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c)))) P) as B5.
    split; [exact R5|]. split; [exact W5|]. split; [exact D5|].
    split. { replace 0 with (0 + 0 + 0 + 0 + 0) by reflexivity.
             eapply wd_mfA_trans; [| exact M5]. eapply wd_mfA_trans; [| exact M4].
             eapply wd_mfA_trans; [| exact M3]. eapply wd_mfA_trans; [exact M1| exact M2]. }
    split. { destruct K1 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15).
             destruct K2 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
             destruct K3 as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15).
             destruct K4 as (J1 & J2 & J3 & J4 & J5 & J6 & J7 & J8 & J9 & J10 & J11 & J12 & J13 & J14 & J15).
             destruct K5 as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15).
             repeat split; congruence. }
    unfold A_wdwalkA.wdA_lv, A_wdwalkA.wdA_wb, A_wdwalkA.wdA_ml, A_wdwalkA.wdA_st, A_wdsegA.wbA.
    fold P.
    set (b1 := u8_val c P) in *. set (b2 := u8_val (A_wdwalkA.vnx c) P) in *.
    set (b3 := u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx c)) P) in *.
    set (b4 := u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c))) P) in *.
    set (b5 := u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c)))) P) in *.
    rewrite !N2Z.inj_mod, !Z2N.id by lia. cbn [Z.of_N Pos.of_succ_nat].
    pose proof (Z.mod_pos_bound b3 3 eq_refl) as M3'.
    split; [lia|].
    split.
    { unfold ZArmsGen.wb_of.
      replace (Z.to_N b3 mod 3)%N with (Z.to_N (b3 mod 3)) by (rewrite Z2N.inj_mod by lia; reflexivity).
      assert (WR3 : b3 mod 3 = 0 \/ b3 mod 3 = 1 \/ b3 mod 3 = 2) by lia.
      destruct WR3 as [W|[W|W]]; rewrite W; reflexivity. }
    split; lia.
  Qed.

  (** a zero shadow over one byte is its shadow byte *)
  Lemma wd_shz0_1 : forall m x, shz0 psegs m x 1 -> u8ro psegs m (Z.shiftr x 3 + SHB) [Z_to_bv 8 0].
  Proof.
    intros m x S. unfold shz0, nshz in S. replace (x + 1 - 1) with x in S by lia.
    rewrite Z.sub_diag in S. exact S.
  Qed.

  Lemma wd_okA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word),
    forall (AOK : actx_siteA F),
    forall (FP : fpA F RNG),
    forall (V : VAT psegs m (V_A F) c),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (ROOM : arm_room d),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1)),
    forall (KPg : d_prog d1 = d_prog d),
    forall (KCf : d_cfg d1 = d_cfg d),
    forall (KFe : d_fe d1 = d_fe d),
    forall (KH : d_h d1 = d_h d),
    forall (KT : d_t d1 = d_t d),
    forall (KAr : d_arena d1 = d_arena d),
    forall (KBl : d_blocks d1 = d_blocks d),
    forall (KSc : d_sched32 d1 = d_sched32 d),
    forall (KAn : d_alloc_n d1 = d_alloc_n d),
    forall (KOb : d_out_bytes d1 = d_out_bytes d),
    forall (KOw : d_out_written d1 = d_out_written d),
    forall (KDg : d_digest d1 = d_digest d),
    forall (KTe : d_terse d1 = d_terse d),
    forall (KLv : d_live d1 = d_live d),
    forall (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None),
    forall (VT : V_A F + 648 <= ATOP),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (ZV : zu64 (V_A F)),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ZH : zu64 hn),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + 648 <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + 648 <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (j2 : list byte),
    forall (s2 : PStateA),
    forall (RNG2 : footprint),
    forall (m3 : mem),
    forall (p : aptrA),
    forall (A : Z),
    forall (LIVE : d_live d1 + (16 + 112) <= 4194304),
    let c2 := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112) : vmc in
    let d2 := A_zallocA.zgrantA d1 p (16 + 112) : DS in
    let q := A + 16 : Z in
    forall (SOE3 : psa_so s2 = psa_so s),
    forall (PR03 : presFA AI F (winVA F) m m3),
    forall (d5 : DS),
    forall (R5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (A_wdwalkA.wdA_v5 c2)),
    forall (W5 : vm_wf d5),
    forall (D5 : dinv d5),
    forall (K5p : d_prog d5 = d_prog d2),
    forall (K5c : d_cfg d5 = d_cfg d2),
    forall (K5f : d_fe d5 = d_fe d2),
    forall (K5h : d_h d5 = d_h d2),
    forall (K5t : d_t d5 = d_t d2),
    forall (K5a : d_arena d5 = d_arena d2),
    forall (K5b : d_blocks d5 = d_blocks d2),
    forall (K5s : d_sched32 d5 = d_sched32 d2),
    forall (K5n : d_alloc_n d5 = d_alloc_n d2),
    forall (K5o : d_out_bytes d5 = d_out_bytes d2),
    forall (K5w : d_out_written d5 = d_out_written d2),
    forall (K5g : d_digest d5 = d_digest d2),
    forall (K5r : d_terse d5 = d_terse d2),
    forall (K5l : d_live d5 = d_live d2),
    forall (LV : Z),
    forall (ELV : -1 + Z.of_N (A_hsiteA.choiceDA 11 d2).1 = LV),
    forall (WB : Z),
    forall (ML : Z),
    forall (EML : 1 + Z.of_N (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).1 = ML),
    forall (ST : Z),
    forall (EST : Z.of_N (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).1 = ST),
    forall (BK : AddrA.img_hi <= A ∧ A + (16 + 112) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (16 + 112) <= ATOP),
    forall (BN0 : 0 <= 16 + 112),
    forall (BTOP : A + (16 + 112) <= ATOP),
    forall (B16 : A mod 16 = 0),
    forall (PLP2 : 0 < zlength (d_prog d2)),
    forall (VIMA3 : AddrA.img_hi <= V_A F),
    forall (PLP3 : 0 < mv_prog_len c2),
    forall (BUFAP : Ab + kb <= A ∨ A + (16 + 112) <= Ab),
    forall (VQ : V_A F + 648 <= A ∨ A + (16 + 112) <= V_A F),
    forall (QBAND : q + 88 <= SHB ∨ SHB + 2 ^ 44 <= q + 64),
    forall (m5 : mem),
    forall (RLV : -1 <= LV <= 9),
    forall (RWB : -16 <= WB <= 32),
    forall (RML : 1 <= ML <= 9),
    forall (RST : 0 <= ST <= 4),
    forall (AN5 : d_alloc_n d5 = d_alloc_n d),
    forall (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5)),
    forall (HAo : Z → option Z),
    forall (HL4 : (4 ≤ length LA)%nat),
    forall (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo),
    forall (TFP : TREP_FP_A trepA tfpA),
    forall (TRA : TREP_ARENA_A trepA tfpA),
    forall (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESP : bv_unsigned (wz (sp + -96)) = sp + -96),
    forall (ds : deflate_state),
    forall (zr : ZRet),
    forall (d6 : DS),
    forall (s3 : PStateA),
    forall (RNG3 : footprint),
    forall (FPLEI : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (u0 u1 u2 b7 u3 u4 u5 u6 : word),
    forall (FRI : bvmap 5 word),
    forall (fcI : bv 32),
    forall (mI : mem),
    forall (nb : list (N * (aptrA * Z))),
    forall (NL : list ablk3),
    forall (FRM0I : frm0 fcI),
    forall (EDI : d6 = sd_alloc_n (sd_blocks d5 (nb ++ d_blocks d5)) (d_alloc_n d6)),
    forall (DAN : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 5),
    forall (NBI : ∀ b : N, In b (map fst nb) → d_alloc_n d5 <= Z.of_N b < d_alloc_n d6),
    forall (NBD : List.NoDup (map fst nb)),
    forall (LBRI : lbl_relA nb NL),
    forall (HPI : AHEAPa (ac_L F) RNG3 (psa_m s3) (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ NL ++ LBL) ++ ac_fk F) mI),
    forall (SOI : psa_so s3 = psa_so s2),
    forall (AEFI : aef_cells psegs PAEF_BLOCK PAEF_EXT mI d6),
    forall (MII : mem_inv psegs mI),
    forall (RTI : RtCellsA.rt_cellsA mI),
    forall (STI : stk psegs mI (ac_lo F) (sp + -96)),
    forall (KEEPI :  ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ LBL) ++ ac_fk F) (bv_unsigned (wz (sp + -96))) a → ¬ A_d2wStmt.d2wX q a → mI (wa a) = m5 (wa a) ∧ (wview psegs m5 (wa a) ≠ None → wview psegs mI (wa a) ≠ None)),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (RES :  zr_rc zr = Z_OK ∧ Permutation (map fst nb) (def_blksA ds) ∧ (∀ HA : Z → option Z, ZdRepA.srep_defA mI (bmapA (nb ++ d_blocks d5) (NL ++ LBL)) HA q (zr_strm zr) ds) ∧ ds_gzhead ds = 0 ∧ ∀ t : zt, ZtInvU.def_hdr_ok t (WB + WB_BIAS) ds),
    forall (FPLEt : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (FRMI : rw_cells psegs mI sp (flo ++ C8 hv0 :: fhi)),
    forall (FRWI : rw_cells psegs mI (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)),
    forall (PR35 : presFA AI F (winVA F) m3 m5),
    forall (PRI5 : presFA AI F (winVA F) m5 mI),
    forall (WR0I : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 (ac_lb F ++ LA) a → wview psegs m (wa a) ≠ None → wview psegs mI (wa a) ≠ None),
    forall (MF05 : mfA 0 d d5),
    forall (OB5 : d_out_bytes d5 = d_out_bytes d),
    forall (AN5x : 0 <= d_alloc_n d5 ∧ d_alloc_n d5 + 5 < 2 ^ 31),
    forall (PC5 : d_pc d5 <= d_fe d5),
    implMDA RNG3 (znote psa_so set_so_psa (wd_lineW LV WB ML ST (zr_rc zr)) d6) s3 (λ (r : () * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), implMDA RNG' ((if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_DEF (Some (ZO_def (zr_strm zr) ds)) (WB + WB_BIAS);; ret (Some (slot, WB + WB_BIAS, zr_strm zr, ds)) else ret None) r.2) s' (λ (r0 : option ZArmsGen.defh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG'0 ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_NOTE) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz hn) (wz q) (wz (V_A F)) (wz AddrA.d___str__82) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) b7 (wz (V_A F)) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) (wz SHB) x25 x26 x27 u3 u4 u5 u6) FRI (wz AddrA.f_dsl_note) fcI None mI (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP V pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS AL AH FRB FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE c2 d2 q SOE3 PR03 d5 R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 RLV RWB RML RST AN5 IDS5 HAo HL4 LXo5 TFP TRA MO5h RM1 RM2 RM3 ESP ds zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI NBD LBRI HPI SOI AEFI MII RTI STI KEEPI RCR RES FPLEt FRMI FRWI PR35 PRI5 WR0I MF05 OB5 AN5x PC5.
    (* ======== deflateInit2_ gave a stream: the pending representation, the note, dsl_hput ======== *)
    destruct RES as (RCOK & PMB & SRD & GZ & HDR).
    assert (FI : d_arena d6 = d_arena d5 /\ d_t d6 = d_t d5 /\ d_prog d6 = d_prog d5 /\ d_cfg d6 = d_cfg d5
                 /\ d_h d6 = d_h d5 /\ d_blocks d6 = nb ++ d_blocks d5) by (rewrite EDI; repeat split; reflexivity).
    destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
    assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) d6 (A_wdwalkA.wdA_v5 c2))
      by (rewrite EDI; generalize (nb ++ d_blocks d5) (d_alloc_n d6); revert R5;
          generalize d5 (A_wdwalkA.wdA_v5 c2); intros dd cc H bl k; exact H).
    assert (WFI : vm_wf d6) by (rewrite EDI; apply wd_vm_wf_alloc; [exact W5| clear - DAN AN5x; lia]).
    assert (IDS6 : ids_ok (nb ++ d_blocks d5) (d_alloc_n d6))
      by (apply (wd_ids_ok_grow nb _ (d_alloc_n d5)); [exact IDS5| exact NBI| exact NBD| clear - DAN; lia]).
    assert (DI6 : dinv d6) by (rewrite EDI; apply wd_dinv_alloc; [exact D5| clear - DAN AN5x; lia| exact IDS6]).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d5) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (NBI b Hb) as Hb'. destruct IDS5 as [FB _].
      rewrite Forall_forall in FB. pose proof (FB x Hx) as Hx'. cbv beta in Hx'. rewrite E in Hx'. clear - Hb' Hx'. lia. }
    set (o := ZO_def (zr_strm zr) ds) in *.
    (* the opened invariant after the call over the pending representation (A_pendCloseA.pend_closeA_fpk) *)
    assert (MOP : MemInvAo (LIBP o q (WB + WB_BIAS) nb) hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)
                    ((p, A, 16 + 112) :: LA) (NL ++ LBL) errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendCloseA.pend_closeA_fpk
        with (d0 := d1) (d := d5) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -96) (HA := HAo).
      all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                 | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                 | exact ACI_BUFH | exact ACI_RSEG | exact AOK | exact MO5h | exact LXo5 | idtac ].
      all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                 | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb | exact LBRI | exact FRS
                 | exact PMB
                 | (rewrite K5t; reflexivity) | (rewrite K5h; reflexivity) | (rewrite K5b; reflexivity)
                 | (rewrite <- app_assoc in HPI; exact HPI)
                 | lazymatch goal with
                   | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                   | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                   | |- _ <= ac_sp _ => clear - FSZ; lia
                   end
                 | idtac ].
      all: lazymatch goal with
           | |- forall a, _ -> _ -> ~ _ -> _ =>
               intros a Ha HC NX; apply KEEPI; [exact Ha| rewrite ESP, <- app_assoc; exact HC| exact NX]
           | |- lib_payload _ = true => reflexivity
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.srep_ofA _ _ _ _ _ _ _ =>
               exact (SREP_D _ _ _ _ _ _ (SRD HAo))
           | |- zt_slot_okA _ _ =>
               unfold zt_slot_okA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.hput_eA, o; cbn [h_p h_n];
               split; [left; exact GZ| apply HDR]
           end. }
    assert (OBI : d_out_bytes d6 = d_out_bytes d) by (rewrite EDI; exact OB5).
    (* ==== dsl_note at the pending representation (opened, A_nsiteOS) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NOTE_PO o q (WB + WB_BIAS) nb F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) (NL ++ LBL)
                errv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_def_lvl
                (wd_lineW LV WB ML ST (zr_rc zr))
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i LV;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i WB;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i ML;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i ST;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                AddrA.d___str__82 (sp + -96) []);
        [ exact AOK
        | fpAk FPLEt; [ exact FP]
        | exact MOP | exact SF0 | exact SF3
        | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.NOTE_STACK_A; clear - SPLO; lia
        | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
        | clear - SP16; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil;
          clear - SPLO ALS ALO AL FSZ AAB AB47; lia
        | vm_compute; reflexivity
        | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.args_staticA app];
          refine (conj _ (conj _ (conj _ (conj _ (conj _ I)))));
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.arg_staticA];
          (split; [clear - RLV RWB RML RST RCR; lia
                  | rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply wd_mod64_mod32])
        | unfold wd_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlinesD.zline_want_def;
          clear - RLV RWB RML RST RCR; lia
        | vm_compute; reflexivity
        | apply wd_line_lenW
        | apply wd_line_bytesW
        | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
        | exact FRM0I ]. }
    cbv beta. intros [u dN] sN RNGN msN [FPLEN NP].
    destruct NP as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FRN & fcN & mN
                    & -> & FRM0N & EDN & MON & PRN & MUN & WMN & KPN).
    cbn [snd] in EDN, MON |- *. subst dN.
    set (lnW := wd_lineW LV WB ML ST (zr_rc zr)) in *.
    set (dN := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true lnW d6) in *.
    set (cN := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 (A_wdwalkA.wdA_v5 c2) lnW
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted (A_wdwalkA.wdA_v5 c2) (zlength lnW))) in *.
    fptr_as FPLEt FPLEN FPLEtN.
    assert (HLN : zlength lnW <= 239) by (unfold lnW; pose proof (wd_line_lenW LV WB ML ST (zr_rc zr)); lia).
    assert (OB6 : d_out_bytes d6 + 239 < 2^63).
    { rewrite OBI. pose proof ROOM as (_ & _ & RO). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO. clear - RO. lia. }
    assert (DIN : dinv dN) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_dinv true lnW d6 HLN OB6 DI6).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.vnote_d_same true lnW d6)
      as (VSa & VSh & VSt & VSb & VSp & VSc & VSs & VSn & VSpc & VSfe & VSl).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true lnW d6) with dN
      in VSa, VSh, VSt, VSb, VSp, VSc, VSs, VSn, VSpc, VSfe, VSl.
    pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STKN & _).
    destruct (stk_split psegs mN (ac_lo F) (sp + -96) (ac_sp F) STKN ltac:(clear - SPLO ALS FSZ; lia)) as [STN _].
    assert (FRWN : rw_cells psegs mN (sp + -96)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRWI|]. intros x Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in Hx. cbn [cells_size csize Nat.add] in Hx.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
        [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
    assert (FRMN : rw_cells psegs mN sp (flo ++ C8 hv0 :: fhi)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRMI|]. intros x Hx.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
        [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
    (* the model: rc = Z_OK, so dsl_hput of the stream *)
    replace (zr_rc zr =? Z_OK) with true by (rewrite RCOK; reflexivity).
    cbv beta iota.
    assert (RW0 : wz (zr_rc zr) = wz 0) by (rewrite RCOK; reflexivity). rewrite RW0.
    (* ==== rc = Z_OK: s3 = wb + 64; dsl_hput(V, K_DEF, q, s3) (A_wdwalkA.wd_putA) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_putA.
    all: lazymatch goal with
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia
                         | (rngkx FPLEtN FSTKk)
                         | idtac ]
         end.
    all: try (clear - ALS SPLO; lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (HPUTL F RNGN dN sN mN cN ((p, A, 16 + 112) :: LA) (NL ++ LBL) errv K_DEF o q (WB + WB_BIAS) nb (sp + -96)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
                 ++ flo ++ C8 hv0 :: fhi));
        [ exact AOK
        | fpAk FPLEtN; [ exact FP]
        | exact MON
        | exact DIN
        | rewrite VSp, FIp, K5p; exact PLP2
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app; split; [exact FRWN|];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA; cbn [cells_size csize Nat.add];
          replace (sp + -96 + Z.of_nat 96) with sp by lia; exact FRMN
        | rewrite cells_size_app, Nat2Z.inj_add, <- FSZ;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA; cbn [cells_size csize Nat.add]; lia | clear - OSL; lia
        | clear - SP16; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, KILL_STACK_A; clear - SPLO; lia
        | left; split; [reflexivity| exists (zr_strm zr), ds; reflexivity]
        | unfold WB_BIAS; clear - RWB; lia
        | vm_compute; reflexivity
        | exact FRM0N ]. }
    cbv beta. intros [slot dH] sH RNGH msH [FPLEH HQ].
    destruct HQ as (raH & h0 & h1 & h2 & ha0 & ha1 & ha2 & ha3 & ha4 & ha5 & ha6 & ha7 & h3 & h4 & h5 & h6 & FRH & fcH & mH
                    & dk & cH & -> & FRM0H & MCH & FRMH & PRH & ESL & KF & DIK & EDH & DIH & SLT & PWH & WRH).
    cbv beta iota delta [fst snd].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
    (* the facts both returns share *)
    fptr_as FPLEtN FPLEH FPLEtH.
    pose proof (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGH dH sH mH cH) MCH) as (LAh & LBLh & errvh & MOH).
    pose proof MOH as (VH & RELH & WFH & CHH & SCRH & HPH & LRH & AEFH & SOH & PAYH & CFGH & IB1H & IB2H & IB3H & ERRH
                       & SPCH & MIH & STKH & AUXH & RTCH & SZ0H & SWH & SHZVH & GLOBH & VHUH & PENH).
    destruct (stk_split psegs mH (ac_lo F) (sp + -96) (ac_sp F) STKH ltac:(clear - SPLO ALS FSZ; lia)) as [STH _].
    pose proof FRMH as FRS2. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FRS2.
    destruct FRS2 as (FRWH & FRMH').
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in FRMH'. cbn [cells_size csize Nat.add] in FRMH'.
    replace (sp + -96 + Z.of_nat 96) with sp in FRMH' by lia.
    assert (PRmH : presFA AI F (winVA F) m mH).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRN| exact PRH]. }
    assert (WRmH : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                     wview psegs mH (wa a) <> None).
    { intros a Ha HB W. apply WRH; [exact Ha| | apply WMN; exact (WR0I a Ha HB W)].
      destruct HB as (b & Hb & Hr). exists b. split; [| exact Hr].
      apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; right; exact Hb]. }
    assert (MFdH : mfA 6 d dH).
    { assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite EDI; exact PC5).
      assert (M56 : mfA 5 d5 d6) by (rewrite EDI; apply wd_mfA_alloc; [zcst| exact PC5| exact DAN]).
      assert (M6N : mfA 1 d6 dN)
        by exact (wd_mfA_of_mf 1 _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_mf true lnW d6 HLN PC6)).
      assert (M5N : mfA 6 d5 dN).
      { eapply wd_mfA_join; [exact (wd_mfA_mono 5 6 _ _ M56 ltac:(zcst))| exact (wd_mfA_mono 1 6 _ _ M6N ltac:(zcst))| |].
        - exact VSn.
        - rewrite EDI. reflexivity. }
      assert (PCN : d_pc dN <= d_fe dN) by (rewrite VSpc, VSfe; exact PC6).
      assert (MNH : mfA 0 dN dH) by (rewrite EDH; exact (wd_mfA_hput dN dk slot _ KF PCN)).
      change 6 with (0 + (6 + 0)).
      eapply wd_mfA_transW; [exact MF05| eapply wd_mfA_transW; [exact M5N| exact MNH| zcst| zcst]| zcst| zcst]. }
    assert (NTH : nthN slot (d_h dH) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds); h_n := WB + WB_BIAS |}).
    { rewrite EDH. cbn [d_h sd_h]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
      - reflexivity.
      - pose proof (vw_h_len _ (di_wf _ DIK)) as HL. rewrite HL. clear - SLT. lia. }
    assert (QR : 0 < q < 2^64) by (unfold q; clear - BK BTOP AL AH; lia).
    destruct HNS as [HN0|HNS].
    * (* ==== hn = NULL: return q (A_wdwalkA.wd_put0A) ==== *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_put0A RNGH x1 (wz (ac_gp F)) (wz RATP_A)
                x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRH fcH sp (V_A F) hn (ac_lo F)).
      all: lazymatch goal with
           | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
           | |- zu64 _ => first [exact ZV | exact ZH]
           | |- _ = 0 => exact HN0
           | |- stk _ _ _ _ => exact STH
           | |- mem_inv _ _ => exact MIH
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               rngkx FPLEtH FSTKk
           | |- _ => first [ (exists j2; exact FRWH) | (clear - ALS SPLO ALO AL FSZ AAB AB47; lia)
                           | (first [assumption | lia]) ]
           end.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
      split; [exact FPLEtH|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
      exists h0, h1, h2, ha1, ha2, ha3, ha4, ha5, ha6, ha7, h3, h4, h5, h6, FRH, fcH, mH, cH, q, hv0.
      split; [reflexivity|]. split; [exact FRM0H|]. split; [exact MCH|]. split; [exact FRMH'|].
      split; [exact PRmH|]. split; [exact DIH|]. split; [exact MFdH|]. split; [exact WRmH|].
      split; [exact QR|]. split; [exact SLT|]. split; [unfold WB_BIAS; clear - RWB; lia|].
      split; [exact NTH|]. split; [exact PWH|].
      rewrite HN0. reflexivity.
    * (* ==== hn = the slot in the arm's frame: *hn = n, return q (A_wdwalkA.wd_putNA) ==== *)
      set (k0 := Z.of_nat (cells_size flo)) in *.
      assert (K0R : 0 <= k0) by (unfold k0; lia).
      assert (FSZ' : sp + k0 + 8 <= ac_sp F).
      { rewrite <- FSZ. unfold k0. rewrite cells_size_app. cbn [cells_size csize]. lia. }
      pose proof FRMH' as FRSP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FRSP.
      destruct FRSP as (FLOH & FHIH). fold k0 in FHIH.
      change (C8 hv0 :: fhi) with ([C8 hv0] ++ fhi) in FHIH.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FHIH. destruct FHIH as (HVH & FHRH).
      cbn [cells_size csize Nat.add] in FHRH.
      (* the arithmetic below runs on the few facts it reads: a full-context lia (and Z.div_mod_to_equations) over this
         proof's ~400 hypotheses does not finish *)
      assert (HNZ : hn <> 0) by (clear - HNS K0R SPLO ALS ALO AL; lia).
      assert (SZHH : u8ro psegs mH (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0]).
      { unfold stk_shz0, ARM_STACK_A in SZ0H. apply wd_shz0_1.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs mH (ac_sp F - 131072) 131072);
          try (clear - HNS K0R FSZ' FSZ ALS SPLO ALO AL AH AAB AB47; lia).
        exact SZ0H. }
      assert (RHN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNGH hn 8).
      { rngk_sub FPLEtH FSTK; [ |];
          clear - HNS K0R FSZ' FSZ ALS SPLO ALO AL AH AAB AB47 TOP OSL; lia. }
      assert (RHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNGH (Z.shiftr hn 3 + SHB) 1).
      { rngk_sub FPLEtH FSTKS; [ |];
          clear - HNS K0R FSZ' FSZ ALS SPLO ALO AL AH AAB AB47 TOP OSL;
          unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_putNA RNGH x1 (wz (ac_gp F)) (wz RATP_A)
                x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRH fcH sp (V_A F) hn (ac_lo F)).
      all: lazymatch goal with
           | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
           | |- zu64 _ => first [exact ZV | exact ZH]
           | |- _ <> 0 => exact HNZ
           | |- stk _ _ _ _ => exact STH
           | |- mem_inv _ _ => exact MIH
           | |- rw_cells _ _ _ _ => rewrite HNS; exact HVH
           | |- u8ro _ _ _ _ => exact SZHH
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               first [ exact RHN | exact RHS
                     | rngkx FPLEtH FSTKk ]
           | |- _ => first [ (exists j2; exact FRWH) | (clear - HNS K0R FSZ' FSZ ALS SPLO ALO AL AAB AB47 HNZ; lia)
                           | (first [assumption | lia]) ]
           end.
      intros m7 MU7 WM7 MI7 HC7.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
      split; [exact FPLEtH|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
      (* the arm's frame at m7, the slot holding n *)
      assert (FRM7 : rw_cells psegs m7 sp (flo ++ C8 (wz (WB + 64)) :: fhi)).
      { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split.
        - eapply rw_cells_transport; [exact FLOH| exact MU7| exact WM7|]. cbn [disjoint_from]. fold k0.
          split; [clear - HNS K0R; lia| exact I].
        - fold k0. change (C8 (wz (WB + 64)) :: fhi) with ([C8 (wz (WB + 64))] ++ fhi).
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split; [rewrite <- HNS; exact HC7|].
          cbn [cells_size csize Nat.add]. eapply rw_cells_transport; [exact FHRH| exact MU7| exact WM7|].
          cbn [disjoint_from]. split; [clear - HNS K0R; lia| exact I]. }
      assert (STA7 : stk psegs m7 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m7 (ac_lo F) sp _ STF FRM7 ltac:(clear - SPLO ALS; lia)) as X.
        replace (sp + Z.of_nat (cells_size (flo ++ C8 (wz (WB + 64)) :: fhi))) with (ac_sp F) in X; [exact X|].
        rewrite <- FSZ. rewrite !cells_size_app. reflexivity. }
      assert (WA7 : warmA F [(hn, hn + 8)] [])
        by (apply warmA_cons_stk; [clear - HNS K0R FSZ' SPLO ALS ALO AL; lia| clear - HNS K0R FSZ' SPLO ALS ALO AL; lia
                                  | apply warmA_nil]).
      assert (SI7 : scr_ivsA LAh []) by (intros iv []).
      assert (SZ07 : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A).
      { unfold ARM_STACK_A in *. unfold stk_shz0, shz0 in *.
        eapply wd_u8ro_shadow_keep;
          [exact SZ0H| exact MU7| clear - ALS ALO AL AH AAB AB47 SPLO; lia
          | | clear - HNS K0R SPLO ALS ALO AL AH; lia].
        rewrite repeat_length. apply wd_nshz_small; clear - ALS ALO AL AH AAB AB47 SPLO; lia. }
      exists h0, h1, h2, ha1, ha2, ha3, ha4, ha5, ha6, ha7, h3, h4, h5, h6, FRH, fcH, m7, cH, q, (wz (WB + 64)).
      split; [reflexivity|]. split; [exact FRM0H|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
          [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
          | exact MOH| exact AOK| exact MU7| exact WM7| exact WA7| exact SI7| exact MI7| exact STA7| | reflexivity
          | exact SZ07| | | exact RELH| exact WFH| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SOH| exact MU7| exact WM7| |];
            cbn [disjoint_from]; repeat split; clear - HNS K0R SPLO ALS ALO AL AH; lia.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCRH| reflexivity| exact MU7| exact WM7| | | | |];
            cbn [disjoint_from]; try (repeat split; clear - HNS K0R SPLO ALS ALO AL AH VT VIM; lia).
          intros b Hb.
          assert (INb : In b (ac_lb F ++ LAh ++ LBLh)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNGH mH sH LAh LBLh b HPH INb) as BB.
          repeat split; clear - BB HNS K0R SPLO ALS ALO AL; lia.
        - unfold VAT in *. eapply rw_cells_transport; [exact VH| exact MU7| exact WM7|]. rewrite vcells_size.
          cbn [disjoint_from]. unfold VSIZE. split; [clear - HNS K0R SPLO ALS ALO AL VT; lia| exact I]. }
      split; [exact FRM7|].
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRmH|].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
          first [ exact ACI_FILE | exact ACI_BUF | exact HPH | exact AOK | exact MU7 | exact WM7 | exact WA7 | exact SI7 ]. }
      split; [exact DIH|]. split; [exact MFdH|].
      split; [intros a Ha HB W; apply WM7; exact (WRmH a Ha HB W)|].
      split; [exact QR|]. split; [exact SLT|]. split; [unfold WB_BIAS; clear - RWB; lia|].
      split; [exact NTH|]. split; [exact PWH|].
      replace (hn =? 0) with false by (symmetry; apply Z.eqb_neq; exact HNZ). reflexivity.
  Qed.

  Lemma wd_failnA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA : list ablk3),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word),
    forall (AOK : actx_siteA F),
    forall (FP : fpA F RNG),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (ROOM : arm_room d),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1)),
    forall (KPg : d_prog d1 = d_prog d),
    forall (KCf : d_cfg d1 = d_cfg d),
    forall (KFe : d_fe d1 = d_fe d),
    forall (KH : d_h d1 = d_h d),
    forall (KT : d_t d1 = d_t d),
    forall (KAr : d_arena d1 = d_arena d),
    forall (KBl : d_blocks d1 = d_blocks d),
    forall (KSc : d_sched32 d1 = d_sched32 d),
    forall (KAn : d_alloc_n d1 = d_alloc_n d),
    forall (KOb : d_out_bytes d1 = d_out_bytes d),
    forall (KOw : d_out_written d1 = d_out_written d),
    forall (KDg : d_digest d1 = d_digest d),
    forall (KTe : d_terse d1 = d_terse d),
    forall (KLv : d_live d1 = d_live d),
    forall (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None),
    forall (VT : V_A F + 648 <= ATOP),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (ZV : zu64 (V_A F)),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ZH : zu64 hn),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + 648 <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + 648 <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (j2 : list byte),
    forall (s2 : PStateA),
    forall (m3 : mem),
    forall (p : aptrA),
    forall (A : Z),
    forall (LIVE : d_live d1 + (16 + 112) <= 4194304),
    let c2 := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112) : vmc in
    let d2 := A_zallocA.zgrantA d1 p (16 + 112) : DS in
    let q := A + 16 : Z in
    forall (SOE3 : psa_so s2 = psa_so s),
    forall (PR03 : presFA AI F (winVA F) m m3),
    forall (d5 : DS),
    forall (D5 : dinv d5),
    forall (K5p : d_prog d5 = d_prog d2),
    forall (K5c : d_cfg d5 = d_cfg d2),
    forall (K5f : d_fe d5 = d_fe d2),
    forall (K5h : d_h d5 = d_h d2),
    forall (K5t : d_t d5 = d_t d2),
    forall (K5a : d_arena d5 = d_arena d2),
    forall (K5b : d_blocks d5 = d_blocks d2),
    forall (K5s : d_sched32 d5 = d_sched32 d2),
    forall (K5n : d_alloc_n d5 = d_alloc_n d2),
    forall (K5o : d_out_bytes d5 = d_out_bytes d2),
    forall (K5w : d_out_written d5 = d_out_written d2),
    forall (K5g : d_digest d5 = d_digest d2),
    forall (K5r : d_terse d5 = d_terse d2),
    forall (K5l : d_live d5 = d_live d2),
    forall (LV : Z),
    forall (ELV : -1 + Z.of_N (A_hsiteA.choiceDA 11 d2).1 = LV),
    forall (WB : Z),
    forall (ML : Z),
    forall (EML : 1 + Z.of_N (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).1 = ML),
    forall (ST : Z),
    forall (EST : Z.of_N (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).1 = ST),
    forall (BK : AddrA.img_hi <= A ∧ A + (16 + 112) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (16 + 112) <= ATOP),
    forall (BN0 : 0 <= 16 + 112),
    forall (BTOP : A + (16 + 112) <= ATOP),
    forall (B16 : A mod 16 = 0),
    forall (PLP2 : 0 < zlength (d_prog d2)),
    forall (VIMA3 : AddrA.img_hi <= V_A F),
    forall (PLP3 : 0 < mv_prog_len c2),
    forall (BUFAP : Ab + kb <= A ∨ A + (16 + 112) <= Ab),
    forall (VQ : V_A F + 648 <= A ∨ A + (16 + 112) <= V_A F),
    forall (QBAND : q + 88 <= SHB ∨ SHB + 2 ^ 44 <= q + 64),
    forall (m5 : mem),
    forall (RLV : -1 <= LV <= 9),
    forall (RWB : -16 <= WB <= 32),
    forall (RML : 1 <= ML <= 9),
    forall (RST : 0 <= ST <= 4),
    forall (AN5 : d_alloc_n d5 = d_alloc_n d),
    forall (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5)),
    forall (HL4 : (4 ≤ length LA)%nat),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESP : bv_unsigned (wz (sp + -96)) = sp + -96),
    forall (zr : ZRet),
    forall (d6 : DS),
    forall (s3 : PStateA),
    forall (RNG3 : footprint),
    forall (u0 u1 u2 b7 u3 u4 u5 u6 : word),
    forall (FRI : bvmap 5 word),
    forall (fcI : bv 32),
    forall (mI : mem),
    forall (FRM0I : frm0 fcI),
    forall (EDI : d6 = sd_alloc_n (sd_blocks d5 (d_blocks d5)) (d_alloc_n d6)),
    forall (DAN : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 5),
    forall (SOI : psa_so s3 = psa_so s2),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (RCN : zr_rc zr ≠ Z_OK),
    forall (FPLEt : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (FRMI : rw_cells psegs mI sp (flo ++ C8 hv0 :: fhi)),
    forall (FRWI : rw_cells psegs mI (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)),
    forall (PR35 : presFA AI F (winVA F) m3 m5),
    forall (PRI5 : presFA AI F (winVA F) m5 mI),
    forall (WR0I : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 (ac_lb F ++ LA) a → wview psegs m (wa a) ≠ None → wview psegs mI (wa a) ≠ None),
    forall (MF05 : mfA 0 d d5),
    forall (OB5 : d_out_bytes d5 = d_out_bytes d),
    forall (AN5x : 0 <= d_alloc_n d5 ∧ d_alloc_n d5 + 5 < 2 ^ 31),
    forall (PC5 : d_pc d5 <= d_fe d5),
    forall (FIa : d_arena d6 = d_arena d5),
    forall (FIt : d_t d6 = d_t d5),
    forall (FIp : d_prog d6 = d_prog d5),
    forall (FIc : d_cfg d6 = d_cfg d5),
    forall (FIh : d_h d6 = d_h d5),
    forall (FIb : d_blocks d6 = d_blocks d5),
    forall (MCI : MemInvAc LIB hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)),
    forall (OBI : d_out_bytes d6 = d_out_bytes d),
    implMDA RNG3 (znote psa_so set_so_psa (wd_lineW LV WB ML ST (zr_rc zr)) d6) s3 (λ (r : () * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), implMDA RNG' (ret None r.2) s' (λ (r0 : option ZArmsGen.defh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG'0 ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_NOTE) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz hn) (wz q) (wz (V_A F)) (wz AddrA.d___str__82) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) b7 (wz (V_A F)) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) (wz SHB) x25 x26 x27 u3 u4 u5 u6) FRI (wz AddrA.f_dsl_note) fcI None mI (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB AL AH FRB FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 m3 p A LIVE c2 d2 q SOE3 PR03 d5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 RLV RWB RML RST AN5 IDS5 HL4 RM1 RM2 RM3 ESP zr d6 s3 RNG3 u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI FRM0I EDI DAN SOI RCR RCN FPLEt FRMI FRWI PR35 PRI5 WR0I MF05 OB5 AN5x PC5 FIa FIt FIp FIc FIh FIb MCI OBI.
      (* ==== dsl_note at the library ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTE_L F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_def_lvl
                  (wd_lineW LV WB ML ST (zr_rc zr))
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i LV;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i WB;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i ML;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i ST;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                  AddrA.d___str__82 (sp + -96) []);
          [ exact AOK
          | fpAk FPLEt; [ exact FP]
          | exact MCI | exact SF0 | exact SF3
          | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.NOTE_STACK_A; clear - SPLO; lia
          | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
          | clear - SP16; Z.div_mod_to_equations; lia
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil;
            clear - SPLO ALS ALO AL FSZ AAB AB47; lia
          | vm_compute; reflexivity
          | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.args_staticA app];
            refine (conj _ (conj _ (conj _ (conj _ (conj _ I)))));
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.arg_staticA];
            (split; [clear - RLV RWB RML RST RCR; lia
                    | rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply wd_mod64_mod32])
          | unfold wd_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlinesD.zline_want_def;
            clear - RLV RWB RML RST RCR; lia
          | vm_compute; reflexivity
          | apply wd_line_lenW
          | apply wd_line_bytesW
          | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
          | exact FRM0I ]. }
      cbv beta. intros [u dN] sN RNGN msN [FPLEN NP].
      destruct NP as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FRN & fcN & mN
                      & -> & FRM0N & EDN & MCN & PRN & MUN & WMN & KPN).
      cbn [snd] in EDN, MCN |- *. subst dN.
      fptr_as FPLEt FPLEN FPLEtN.
      pose proof (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGN _ sN mN _) MCN) as (LAn & LBLn & errvn & MON).
      pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STKN & _).
      destruct (stk_split psegs mN (ac_lo F) (sp + -96) (ac_sp F) STKN ltac:(clear - SPLO ALS FSZ; lia)) as [STN _].
      assert (FRWN : rw_cells psegs mN (sp + -96)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRWI|]. intros x Hx.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in Hx. cbn [cells_size csize Nat.add] in Hx.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
          [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
      cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
      (* ==== rc != Z_OK: return 0 (A_wdwalkA.wd_rcbadA) ==== *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_rcbadA RNGN x1 (wz (ac_gp F)) (wz RATP_A)
                x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRN fcN sp (V_A F) hn (ac_lo F)).
      all: lazymatch goal with
           | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
           | |- bv_unsigned _ <> 0 =>
               rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); unfold Z_OK in RCN;
               intros E0; apply RCN; clear - E0 RCR; Z.div_mod_to_equations; lia
           | |- zu64 _ => first [exact ZV | exact ZH]
           | |- stk _ _ _ _ => exact STN
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               rngkx FPLEtN FSTKk
           | |- _ => first [ (exists j2; exact FRWN) | (clear - ALS SPLO ALO AL FSZ AAB AB47; lia)
                           | (first [assumption | lia]) ]
           end.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
      split; [exact FPLEtN|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
      exists n0, n1, n2, na1, na2, na3, na4, na5, na6, na7, n3, n4, n5, n6, FRN, fcN, mN. eexists. exists 0, hv0.
      split; [reflexivity|]. split; [exact FRM0N|].
      split; [exact MCN|].
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRMI|]. intros x Hx.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
          [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5| exact PRN]. }
      assert (HLN : zlength (wd_lineW LV WB ML ST (zr_rc zr)) <= 239) by (pose proof (wd_line_lenW LV WB ML ST (zr_rc zr)); lia).
      assert (DI6 : dinv d6).
      { rewrite EDI. apply wd_dinv_alloc; [exact D5| clear - DAN AN5x; lia|].
        apply (wd_ids_ok_grow [] _ (d_alloc_n d5)); [exact IDS5| intros b []| constructor| clear - DAN; lia]. }
      assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite EDI; exact PC5).
      split.
      { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_dinv true _ d6 HLN
                 ltac:(rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia)
                 DI6). }
      split.
      { assert (M56 : mfA 5 d5 d6) by (rewrite EDI; apply wd_mfA_alloc; [zcst| exact PC5| exact DAN]).
        assert (M6N : mfA 1 d6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wd_lineW LV WB ML ST (zr_rc zr)) d6))
          by exact (wd_mfA_of_mf 1 _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_mf true _ d6 HLN PC6)).
        assert (M5N : mfA 6 d5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wd_lineW LV WB ML ST (zr_rc zr)) d6)).
        { eapply wd_mfA_join; [exact (wd_mfA_mono 5 6 _ _ M56 ltac:(zcst))| exact (wd_mfA_mono 1 6 _ _ M6N ltac:(zcst))| |].
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.vnote_d_same true (wd_lineW LV WB ML ST (zr_rc zr)) d6)
              as (_ & _ & _ & _ & _ & _ & _ & AN & _). exact AN.
          - rewrite EDI. reflexivity. }
        change 6 with (0 + 6). eapply wd_mfA_transW; [exact MF05| exact M5N| zcst| zcst]. }
      split; [intros a Ha HB W; apply WMN; exact (WR0I a Ha HB W)|].
      split; [reflexivity| intros _; reflexivity].
  Qed.

  Lemma wd_afterA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word),
    forall (AOK : actx_siteA F),
    forall (FP : fpA F RNG),
    forall (V : VAT psegs m (V_A F) c),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (ROOM : arm_room d),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1)),
    forall (WF1 : vm_wf d1),
    forall (KPg : d_prog d1 = d_prog d),
    forall (KCf : d_cfg d1 = d_cfg d),
    forall (KFe : d_fe d1 = d_fe d),
    forall (KH : d_h d1 = d_h d),
    forall (KT : d_t d1 = d_t d),
    forall (KAr : d_arena d1 = d_arena d),
    forall (KBl : d_blocks d1 = d_blocks d),
    forall (KSc : d_sched32 d1 = d_sched32 d),
    forall (KAn : d_alloc_n d1 = d_alloc_n d),
    forall (KOb : d_out_bytes d1 = d_out_bytes d),
    forall (KOw : d_out_written d1 = d_out_written d),
    forall (KDg : d_digest d1 = d_digest d),
    forall (KTe : d_terse d1 = d_terse d),
    forall (KLv : d_live d1 = d_live d),
    forall (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None),
    forall (VT : V_A F + 648 <= ATOP),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (ZV : zu64 (V_A F)),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ZH : zu64 hn),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + 648 <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + 648 <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (j2 : list byte),
    forall (s2 : PStateA),
    forall (RNG2 : footprint),
    forall (FPLE2 : ITreeAU2.fp_le RNG RNG2),
    forall (m3 : mem),
    forall (p : aptrA),
    forall (A : Z),
    forall (LIVE : d_live d1 + (16 + 112) <= 4194304),
    let c2 := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112) : vmc in
    let d2 := A_zallocA.zgrantA d1 p (16 + 112) : DS in
    forall (HP3 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m3),
    let q := A + 16 : Z in
    forall (SOE3 : psa_so s2 = psa_so s),
    forall (FRM3 : rw_cells psegs m3 sp (flo ++ C8 hv0 :: fhi)),
    forall (FRW3 : rw_cells psegs m3 (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)),
    forall (PR03 : presFA AI F (winVA F) m m3),
    forall (WR03 : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 (ac_lb F ++ LA) a → wview psegs m (wa a) ≠ None → wview psegs m3 (wa a) ≠ None),
    forall (d5 : DS),
    forall (R5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (A_wdwalkA.wdA_v5 c2)),
    forall (W5 : vm_wf d5),
    forall (D5 : dinv d5),
    forall (MF5 : mfA 0 d2 d5),
    forall (K5p : d_prog d5 = d_prog d2),
    forall (K5c : d_cfg d5 = d_cfg d2),
    forall (K5f : d_fe d5 = d_fe d2),
    forall (K5h : d_h d5 = d_h d2),
    forall (K5t : d_t d5 = d_t d2),
    forall (K5a : d_arena d5 = d_arena d2),
    forall (K5b : d_blocks d5 = d_blocks d2),
    forall (K5s : d_sched32 d5 = d_sched32 d2),
    forall (K5n : d_alloc_n d5 = d_alloc_n d2),
    forall (K5o : d_out_bytes d5 = d_out_bytes d2),
    forall (K5w : d_out_written d5 = d_out_written d2),
    forall (K5g : d_digest d5 = d_digest d2),
    forall (K5r : d_terse d5 = d_terse d2),
    forall (K5l : d_live d5 = d_live d2),
    forall (ELV : -1 + Z.of_N (A_hsiteA.choiceDA 11 d2).1 = A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2))),
    forall (EML : 1 + Z.of_N (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).1 = A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2))),
    forall (EST : Z.of_N (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).1 = A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2))),
    forall (BK : AddrA.img_hi <= A ∧ A + (16 + 112) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (16 + 112) <= ATOP),
    forall (BN0 : 0 <= 16 + 112),
    forall (BTOP : A + (16 + 112) <= ATOP),
    forall (B16 : A mod 16 = 0),
    forall (INQ : In {| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := 16 + 112 |} (LBa F ((p, A, 16 + 112) :: LA) LBL)),
    forall (PLP2 : 0 < zlength (d_prog d2)),
    forall (VIMA3 : AddrA.img_hi <= V_A F),
    forall (PLP3 : 0 < mv_prog_len c2),
    forall (BUFAP : Ab + kb <= A ∨ A + (16 + 112) <= Ab),
    forall (VQ : V_A F + 648 <= A ∨ A + (16 + 112) <= V_A F),
    forall (QBAND : q + 88 <= SHB ∨ SHB + 2 ^ 44 <= q + 64),
    forall (m5 : mem),
    forall (MU35 : munch [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] m3 m5),
    forall (WM35 : wmono psegs m3 m5),
    forall (HP5 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m5),
    forall (RLV : -1 <= A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)) <= 9),
    forall (RWB : -16 <= A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) <= 32),
    forall (RML : 1 <= A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)) <= 9),
    forall (RST : 0 <= A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)) <= 4),
    forall (AN5 : d_alloc_n d5 = d_alloc_n d),
    forall (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5)),
    forall (OB :  ∀ b : ablk3, In b (ac_lb F ++ LA ++ LBL) → (ab3_addr b + ab3_size b <= A ∨ A + (16 + 112) <= ab3_addr b) ∧ (ab3_addr b + ab3_size b <= V_A F ∨ V_A F + 648 <= ab3_addr b) ∧ ABase.AIMG_HI <= ab3_addr b ∧ ab3_addr b + ab3_size b <= ATOP),
    forall (HAo : Z → option Z),
    forall (HL4 : (4 ≤ length LA)%nat),
    forall (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo),
    forall (SDF : SREP_DEF_FRAME_A srep_defA),
    forall (SIF : SREP_INF_FRAME_A srep_infA),
    forall (TRF : TREP_FRAME_A trepA tfpA),
    forall (TFP : TREP_FP_A trepA tfpA),
    forall (TRA : TREP_ARENA_A trepA tfpA),
    forall (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESP : bv_unsigned (wz (sp + -96)) = sp + -96),
    ∀ (a : option deflate_state * ZRet * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), A_d2wStmt.d2w_postA AI (wz A_wdsegA.A_WD_RET_DI) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) (wz hn) (wz q) (wz (V_A F)) (wz (A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)))) (wz (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)))) (wz (A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)))) (wz (A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)))) x23 (wz SHB) x25 x26 x27 (ac_L F) RNG2 d5 s2 (ac_lb F ++ (p, A, 16 + 112) :: LA) LBL (ac_fk F) (ac_lo F) q (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) m5 a s' RNG' ms' → implMDA RNG' ((let '(os, zr) := a.1 in znote psa_so set_so_psa (DslBytes.s "want_def lvl=" ++ sdecZ (A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2))) ++ DslBytes.s " wb=" ++ sdecZ (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) ++ DslBytes.s " ml=" ++ sdecZ (A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2))) ++ DslBytes.s " st=" ++ sdecZ (A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2))) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;; match os with | Some ds => if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_DEF (Some (ZO_def (zr_strm zr) ds)) (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) + WB_BIAS);; ret (Some (slot, A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) + WB_BIAS, zr_strm zr, ds)) else ret None | None => ret None end) a.2) s' (λ (r : option ZArmsGen.defh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG'0 ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s'0 RNG'0 ms'0) ms'.
  Proof.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP V pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS AL AH FRB FSTKk d1 EG WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 RNG2 FPLE2 m3 p A LIVE c2 d2 HP3 q SOE3 FRM3 FRW3 PR03 WR03 d5 R5 W5 D5 MF5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l ELV EML EST BK BN0 BTOP B16 INQ PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 MU35 WM35 HP5 RLV RWB RML RST AN5 IDS5 OB HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h RM1 RM2 RM3 ESP.
    (* ==== after deflateInit2_ ==== *)
    cbv beta. intros [[os zr] d6] s3 RNG3 ms6 POST6. cbv beta iota in POST6.
    destruct POST6 as (FPLEI & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FRI & fcI & mI & nb & NL
                       & -> & FRM0I & EDI & DAN & NBI & NBD & LBRI & HPI & SOI & AEFI & MII & RTI & STI & SZI & KEEPI & RCR
                       & RES).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_TICKS in DAN.
    cbv beta iota delta [fst snd].
    fptr_as FPLE2 FPLEI FPLEt.
    rewrite ESP in STI, SZI.
    (* what the call keeps for want_def: the stack at and above its sp *)
    assert (KST : forall a, sp + -96 <= a < 2^47 ->
              mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None)).
    { intros a Ha. apply KEEPI; [clear - Ha SPLO ALS ALO AL; lia| left; rewrite ESP; exact Ha|].
      intros [X|X].
      - unfold fp_strmA, q in X. clear - X Ha BK ALO AL SPLO ALS. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
        clear - X Ha SPLO ALS ALO AL. lia. }
    assert (FRMI : rw_cells psegs mI sp (flo ++ C8 hv0 :: fhi)).
    { assert (F5 : rw_cells psegs m5 sp (flo ++ C8 hv0 :: fhi)).
      { eapply rw_cells_transport; [exact FRM3| exact MU35| exact WM35|]. cbn [disjoint_from].
        unfold q. clear - BK VT ALO AL SPLO ALS. repeat split; lia. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F5|]. intros x Hx.
      destruct (KST x ltac:(clear - Hx FSZ SPLO ALS AAB AB47; lia)) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (FRWI : rw_cells psegs mI (sp + -96)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
    { assert (F5 : rw_cells psegs m5 (sp + -96)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
      { eapply rw_cells_transport; [exact FRW3| exact MU35| exact WM35|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA. cbn [disjoint_from cells_size csize Nat.add].
        unfold q. clear - BK VT ALO AL SPLO ALS. repeat split; lia. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F5|]. intros x Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in Hx. cbn [cells_size csize Nat.add] in Hx.
      destruct (KST x ltac:(clear - Hx FSZ SPLO ALS AAB AB47; lia)) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    (* ==== s7 = rc; dsl_note(V, "want_def lvl=%d wb=%d ml=%d st=%d rc=%d\n", ..) (A_wdsegA.wdA_c2) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wdA_c2.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    set (LV := A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2))) in *.
    set (WB := A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) in *.
    set (ML := A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2))) in *.
    set (ST := A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2))) in *.
    fold (wd_lineW LV WB ML ST (zr_rc zr)).
    (* ---- the arm-level preservation and the callers' writability through the hooks, the reads and the call ---- *)
    assert (NXA : forall a, (A <= a < A + (16 + 112) \/ V_A F <= a < V_A F + 648
                             \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a) ->
                   ~ aclientA AI F (winVA F) a).
    { intros a XA HC. unfold aclientA in HC.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in XA.
      destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
      - clear - XA H1 BK VT ALO AL ALS. lia.
      - pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (O1 & O2 & O3 & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in O3. clear - XA Hr O1 O2 O3. lia.
      - assert (INb : In bq (LBa F ((p, A, 16 + 112) :: LA) LBL)) by (apply in_or_app; right; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb)
          as (B0 & _ & BB).
        assert (NE : bq <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
        { intros ->. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP3) as ND.
          unfold LBa in ND. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_disjA; [exact ND| | exact Hb].
          apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INQ NE)
          as [DJ|DJ]; cbn in DJ;
          unfold winVA, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in NWa, B0;
          clear - XA Hr DJ NWa B0; lia.
      - destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
        unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA. clear - XA Hr HI NA BK VIM. lia.
      - assert (A47 : 0 <= a' < 2 ^ 47).
        { destruct Ha' as [X|(bq & Hb & Hr)]; [clear - X ALO AL ALS; lia|].
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3
                        (in_or_app _ _ _ (or_intror Hb))) as (HB0 & _ & HB).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB0. clear - Hr HB0 HB AH. lia. }
        assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
        { clear - A47. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.div_mod_to_equations. lia. }
        unfold SHB in SB. clear - XA SB BK VBAND. lia. }
    assert (PR35 : presFA AI F (winVA F) m3 m5).
    { intros a Ha HC. split; [| apply WM35]. apply MU35. rewrite wa_unsigned by lia. cbn [outside].
      assert (N1 : ~ (A <= a < A + (16 + 112))) by (intros X; exact (NXA a (or_introl X) HC)).
      assert (N2 : ~ (V_A F <= a < V_A F + 648)) by (intros X; exact (NXA a (or_intror (or_introl X)) HC)).
      unfold q. clear - N1 N2. repeat split; lia. }
    assert (PRI5 : presFA AI F (winVA F) m5 mI).
    { intros a Ha HC.
      assert (NXa : ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.d2wX q a).
      { intros [X|X].
        - unfold fp_strmA, q in X. assert (XA : A <= a < A + (16 + 112)) by (clear - X; lia).
          exact (NXA a (or_introl XA) HC).
        - exact (NXA a (or_intror (or_intror X)) HC). }
      pose proof HC as HC'. unfold aclientA in HC'.
      destruct HC' as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
      - apply KEEPI; [exact Ha| left; rewrite ESP; clear - H1 SPLO ALS FSZ; lia| exact NXa].
      - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists (to_ablock bq). split.
        + apply in_or_app; left; apply in_map. apply in_or_app; left; apply in_or_app; left; exact Hb.
        + destruct bq as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
      - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists bq. split; [apply in_or_app; right; exact Hb| exact Hr].
      - apply KEEPI; [exact Ha| right; left; exact Hi| exact NXa].
      - destruct Ha' as [X|(bq & Hb & Hr)].
        + apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
          split; [left; clear - X ALO AL ALS; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shad_shadow_of].
        + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
          * destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP5
                        (in_or_app _ _ _ (or_intror Hb)) HPI (in_or_app _ _ _ (or_intror Hb)) Hr) as [E W].
            split; [exact E| intros _; exact W].
          * apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
            split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
            symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shad_shadow_of. }
    assert (WR0I : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                     wview psegs mI (wa a) <> None).
    { intros a Ha HB W. apply (WR03 a Ha HB) in W. apply WM35 in W.
      destruct HB as (b & Hb & Hr).
      assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Hb).
      pose proof (OB b Hb') as (O1 & _ & O3 & _).
      refine (proj2 (KEEPI a Ha _ _) W).
      - right; right; left. exists (to_ablock b). split.
        + apply in_or_app; left; apply in_map. apply in_or_app; left.
          apply in_app_or in Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb| apply in_or_app; right; right; exact Hb].
        + destruct b as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
      - intros [X|X].
        + unfold fp_strmA, q in X. clear - X Hr O1. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in O3. clear - X Hr O3. lia. }
    (* ---- the D-state: a read, the grant, five reads (grade 0), the call's ticks ---- *)
    assert (MF05 : mfA 0 d d5).
    { pose proof (vw_cur _ WF1) as (_ & PCa & _).
      assert (MFa : mfA 0 d d1) by (rewrite ED1; apply wd_mfA_u8_0; exact PCFE).
      assert (MFb : mfA 0 d1 d2) by (apply wd_mfA_zgrant; exact PCa).
      change (mfA (0 + (0 + 0)) d d5).
      eapply wd_mfA_transW; [exact MFa| eapply wd_mfA_transW; [exact MFb| exact MF5| zcst| zcst]| zcst| zcst]. }
    assert (OB5 : d_out_bytes d5 = d_out_bytes d).
    { pose proof MF05 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O _ _ _ _]. clear - O. lia. }
    assert (AN5x : 0 <= d_alloc_n d5 /\ d_alloc_n d5 + 5 < 2^31).
    { pose proof (vw_alloc_n _ W5) as AN. rewrite AN5 in AN |- *. clear - AN RM2. lia. }
    pose proof (vw_cur _ W5) as (_ & PC5 & _).
    assert (LVM : forall HA m0 (e e' : DS) ps LA0 LBL0, librepAx srep_defA srep_infA trepA tfpA m0 e ps LA0 LBL0 HA ->
              d_h e' = d_h e -> d_t e' = d_t e -> d_blocks e' = d_blocks e -> d_arena e' = d_arena e ->
              librepAx srep_defA srep_infA trepA tfpA m0 e' ps LA0 LBL0 HA).
    { intros HA0 m0 e e' ps LA0 LBL0 H Eh Et Eb _.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m0 e e' ps LA0 LBL0 HA0
               H Eh Et Eb). }
    destruct os as [ds|].
    2: {
      (* ======== deflateInit2_ failed: the note at the library, return 0 ======== *)
      destruct RES as (RCN & -> & -> & MSG).
      cbn [app] in EDI.
      assert (FI : d_arena d6 = d_arena d5 /\ d_t d6 = d_t d5 /\ d_prog d6 = d_prog d5 /\ d_cfg d6 = d_cfg d5
                   /\ d_h d6 = d_h d5 /\ d_blocks d6 = d_blocks d5) by (rewrite EDI; repeat split; reflexivity).
      destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
      assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) d6 (A_wdwalkA.wdA_v5 c2))
        by (rewrite EDI; generalize (d_blocks d5) (d_alloc_n d6); revert R5;
            generalize d5 (A_wdwalkA.wdA_v5 c2); intros dd cc H bl k; exact H).
      assert (WFI : vm_wf d6) by (rewrite EDI; apply wd_vm_wf_alloc; [exact W5| clear - DAN AN5x; lia]).
      (* the invariant after the failed call (A_pendCloseA.plain_closeA_fpk), back at the library *)
      assert (MOI : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG3 d6 s3 mI
                      (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) ([] ++ LBL) errv).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendCloseA.plain_closeA_fpk
          with (d0 := d1) (d := d5) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -96).
        all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                   | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                   | exact ACI_BUFH | exact ACI_RSEG | exact SDF | exact SIF | exact TRF | exact LVM | exact AOK
                   | exact MO5h | exact LXo5 | idtac ].
        all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                   | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb
                   | (rewrite K5t; reflexivity) | (rewrite K5h; reflexivity) | (rewrite K5b; reflexivity)
                   | (rewrite <- app_assoc in HPI; exact HPI)
                   | lazymatch goal with
                     | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                     | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                     | |- _ <= ac_sp _ => clear - FSZ; lia
                     end
                   | idtac ].
        intros a Ha HC NX. apply KEEPI; [exact Ha| rewrite ESP, <- app_assoc; exact HC| exact NX]. }
      assert (MCI : MemInvAc LIB hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)).
      { apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2))).
        exists ((p, A, 16 + 112) :: LA), ([] ++ LBL), errv. eapply wd_minvo_swap; [exact MOI|].
        pose proof MOI as (_ & _ & _ & _ & _ & _ & LRI & _). exists HAo. exact LRI. }
      assert (OBI : d_out_bytes d6 = d_out_bytes d) by (rewrite EDI; exact OB5).
      exact (wd_failnA F RNG d s m c LA hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB AL AH FRB FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 m3 p A LIVE SOE3 PR03 d5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 RLV RWB RML RST AN5 IDS5 HL4 RM1 RM2 RM3 ESP zr d6 s3 RNG3 u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI FRM0I EDI DAN SOI RCR RCN FPLEt FRMI FRWI PR35 PRI5 WR0I MF05 OB5 AN5x PC5 FIa FIt FIp FIc FIh FIb MCI OBI).
    }
    exact (wd_okA F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP V pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS AL AH FRB FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE SOE3 PR03 d5 R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 RLV RWB RML RST AN5 IDS5 HAo HL4 LXo5 TFP TRA MO5h RM1 RM2 RM3 ESP ds zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI NBD LBRI HPI SOI AEFI MII RTI STI KEEPI RCR RES FPLEt FRMI FRWI PR35 PRI5 WR0I MF05 OB5 AN5x PC5).
  Qed.

  Lemma wd_missA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (AOK : actx_siteA F),
    forall (FP : fpA F RNG),
    forall (V : VAT psegs m (V_A F) c),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (SO : stdout_file m (psa_so s)),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (HTR : In [ABase.AMALLOC_PC; AddrA.f_fa_zalloc_hook + 0x5c] (ABase.al_U (ac_L F))),
    forall (FTR : Forall (λ r : Z, In [ABase.AFREE_PC; r] (ABase.al_U (ac_L F))) A_d2wStmt.D2W_FREE_RAS),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (ROOM : arm_room d),
    forall (RSV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (FRM : rw_cells psegs m sp (flo ++ C8 hv0 :: fhi)),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VFK : ∃ c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) ∧ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1)),
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c))),
    forall (WF1 : vm_wf d1),
    forall (KP1 : A_hsiteA.dkeepA d d1),
    forall (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None),
    forall (VT : V_A F + 648 <= ATOP),
    forall (RVA : amem_rng (V_A F) 648),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (ZV : zu64 (V_A F)),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ZH : zu64 hn),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + VSIZE <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + VSIZE <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (RPG : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (RSS : ExecF.rng RNG (shadow_of (sp + -88)) 1),
    forall (y11 y12 y13 y14 y15 y16 y17 : word),
    forall (m2 : mem),
    forall (MI2 : mem_inv psegs m2),
    forall (V2 : VAT psegs m2 (V_A F) (set_pc c (u8_pc c))),
    forall (ST2 : stk psegs m2 (ac_lo F) (sp + -96)),
    forall (NC2 : rw_cells psegs m2 (sp + -88) [C8 (H_hget.hget_n (H_hget.hget_res c (to_bytes (d_prog d)) K_DEF) (wz 0))]),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (DI1 : dinv d1),
    forall (MF1 : mfA 1 d d1),
    forall (MU02 : munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m2),
    forall (WM02 : wmono psegs m m2),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (SZ0K : ∀ m' : mem, munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m' → stk_shz0 psegs m' (ac_sp F) ARM_STACK_A),
    forall (LAD : ∀ b : ablk3, In b LA → disjoint_from [(sp - 112, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)),
    forall (FR2 : ∀ nw : word, rw_cells psegs m2 (sp + -88) [C8 nw] → A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m2 nw),
    ExecF.evtF psegs RNG (λ ms' : machine_state, implMDA RNG ((ok <- dsl_zalloc (amallocD RESV) Lz SIZEOF_z_stream;; (if negb ok then ret None else lv <- dsl_choice 11;; bs <- dsl_choice 8;; wrap <- dsl_choice 3;; mlc <- dsl_choice 9;; stc <- dsl_choice 5;; ' (os, zr) <- zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, Deflate.deflateInit2_m hk {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |} (-1 + Z.of_N lv) Z_DEFLATED (ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap) (1 + Z.of_N mlc) (Z.of_N stc));; znote psa_so set_so_psa (DslBytes.s "want_def lvl=" ++ sdecZ (-1 + Z.of_N lv) ++ DslBytes.s " wb=" ++ sdecZ (ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap) ++ DslBytes.s " ml=" ++ sdecZ (1 + Z.of_N mlc) ++ DslBytes.s " st=" ++ sdecZ (Z.of_N stc) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;; match os with | Some ds => if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_DEF (Some (ZO_def (zr_strm zr) ds)) (ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap + WB_BIAS);; ret (Some (slot, ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap + WB_BIAS, zr_strm zr, ds)) else ret None | None => ret None end)) d1) s (λ (r : option ZArmsGen.defh * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG' ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_HGET) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz hn) x9 (wz (H_hget.hget_p (H_hget.hget_res c (to_bytes (d_prog d)) K_DEF))) y11 y12 y13 y14 y15 y16 y17 (wz (V_A F)) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31) FR (ret_pc (wz A_wdsegA.A_WD_RET_HGET)) fc None m2 (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V SCR HP LR SO pb Ab kb IB1 IB2 IB3 VHU SF0 SF3 HTR FTR PLP ROOM RSV FRM FSZ OSL SP16 SPLO HNS RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP VFK UZ1 VIM VAB FSTK FSTKS FIMG FIMGS FV FVS FFR FFRS AL AH FRB FSTKk d1 EG REL1 WF1 KP1 HG VT RVA VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF RPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MI2 V2 ST2 NC2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2.
  rewrite HG in NC2. cbn [H_hget.hget_p H_hget.hget_n] in NC2 |- *. rewrite HG. cbn [H_hget.hget_p].
  destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
  (* the opened invariant at dsl_zalloc's call: memory m2, the D-state d1, V's cells after the read *)
  assert (FRM2 : rw_cells psegs m2 sp (flo ++ C8 hv0 :: fhi)).
  { eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02|]. cbn [disjoint_from]. unfold VSIZE in *.
    repeat split; lia. }
  pose proof (FR2 _ NC2) as FRW2. destruct FRW2 as [j2 FRW2].
  assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
  { pose proof (stk_release psegs m2 (ac_lo F) (sp + -96) _ ST2 FRW2 ltac:(lia)) as X.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in X.
    cbn [cells_size csize Nat.add] in X. replace (sp + -96 + Z.of_nat 96) with sp in X by lia.
    pose proof (stk_release psegs m2 (ac_lo F) sp _ X FRM2 ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
  assert (WA : warmA F [(sp - 112, sp); (V_A F + 16, V_A F + 24)] []).
  { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
    right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
  assert (SI : scr_ivsA LA []) by (intros iv []).
  assert (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c)) LA LBL errv).
  { eapply minvo_closeWD; [exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| |
                           exact (SZ0K m2 MU02)| | exact V2| exact REL1| exact WF1| reflexivity| reflexivity| exact KAr
                         | exact KH| exact KT| exact KBl| exact KPg| exact KCf| exact KSc| exact KAn].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
        cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
        cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
  (* ==== not found: dsl_zalloc(V, 112) (A_wdwalkA.wd_missA, then A_sitesA.zalloc_siteA) ==== *)
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_missA RNG x1 (wz (ac_gp F)) (wz RATP_A)
            x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
  all: lazymatch goal with
       | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
       | |- _ => first [ assumption | (unfold zu64; lia) | lia | (exists j2; exact FRW2) ]
       end.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
  { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zalloc_siteA RESV LIB hp AI glob_shzA) with (n := 112).
    all: first [ exact MSETF | exact (ll_frameA _ _ LAWS) | exact (ll_arenaA _ _ LAWS) | exact GS_FRAME
               | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE
               | exact ACI_BUF | exact AOK | exact FP | exact MO2 | exact RSV | exact ST2 | idtac ].
    all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in *.
    all: first [ lia | idtac ].
    pose proof (SZ0K m2 MU02) as S2. unfold stk_shz0, ARM_STACK_A in *.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - 131072) 131072); try lia.
    exact S2. }
  cbv beta. intros [ok d2] s2 RNG2 ms3 [FPLE2 PO2].
  destruct PO2 as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m3 & -> & ZC & VH3 & CASE).
  pose proof ZC as (MI3 & STA3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & RT3 & SZ3 & SW3 & SZV3 & GS3
                    & FRK3 & PR23 & ZP3).
  pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & (PEN2m & PEN2r)).
  (* the frames ride through the allocator (they lie at or above its call's sp) *)
  assert (FRM3 : rw_cells psegs m3 sp (flo ++ C8 hv0 :: fhi)) by (apply (FRK3 _ _ FRM2); lia).
  assert (FRW3 : rw_cells psegs m3 (sp + -96)
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
  { apply (FRK3 _ _ FRW2).
    - lia.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA. cbn [cells_size csize Nat.add]. lia. }
  destruct (stk_split psegs m3 (ac_lo F) (sp + -96) (ac_sp F) STA3 ltac:(lia)) as [ST3 _].
  (* the arm-level preservation and the callers' writability up to here *)
  assert (PR03 : presFA AI F (winVA F) m m3).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [| exact PR23].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
      first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA | exact SI ]. }
  assert (WR03 : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                   wview psegs m3 (wa a) <> None).
  { intros a Ha (b & Hb & Hr) W. apply WM02 in W.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s LA LBL (sp + -96) m2 m3
                    AOK HP2 ZP3 b a ltac:(rewrite app_assoc; apply in_or_app; left; exact Hb) Hr)).
    exact W. }
  destruct ok; cbn [negb].
  + (* ======== granted: the create path ======== *)
    destruct CASE as (p & A & -> & -> & BR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BLK3 & RA3 & RSA3).
    set (c2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112)) in *.
    set (d2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA d1 p (16 + 112)) in *.
    assert (DI2 : dinv d2)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI1| lia| exact LIVE]).
    (* the model's five choices: dsl_u8 reads (wd_choices5A) *)
    cbv beta iota delta [negb].
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 11)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 8)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 3)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta zeta.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 9)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 5)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta zeta.
    destruct (wd_choices5A (ac_pay F) (ac_cfg F) d2 c2 REL3 WF3 DI2)
      as (R5 & W5 & D5 & MF5 & K5 & ELV & EWB & EML & EST).
    (* the fresh z_stream q = A + 16 in the granted block *)
    set (q := A + 16) in *.
    pose proof BR as (BK & BN0 & BTOP & B16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (INQ : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
      apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG2 (psa_m s2)
                (LBa F ((p, A, 16 + 112) :: LA) LBL) m3 p A (16 + 112) q 112 HP3 INQ ltac:(unfold q; lia)
                ltac:(unfold q; lia) ltac:(lia)) as (SHQ & _ & RQ & _).
    assert (SZQ : shz0 psegs m3 q 112)
      by (apply wd_shz_al_shz0; [unfold q; lia| lia| unfold q; Z.div_mod_to_equations; lia| exact SHQ]).
    assert (RQS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG2 (shadow_of q) 14).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB, q;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    change (Z.to_nat 112) with 112%nat in BLK3.
    assert (BLK3' : rw_cells psegs m3 q [CB 64 (repeat (Z_to_bv 8 0) 64); CB 8 (repeat (Z_to_bv 8 0) 8);
                                           CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8);
                                           CB 24 (repeat (Z_to_bv 8 0) 24)]).
    { pose proof (rw_cells_split_CB psegs m3 q [] 112 (repeat (Z_to_bv 8 0) 112) [] [64; 8; 8; 8; 24]%nat) as X.
      cbn [app] in X. specialize (X BLK3 eq_refl). exact X. }
    pose proof (ll_fa_readyA _ _ LAWS m3 d1 (pws (set_pc c (u8_pc c))) LA LBL LR3) as FAR3.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    (* ==== the hooks (A_wdwalkA.wd_hooksA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_hooksA with (q := q) (lo := ac_lo F).
    (*           speed: footprint goals to rngkx first; arithmetic ones by the trimmed lia (the block's band keeps BK),
       one plain lia last *)
    all: lazymatch goal with
         | |- forall m' : word -> option byte, _ => idtac
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
             first [ assumption | (rngkx FPLE2 FSTKk) | (rngkx FPLE2 FIMG) | idtac ]
         | |- _ => first [ assumption | exact SZQ | exact FAR3 | exact MI3 | exact BLK3'
                         | (unfold zu64; lia_nd0) | (unfold q; lia_nd0) | (unfold q; lia_nd10 BK)
                         | (unfold q; Z.div_mod_to_equations; lia_nd0) | (unfold q; lia)
                         | idtac ]
         end.
    intros m4 z10 z11 z12 MU4 WM4 MI4 BLK4.
    (* the opened invariant after the grant (m3, d2, c2, the grown arena) *)
    assert (LR3g : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
    { apply (ll_arenaA _ _ LAWS m3 d2 (pws c2) LA LBL d1 p A (16 + 112)); try reflexivity. exact LR3. }
    assert (MO3 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv).
    { split; [exact V3|]. split; [exact REL3|]. split; [exact WF3|]. split; [exact CH3|]. split; [exact SCR3|].
      split; [exact HP3|]. split; [exact LR3g|]. split; [exact AEF3|]. split; [exact SO3|].
      split; [exact PAY3|]. split; [exact CFG3|].
      assert (EP2 : d_prog d2 = d_prog d) by exact KPg. assert (EC2 : d_cfg d2 = d_cfg d) by exact KCf.
      rewrite EBUF, EP2, EC2. unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
      split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
      split; [exact VH3|].
      split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
        all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH
                   | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                   | exact ACI_DSLC | exact ACI_ERRNO ].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
    (* the reads' premises at m3 (ArmReadA.rd_pre_ofA), then through the hooks' stores *)
    assert (PLP2 : 0 < zlength (d_prog d2)) by (change (d_prog d2) with (d_prog d1); rewrite KPg; exact PLP).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 AOK
                (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ MO3))) PLP2)
      as (WFC3 & PRE3 & PB3 & SHB3 & SZV3' & SZP3 & RVA3 & RPA3 & VIMA3 & PLP3).
    assert (BUFAP : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= A \/ A + (16 + 112) <= ab3_addr (ac_buf F)).
    { pose proof (wd_blk_apart_new (ac_L F) RNG2 (psa_m s2) m3 (ac_lb F) (LA ++ LBL) (ac_fk F) (ac_buf F) (p, A, 16 + 112)
                    HP3 INB) as X. exact X. }
    rewrite EBUF in BUFAP. unfold ab3_addr, ab3_size in BUFAP. cbn [fst snd] in BUFAP.
    assert (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F).
    { destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
        by (apply in_or_app; right; exact INF).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INQ INF'
                  ltac:(discriminate)) as [DJ|DJ]; cbn in DJ; unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
    assert (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64) by (unfold q, SHB; lia).
    unfold VSIZE in *.
    assert (V4 : VAT psegs m4 (V_A F) c2).
    { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold VSIZE. split; [unfold q; lia| exact I]. }
    assert (PB4 : u8ro psegs m4 (mv_prog c2) (to_bytes (d_prog d2))).
    { eapply u8ro_transport; [exact PB3| exact MU4|]. cbn [disjoint_from]. split; [| exact I].
      unfold to_bytes. rewrite length_map. change (d_prog d2) with (d_prog d1). change (mv_prog c2) with (mv_prog c).
      rewrite KPg, E1. unfold zlength in *. unfold q. lia_nd1 BUFAP. }
    assert (SZV4 : shz0 psegs m4 (V_A F) 648).
    { unfold shz0 in *. eapply wd_u8ro_shadow_keep2; [exact SZV3'| exact MU4| lia| | exact QBAND].
      rewrite repeat_length. apply wd_shadow_end_band; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; lia. }
    assert (SZP4 : shz psegs m4 (mv_prog c2) (mv_prog_len c2)).
    { destruct SZP3 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
      eapply wd_u8ro_shadow_keep2; [exact SZU0| exact MU4| unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia| | exact QBAND].
      unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
      pose proof (nshz_pos (mv_prog c2) (mv_prog_len c2) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia) ltac:(first [exact PLP3| lia])) as NP.
      pose proof (wd_shadow_end_band (mv_prog c2) (mv_prog_len c2) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia) ltac:(first [exact PLP3| lia])
                    ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia)) as SE. lia_nd. }
    (* ==== the five inlined choices and deflateInit2_'s call (A_wdwalkA.wd_choiceA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_choiceA with (v := c2) (q := q).
    all: lazymatch goal with
         | |- forall m' : word -> option byte, _ => idtac
         | |- _ => first [ exact V4 | exact PB4 | exact MI4 | exact PRE3 | exact PLP3 | exact SZV4 | exact SZP4
                         | exact RVA | exact RPA3 | exact VIMA
                         | (rngk FPLE2; [ assumption])
                         | assumption | (unfold zu64; lia) | lia | idtac ]
         end.
    intros m5 MU5 WM5 MI5 V5 PB5 SZV5 SZP5.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    cbn [fst snd].
    (* the model's five values = the machine's (wd_choices5A) *)
    rewrite ELV, EML, EST.
    match goal with |- context [ZArmsGen.wb_of ?b ?w] =>
      replace (ZArmsGen.wb_of b w) with (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) by (rewrite <- EWB; reflexivity)
    end.
    set (d5 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5
                 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9
                    (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3
                       (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8
                          (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d2)))))))))) in *.
    (* ==== deflateInit2_(q, level, 8, wb, ml, st, "1.3.1", 112) (A_d2wStmt.deflateInit2_stmtA) ==== *)
    assert (MU35 : munch [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] m3 m5).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU4]| eapply munch_weaken; [| exact MU5]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM4| exact WM5]).
    assert (FW35 : Forall (fun iv => AddrA.img_hi <= fst iv) [(q + 64, q + 88); (V_A F + 16, V_A F + 24)]).
    { apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst]; unfold q in *; lia. }
    assert (FS35 : Forall (fun iv => snd iv <= SHB \/ SHB + 2 ^ 44 <= fst iv)
                     [(q + 64, q + 88); (V_A F + 16, V_A F + 24)]).
    { apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd]; unfold q, SHB in *; lia. }
    assert (HP5 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m5).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP3| exact MU35| exact WM35|].
      destruct VFK as (cf & INF & VSZ).
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range; right; left.
      - exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
        split; [exact INQ|]. cbn. unfold q. lia.
      - exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)).
        split; [apply in_or_app; right; exact INF|]. cbn. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (GS5 : glob_shzA m5) by (eapply wd_glob_keep; [exact MU35| exact WM35| exact FS35| exact GS3]).
    destruct (VERS m5 MI5 GS5) as (VB5 & VS5).
    assert (RT5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m5)
      by (eapply wd_rt_cells_keep; [exact MU35| exact WM35| exact FW35| exact RT3]).
    destruct K5 as (K5p & K5c & K5f & K5h & K5t & K5a & K5b & K5s & K5n & K5o & K5w & K5g & K5r & K5l & _).
    assert (AEF5 : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d5).
    { pose proof (wd_aef_keep m3 m5 _ d1 MU35 WM35 FW35 AEF3) as X.
      unfold aef_cells in *. rewrite K5c, K5s, K5n. exact X. }
    assert (ST5 : stk psegs m5 (ac_lo F) (sp + -96)).
    { eapply stk_transport_disjoint; [exact ST3| exact MU35| exact WM35|]. cbn [disjoint_from].
      unfold q in *. repeat split; lia_nd. }
    assert (SZ5 : stk_shz0 psegs m5 (sp + -96) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_STACK_A).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_STACK_A in *. unfold ARM_STACK_A in SZ3.
      assert (S5 : shz0 psegs m5 (ac_sp F - 131072) 131072)
        by (eapply wd_shz0_keep; [exact MU35| exact FS35| lia_nd| lia_nd| lia_nd| exact SZ3]).
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m5 (ac_sp F - 131072) 131072);
        first [exact S5 | lia_nd]. }
    assert (ZS5 : rw_cells psegs m5 q OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.fresh_zstreamA).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.fresh_zstreamA.
      eapply rw_cells_transport; [exact BLK4| exact MU5| exact WM5|].
      cbn [cells_size csize Nat.add disjoint_from]. unfold q in *. split; [lia| exact I]. }
    assert (SZQ5 : shz0 psegs m5 q 112)
      by (eapply wd_shz0_keep; [exact MU35| exact FS35| unfold q; lia_nd| lia_nd| unfold q; lia_nd| exact SZQ]).
    assert (RQS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG2 (shadow_of q) (Z.of_nat (nshz q 112))).
    { replace (Z.of_nat (nshz q 112)) with 14; [exact RQS|].
      unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold q; lia). change (2 ^ 3) with 8. unfold q in *.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia_nd). Z.div_mod_to_equations; lia_nd. }
    assert (RLV : -1 <= A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)) <= 9).
    { unfold A_wdwalkA.wdA_lv. pose proof (Z.mod_pos_bound (u8_val c2 (to_bytes (d_prog d2))) 11 ltac:(lia)). lia. }
    assert (RWB : -16 <= A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) <= 32).
    { unfold A_wdwalkA.wdA_wb, A_wdsegA.wbA. cbv zeta.
      pose proof (Z.mod_pos_bound (u8_val (A_wdwalkA.vnx c2) (to_bytes (d_prog d2))) 8 ltac:(lia)).
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
    assert (RML : 1 <= A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)) <= 9).
    { unfold A_wdwalkA.wdA_ml.
      pose proof (Z.mod_pos_bound (u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c2))) (to_bytes (d_prog d2))) 9
                    ltac:(lia)). lia. }
    assert (RST : 0 <= A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)) <= 4).
    { unfold A_wdwalkA.wdA_st.
      pose proof (Z.mod_pos_bound (u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c2))))
                                    (to_bytes (d_prog d2))) 5 ltac:(lia)). lia. }
    assert (LBR5 : lbl_relA (d_blocks d5) LBL).
    { rewrite K5b. change (d_blocks d2) with (d_blocks d1). rewrite KBl.
      pose proof LR as (HA0 & _ & _ & LBR0 & _). exact LBR0. }
    assert (AN5 : d_alloc_n d5 = d_alloc_n d) by (rewrite K5n; exact KAn).
    pose proof (di_wf _ D5) as WF5'. pose proof (di_ids _ D5) as IDS5.
    (* ==== the invariant at deflateInit2_'s call (pc-inflate's A_wisiteA, replayed) ==== *)
    assert (MCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt LIB hp AI glob_shzA).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk.
      all: first [ exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV
                 | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG ]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt in MCC.
    (* the blocks before the grant: apart from the new block and from V's frame, inside the heap's bounds *)
    assert (OB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
              (ab3_addr b + ab3_size b <= A \/ A + (16 + 112) <= ab3_addr b)
              /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + 648 <= ab3_addr b)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP).
    { intros b Hb.
      pose proof (wd_blk_apart_in2 _ _ _ _ (ac_lb F) (LA ++ LBL) (ac_fk F) b (p, A, 16 + 112) HP3 Hb) as D1.
      destruct VFK as (cf & INF & VSZ).
      assert (INb : In (to_ablock b) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
      { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
          [left; exact Hb| right; right; exact Hb]. }
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
        by (apply in_or_app; right; exact INF).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb) as (B0 & _ & BB).
      destruct b as [[pb0 Ab0] kb0].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ, B0, BB; unfold ab3_addr, ab3_size in D1 |- *; cbn [fst snd] in D1 |- *;
        unfold V_A, A_V_OFF, A_V_SIZE in VSZ |- *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0 |- *;
        clear - D1 DJ B0 BB VSZ; repeat split; lia. }
    assert (OUT35 : forall a, 0 <= a < 2^64 ->
              (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
               \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
              outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] a).
    { assert (OBL : forall b, In b LBL \/ In b (lib_arenaA LA) -> In b (ac_lb F ++ LA ++ LBL)).
      { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
      intros a Ha HA.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - pose proof (OB b (OBL b (or_introl Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
        clear - O1 O2 Hr. repeat split; lia.
      - pose proof (OB b (OBL b (or_intror Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
        clear - O1 O2 Hr. repeat split; lia.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. cbn [outside]. unfold q. clear - Hd BK VIM. repeat split; lia.
      - assert (A' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= a' < ATOP).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)];
            [pose proof (OB b (OBL b (or_introl Hb))) as (_ & _ & O3 & O4)
            | pose proof (OB b (OBL b (or_intror Hb))) as (_ & _ & O3 & O4)]; clear - O3 O4 Hr; lia. }
        assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
        { clear - A' AH. unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *.
          rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        cbn [outside]. unfold SHB in SB, QBAND. clear - SB QBAND VBAND. repeat split; lia. }
    (* the library before the grant, at its header map, carried to m5 *)
    pose proof LR3 as (HAo & LXo3).
    pose proof LXo3 as (_ & _ & LBRo & _ & _ & HL4 & _).
    assert (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo)
      by (eapply wd_libx_munch; [exact LXo3| exact MU35| exact WM35| exact OUT35]).
    (* the library at the grown list at m4 *)
    assert (LR4 : LIB m4 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
    { exists HAo. pose proof REPL as (_ & _ & _ & _ & _ & _ & TRA & _).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m4 d1 d2);
        [| reflexivity| reflexivity| reflexivity].
      eapply wd_libx_munch; [exact LXo3| exact MU4| exact WM4|].
      intros a Ha HA. pose proof (OUT35 a Ha HA) as (O1 & _ & _). split; [exact O1| exact I]. }
    assert (HP4 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m4).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP3| exact MU4| exact WM4|].
      constructor; [| constructor]. cbn [fst snd]. right; left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
      split; [exact INQ| cbn; unfold q; lia]. }
    (* m4: the hooks' stores lie in the new stream's payload (A_pendGA.minvc_close_callA_fpk) *)
    assert (MO4 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m4 c2 ((p, A, 16 + 112) :: LA) LBL errv).
    { eapply (MCC LIB F RNG2 RNG2 d2 d2 s2 s2 m3 m4 c2 ((p, A, 16 + 112) :: LA) LBL [] errv (sp + -96)
                (fun a => q + 64 <= a < q + 88)).
      - exact AOK.
      - exact MO3.
      - clear - SPLO ALS. lia.
      - clear - FSZ. lia.
      - fprf.
      - intros a Ha _ NX. split; [apply MU4; rewrite wa_unsigned by lia; cbn [outside]; split; [exact NX| exact I]| apply WM4].
      - intros a Xa. left. exists (p, A, 16 + 112). split.
        + unfold lib_arenaA. cbn [length]. replace (S (length LA) - 3)%nat with (S (length LA - 3)) by (clear - HL4; lia).
          cbn [firstn]. left. reflexivity.
        + unfold ab3_addr, ab3_size. cbn [fst snd]. cbv beta in Xa. unfold q in Xa. clear - Xa. lia.
      - exact HP4.
      - reflexivity.
      - eapply wd_aef_cells_munch; [exact AEF3| exact MU4| exact WM4|]. constructor; [| constructor]. cbn [fst]. unfold q.
        clear - BK. lia.
      - exact MI4.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP3| exact HP4| exact RT3].
      - eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4|]. cbn [disjoint_from]. unfold q.
        split; [clear - BK ALO AL; lia| exact I].
      - exact REL3.
      - exact WF3.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact LR4. }
    (* m5: the choices' store is V's pc word (minvo_closeWD) *)
    assert (MO5 : MemInvAo LIB hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv).
    { pose proof MO4 as (_ & _ & _ & _ & SCR4 & _ & _ & _ & SO4 & _ & _ & _ & _ & _ & _ & _ & _ & STK4 & _ & _ & SZ04 & _).
      eapply (minvo_closeWD F RNG2 d2 d5 s2 m4 m5 [(V_A F + 16, V_A F + 24)] [] c2 (A_wdwalkA.wdA_v5 c2));
        [exact MO4| exact AOK| exact MU5| exact WM5| | intros iv []| exact MI5| | | | | exact V5| exact R5| exact W5
        | reflexivity| reflexivity| exact K5a| exact K5h| exact K5t| exact K5b| exact K5p| exact K5c| exact K5s
        | exact K5n].
      - constructor; [| apply warmA_nil]. right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia.
      - eapply stk_transport_disjoint; [exact STK4| exact MU5| exact WM5|]. cbn [disjoint_from].
        split; [clear - VT ALO; lia| exact I].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO4| exact MU5| exact WM5| |];
          cbn [disjoint_from]; repeat split; clear - VIM; lia.
      - unfold stk_shz0, shz0 in SZ04 |- *. unfold ARM_STACK_A in SZ04 |- *.
        eapply wd_u8ro_shadow_keep2; [exact SZ04| exact MU5| clear - ALS ALO AL; lia| | unfold SHB; clear - VBAND; lia].
        rewrite repeat_length. apply wd_shadow_end_band; clear - ALS ALO AL AAB AB47; lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
          [exact SCR4| exact K5t| exact MU5| exact WM5| | | | | ];
          try (cbn [disjoint_from]; split; [clear - VIM; lia| exact I]).
        intros b [<-|Hb]; cbn [disjoint_from]; split; try exact I.
        + unfold ab3_addr, ab3_size. cbn [fst snd]. clear - VQ. lia.
        + pose proof (OB b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & O2 & _). clear - O2. lia. }
    (* the same invariant at the library's header map before the grant (A_pendCloseA's input) *)
    pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
    assert (LX5 : librepAx srep_defA srep_infA trepA tfpA m5 d5 (pws (A_wdwalkA.wdA_v5 c2)) ((p, A, 16 + 112) :: LA) LBL HAo).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m5 d1 d5);
        [exact LXo5| rewrite K5h; reflexivity| rewrite K5t; reflexivity| rewrite K5b; reflexivity]. }
    assert (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5
                     (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv)
      by (eapply wd_minvo_swap; [exact MO5| exact LX5]).
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_TICKS_MAX in RM2.
    assert (ESP : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; clear - SPLO ALS ALO AL FSZ AAB AB47; lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply D2W with (L := ac_L F) (RNG := RNG2) (d := d5) (s := s2) (LB := ac_lb F ++ (p, A, 16 + 112) :: LA)
                      (LBL := LBL) (FK := ac_fk F) (m := m5) (lo := ac_lo F) (pv := q);
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_TICKS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A; rewrite ?ESP.
      (* the heap, the hooks' statics, the D-state *)
      - rewrite <- app_assoc. exact HP5.
      - exact RSV.
      - exact HOOK_CI.
      - exact LBR5.
      - exact AEF5.
      - exact (vw_sched32 _ WF5').
      - exact (proj1 (vw_alloc_n _ WF5')).
      - rewrite AN5. clear - RM2. lia.
      - exact (vw_cfg _ WF5').
      - exact IDS5.
      (* the machine, the stack *)
      - exact MI5.
      - exact RT5.
      - exact ST5.
      - exact ALO.
      - unfold HIGHMEM_LO. clear - AL ALO. lia.
      - clear - SPLO ALS. lia.
      - clear - TOP FSZ. lia.
      - clear - SP16. lia.
      - exact SZ5.
      - reflexivity.
      - vm_compute. reflexivity.
      - exact FRM0.
      (* the unwinder's traces *)
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.A_HOOK_MRA. exact HTR.
      - exact UZ1.
      - exact FTR.
      (* the version string *)
      - exact VB5.
      - exact VS5.
      (* the z_stream *)
      - exact ZS5.
      - unfold q. clear - B16. lia.
      - unfold q. clear - BK. lia.
      - exact SZQ5.
      - unfold amem_rng, q, SHB, HIGHMEM_LO. clear - BK BTOP AH. lia.
      - unfold q. clear - BK. lia.
      - left. unfold q. clear - BTOP ALO. lia.
      - exists (p, A, 16 + 112). split; [apply in_or_app; right; left; reflexivity| unfold ab3_addr, ab3_size, q; cbn; lia].
      (* the footprint *)
      - rngkx FPLE2 FSTK.
      - rngkx FPLE2 FSTKS.
      - rngkx FPLE2 FIMG.
      - rngkx FPLE2 FIMGS.
      - exact RQ.
      - exact RQS5.
      (* the four ints *)
      - clear - RLV. lia.
      - clear - RWB. lia.
      - clear - RML. lia.
      - clear - RST. lia. }
    exact (wd_afterA F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP V pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS AL AH FRB FSTKk d1 EG WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 RNG2 FPLE2 m3 p A LIVE HP3 SOE3 FRM3 FRW3 PR03 WR03 d5 R5 W5 D5 MF5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l ELV EML EST BK BN0 BTOP B16 INQ PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 MU35 WM35 HP5 RLV RWB RML RST AN5 IDS5 OB HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h RM1 RM2 RM3 ESP).
  + (* ======== refused: return 0 (A_wdwalkA.wd_nullA) ======== *)
    destruct CASE as (-> & -> & V3 & CH3 & SCR3 & HP3 & LR3).
    cbv beta iota delta [negb].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_nullA RNG2 x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST3 | (exists j2; exact FRW3) | exact MI3
                         | (rngkx FPLE2 FSTKk)
                         | idtac ]
         end.
    all: try (clear - ALS SPLO; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta. cbn [snd].
    split; [exact FPLE2|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m3, (set_pc c (u8_pc c)), 0, hv0.
    split; [reflexivity|]. split; [exact FRM0|].
    split.
    { exists LA, LBL, errv.
      split; [exact V3|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact CH3|]. split; [exact SCR3|].
      split; [exact HP3|]. split; [exact LR3|]. split; [exact AEF3|]. split; [exact SO3|].
      split; [exact PAY3|]. split; [exact CFG3|].
      rewrite KPg, KCf, EBUF. unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
      split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
      split; [exact VH3|].
      split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
        all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH
                   | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                   | exact ACI_DSLC | exact ACI_ERRNO ].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
    split; [exact FRM3|]. split; [exact PR03|].
    split; [exact DI1|]. split; [exact (wd_mfA_mono 1 6 d d1 MF1 ltac:(lia))|]. split; [exact WR03|].
    split; [reflexivity| intros _; reflexivity].
  Qed.

  Lemma wd_hitA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (AOK : actx_siteA F),
    forall (WF : vm_wf d),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (SO : stdout_file m (psa_so s)),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (FRM : rw_cells psegs m sp (flo ++ C8 hv0 :: fhi)),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (Some (slot, e), d1)),
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c))),
    forall (WF1 : vm_wf d1),
    forall (KP1 : A_hsiteA.dkeepA d d1),
    forall (HG : e = nthN slot (d_h d) h_empty ∧ (slot < 16)%N ∧ h_kind e = K_DEF ∧ ∃ p : Z, H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = Some (K_DEF, p, h_n e) ∧ hp (h_p e) p ∧ 0 <= p < 2 ^ 64 ∧ p = ArmKitM1A.pword slot (mv_h c)),
    forall (VT : V_A F + 648 <= ATOP),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + VSIZE <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + VSIZE <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (RPG : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (RSS : ExecF.rng RNG (shadow_of (sp + -88)) 1),
    forall (y11 y12 y13 y14 y15 y16 y17 : word),
    forall (m2 : mem),
    forall (MI2 : mem_inv psegs m2),
    forall (V2 : VAT psegs m2 (V_A F) (set_pc c (u8_pc c))),
    forall (ST2 : stk psegs m2 (ac_lo F) (sp + -96)),
    forall (NC2 : rw_cells psegs m2 (sp + -88) [C8 (H_hget.hget_n (H_hget.hget_res c (to_bytes (d_prog d)) K_DEF) (wz 0))]),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (DI1 : dinv d1),
    forall (MF1 : mfA 1 d d1),
    forall (MU02 : munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m2),
    forall (WM02 : wmono psegs m m2),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (SZ0K : ∀ m' : mem, munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m' → stk_shz0 psegs m' (ac_sp F) ARM_STACK_A),
    forall (LAD : ∀ b : ablk3, In b LA → disjoint_from [(sp - 112, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)),
    forall (FR2 : ∀ nw : word, rw_cells psegs m2 (sp + -88) [C8 nw] → A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m2 nw),
    ExecF.evtF psegs RNG (λ ms' : machine_state, implMDA RNG (match h_p e with | Some (ZO_def z ds) => ret (Some (slot, h_n e, z, ds)) | _ => ret None end d1) s (λ (r : option ZArmsGen.defh * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG' ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_HGET) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz hn) x9 (wz (H_hget.hget_p (H_hget.hget_res c (to_bytes (d_prog d)) K_DEF))) y11 y12 y13 y14 y15 y16 y17 (wz (V_A F)) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31) FR (ret_pc (wz A_wdsegA.A_WD_RET_HGET)) fc None m2 (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK WF SCR HP LR SO pb Ab kb IB1 IB2 IB3 VHU PLP FRM FSZ OSL SP16 SPLO HNS RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS FIMG FIMGS FV FVS FFR FFRS AL AH FRB FSTKk slot e d1 EG REL1 WF1 KP1 HG VT VIMA PLP' FLOB ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF RPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MI2 V2 ST2 NC2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2.
  destruct HG as (Ee & SLT & HK & pv & HRES & HPP & PVR & PW).
  rewrite HRES in NC2. cbn [H_hget.hget_p H_hget.hget_n] in NC2 |- *. rewrite HRES. cbn [H_hget.hget_p].
  (* the slot holds a K_DEF stream (the library's kinds law) *)
  pose proof (vw_h_len _ WF) as HL16.
  assert (INE : In e (d_h d)).
  { rewrite Ee. rewrite nthN_nth. apply nth_In. lia. }
  destruct (ll_kindsA _ _ LAWS m d (pws c) LA LBL e LR INE) as ((KD & _) & _).
  destruct (KD HK) as (z & ds & EP).
  pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & HNR). cbn beta in HNR.
  assert (PV0 : 0 < pv) by (rewrite EP in HPP; exact (ll_hp_nzA _ _ LAWS _ _ HPP)).
  destruct HNS as [HN0|HNS].
  + (* hn = NULL: return pv (A_wdwalkA.wd_hit0A) *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_hit0A RNG x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST2 | exact (FR2 _ NC2) | exact MI2 | idtac ]
         end.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
    rewrite EP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    split; [fprf|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
    (* the arm's frame and stack at m2 *)
    assert (FRM2 : rw_cells psegs m2 sp (flo ++ C8 hv0 :: fhi)).
    { eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02|]. cbn [disjoint_from]. unfold VSIZE in *.
      repeat split; lia. }
    assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m2 (ac_lo F) sp _ STF FRM2 ltac:(lia)) as X. rewrite FSZ in X. exact X. }
    assert (WA : warmA F [(sp - 112, sp); (V_A F + 16, V_A F + 24)] []).
    { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
      right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
    exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m2, (set_pc c (u8_pc c)), pv, hv0.
    split; [reflexivity|]. split; [exact FRM0|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
        [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
        | exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| | reflexivity| | | exact V2
        | exact REL1| exact WF1| reflexivity| reflexivity| exact KAr| exact KH| exact KT| exact KBl| exact KPg| exact KCf
        | exact KSc| exact KAn].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
          cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
      - exact (SZ0K m2 MU02).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
          [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
          cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
    split; [exact FRM2|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
            first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA
                  | exact SI ]|].
    split; [exact DI1|]. split; [exact (wd_mfA_mono 1 6 d d1 MF1 ltac:(lia))|].
    split; [intros a _ _ W; apply WM02; exact W|].
    split; [lia|]. split; [exact SLT|]. split; [lia|].
    split.
    { rewrite KH. subst e. destruct (nthN slot (d_h d) h_empty) as [k0 p0 n0] eqn:EN.
      cbn in HK, EP |- *. subst k0 p0. reflexivity. }
    split; [| rewrite HN0; reflexivity].
    rewrite nthN_nth. unfold pws. cbn [mv_h set_pc]. rewrite PW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.pword.
    exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)).
  + (* hn = the slot in the arm's frame: *hn = n, return pv (A_wdwalkA.wd_hitNA) *)
    set (k0 := Z.of_nat (cells_size flo)) in *.
    assert (K0R : 0 <= k0) by (unfold k0; lia).
    assert (FSZ' : sp + k0 + 8 <= ac_sp F).
    { rewrite <- FSZ. unfold k0. rewrite cells_size_app. cbn [cells_size csize]. lia. }
    assert (FRM2 : rw_cells psegs m2 sp (flo ++ C8 hv0 :: fhi)).
    { eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02|]. cbn [disjoint_from]. unfold VSIZE in *.
      repeat split; lia. }
    pose proof FRM2 as FRS. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FRS.
    destruct FRS as (FLO2 & FHI2). fold k0 in FHI2.
    change (C8 hv0 :: fhi) with ([C8 hv0] ++ fhi) in FHI2.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FHI2. destruct FHI2 as (HV2 & FHR2).
    cbn [cells_size csize Nat.add] in FHR2.
    assert (HNZ : hn <> 0) by lia.
    assert (SZH2 : u8ro psegs m2 (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0]).
    { pose proof (SZ0K m2 MU02) as S2. unfold stk_shz0, ARM_STACK_A in S2. apply wd_shz0_1.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - 131072) 131072); try lia.
      exact S2. }
    assert (RHN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG hn 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    assert (RHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (Z.shiftr hn 3 + SHB) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_hitNA RNG x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST2 | exact (FR2 _ NC2) | exact MI2
                         | (rewrite HNS; exact HV2) | idtac ]
         end.
    intros m3 MU3 WM3 MI3 HC3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
    rewrite EP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    split; [fprf|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
    (* memory: the frames, V's pc word, the slot *)
    assert (MU03 : munch [(sp - 112, sp); (V_A F + 16, V_A F + 24); (hn, hn + 8)] m m3).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU02]| eapply munch_weaken; [| exact MU3]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM03 : wmono psegs m m3) by (eapply wmono_trans; [exact WM02| exact WM3]).
    (* the arm's frame at m3, the slot holding n *)
    assert (FRM3 : rw_cells psegs m3 sp (flo ++ C8 (wz (h_n e)) :: fhi)).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split.
      - eapply rw_cells_transport; [exact FLO2| exact MU3| exact WM3|]. cbn [disjoint_from]. fold k0. split; [lia| exact I].
      - fold k0. change (C8 (wz (h_n e)) :: fhi) with ([C8 (wz (h_n e))] ++ fhi).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split; [rewrite <- HNS; exact HC3|].
        cbn [cells_size csize Nat.add]. eapply rw_cells_transport; [exact FHR2| exact MU3| exact WM3|].
        cbn [disjoint_from]. split; [lia| exact I]. }
    assert (STA3 : stk psegs m3 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m3 (ac_lo F) sp _ STF FRM3 ltac:(lia)) as X.
      replace (sp + Z.of_nat (cells_size (flo ++ C8 (wz (h_n e)) :: fhi))) with (ac_sp F) in X; [exact X|].
      rewrite <- FSZ. rewrite !cells_size_app. reflexivity. }
    assert (WA : warmA F [(sp - 112, sp); (V_A F + 16, V_A F + 24); (hn, hn + 8)] []).
    { apply warmA_cons_stk; [lia| lia|]. constructor.
      - right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia.
      - apply warmA_cons_stk; [lia| lia| apply warmA_nil]. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (SZ03 : stk_shz0 psegs m3 (ac_sp F) ARM_STACK_A).
    { pose proof (SZ0K m2 MU02) as S2. unfold ARM_STACK_A in *. unfold stk_shz0, shz0 in *.
      eapply wd_u8ro_shadow_keep; [exact S2| exact MU3| lia| | lia].
      rewrite repeat_length. apply wd_nshz_small; lia. }
    destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
    exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m3, (set_pc c (u8_pc c)), pv,
      (wz (h_n e)).
    split; [reflexivity|]. split; [exact FRM0|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
        [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
        | exact MO0| exact AOK| exact MU03| exact WM03| exact WA| exact SI| exact MI3| exact STA3| | reflexivity
        | exact SZ03| | | exact REL1| exact WF1| reflexivity| reflexivity| exact KAr| exact KH| exact KT| exact KBl
        | exact KPg| exact KCf| exact KSc| exact KAn].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU03| exact WM03| |];
          cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
          [exact SCR| exact KT| exact MU03| exact WM03| | | | |];
          cbn [disjoint_from]; unfold VSIZE in *; try (repeat split; lia).
        intros b Hb. pose proof (LAD b Hb) as (D1 & D2 & _).
        assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
        repeat split; lia_nd2 D1 D2.
      - unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3|]. rewrite vcells_size.
        cbn [disjoint_from]. unfold VSIZE. split; [lia| exact I]. }
    split; [exact FRM3|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
            first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU03 | exact WM03 | exact WA
                  | exact SI ]|].
    split; [exact DI1|]. split; [exact (wd_mfA_mono 1 6 d d1 MF1 ltac:(lia))|].
    split; [intros a _ _ W; apply WM03; exact W|].
    split; [lia|]. split; [exact SLT|]. split; [lia|].
    split.
    { rewrite KH. subst e. destruct (nthN slot (d_h d) h_empty) as [k1 p1 n1] eqn:EN.
      cbn in HK, EP |- *. subst k1 p1. reflexivity. }
    split; [| replace (hn =? 0) with false by (symmetry; apply Z.eqb_neq; exact HNZ); reflexivity].
    rewrite nthN_nth. unfold pws. cbn [mv_h set_pc]. rewrite PW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.pword.
    exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)).
  Qed.

  Theorem want_def_siteA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.want_def_siteA_stmt.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI SF0 SF3 HTR FTR PLP ROOM RSV FRM FSZ OSL SP16 SPLO HNS RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.WD_STACK_A in *. unfold ARM_STACK_A, KILL_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    (* the stack below the arm's frame, and its footprint *)
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (FSTKk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* ==== the model's dsl_hget ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.want_defA, ZArmsGen.want_def.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_hget Lz K_DEF)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA K_DEF));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.dsl_hget_runA|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hget_sim hp (ac_pay F) (ac_cfg F) K_DEF d c REL WF) as HG.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA K_DEF d) as [g d1] eqn:EG. cbn [fst snd] in *.
    destruct HG as (REL1 & WF1 & KP1 & HG).
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG d s m c AOK
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO0))) PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RVA & RPA & VIMA & PLP').
    (* the walk's two word facts, once (the later calls of A_wdwalkA find them by assumption) *)
    assert (ZV : zu64 (V_A F))
      by first [ (unfold zu64; lia) | (unfold V_A, A_V_OFF, VSIZE in *; unfold zu64; lia) ].
    assert (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)))
      by (rewrite cells_size_app; cbn [cells_size csize]; lia).
    assert (ZH : zu64 hn) by (unfold zu64; destruct HNS as [-> | ->]; lia).
    (* ==== want_def's prologue (A_wdwalkA.wd_enterA), to dsl_hget's entry ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_enterA RNG x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | (unfold V_A, A_V_OFF, VSIZE in *; unfold zu64; lia) | idtac ]
         end.
    intros m1 MU1 WM1 MI1 ST1 [j0 FR1] SHB1.
    (* the facts dsl_hget reads, at m1: the prologue wrote only want_def's frame *)
    assert (DJF : forall A n, A + n <= sp - 96 \/ sp <= A -> disjoint_from [(sp + -96, sp)] A n)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    unfold VSIZE in *.
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply DJF.
      unfold VSIZE. lia. }
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv).
    (* the payload lies in the input buffer, a heap block below ATOP *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as BBUF.
    pose proof REL as (E1 & E2 & _).
    assert (PBLO : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, E2; lia).
    assert (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d))).
    { eapply u8ro_transport; [exact PB| exact MU1|]. apply DJF. left.
      unfold to_bytes. rewrite length_map. rewrite E1, E2 in PBLO. unfold zlength in PBLO. lia. }
    (* the shadow facts: the shadow band lies below the run's floor *)
    assert (LOA : 140735332483072 <= sp + -96) by lia.
    assert (SZV1 : shz0 psegs m1 (V_A F) 648).
    { unfold shz0 in *. eapply wd_u8ro_shadow_keep; [exact SZV0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA. lia.
      - rewrite repeat_length. apply wd_nshz_small; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; lia. }
    assert (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)).
    { destruct SZP0 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
      eapply wd_u8ro_shadow_keep; [exact SZU0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO in RPA. lia.
      - unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        pose proof (wd_nshz_small (mv_prog c) (mv_prog_len c) ltac:(lia) ltac:(lia)
                      ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA; lia)) as NS. lia. }
    assert (SZOA : shz0 psegs m1 (sp + -88) 8).
    { unfold stk_shz0 in SZ0.
      assert (SZ0' : shz0 psegs m1 (ac_sp F - 131072) 131072).
      { unfold shz0 in *. eapply wd_u8ro_shadow_keep; [exact SZ0| exact MU1| lia| | exact LOA].
        rewrite repeat_length. apply wd_nshz_small; lia. }
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - 131072) 131072); try lia.
      exact SZ0'. }
    assert (NC1 : rw_cells psegs m1 (sp + -88) [C8 (wz 0)])
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_frame_n; exact FR1).
    (* the payload's footprint and its shadow's: a slice of the input buffer's heap block (A_ksiteA.blk_factsK) *)
    assert (BUFF : exists pb Ab kb, ac_buf F = (pb, Ab, kb)) by (destruct (ac_buf F) as [[pb Ab] kb]; eauto).
    destruct BUFF as (pb & Ab & kb & EBUF).
    assert (INHb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab kb) (LBa F LA LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, kb). split; [reflexivity|].
      apply in_or_app. left. rewrite <- EBUF. exact INB. }
    rewrite EBUF in IB1, IB3. unfold ab3_addr, ab3_size in IB1, IB3. cbn [fst snd] in IB1, IB3.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m
                pb Ab kb (mv_prog c) (mv_prog_len c) HP INHb) as (_ & _ & RPG & WPG).
    { rewrite E1. unfold zlength in *. lia. }
    { rewrite E1, E2. lia. }
    { exact PLP'. }
    assert (RPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c))
                    (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPG.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPG| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB, nshz in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia);
        unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia. }
    (* the stack slot's footprint and its shadow byte's *)
    assert (RSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (sp + -88)) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* ==== dsl_hget(V, K_DEF, &n) (A_hgetA.dsl_hget_specA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_specA RNG (sp + -96) (V_A F) (sp + -88) (wz 0) c
                (to_bytes (d_prog d)) K_DEF (ac_lo F) m1 FR fc).
      all: first [ exact V1 | exact PB1 | exact MI1 | exact PRE | exact NC1 | exact SHB1 | exact SZP1 | exact SZOA
                 | (unfold VSIZE; exact SZV1) | exact RVA | exact RPA | exact VIMA | exact FIMG | exact FV | exact FVS
                 | exact FP | exact ST1 | exact RPG | exact RPS | exact RSS | idtac ].
      (*           speed: each goal to its one route (the rng goals, the window, the VSIZE / K_DEF ones, the rest) *)
      all: lazymatch goal with
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia_nd| lia_nd]
           | |- amem_rng _ _ => unfold amem_rng, HIGHMEM_LO; lia_nd
           | |- context [VSIZE] => unfold VSIZE; lia_nd
           | |- context [K_DEF] => unfold K_DEF; lia_nd
           | |- _ => lia_nd
           end. }
    cbv beta. intros ms2 POST2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_postA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_postR in POST2.
    destruct POST2 as (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & NC2
                       & SHB2 & SZV2 & SZP2 & SZOA2).
    (* the model's D-state after the hget: one dsl_u8 read *)
    assert (ED1 : d1 = snd (u8DA d)).
    { pose proof (f_equal snd EG) as ES.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA in ES.
      destruct (u8DA d) as [b0 d0]. cbn [snd] in ES |- *. symmetry. exact ES. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (DI1 : dinv d1) by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dinv_u8DA; exact DI).
    assert (MF1 : mfA 1 d d1) by (rewrite ED1; apply wd_mfA_u8; exact PCFE).
    (* memory so far: want_def's frame and dsl_hget's below it, V's pc word *)
    assert (MU02 : munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    (* V's fake frame lies in a client window below the shadow band or above it *)
    assert (VBAND : V_A F + 648 <= 2147446784 \/ 17594333495296 <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* the arm stack's zero shadow rides through writes to the stack and V's pc word *)
    assert (SZ0K : forall m', munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { intros m' MU'. unfold ARM_STACK_A. unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU'|].
      rewrite repeat_length. cbn [disjoint_from]. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      destruct VBAND as [VB|VB]; Z.div_mod_to_equations; repeat split; lia. }
    (* the arena blocks: heap blocks below ATOP, apart from V's fake frame *)
    assert (LAD : forall b, In b LA -> disjoint_from [(sp - 112, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
      destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      assert (INb' : In (to_ablock b) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact INb).
      destruct b as [[pb' Ab'] kb'].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb' INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ; unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; cbn [disjoint_from];
        unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    (* want_def's frame at m2: the local n as dsl_hget left it, the saved registers untouched *)
    assert (FR2 : forall nw, rw_cells psegs m2 (sp + -88) [C8 nw] ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m2 nw).
    { intros nw NW. exists j0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in *.
      change (CB 8 j0 :: C8 (wz 0) :: ?r) with ([CB 8 j0] ++ [C8 (wz 0)] ++ r) in FR1.
      change (CB 8 j0 :: C8 nw :: ?r) with ([CB 8 j0] ++ [C8 nw] ++ r).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FR1. destruct FR1 as [FJ FR1].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FR1. destruct FR1 as [_ FRr].
      cbn [cells_size csize Nat.add] in FRr.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split.
      - eapply rw_cells_transport; [exact FJ| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add].
        cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. cbn [cells_size csize Nat.add].
        replace (sp + -96 + Z.of_nat 8) with (sp + -88) by lia. split; [exact NW|].
        replace (sp + -88 + Z.of_nat 8) with (sp + -96 + Z.of_nat 8 + Z.of_nat 8) by lia.
        eapply rw_cells_transport; [exact FRr| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add].
        cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
    destruct g as [[slot e]|].
    - (* ======== hit: a live K_DEF stream in [slot] ======== *)
      exact (wd_hitA F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK WF SCR HP LR SO pb Ab kb IB1 IB2 IB3 VHU PLP FRM FSZ OSL SP16 SPLO HNS RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS FIMG FIMGS FV FVS FFR FFRS AL AH FRB FSTKk slot e d1 EG REL1 WF1 KP1 HG VT VIMA PLP' FLOB ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF RPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MI2 V2 ST2 NC2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2).
    - (* ======== miss: create one ======== *)
      exact (wd_missA F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V SCR HP LR SO pb Ab kb IB1 IB2 IB3 VHU SF0 SF3 HTR FTR PLP ROOM RSV FRM FSZ OSL SP16 SPLO HNS RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP VFK UZ1 VIM VAB FSTK FSTKS FIMG FIMGS FV FVS FFR FFRS AL AH FRB FSTKk d1 EG REL1 WF1 KP1 HG VT RVA VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF RPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MI2 V2 ST2 NC2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2).
  Qed.
End WdsiteA.
